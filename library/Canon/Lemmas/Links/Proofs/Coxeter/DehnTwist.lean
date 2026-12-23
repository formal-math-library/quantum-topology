import Canon.Lemmas.Coxeter.TitsConjecture.FreeRepresentation
import Canon.Published.Coxeter.DehnTwistRepresentation
import Mathlib.CategoryTheory.SingleObj

/-!
# The representation of Crisp and Paris on a free groupoid and on a free group

The Artin group of a Coxeter matrix with entries `2` and `3` off the diagonal acts by Dehn twists on
the fundamental groupoid of a surface. This is the free groupoid on a graph with a loop `α_s` at
each vertex `s` and an edge `β_{s,t}` for each entry `3` with `s < t`; the action is given by
`Published.Coxeter.CrispParis.twist` and `Published.Coxeter.CrispParis.representation`. The proof of
the conjecture of Tits applies the same formulas to a free group with the symbols `α s` and `β s t`,
where there is a symbol `β s t` for every pair: `CoxeterMatrix.Tits.twist` and
`CoxeterMatrix.Tits.representation`.

A path of the groupoid is determined by its ends and by its word in these symbols. On the words of
paths the two actions are the same. On the further symbols `β s t` the action on the free group is
given by paths of the groupoid as well.

## Main results

* `Published.Links.CrispParis.word_injective`: the word of a path determines it.
* `Published.Links.CrispParis.eq_twist_iff`: the twist of the free group in terms of the twist of
  the free groupoid. The converse is `Published.Links.CrispParis.eq_groupoid_twist_iff`.
* `Published.Links.CrispParis.eq_representation_iff`: the representation on the free group in terms
  of the representation on the free groupoid. The converse is
  `Published.Links.CrispParis.eq_groupoid_representation_iff`.
* `Published.Links.CrispParis.exists_coxeterMatrix`: every simple graph is the graph of the entries
  `3` of a Coxeter matrix of this kind.
-/

noncomputable section

open CategoryTheory MulOpposite Published.Coxeter.CrispParis
open CoxeterMatrix (Tits.α Tits.β)

universe u

namespace Published.Links.CrispParis

variable {S : Type u} [LinearOrder S] {M : CoxeterMatrix S}

/-- The symbol of an edge of the graph of a Coxeter matrix. -/
def edgeWord : ∀ {r s : Graph M}, Edge M r s → FreeGroup (S ⊕ S × S)
  | _, _, .loop s => Tits.α s
  | _, _, .arrow s t _ => Tits.β s t

variable (M) in
/-- The functor that sends a path to its word in the free group on loops and pairs. -/
def wordFunctor : Quiver.FreeGroupoid (Graph M) ⥤ SingleObj (FreeGroup (S ⊕ S × S))ᵐᵒᵖ :=
  Quiver.FreeGroupoid.lift { obj := fun _ => SingleObj.star _, map := fun e => op (edgeWord e) }

/-- The word of a path. -/
def word {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) : FreeGroup (S ⊕ S × S) :=
  unop ((wordFunctor M).map f)

theorem word_id (x : Quiver.FreeGroupoid (Graph M)) : word (𝟙 x) = 1 :=
  congrArg unop ((wordFunctor M).map_id x)

theorem word_comp {x y z : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) (g : y ⟶ z) :
    word (f ≫ g) = word f * word g :=
  congrArg unop ((wordFunctor M).map_comp f g)

theorem word_inv {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) : word (inv f) = (word f)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← word_comp, IsIso.inv_hom_id, word_id]

theorem word_alpha (s : S) : word (alpha M s) = Tits.α s :=
  one_mul (Tits.α s)

theorem word_beta {s t : S} (h : IsJoined M s t) : word (beta h) = Tits.β s t :=
  one_mul _

theorem word_zpow {x : Quiver.FreeGroupoid (Graph M)} (f : End x) (m : ℤ) :
    word (f ^ m).asHom = word f.asHom ^ m := by
  let φ : End x →* (FreeGroup (S ⊕ S × S))ᵐᵒᵖ :=
    { toFun := fun g => op (word g.asHom)
      map_one' := congrArg op (word_id x)
      map_mul' := fun g h => congrArg op (word_comp h g) }
  exact congrArg unop (map_zpow φ f m)

/-- A property of paths holds if it holds for the generators and is stable under the operations of
the groupoid. -/
theorem hom_induction {P : ∀ {x y : Quiver.FreeGroupoid (Graph M)}, (x ⟶ y) → Prop}
    (hid : ∀ x : Quiver.FreeGroupoid (Graph M), P (𝟙 x))
    (hcomp : ∀ {x y z : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) (g : y ⟶ z),
      P f → P g → P (f ≫ g))
    (hinv : ∀ {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y), P f → P (inv f))
    (hα : ∀ s, P (alpha M s)) (hβ : ∀ {s t : S} (h : IsJoined M s t), P (beta h))
    {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) : P f := by
  have hinv' {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) (hf : P f) : P (Groupoid.inv f) := by
    rw [Groupoid.inv_eq_inv]
    exact hinv f hf
  have key : ∀ {a b : Quiver.Symmetrify (Graph M)} (p : Quiver.Path a b),
      P ((Quotient.functor (Quiver.FreeGroupoid.redStep (V := Graph M))).map p) := by
    intro a b p
    induction p with
    | nil => exact hid _
    | @cons b c p e ih =>
      refine hcomp _ ((Quotient.functor Quiver.FreeGroupoid.redStep).map e.toPath) ih ?_
      rcases e with e | e
      · cases e with
        | loop => exact hα b
        | arrow _ h => exact hβ h
      · cases e with
        | loop => exact hinv' _ (hα b)
        | arrow _ h => exact hinv' _ (hβ h)
  obtain ⟨p, rfl⟩ := (Quotient.functor _).map_surjective f
  exact key p

/-- The paths that start at a given vertex. -/
abbrev PathsFrom (x₀ : Quiver.FreeGroupoid (Graph M)) :=
  Σ x : Quiver.FreeGroupoid (Graph M), (x₀ ⟶ x)

variable {x₀ : Quiver.FreeGroupoid (Graph M)}

open Classical in
/-- Continuing the paths that end at the source of `e` by `e`, and those that end at its target by
the inverse of `e`. -/
def continueBy {x y : Quiver.FreeGroupoid (Graph M)} (e : x ⟶ y) (p : PathsFrom x₀) :
    PathsFrom x₀ :=
  if h : p.1 = x then ⟨y, p.2 ≫ eqToHom h ≫ e⟩
  else if h : p.1 = y then ⟨x, p.2 ≫ eqToHom h ≫ inv e⟩ else p

theorem continueBy_source {x y : Quiver.FreeGroupoid (Graph M)} (e : x ⟶ y) (f : x₀ ⟶ x) :
    continueBy e ⟨x, f⟩ = ⟨y, f ≫ e⟩ := by
  simp [continueBy]

theorem continueBy_inv {x y : Quiver.FreeGroupoid (Graph M)} (e : x ⟶ y) (p : PathsFrom x₀) :
    continueBy (inv e) (continueBy e p) = p := by
  obtain ⟨z, f⟩ := p
  by_cases h : z = x
  · subst h
    simp [continueBy_source]
  · by_cases h' : z = y
    · subst h'
      have h1 : continueBy e ⟨z, f⟩ = ⟨x, f ≫ inv e⟩ := by
        rw [continueBy, dif_neg h, dif_pos rfl, eqToHom_refl, Category.id_comp]
      have h2 : continueBy (inv e) ⟨x, f ≫ inv e⟩ = ⟨z, f⟩ := by
        rw [continueBy, dif_neg (Ne.symm h), dif_pos rfl]
        simp
      rw [h1, h2]
    · simp [continueBy, h, h']

/-- The permutation of the paths with a given start by continuing them by `e`. -/
def continuePerm {x y : Quiver.FreeGroupoid (Graph M)} (e : x ⟶ y) :
    Equiv.Perm (PathsFrom x₀) where
  toFun := continueBy e
  invFun := continueBy (inv e)
  left_inv := continueBy_inv e
  right_inv p := by simpa using continueBy_inv (inv e) p

/-- The action of the free group on the paths with a given start, from the right. -/
def pathAction (x₀ : Quiver.FreeGroupoid (Graph M)) :
    FreeGroup (S ⊕ S × S) →* (Equiv.Perm (PathsFrom x₀))ᵐᵒᵖ :=
  FreeGroup.lift (Sum.elim (fun s => op (continuePerm (alpha M s)))
    fun p => if h : IsJoined M p.1 p.2 then op (continuePerm (beta h)) else 1)

theorem pathAction_word {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) :
    ∀ g : x₀ ⟶ x, (pathAction x₀ (word f)).unop ⟨x, g⟩ = ⟨y, g ≫ f⟩ := by
  induction f using hom_induction with
  | hid x =>
    intro g
    rw [word_id, map_one, Category.comp_id]
    rfl
  | hcomp f g hf hg =>
    intro k
    rw [word_comp, map_mul, unop_mul, Equiv.Perm.mul_apply, hf, hg, Category.assoc]
  | hinv f hf =>
    intro g
    rw [word_inv, map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, hf, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  | hα s =>
    intro g
    rw [word_alpha, pathAction, FreeGroup.lift_apply_of]
    exact continueBy_source _ g
  | @hβ s t h =>
    intro g
    rw [word_beta, pathAction, FreeGroup.lift_apply_of, Sum.elim_inr, dif_pos h]
    exact continueBy_source _ g

/-- A path is determined by its start and its word. -/
theorem word_injective (x y : Quiver.FreeGroupoid (Graph M)) :
    Function.Injective (word : (x ⟶ y) → FreeGroup (S ⊕ S × S)) := fun f g h => by
  have h1 := pathAction_word f (𝟙 x)
  rw [h, pathAction_word g (𝟙 x)] at h1
  simpa using h1.symm

/-- The functor of an automorphism of the free groupoid. -/
def autFunctor (F : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M)))) :
    Quiver.FreeGroupoid (Graph M) ⥤ Quiver.FreeGroupoid (Graph M) :=
  F.hom

theorem word_eqToHom {x y : Quiver.FreeGroupoid (Graph M)} (h : x = y) : word (eqToHom h) = 1 := by
  subst h
  exact word_id x

/-- An automorphism of the free groupoid that fixes the vertices is determined by the words of its
values. -/
theorem aut_ext {F F' : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M)))}
    (hF : ∀ x, (autFunctor F).obj x = x) (hF' : ∀ x, (autFunctor F').obj x = x)
    (h : ∀ (x y : Quiver.FreeGroupoid (Graph M)) (f : x ⟶ y),
      word ((autFunctor F).map f) = word ((autFunctor F').map f)) : F = F' :=
  Iso.ext <| CategoryTheory.Functor.ext (F := autFunctor F) (G := autFunctor F')
    (fun x => (hF x).trans (hF' x).symm) fun x y f => word_injective _ _ (by
      rw [word_comp, word_comp, word_eqToHom, word_eqToHom, one_mul, mul_one, h])

/-- An automorphism of the free group is determined by its values on the words of paths and on the
symbols of the pairs without an edge. -/
theorem mulAut_ext {φ ψ : MulAut (FreeGroup (S ⊕ S × S))}
    (h1 : ∀ {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y), φ (word f) = ψ (word f))
    (h2 : ∀ r s, ¬IsJoined M r s → φ (Tits.β r s) = ψ (Tits.β r s)) : φ = ψ := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ ?_)
  rintro (s | ⟨r, s⟩)
  · have := h1 (alpha M s)
    rwa [word_alpha] at this
  · by_cases h : IsJoined M r s
    · have := h1 (beta h)
      rwa [word_beta] at this
    · exact h2 r s h

variable {G : SimpleGraph S} [DecidableRel G.Adj]

theorem word_before (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ) (s : S) :
    word (before M t m s) = CoxeterMatrix.Tits.leftFactor G t s m := by
  unfold before CoxeterMatrix.Tits.leftFactor
  split_ifs with h h' h'
  · rw [word_comp, word_comp, word_zpow, word_inv, word_beta, word_alpha, mul_assoc]
  · exact absurd ⟨h.2, (hG s t).2 h.1⟩ h'
  · exact absurd ⟨(hG s t).1 h'.2, h'.1⟩ h
  · exact word_id _

theorem word_after (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ) (s : S) :
    word (after M t (-m) s) = CoxeterMatrix.Tits.rightFactor G t s m := by
  unfold after CoxeterMatrix.Tits.rightFactor
  split_ifs with h h' h'
  · rw [word_comp, word_comp, word_zpow, word_inv, word_beta, word_alpha, mul_assoc]
  · exact absurd ⟨h.2, ((hG t s).2 h.1).symm⟩ h'
  · exact absurd ⟨(hG t s).1 h'.2.symm, h'.1⟩ h
  · exact word_id _

/-- The two twists agree on the words of paths. -/
theorem word_twist (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ)
    {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) :
    word ((autFunctor (twist M t m)).map f) = CoxeterMatrix.Tits.twist G t m (word f) := by
  induction f using hom_induction with
  | hid x => rw [CategoryTheory.Functor.map_id, word_id, word_id, map_one]
  | hcomp f g hf hg => rw [CategoryTheory.Functor.map_comp, word_comp, word_comp, hf, hg, map_mul]
  | hinv f hf => rw [CategoryTheory.Functor.map_inv, word_inv, word_inv, hf, map_inv]
  | hα s =>
    rw [word_alpha, CoxeterMatrix.Tits.twist_apply, CoxeterMatrix.Tits.twistHom_α]
    refine (congrArg word (act_alpha t m s)).trans ?_
    rw [twistAlpha, word_comp, word_comp, word_before hG, word_after hG, word_alpha, mul_assoc]
  | @hβ r s h =>
    rw [word_beta, CoxeterMatrix.Tits.twist_apply, CoxeterMatrix.Tits.twistHom_β]
    refine (congrArg word (act_beta t m h)).trans ?_
    unfold twistBeta
    split_ifs
    · rw [word_comp, word_comp, word_before hG, word_after hG, word_beta, mul_assoc]
    · exact word_beta h

/-- The twist at the symbol of a pair, in terms of the paths of the groupoid. -/
theorem twist_β (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ) (r s : S) :
    CoxeterMatrix.Tits.twist G t m (Tits.β r s) = if r < t ∧ t < s then
      word (before M t m r) * Tits.β r s * word (after M t (-m) s) else Tits.β r s := by
  rw [CoxeterMatrix.Tits.twist_apply, CoxeterMatrix.Tits.twistHom_β, word_before hG, word_after hG]

/-- **The twist on the free group.** Let `G` be the graph of the entries `3` of the Coxeter matrix
`M`. The automorphism `CoxeterMatrix.Tits.twist G t m` is the only one that acts on the words of
paths like `Published.Coxeter.CrispParis.twist M t m` and sends the symbol `β r s` of a pair without
an edge to the same product of paths as an edge from `r` to `s`. -/
theorem eq_twist_iff (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ)
    (φ : MulAut (FreeGroup (S ⊕ S × S))) :
    φ = CoxeterMatrix.Tits.twist G t m ↔
      (∀ (x y : Quiver.FreeGroupoid (Graph M)) (f : x ⟶ y),
        φ (word f) = word ((autFunctor (twist M t m)).map f)) ∧
      ∀ r s, ¬IsJoined M r s → φ (Tits.β r s) = if r < t ∧ t < s then
        word (before M t m r) * Tits.β r s * word (after M t (-m) s) else Tits.β r s := by
  constructor
  · rintro rfl
    exact ⟨fun x y f => (word_twist hG t m f).symm, fun r s _ => twist_β hG t m r s⟩
  · rintro ⟨h1, h2⟩
    exact mulAut_ext (M := M) (fun f => (h1 _ _ f).trans (word_twist hG t m f))
      fun r s h => (h2 r s h).trans (twist_β hG t m r s).symm

/-- **The twist on the free groupoid.** The automorphism `Published.Coxeter.CrispParis.twist M t m`
is the only one that fixes the vertices and acts on the words of paths like
`CoxeterMatrix.Tits.twist G t m`. -/
theorem eq_groupoid_twist_iff (hG : ∀ i j, G.Adj i j ↔ M i j = 3) (t : S) (m : ℤ)
    (F : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M)))) :
    F = twist M t m ↔ (∀ x, (autFunctor F).obj x = x) ∧
      ∀ (x y : Quiver.FreeGroupoid (Graph M)) (f : x ⟶ y),
        word ((autFunctor F).map f) = CoxeterMatrix.Tits.twist G t m (word f) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ f => word_twist hG t m f⟩
  · rintro ⟨h1, h2⟩
    exact aut_ext h1 (fun _ => rfl) fun x y f => (h2 x y f).trans (word_twist hG t m f).symm

section representation

variable (hM : ∀ s t, s ≠ t → M s t = 2 ∨ M s t = 3)

theorem representation_braidGenerator (s : S) :
    representation hM (M.braidGenerator s) = twist M s 1 :=
  PresentedGroup.toGroup.of _

theorem autFunctor_representation_obj (b : M.BraidGroup) (x : Quiver.FreeGroupoid (Graph M)) :
    (autFunctor (representation hM b)).obj x = x := by
  have hb : b ∈ Subgroup.closure (Set.range M.braidGenerator) :=
    M.closure_range_braidGenerator ▸ Subgroup.mem_top b
  induction hb using Subgroup.closure_induction'' generalizing x with
  | mem _ hb =>
    obtain ⟨s, rfl⟩ := hb
    rw [representation_braidGenerator]
    rfl
  | inv_mem _ hb =>
    obtain ⟨s, rfl⟩ := hb
    rw [map_inv, representation_braidGenerator]
    rfl
  | one => rw [map_one]; rfl
  | mul b c _ _ hb hc =>
    rw [map_mul]
    exact (congrArg (autFunctor (representation hM b)).obj (hc x)).trans (hb x)

variable (hG : ∀ i j, G.Adj i j ↔ M i j = 3)

theorem tits_representation_braidGenerator (s : S) :
    CoxeterMatrix.Tits.representation G M hM hG (M.braidGenerator s) =
      CoxeterMatrix.Tits.twist G s 1 :=
  CoxeterMatrix.BraidGroup.lift_braidGenerator _ _ s

/-- The two representations agree on the words of paths. -/
theorem word_representation (b : M.BraidGroup) {x y : Quiver.FreeGroupoid (Graph M)} (f : x ⟶ y) :
    word ((autFunctor (representation hM b)).map f) =
      CoxeterMatrix.Tits.representation G M hM hG b (word f) := by
  have hb : b ∈ Subgroup.closure (Set.range M.braidGenerator) :=
    M.closure_range_braidGenerator ▸ Subgroup.mem_top b
  induction hb using Subgroup.closure_induction'' generalizing x y with
  | mem _ hb =>
    obtain ⟨s, rfl⟩ := hb
    rw [tits_representation_braidGenerator, representation_braidGenerator, word_twist hG]
  | inv_mem _ hb =>
    obtain ⟨s, rfl⟩ := hb
    rw [map_inv (CoxeterMatrix.Tits.representation G M hM hG), tits_representation_braidGenerator,
      ← zpow_neg_one (CoxeterMatrix.Tits.twist G s 1), CoxeterMatrix.Tits.twist_zpow,
      ← word_twist hG, map_inv, representation_braidGenerator]
    rfl
  | one =>
    rw [map_one, map_one]
    rfl
  | mul b c _ _ hb hc =>
    rw [map_mul (CoxeterMatrix.Tits.representation G M hM hG), MulAut.mul_apply, ← hc, ← hb,
      map_mul]
    rfl

/-- **The representation on the free group.** Let `G` be the graph of the entries `3` of the Coxeter
matrix `M`. The homomorphism `CoxeterMatrix.Tits.representation G M` is the only one that acts on
the words of paths like `Published.Coxeter.CrispParis.representation` and whose generators treat the
symbol `β r s` of a pair without an edge like an edge from `r` to `s`. -/
theorem eq_representation_iff (φ : M.BraidGroup →* MulAut (FreeGroup (S ⊕ S × S))) :
    φ = CoxeterMatrix.Tits.representation G M hM hG ↔
      (∀ (b : M.BraidGroup) (x y : Quiver.FreeGroupoid (Graph M)) (f : x ⟶ y),
        φ b (word f) = word ((autFunctor (representation hM b)).map f)) ∧
      ∀ t r s, ¬IsJoined M r s → φ (M.braidGenerator t) (Tits.β r s) = if r < t ∧ t < s then
        word (before M t 1 r) * Tits.β r s * word (after M t (-1) s) else Tits.β r s := by
  constructor
  · rintro rfl
    refine ⟨fun b x y f => (word_representation hM hG b f).symm, fun t r s _ => ?_⟩
    rw [tits_representation_braidGenerator, twist_β hG]
  · rintro ⟨h1, h2⟩
    refine CoxeterMatrix.BraidGroup.hom_ext fun t => mulAut_ext (M := M)
      (fun f => (h1 _ _ _ f).trans (word_representation hM hG _ f)) fun r s h => ?_
    rw [h2 t r s h, tits_representation_braidGenerator, twist_β hG]

/-- **The representation on the free groupoid.** The automorphism by which an element `b` of the
Artin group acts in `Published.Coxeter.CrispParis.representation` is the only one that fixes the
vertices and acts on the words of paths like `CoxeterMatrix.Tits.representation G M` at `b`. -/
theorem eq_groupoid_representation_iff (b : M.BraidGroup)
    (F : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M)))) :
    F = representation hM b ↔ (∀ x, (autFunctor F).obj x = x) ∧
      ∀ (x y : Quiver.FreeGroupoid (Graph M)) (f : x ⟶ y),
        word ((autFunctor F).map f) =
          CoxeterMatrix.Tits.representation G M hM hG b (word f) := by
  constructor
  · rintro rfl
    exact ⟨autFunctor_representation_obj hM b, fun _ _ f => word_representation hM hG b f⟩
  · rintro ⟨h1, h2⟩
    exact aut_ext h1 (autFunctor_representation_obj hM b) fun x y f =>
      (h2 x y f).trans (word_representation hM hG b f).symm

end representation

/-- Every simple graph is the graph of the entries `3` of a Coxeter matrix. -/
theorem exists_coxeterMatrix (G : SimpleGraph S) [DecidableRel G.Adj] :
    ∃ M : CoxeterMatrix S,
      (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) ∧ ∀ i j, G.Adj i j ↔ M i j = 3 := by
  refine ⟨⟨Matrix.of fun i j => if i = j then 1 else if G.Adj i j then 3 else 2, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · ext i j
    simp [eq_comm, G.adj_comm]
  · simp
  · intro i j h
    simp only [Matrix.of_apply, h, if_false]
    split_ifs <;> simp
  · intro i j h
    by_cases h' : G.Adj i j <;> simp [h, h']
  · intro i j
    by_cases h : i = j
    · simp [h]
    · by_cases h' : G.Adj i j <;> simp [h, h']

end Published.Links.CrispParis
