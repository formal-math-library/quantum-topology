/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.DiagramLift
import Canon.Lemmas.InfinityCat.PartlyMarked.Members
import Canon.Lemmas.InfinityCat.PartlyMarked.OfSemiInert
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.ReversedMonoidal

/-!
# Families over the partly marked sets in the operad of presentable infinity-categories

Let a family over the finite sets with marked points that may be lost have as values the products
of presentable members, and let its maps to the sets with one point be functors of several variables
that preserve small colimits in each of them.  Then over the semi-inert maps out of `⟨k⟩` it comes
from the operad of presentable infinity-categories, by a map which sends the arrows with an inert
map of targets to coCartesian edges.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Notation 4.8.1.2.

## Main results

* `InfinityCat.PartlyMarked.exists_isMultilinear`: the transports are multilinear morphisms.
* `InfinityCat.PartlyMarked.exists_isUniversalHom`: over inert maps they are universal.
* `InfinityCat.PartlyMarked.exists_lift`: the map to the operad.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.PartlyMarked

section Single

variable {ι : Type} {d d' : PartlyMarked.{u} ι}

/-- Only the point itself is not forgotten. -/
theorem pos_single_ne_none {z x : d.Pos} : Hom.pos (single z) x ≠ none ↔ x = z := by
  rcases z with i | ⟨a, ha⟩ <;> rcases x with j | ⟨b, hb⟩
  · change Option.bind (if j = i then MarkedPos.elem (0 : Fin 1) else MarkedPos.base) _ ≠ none ↔ _
    by_cases h : j = i
    · rw [if_pos h]
      exact iff_of_true (fun h' => by cases h') (congrArg Sum.inl h)
    · rw [if_neg h]
      exact iff_of_false (fun h' => h' rfl) fun h' => h (Sum.inl.inj h')
  · rw [pos_inr_of_notMem _ hb (Set.notMem_empty b)]
    exact iff_of_false (fun h' => h' rfl) fun h' => by cases h'
  · exact iff_of_false (fun h' => h' rfl) fun h' => by cases h'
  · by_cases h : b = a
    · subst h
      rw [pos_inr_of_mem (single (.inr ⟨b, ha⟩)) hb (Set.mem_singleton b)]
      exact iff_of_true (fun h' => by cases h') rfl
    · rw [pos_inr_of_notMem (single (.inr ⟨a, ha⟩)) hb h]
      exact iff_of_false (fun h' => h' rfl) fun h' => h (congrArg Subtype.val (Sum.inr.inj h'))

/-- The points that are not forgotten if all points but one are forgotten at the end. -/
theorem pos_comp_single_ne_none {h : d ⟶ d'} {z : d'.Pos} {x : d.Pos} :
    Hom.pos (h ≫ single z) x ≠ none ↔ Hom.pos h x = some z := by
  rw [pos_comp]
  rcases Hom.pos h x with _ | y
  · exact iff_of_false (fun h' => h' rfl) fun h' => by cases h'
  · exact pos_single_ne_none.trans ⟨congrArg some, Option.some.inj⟩

/-- A map to a set with one point is determined by the points that it does not forget. -/
theorem hom_ext_one {c : Option ι} {f g : d ⟶ one c}
    (h : ∀ x, Hom.pos f x ≠ none ↔ Hom.pos g x ≠ none) : f = g := by
  have : Subsingleton (one.{u} c).Pos := ⟨by
    rcases c with _ | a <;> rintro (i | b) (j | b')
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i j)
    · exact b'.2.elim
    · exact b.2.elim
    · exact b.2.elim
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · exact congrArg Sum.inr (Subtype.ext (b.2.trans b'.2.symm))⟩
  refine hom_ext_pos fun i => ?_
  have h' := h (.inl i)
  rcases hf : Hom.pos f (.inl i) with _ | x <;> rcases hg : Hom.pos g (.inl i) with _ | y
  · rfl
  · exact absurd hf (h'.2 fun e => by rw [hg] at e; cases e)
  · exact absurd hg (h'.1 fun e => by rw [hf] at e; cases e)
  · exact congrArg some (Subsingleton.elim x y)

end Single

variable {ι : Type} {E : SSet.{u}} {p : E ⟶ nerve (PartlyMarked.{u} ι)}
  {d d' : PartlyMarked.{u} ι}

/-- If the point `y` comes from the point `x` only, then both have the same mark, and the transport
followed by the functor to the member at `y` is the functor to the member at `x`. -/
theorem exists_areNaturallyEquivalent_single (hp : IsCoCartesianFibration p) {h : d ⟶ d'}
    {x : d.Pos} {y : d'.Pos} (hx : Hom.pos h x = some y)
    (hu : ∀ x', Hom.pos h x' = some y → x' = x)
    {F : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm d')}
    (hF : IsAssociatedFunctor p (nerve.edgeMk h) F)
    {G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z)}
    (hG : IsMembers p G)
    {G' : ∀ z : d'.Pos, (fibre p (nerveEquiv.symm d') : SSet.{u}) ⟶ member p (color z)}
    (hG' : IsMembers p G') :
    ∃ e : color x = color y, AreNaturallyEquivalent (F ≫ G' y)
      (G x ≫ eqToHom (congrArg (fun c => (member p c : SSet.{u})) e)) := by
  rcases x with i | ⟨a, ha⟩ <;> rcases y with j | ⟨b, hb⟩
  · refine ⟨rfl, (congrArg (AreNaturallyEquivalent _) (Category.comp_id (G (.inl i)))).mpr ?_⟩
    refine hF.areNaturallyEquivalent_comp hp (hom_ext_one fun x' => ?_) (hG' (.inl j)) (hG (.inl i))
    exact pos_comp_single_ne_none.trans
      (Iff.trans ⟨hu x', fun h => h ▸ hx⟩ pos_single_ne_none.symm)
  · cases hu (.inr ⟨b, h.marks_le hb⟩) (pos_inr_of_mem h _ hb)
  · by_cases ha' : a ∈ d'.marks
    · rw [pos_inr_of_mem h ha ha'] at hx
      cases hx
    · rw [pos_inr_of_notMem h ha ha'] at hx
      cases hx
  · have hab : a = b := by
      by_cases ha' : a ∈ d'.marks
      · rw [pos_inr_of_mem h ha ha'] at hx
        exact congrArg Subtype.val (Sum.inr.inj (Option.some.inj hx))
      · rw [pos_inr_of_notMem h ha ha'] at hx
        cases hx
    subst hab
    refine ⟨rfl, (congrArg (AreNaturallyEquivalent _) (Category.comp_id (G (.inr ⟨a, ha⟩)))).mpr ?_⟩
    refine hF.areNaturallyEquivalent_comp hp (hom_ext_one fun x' => ?_) (hG' (.inr ⟨a, hb⟩))
      (hG (.inr ⟨a, ha⟩))
    exact pos_comp_single_ne_none.trans
      (Iff.trans ⟨hu x', fun h => h ▸ hx⟩ pos_single_ne_none.symm)

/-- A functor of several variables that preserves colimits in each of them, with its variables named
otherwise. -/
theorem exists_reindex {κ κ' : Type} [DecidableEq κ] [DecidableEq κ'] {X : κ → SSet.{u}}
    {Z : SSet.{u}} {σ : κ' → κ} (hσ : Function.Bijective σ) {μ : piSSet X ⟶ Z}
    (hμ : PreservesColimitsSeparately.{w} μ) :
    ∃ ν : piSSet (fun q => X (σ q)) ⟶ Z, PreservesColimitsSeparately.{w} ν ∧
      piSSetLift (fun q => piSSetProj (σ q)) ≫ ν = μ := by
  have := isIso_piSSetLift_proj (X := X) hσ
  let ρ : piSSet X ⟶ piSSet fun q => X (σ q) := piSSetLift fun q => piSSetProj (σ q)
  have h : ρ ≫ inv ρ ≫ μ = μ := IsIso.hom_inv_id_assoc ρ μ
  refine ⟨inv ρ ≫ μ, ?_, h⟩
  have h' := (mem_multilinearMaps_reindex_iff.{w} (X := X) hσ (SSet.diagramVertex (inv ρ ≫ μ))).1
    ((congrArg PreservesColimitsSeparately.{w} ((homOfVertex_pre ρ _).trans
      ((congrArg (ρ ≫ ·) (SSet.homOfVertex_diagramVertex_eq _)).trans h))).mpr hμ)
  exact (congrArg PreservesColimitsSeparately.{w} (SSet.homOfVertex_diagramVertex_eq _)).mp h'

section Family

variable (hP : ∀ c, ∃ _ : Quasicategory (member p c), IsPresentable.{w} (member p c))

/-- The members as presentable infinity-categories. -/
abbrev memberFamily {n : ℕ} (r : d.Pos ≃ Fin n) : PresentableFamily.{w, u} :=
  ⟨n, fun i => ⟨member p (color (r.symm i)), hP _⟩⟩

variable {n n' : ℕ} {r : d.Pos ≃ Fin n} {r' : d'.Pos ≃ Fin n'} {α : Fin n → Option (Fin n')}
  {h : d ⟶ d'} (hα : ∀ x, α (r x) = (Hom.pos h x).map r')
  {G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z)}
  (hG : IsMembers p G)
  {G' : ∀ z : d'.Pos, (fibre p (nerveEquiv.symm d') : SSet.{u}) ⟶ member p (color z)}
  (hG' : IsMembers p G')
  {F : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm d')}
  (hF : IsAssociatedFunctor p (nerve.edgeMk h) F)

include hα in
/-- The numbers of the points and their images. -/
theorem pos_symm_eq_iff {i : Fin n} {j : Fin n'} :
    Hom.pos h (r.symm i) = some (r'.symm j) ↔ α i = some j := by
  have := hα (r.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  rcases Hom.pos h (r.symm i) with _ | y
  · exact iff_of_false (fun h' => by cases h') fun h' => by cases h'
  · exact ⟨fun h' => congrArg some (r'.symm_apply_eq.1 (Option.some.inj h').symm).symm,
      fun h' => congrArg some (r'.eq_symm_apply.2 (Option.some.inj h'))⟩

include hα hG hG' hF in
/-- If the maps to the sets with one point are operations, then every transport is a multilinear
morphism of the families of members. -/
theorem exists_isMultilinear (hp : IsCoCartesianFibration p)
    (hO : ∀ (d : PartlyMarked.{u} ι) (c : Option ι) (h : d ⟶ one.{u} c) G H,
      IsMembers p G → IsAssociatedFunctor p (nerve.edgeMk h) H → IsOperation.{w} p G h H) :
    ∃ o : PresentableFamily.toCatFamily (memberFamily hP r) ⟶
        PresentableFamily.toCatFamily (memberFamily hP r'),
      CatFamily.index o = α ∧ PresentableFamily.IsMultilinear.{w} o ∧
        AreNaturallyEquivalent
          (F ≫ piSSetLift (X := fun j => member p (color (r'.symm j))) fun j => G' (r'.symm j))
          (piSSetLift (X := fun i => member p (color (r.symm i))) (fun i => G (r.symm i)) ≫
            CatFamily.productHom o) := by
  classical
  choose H hH using fun j : Fin n' => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (h ≫ single (r'.symm j)) :
      Edge (nerveEquiv.symm d) (nerveEquiv.symm (one.{u} (color (r'.symm j)))))
  choose μ hμ hHμ using fun j => hO d _ (h ≫ single (r'.symm j)) G (H j) hG (hH j)
  let σ : ∀ j : Fin n', {i : Fin n // α i = some j} →
      {z : d.Pos // Hom.pos (h ≫ single (r'.symm j)) z ≠ none} := fun j i =>
    ⟨r.symm i.1, pos_comp_single_ne_none.2 ((pos_symm_eq_iff hα).2 i.2)⟩
  have hσ : ∀ j, Function.Bijective (σ j) := fun j =>
    ⟨fun i i' h => Subtype.ext (r.symm.injective (congrArg Subtype.val h)), fun z =>
      ⟨⟨r z.1, (pos_symm_eq_iff hα).1 (by
        rw [r.symm_apply_apply]
        exact pos_comp_single_ne_none.1 z.2)⟩, Subtype.ext (r.symm_apply_apply _)⟩⟩
  choose ν hν hνμ using fun j => exists_reindex (hσ j) (hμ j)
  let o := PrLTensor.familyHom (memberFamily hP r).2 (memberFamily hP r').2 α ν hν
  have ho : ∀ j, CatFamily.operation o.1 j = ν j := fun j => CatFamily.operation_homMk
    (X := PresentableFamily.toCatFamily (memberFamily hP r))
    (Y := PresentableFamily.toCatFamily (memberFamily hP r')) α ν j
  refine ⟨o.1, rfl, fun j => (congrArg PreservesColimitsSeparately.{w} (ho j)).mpr (hν j),
    AreNaturallyEquivalent.piSSet_lift (f := fun j => F ≫ G' (r'.symm j))
      (g := fun j =>
        piSSetLift (X := fun i => member p (color (r.symm i))) (fun i => G (r.symm i)) ≫
        (piSSetLift (X := fun i : {i : Fin n // α i = some j} => member p (color (r.symm i.1)))
          fun i => piSSetProj i.1) ≫ CatFamily.operation o.1 j) fun j => ?_⟩
  have := fun c => (hP c).fst
  have h₁ := (hF.areNaturallyEquivalent_comp hp rfl (hG' (r'.symm j)) (hH j)).trans (hHμ j)
  refine (congrArg (AreNaturallyEquivalent _) ?_).mp h₁
  refine (congrArg (piSSetLift (X := fun z : {z : d.Pos // Hom.pos (h ≫ single (r'.symm j)) z ≠
    none} => member p (color z.1)) (fun z => G z.1) ≫ ·) (hνμ j).symm).trans ?_
  exact congrArg (fun m => piSSetLift (X := fun i => member p (color (r.symm i)))
    (fun i => G (r.symm i)) ≫ piSSetLift (X := fun i : {i : Fin n // α i = some j} =>
      member p (color (r.symm i.1))) (fun i => piSSetProj i.1) ≫ m) (ho j).symm

include hα hG hG' hF in
/-- If every point at the end comes from exactly one point, then the transport is a universal
morphism of the families of members. -/
theorem exists_isUniversalHom (hp : IsCoCartesianFibration p) (hi : ∀ j, ∃! i, α i = some j) :
    ∃ o : (show PresentableFamily.subcategory.{w, u}.Obj from memberFamily hP r) ⟶
        (show PresentableFamily.subcategory.{w, u}.Obj from memberFamily hP r'),
      PresentableFamily.IsUniversalHom o ∧ CatFamily.index o.1 = α ∧
        AreNaturallyEquivalent
          (F ≫ piSSetLift (X := fun j => member p (color (r'.symm j))) fun j => G' (r'.symm j))
          (piSSetLift (X := fun i => member p (color (r.symm i))) (fun i => G (r.symm i)) ≫
            CatFamily.productHom o.1) := by
  have := fun c => (hP c).fst
  choose i hi hiu using hi
  choose e he using fun j => exists_areNaturallyEquivalent_single hp
    ((pos_symm_eq_iff (r := r) (r' := r') hα).2 (hi j))
    (fun x' hx' => r.eq_symm_apply.2 (hiu j _ ((pos_symm_eq_iff (r' := r') hα).1 (by
      rwa [r.symm_apply_apply])))) hF hG hG'
  obtain ⟨o, ho, hoα, hop⟩ := PresentableFamily.exists_isUniversalHom_of_bijective
    (memberFamily hP r).2 (memberFamily hP r').2 α i hi hiu
    (fun j => eqToHom (congrArg (fun c => (member p c : SSet.{u})) (e j)))
    fun j => isEquivalence_of_isIso _
  refine ⟨o, ho, hoα, (congrArg (fun m => AreNaturallyEquivalent _
    (piSSetLift (X := fun i => member p (color (r.symm i))) (fun i => G (r.symm i)) ≫ m)) hop).mpr
    (AreNaturallyEquivalent.piSSet_lift he)⟩

end Family

/-- The fibres of a pullback, over a vertex with a given image. -/
theorem exists_fibreIso {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {q : X ⟶ S}
    {g : S' ⟶ S} (sq : IsPullback t p' q g) {s : S' _⦋0⦌} {v : S _⦋0⦌} (hs : g.app _ s = v) :
    ∃ e : (fibre p' s : SSet.{u}) ≅ (fibre q v : SSet.{u}),
      e.hom ≫ (fibre q v).ι = (fibre p' s).ι ≫ t := by
  subst hs
  exact ⟨fibreIsoOfIsPullback sq s, fibreIsoOfIsPullback_hom_ι sq s⟩

/-- **A family over the partly marked sets whose values are products of presentable members and
whose maps to sets with one point are operations comes from the operad of presentable
infinity-categories**, over the semi-inert maps. -/
theorem exists_lift {k : ℕ} {E : SSet.{u}} {p : E ⟶ nerve (PartlyMarked.{u} (Fin k))}
    (P : SemiInertFrom.{u} k ⥤ PartlyMarked.{u} (Fin k))
    (e : ∀ a, (P.obj a).Pos ≃ Fin a.obj.right.card)
    (he : ∀ {a b : SemiInertFrom.{u} k} (g : a ⟶ b) x,
      g.hom.right (e a x) = (Hom.pos (P.map g) x).map (e b))
    (hp : IsCoCartesianFibration p)
    (hP : ∀ c, ∃ _ : Quasicategory (member p c), IsPresentable.{w} (member p c))
    (hS : ∀ (d : PartlyMarked.{u} (Fin k)) G, IsMembers p (d := d) G →
      IsEquivalence (piSSetLift (X := fun z : d.Pos => member p (color z)) G))
    (hO : ∀ (d : PartlyMarked.{u} (Fin k)) (c : Option (Fin k)) (h : d ⟶ one.{u} c) G H,
      IsMembers p G → IsAssociatedFunctor p (nerve.edgeMk h) H → IsOperation.{w} p G h H) :
    ∃ (t : SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} k)) ⟶ PrLTensor.{w, u})
      (f : catElements (t ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) ⟶
        pullback p (nerveMap P)),
      t ≫ PrLTensor.proj = SSet.uliftFunctor.{u + 1, u}.map
        (nerveMap (SemiInertOver.toArrows _) ≫ semiInertArrows.target) ≫ NFin.ofULift ∧
      (∀ e, NFin.IsInertEdge (PrLTensor.proj.app (op ⦋1⦌) (t.app _ e)) →
        IsCoCartesianEdge PrLTensor.proj.{w, u} (t.app _ e)) ∧
      IsClassifyingEquivalence (t ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
        (pullback.snd p (nerveMap P)) f := by
  let q : pullback p (nerveMap P) ⟶ nerve (SemiInertFrom.{u} k) := pullback.snd p (nerveMap P)
  have sq : IsPullback (pullback.fst p (nerveMap P)) q p (nerveMap P) := .of_hasPullback _ _
  have hq : IsCoCartesianFibration q := hp.of_isPullback sq
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨F₀, f₀, hF₀, α, hα, hnat⟩ := hq.exists_classifyingDiagram
  choose G hG using fun (d : PartlyMarked.{u} (Fin k)) (z : d.Pos) =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
      (nerve.edgeMk (single z) : Edge (nerveEquiv.symm d) (nerveEquiv.symm (one.{u} (color z))))
  have hs : ∀ s : (nerve (SemiInertFrom.{u} k)) _⦋0⦌,
      (nerveMap P).app _ s = nerveEquiv.symm (P.obj (nerveEquiv s)) := fun s =>
    nerveEquiv.eq_symm_apply.2 rfl
  choose φ hφ using fun s => exists_fibreIso sq (hs s)
  let L : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} k))
  let Φ : ∀ a : SemiInertFrom.{u} k, (fibre p (nerveEquiv.symm (P.obj a)) : SSet.{u}) ⟶
      piSSet fun i => member p (color ((e a).symm i)) := fun a =>
    piSSetLift fun i => G (P.obj a) ((e a).symm i)
  have := fun c => (hP c).fst
  have := hq.1
  have hQ : ∀ s, Quasicategory (fibre q s : SSet.{u}) := fun _ => quasicategory_fibre _ _
  have : ∀ v : CatInfty.{u} _⦋0⦌, Quasicategory (CatInfty.obj v).obj := fun v =>
    (CatInfty.obj v).property
  have hΦ : ∀ a, IsEquivalence (Φ a) := fun a => by
    have h := hS (P.obj a) (G _) (hG _)
    have := h.2.1
    have := isIso_piSSetLift_proj (X := fun z : (P.obj a).Pos => member p (color z))
      (e a).symm.bijective
    exact h.comp (isEquivalence_of_isIso (piSSetLift fun i => piSSetProj ((e a).symm i)))
  let X : L _⦋0⦌ → PresentableFamily.{w, u} := fun z => memberFamily hP (e (nerveEquiv z.down))
  let ψ : ∀ z : L _⦋0⦌, (CatInfty.obj (F₀.app _ z)).obj ⟶
      (CatFamily.productObj (PresentableFamily.toCatFamily (X z))).carrier := fun z =>
    α z.down ≫ (φ z.down).hom ≫ Φ (nerveEquiv z.down)
  have hψ : ∀ z, IsEquivalence (ψ z) := fun z =>
    (hα _).comp ((isEquivalence_of_isIso _).comp (hΦ _))
  have hedge : ∀ {a b : SemiInertFrom.{u} k}
      (ε : Edge (X := L) (ULift.up (nerveEquiv.symm a)) (ULift.up (nerveEquiv.symm b))),
      ∃ g : a ⟶ b, ε = liftedEdge (nerve.edgeMk g) := fun {a b} ε => by
    let ε' : Edge (X := nerve (SemiInertFrom.{u} k)) (nerveEquiv.symm a) (nerveEquiv.symm b) :=
      Edge.mk ε.edge.down (congrArg ULift.down ε.src_eq) (congrArg ULift.down ε.tgt_eq)
    exact ⟨nerve.homEquiv ε', Edge.ext (congrArg (fun z : Edge (X := nerve (SemiInertFrom.{u} k))
      (nerveEquiv.symm a) (nerveEquiv.symm b) => ULift.up z.edge)
        (nerve.homEquiv.symm_apply_apply ε').symm)⟩
  have hiso : ∀ {A B B' C C' D : SSet.{u}} (x : A ⟶ B) (y : B ⟶ B') (F : B' ⟶ C) (i : C' ≅ C)
      (E : C ⟶ D), (x ≫ y ≫ F ≫ i.inv) ≫ i.hom ≫ E = (x ≫ y) ≫ F ≫ E := by
    intros
    simp
  have key : ∀ {a b : SemiInertFrom.{u} k} (g : a ⟶ b)
      (F : (fibre p (nerveEquiv.symm (P.obj a)) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm (P.obj b))),
      IsAssociatedFunctor p (nerve.edgeMk (P.map g)) F →
      ∀ o : PresentableFamily.toCatFamily (memberFamily hP (e a)) ⟶
        PresentableFamily.toCatFamily (memberFamily hP (e b)),
      AreNaturallyEquivalent (F ≫ Φ b) (Φ a ≫ CatFamily.productHom o) →
        AreNaturallyEquivalent ((CatInfty.functor ((liftedEdge (nerve.edgeMk g :
          Edge (nerveEquiv.symm a) (nerveEquiv.symm b))).map F₀)).hom ≫
            ψ (ULift.up (nerveEquiv.symm b)))
          (ψ (ULift.up (nerveEquiv.symm a)) ≫ CatFamily.productHom o) := fun {a b} g F hF o ho => by
    have := (hΦ b).2.1
    have : Quasicategory (fibre q (nerveEquiv.symm b) : SSet.{u}) := hQ _
    have hF' := IsAssociatedFunctor.of_isPullback_named sq (nerve.edgeMk g) (nerve.edgeMk (P.map g))
      (nerveMap_app_mk₁ P g) (hs (nerveEquiv.symm a)) (hs (nerveEquiv.symm b))
      (e := φ (nerveEquiv.symm a)) (hφ _) (e' := φ (nerveEquiv.symm b)) (hφ _) hF
    have h₁ := (areNaturallyEquivalent_of_natEquiv (hnat _ _ _ _ hF')).symm.comp_right
      ((φ (nerveEquiv.symm b)).hom ≫ Φ b)
    have h₂ := ho.comp_left (α (nerveEquiv.symm a) ≫ (φ (nerveEquiv.symm a)).hom)
    exact h₁.trans ((congrArg (AreNaturallyEquivalent · _) (hiso _ _ _ _ _)).mpr h₂)
  have hmk : ∀ {a b : SemiInertFrom.{u} k} (g : a ⟶ b),
      (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertOver.toArrows _) ≫
        semiInertArrows.target) ≫ NFin.ofULift).app (op ⦋1⦌)
          (liftedEdge (nerve.edgeMk g : Edge (nerveEquiv.symm a) (nerveEquiv.symm b))).edge =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} a.obj.right.card ⟶ FinPtd.of b.obj.right.card
          from g.hom.right) := fun {a b} g => by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨t, ht, -, htF, htc⟩ := PrLTensor.exists_lift_of_equivalences F₀
    (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertOver.toArrows _) ≫
      semiInertArrows.target) ≫ NFin.ofULift) X (fun z => ComposableArrows.ext₀ rfl) ψ hψ
    (fun {y z} ε => by
      obtain ⟨s⟩ := y
      obtain ⟨s'⟩ := z
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective s
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s'
      obtain ⟨g, rfl⟩ := hedge ε
      obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
        (nerve.edgeMk (P.map g) : Edge (nerveEquiv.symm (P.obj a)) (nerveEquiv.symm (P.obj b)))
      obtain ⟨o, hoα, hom, ho⟩ := exists_isMultilinear hP (he g) (hG _) (hG _) hF hp hO
      exact ⟨o, hom, (hmk g).trans (congrArg (fun β => ComposableArrows.mk₁
        (show FinPtd.of.{u + 1} a.obj.right.card ⟶ FinPtd.of b.obj.right.card from β)) hoα.symm),
        key g F hF o ho⟩)
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent htF.symm
  refine ⟨t, f ≫ f₀, ht, fun ε hε => ?_, hF₀.1, CatTransfer.isEquivalenceOver_comp
    (isCoCartesianFibration_catElementsProj _) hF₀.1 hf hF₀.2⟩
  obtain ⟨x⟩ := ε
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (P.map g) : Edge (nerveEquiv.symm (P.obj a)) (nerveEquiv.symm (P.obj b)))
  have hg : ∀ j, ∃! i, g.hom.right i = some j := (congrArg NFin.IsInertEdge
    ((ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋1⦌)) _).trans (hmk g))).mp hε
  obtain ⟨o, ho, hoα, hFo⟩ := exists_isUniversalHom hP (he g) (hG _) (hG _) hF hp hg
  exact htc (liftedEdge (nerve.edgeMk g)) o ho ((hmk g).trans (congrArg (fun β =>
    ComposableArrows.mk₁ (show FinPtd.of.{u + 1} a.obj.right.card ⟶ FinPtd.of b.obj.right.card
      from β)) hoα.symm)) (key g F hF o.1 hFo)

end InfinityCat.PartlyMarked
