import Canon.Lemmas.KhovanovStudies.Webster.InsertDescent
import Canon.Lemmas.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.StrandAdditionFlip
import Canon.Lemmas.KLR.TensorProductModuleExamples

/-!
# Caps over the empty row

When a cap is placed over no other strands, the algebra above it is the ground field and there is
only one place of the maximum, so the algebra that acts on its bimodule is the block of its two
ends. The relations of the cap are then zero in the module `L_λ` of these ends.

## Main definitions

* `FurtherTheory.WebsterCups.blockEquiv`: a block whose black labels are written in two ways.
* `FurtherTheory.WebsterCups.emptyRowEquiv`: the algebra that acts on the bimodule is the block of
  the two ends.

## Main statements

* `FurtherTheory.WebsterCups.emptyRowEquiv_mem_pairRelations`: the relations of the cap are killed
  in `L_λ`.
* `FurtherTheory.WebsterCups.tmul_flip_insertDiagram_mem_span_iff`: before violated diagrams are
  killed they are what is killed in `L_λ`.
-/

universe u v

open scoped TensorProduct

namespace FurtherTheory.WebsterCups

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open FloerLinks.Webster.InsertDescent
open KLR.StendhalAlgebra (Gen)

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

section Blocks

variable {n : ℕ} (ls : Fin n → I → ℕ) {ν' ν : Multiset I}

/-- A block whose black labels are written in two ways. -/
noncomputable def blockEquiv (e : ν' = ν) :
    TensorProductAlgebra Q ls ν' ≃ₐ[k] TensorProductAlgebra Q ls ν :=
  e ▸ AlgEquiv.refl

/-- It commutes with the reflection. -/
theorem blockEquiv_flip (e : ν' = ν) (a : TensorProductAlgebra Q ls ν') :
    blockEquiv Q ls e (TensorProductAlgebra.flip Q ls a) =
      TensorProductAlgebra.flip Q ls (blockEquiv Q ls e a) := by
  subst e
  rfl

/-- It keeps degrees. -/
theorem blockEquiv_mem_grading (C : CartanDatum I) (D : ℕ) (e : ν' = ν) {m : ℤ}
    {a : TensorProductAlgebra Q ls ν'} :
    blockEquiv Q ls e a ∈ grading C Q D ls ν m ↔ a ∈ grading C Q D ls ν' m := by
  subst e
  rfl

variable {ls}

/-- Two arrangements are the same, for black labels written in two ways. -/
structure IsSame (s' : StendhalTriple ls ν') (s : StendhalTriple ls ν) : Prop where
  seq : ∀ (a' : Fin (Multiset.card ν')) (a : Fin (Multiset.card ν)), (a' : ℕ) = a →
    s'.seq a' = s.seq a
  kappa : ∀ m, (s'.kappa m : ℕ) = s.kappa m

/-- For the same labels they are equal. -/
theorem IsSame.eq {s' s : StendhalTriple ls ν} (h : IsSame s' s) : s' = s :=
  StendhalTriple.ext (Subtype.ext (funext fun a => h.seq a a rfl))
    (OrderHom.ext _ _ (funext fun m => Fin.ext (h.kappa m)))

variable {s' t' : StendhalTriple ls ν'} {s t : StendhalTriple ls ν}

/-- The idempotent of an arrangement. -/
theorem blockEquiv_idem (e : ν' = ν) (hs : IsSame s' s) :
    blockEquiv Q ls e (TensorProductAlgebra.idem Q ls s') = TensorProductAlgebra.idem Q ls s := by
  subst e
  rw [hs.eq]
  rfl

/-- A dot. -/
theorem blockEquiv_dot (e : ν' = ν) (hs : IsSame s' s) {a' : Fin (Multiset.card ν')}
    {a : Fin (Multiset.card ν)} (h : (a' : ℕ) = a) :
    blockEquiv Q ls e (TensorProductAlgebra.mk Q ls (StendhalAlgebra.dot Q ls a' s')) =
      TensorProductAlgebra.mk Q ls (StendhalAlgebra.dot Q ls a s) := by
  subst e
  rw [hs.eq, Fin.ext h]
  rfl

/-- A crossing of black strands. -/
theorem blockEquiv_cross (e : ν' = ν) (hs : IsSame s' s) {a' : Fin (Multiset.card ν' - 1)}
    {a : Fin (Multiset.card ν - 1)} (h : (a' : ℕ) = a) (ha' : s'.Adjacent a')
    (ha : s.Adjacent a) :
    blockEquiv Q ls e (TensorProductAlgebra.mk Q ls (StendhalAlgebra.cross Q ls a' s' ha')) =
      TensorProductAlgebra.mk Q ls (StendhalAlgebra.cross Q ls a s ha) := by
  subst e
  obtain rfl := hs.eq
  obtain rfl := Fin.ext h
  rfl

/-- The crossings of a red and a black strand. -/
theorem blockEquiv_step (e : ν' = ν) (hs : IsSame s' s) (ht : IsSame t' t) {m' m : Fin n}
    (h : m' = m) (hm' : s'.Step m' t') (hm : s.Step m t) :
    blockEquiv Q ls e (TensorProductAlgebra.mk Q ls (StendhalAlgebra.up Q ls hm')) =
        TensorProductAlgebra.mk Q ls (StendhalAlgebra.up Q ls hm) ∧
      blockEquiv Q ls e (TensorProductAlgebra.mk Q ls (StendhalAlgebra.down Q ls hm')) =
        TensorProductAlgebra.mk Q ls (StendhalAlgebra.down Q ls hm) := by
  subst e h
  obtain rfl := hs.eq
  obtain rfl := ht.eq
  exact ⟨rfl, rfl⟩

end Blocks

section Place

variable {lam mu : I → ℕ} {g : Multiset I} (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I))

/-- Over the empty row the maximum has no strand on its left. -/
theorem pos_eq_zero : x.pos = 0 := Nat.le_zero.1 (pos_le x)

/-- Below the maximum there are the strands of the cap alone. -/
theorem isSame_insertTriple (s : StendhalTriple (capPair ![lam, mu] (0 : Fin 1)) g) :
    IsSame (ls := ![lam, mu]) (insertTriple x s) s where
  seq a' a h := by
    obtain rfl : a' = place x a := Fin.ext (by
      rw [h]; show (a : ℕ) = x.pos + a; rw [pos_eq_zero, zero_add])
    exact seq_place x s a
  kappa m := by
    have h := (kappa_redEnd x s m).trans ((congrArg (· + _) (pos_eq_zero x)).trans (zero_add _))
    have e : redEnd (0 : Fin 1) m = m := Fin.ext (zero_add _)
    rwa [e] at h

/-- A diagram placed below the maximum is the diagram itself. -/
theorem blockEquiv_insertDiagram
    (v : FreeAlgebra k (Gen (capPair ![lam, mu] (0 : Fin 1)) g)) :
    blockEquiv Q ![lam, mu] (zero_add g) (insertDiagram x v) =
      TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.mk Q ![lam, mu] v) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext
    (f := (blockEquiv Q ![lam, mu] (zero_add g)).toAlgHom.comp (insertDiagram x))
    (g := (TensorProductAlgebra.mk Q ![lam, mu]).comp (StendhalAlgebra.mk Q ![lam, mu]))
    (funext fun y => ?_)) v
  show blockEquiv Q ![lam, mu] (zero_add g) (insertDiagram x (FreeAlgebra.ι k y)) =
    TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.mk Q ![lam, mu] (FreeAlgebra.ι k y))
  rw [insertDiagram_eq, frameValue, AlgHom.comp_apply, frameMap, FreeAlgebra.lift_ι_apply]
  have hp : ∀ a : ℕ, x.pos + a = a := fun a => by rw [pos_eq_zero, zero_add]
  have hs := isSame_insertTriple x (g := g)
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact blockEquiv_idem Q (zero_add g) (hs s)
  · exact blockEquiv_dot Q (zero_add g) (a' := place x a) (hs s) (hp a)
  · exact blockEquiv_cross Q (zero_add g) (a' := pair x a) (hs s) (hp a) (adjacent x h) h
  · exact (blockEquiv_step Q (zero_add g) (m' := redEnd (0 : Fin 1) m) (hs s) (hs t)
      (Fin.ext (zero_add _)) (step x h) h).1
  · exact (blockEquiv_step Q (zero_add g) (m' := redEnd (0 : Fin 1) m) (hs s) (hs t)
      (Fin.ext (zero_add _)) (step x h) h).2

variable (lam mu) in
/-- There is a place of the maximum over the empty row. -/
theorem nonempty_capPlace : Nonempty (CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I)) := by
  obtain ⟨s⟩ := KLRAlgebra.Seq.nonempty (0 : Multiset I)
  exact ⟨⟨(⟨s, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, 0), fun m => m.elim0⟩⟩

/-- There is only one. -/
theorem capPlace_eq (x y : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I)) : x = y := by
  have := StendhalTriple.subsingleton_zero (lam := ![lam, mu] ∘ gapSkip (0 : Fin 1))
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Fin.ext ((pos_eq_zero x).trans (pos_eq_zero y).symm)))

end Place

section Middle

variable (C : CartanDatum I) (w : List I) (lam mu : I → ℕ)

/-- The idempotent of the arrangements with all black strands between the red ones. -/
noncomputable def middleIdem : Block C Q w lam mu :=
  ∑ᶠ s : {s : StendhalTriple ![lam, mu] (content C w lam) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (content C w lam)},
    TensorProductAlgebra.idem Q ![lam, mu] s.1

/-- The reflection fixes it. -/
theorem flip_middleIdem :
    TensorProductAlgebra.flip Q ![lam, mu] (middleIdem Q C w lam mu) =
      middleIdem Q C w lam mu := by
  classical
  rw [middleIdem, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun s _ => TensorProductAlgebra.flip_idem Q _ s.1

/-- In the box of `L_λ` all black strands are between the red ones. -/
theorem middleIdem_mul_boxIdem :
    middleIdem Q C w lam mu * boxIdem C Q w lam mu = boxIdem C Q w lam mu := by
  classical
  let b := StendhalAlgebra.dividedIdem.block (extremalSequence C w fun j => (lam j : ℤ))
    (redPlaces C w lam)
  let ν : Fin 3 → Multiset I := fun j => KLRAlgebra.divContent (b j)
  let S : Finset (StendhalTriple ![lam, mu] (content C w lam)) :=
    StendhalAlgebra.ofTensorKLR.splitTriples ![lam, mu] ν
  have h0 : ν 0 = 0 := rfl
  have h2 : ν 2 = 0 := by
    have hb : b 2 = [] := List.drop_eq_nil_of_le ((List.length_take_le _ _).trans le_rfl)
    show KLRAlgebra.divContent (b 2) = 0
    rw [hb]
    rfl
  have hc : Multiset.card (content C w lam) = Multiset.card (ν 1) := by
    show Multiset.card (∑ j, ν j) = _
    rw [Fin.sum_univ_three, h0, h2, zero_add, add_zero]
  have hS : ∀ s ∈ S, (s.kappa 0 : ℕ) = 0 ∧
      (s.kappa 1 : ℕ) = Multiset.card (content C w lam) := fun s hs => by
    have h := (StendhalAlgebra.ofTensorKLR.mem_splitTriples.1 hs).1
    refine ⟨(h 0).trans ?_, (h 1).trans ?_⟩
    · show ∑ j ∈ Finset.Iio (1 : Fin 3), Multiset.card (ν j) = 0
      rw [show Finset.Iio (1 : Fin 3) = {0} from rfl, Finset.sum_singleton, h0,
        Multiset.card_zero]
    · show ∑ j ∈ Finset.Iio (2 : Fin 3), Multiset.card (ν j) = _
      rw [show Finset.Iio (2 : Fin 3) = {0, 1} from rfl, Finset.sum_pair (by decide), h0,
        Multiset.card_zero, zero_add, hc]
  let d : StendhalAlgebra Q ![lam, mu] (content C w lam) :=
    StendhalAlgebra.dividedIdem Q ![lam, mu] (extremalSequence C w fun j => (lam j : ℤ))
      (redPlaces C w lam)
  let E : Block C Q w lam mu := ∑ s ∈ S, TensorProductAlgebra.idem Q ![lam, mu] s
  have hd : d * ∑ s ∈ S, StendhalAlgebra.idem Q ![lam, mu] s = d :=
    (congrArg (d * ·) (StendhalAlgebra.ofTensorKLR_one Q ![lam, mu] ν).symm).trans
      ((map_mul (StendhalAlgebra.ofTensorKLR Q ![lam, mu] ν) _ _).symm.trans
        (congrArg _ (mul_one _)))
  have hE : E * boxIdem C Q w lam mu = boxIdem C Q w lam mu := by
    have hf : TensorProductAlgebra.flip Q ![lam, mu] (TensorProductAlgebra.mk Q ![lam, mu]
        (∑ s ∈ S, StendhalAlgebra.idem Q ![lam, mu] s)) = E := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun s _ => TensorProductAlgebra.flip_idem Q _ s
    have h := congrArg (fun x => TensorProductAlgebra.flip Q ![lam, mu]
      (TensorProductAlgebra.mk Q ![lam, mu] x)) hd
    simp only [map_mul, TensorProductAlgebra.flip_mul] at h
    rw [hf] at h
    exact h
  have hm : middleIdem Q C w lam mu * E = E := by
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun s hs => ?_)
    rw [middleIdem, finsum_eq_sum_of_fintype]
    refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single ⟨s, hS s hs⟩ (fun t _ ht => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans (TensorProductAlgebra.idem_mul_idem Q _ s))
    rw [TensorProductAlgebra.idem, TensorProductAlgebra.idem, ← map_mul,
      StendhalAlgebra.idem_mul_idem_of_ne Q _ fun h => ht (Subtype.ext h), map_zero]
  rw [← hE, ← mul_assoc, hm]

/-- The block below a cap over the empty row. -/
abbrev BelowBlock : Type _ :=
  TensorProductAlgebra Q ![lam, mu] ((0 : Multiset I) + capContent C w ![lam, mu] (0 : Fin 1))

/-- It is the block of the two ends. -/
noncomputable def belowEquiv : BelowBlock Q C w lam mu ≃ₐ[k] Block C Q w lam mu :=
  blockEquiv Q ![lam, mu] (zero_add _)

/-- It commutes with the reflection. -/
theorem belowEquiv_flip (a : BelowBlock Q C w lam mu) :
    belowEquiv Q C w lam mu (TensorProductAlgebra.flip Q ![lam, mu] a) =
      TensorProductAlgebra.flip Q ![lam, mu] (belowEquiv Q C w lam mu a) :=
  blockEquiv_flip Q ![lam, mu] _ a

variable {lam mu} in
/-- The idempotent of the cap is that of the middle arrangements. -/
theorem belowEquiv_capIdem (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I)) :
    belowEquiv Q C w lam mu (capIdem C Q w x) = middleIdem Q C w lam mu :=
  ((belowEquiv Q C w lam mu).toAddEquiv.map_finsum _).trans
    (finsum_congr fun s => blockEquiv_idem Q _ (isSame_insertTriple x s.1))

/-- The algebra that acts on the bimodule of a cap over the empty row. -/
abbrev EmptyRowAlgebra : Type _ :=
  TensorProductAlgebra Q (![lam, mu] ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) ⊗[k]
    BelowBlock Q C w lam mu

/-- The algebra of a row without black strands is the ground field. -/
noncomputable def scalarEquiv {n : ℕ} (ls : Fin n → I → ℕ) :
    TensorProductAlgebra Q ls (0 : Multiset I) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (TensorProductAlgebra Q ls (0 : Multiset I)))
    (show Function.Bijective (Algebra.ofId k _) from
      TensorProductAlgebra.algebraMap_zero_bijective Q ls)).symm

/-- So the algebra that acts on the bimodule is the block of the two ends. -/
noncomputable def emptyRowEquiv : EmptyRowAlgebra Q C w lam mu ≃ₐ[k] Block C Q w lam mu :=
  (Algebra.TensorProduct.congr (scalarEquiv Q _) (belowEquiv Q C w lam mu)).trans
    (Algebra.TensorProduct.lid k (Block C Q w lam mu))

/-- Its value at a scalar and a diagram. -/
theorem emptyRowEquiv_algebraMap_tmul (r : k) (b : BelowBlock Q C w lam mu) :
    emptyRowEquiv Q C w lam mu (algebraMap k _ r ⊗ₜ b) = r • belowEquiv Q C w lam mu b := by
  show Algebra.TensorProduct.lid k (Block C Q w lam mu) (scalarEquiv Q _ (algebraMap k _ r) ⊗ₜ
    belowEquiv Q C w lam mu b) = _
  rw [AlgEquiv.commutes, Algebra.TensorProduct.lid_tmul]
  rfl

/-- Its value at a diagram. -/
theorem emptyRowEquiv_one_tmul (b : BelowBlock Q C w lam mu) :
    emptyRowEquiv Q C w lam mu (1 ⊗ₜ b) = belowEquiv Q C w lam mu b := by
  have h := emptyRowEquiv_algebraMap_tmul Q C w lam mu 1 b
  rwa [map_one, one_smul] at h

variable {lam mu} in
/-- A diagram below the maximum of the cap, as an element of the block. -/
theorem emptyRowEquiv_capTensor (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I))
    (z : BelowBlock Q C w lam mu) :
    emptyRowEquiv Q C w lam mu (capTensor C Q w 1 x z) =
      TensorProductAlgebra.flip Q ![lam, mu] (belowEquiv Q C w lam mu z) *
        middleIdem Q C w lam mu := by
  have := StendhalTriple.subsingleton_zero (lam := ![lam, mu] ∘ gapSkip (0 : Fin 1))
  rw [capTensor, one_mul, ← Fintype.sum_subsingleton (fun s => TensorProductAlgebra.idem Q
    (![lam, mu] ∘ gapSkip (0 : Fin 1)) s) x.triple, TensorProductAlgebra.sum_idem,
    emptyRowEquiv_one_tmul, belowEquiv_flip, map_mul, belowEquiv_capIdem,
    TensorProductAlgebra.flip_mul, flip_middleIdem]

end Middle

section Relations

variable [DecidableEq I] (C : CartanDatum I) (D : ℕ) (w : List I) (lam mu : I → ℕ)
  [Fact (IsParameterPolynomials C Q)]

/-- The left ideal of what is killed in `L_λ`. -/
noncomputable abbrev pairRelations : Submodule (Block C Q w lam mu) (Block C Q w lam mu) :=
  Submodule.span _ (killed C Q D w lam mu : Set (Block C Q w lam mu))

omit [DecidableEq I] in
/-- The arrangements that are not in the middle are killed in `L_λ`. -/
theorem one_sub_middleIdem_mem : 1 - middleIdem Q C w lam mu ∈ pairRelations Q C D w lam mu := by
  have h : (1 - middleIdem Q C w lam mu) * (1 - boxIdem C Q w lam mu) ∈
      pairRelations Q C D w lam mu :=
    (pairRelations Q C D w lam mu).smul_mem _ (Submodule.subset_span (Or.inl rfl))
  rwa [mul_sub, mul_one, sub_mul, one_mul, middleIdem_mul_boxIdem, sub_self, sub_zero] at h

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The relation on the unit, in the block. -/
theorem emptyRowEquiv_unit :
    emptyRowEquiv Q C w lam mu (1 - ∑ᶠ x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I),
      capTensor C Q w 1 x 1) = 1 - middleIdem Q C w lam mu := by
  obtain ⟨x⟩ := nonempty_capPlace lam mu
  rw [finsum_eq_single _ x fun y hy => absurd (capPlace_eq y x) hy, map_sub, map_one,
    emptyRowEquiv_capTensor, map_one, TensorProductAlgebra.flip_one, one_mul]

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram below the maximum of the cap, as an element of the block. -/
theorem emptyRowEquiv_capTensor_insertDiagram
    (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I))
    (v : FreeAlgebra k (Gen (capPair ![lam, mu] (0 : Fin 1))
      (capContent C w ![lam, mu] (0 : Fin 1)))) :
    emptyRowEquiv Q C w lam mu (capTensor C Q w 1 x (insertDiagram x v)) =
      (TensorProductAlgebra.flip Q ![lam, mu] (TensorProductAlgebra.mk Q ![lam, mu]
        (StendhalAlgebra.mk Q ![lam, mu] v)) : Block C Q w lam mu) * middleIdem Q C w lam mu :=
  (emptyRowEquiv_capTensor Q C w x _).trans
    (congrArg (TensorProductAlgebra.flip Q ![lam, mu] · * middleIdem Q C w lam mu)
      (blockEquiv_insertDiagram Q x v))

/-- The relations of the cap are killed in `L_λ`. -/
theorem emptyRowEquiv_mem_pairRelations {z : EmptyRowAlgebra Q C w lam mu}
    (hz : IsCapRelation C Q D w (lamPlus := ![lam, mu]) (j := (0 : Fin 1)) (ν := 0) z) :
    emptyRowEquiv Q C w lam mu z ∈ pairRelations Q C D w lam mu := by
  let S := pairRelations Q C D w lam mu
  have h1 : 1 - middleIdem Q C w lam mu ∈ S := one_sub_middleIdem_mem Q C D w lam mu
  cases hz with
  | unit => exact (congrArg (· ∈ S) (emptyRowEquiv_unit Q C w lam mu)).mpr h1
  | box x v hv =>
    refine (congrArg (· ∈ S) (emptyRowEquiv_capTensor_insertDiagram Q C w lam mu x v)).mpr ?_
    let t : Block C Q w lam mu := TensorProductAlgebra.flip Q ![lam, mu]
      (TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.mk Q ![lam, mu] v))
    have ht : t ∈ S := hv
    have h := sub_mem ht (S.smul_mem t h1)
    rwa [smul_eq_mul, mul_sub, mul_one, sub_sub_cancel] at h
  | dot x b => exact b.elim0
  | cross x y b => exact b.elim0
  | up x y m => exact m.elim0
  | down x y m => exact m.elim0
  | fromLeft x y b => exact b.elim0
  | fromRight x y b => exact b.elim0

end Relations

section Stendhal

variable (C : CartanDatum I) (D : ℕ) (w : List I)

/-- In `K̃` a diagram at the bottom acts on what is below the maximum. -/
theorem one_tmul_flip_mul_capTensor {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
    {ν : Multiset I} (x : CapPlace lamPlus j ν)
    (c z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (1 : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k] StendhalAlgebra.flip Q lamPlus c *
      Stendhal.capTensor C Q w 1 x z = Stendhal.capTensor C Q w 1 x (z * c) := by
  have e : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a a' : A)
      (b b' : B), (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
    fun a a' b b' => Algebra.TensorProduct.tmul_mul_tmul a a' b b'
  refine (e _ _ _ _).trans ?_
  rw [one_mul, ← StendhalAlgebra.flip_mul, mul_assoc]
  rfl

variable {lam mu : I → ℕ}

/-- The class of a diagram below the maximum, before violated diagrams are killed. -/
theorem emptyRowEquiv_killViolated_insertDiagram
    (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I))
    (v : FreeAlgebra k (Gen (capPair ![lam, mu] (0 : Fin 1))
      (capContent C w ![lam, mu] (0 : Fin 1)))) :
    emptyRowEquiv Q C w lam mu (killViolated C Q w ![lam, mu] (0 : Fin 1) 0
      (1 ⊗ₜ StendhalAlgebra.flip Q ![lam, mu] (Stendhal.insertDiagram x v))) =
      TensorProductAlgebra.flip Q ![lam, mu] (TensorProductAlgebra.mk Q ![lam, mu]
        (StendhalAlgebra.mk Q ![lam, mu] v)) := by
  have h : killViolated C Q w ![lam, mu] (0 : Fin 1) 0
      (1 ⊗ₜ StendhalAlgebra.flip Q ![lam, mu] (Stendhal.insertDiagram x v)) =
      1 ⊗ₜ TensorProductAlgebra.flip Q ![lam, mu] (insertDiagram x v) :=
    (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ[k] ·) (map_one _)
      ((TensorProductAlgebra.flip_mk Q _ _).symm.trans
        (congrArg _ (Stendhal.mk_insertDiagram x v))))
  rw [h, emptyRowEquiv_one_tmul, belowEquiv_flip]
  exact congrArg _ (blockEquiv_insertDiagram Q x v)

variable [DecidableEq I] [Fact (IsParameterPolynomials C Q)]

/-- **Over the empty row `K̃` is `L_λ`**: a diagram below the maximum kills the generator exactly
when it is zero in `L_λ`. -/
theorem tmul_flip_insertDiagram_mem_span_iff
    (x : CapPlace ![lam, mu] (0 : Fin 1) (0 : Multiset I))
    (v : FreeAlgebra k (Gen (capPair ![lam, mu] (0 : Fin 1))
      (capContent C w ![lam, mu] (0 : Fin 1)))) :
    1 ⊗ₜ StendhalAlgebra.flip Q ![lam, mu] (Stendhal.insertDiagram x v) ∈
        Ideal.span {r | IsStendhalCapRelation C Q D w (lamPlus := ![lam, mu]) (j := (0 : Fin 1))
          (ν := 0) r} ↔
      boxElement C Q D w v = 0 := by
  let S := Ideal.span {r | IsStendhalCapRelation C Q D w (lamPlus := ![lam, mu]) (j := (0 : Fin 1))
    (ν := 0) r}
  refine ⟨fun h => (boxElement_eq_zero_iff v).2 ?_, fun h => ?_⟩
  · let φ := (emptyRowEquiv Q C w lam mu).toAlgHom.comp
      (killViolated C Q w ![lam, mu] (0 : Fin 1) 0)
    have hS : S ≤ Ideal.comap φ (pairRelations Q C D w lam mu) := Ideal.span_le.2 fun r hr =>
      emptyRowEquiv_mem_pairRelations Q C D w lam mu ⟨r, hr, rfl⟩
    exact (congrArg (· ∈ pairRelations Q C D w lam mu)
      (emptyRowEquiv_killViolated_insertDiagram Q C w x v)).mp (hS h)
  · have h1 : Stendhal.capTensor C Q w 1 x (Stendhal.insertDiagram x v) ∈ S :=
      Submodule.subset_span (.box x v h)
    have h2 : 1 - Stendhal.capTensor C Q w 1 x 1 ∈ S := by
      have hu : 1 - ∑ᶠ x, Stendhal.capTensor C Q w 1 x 1 ∈ S := Submodule.subset_span .unit
      rwa [finsum_eq_single _ x fun y hy => absurd (capPlace_eq y x) hy] at hu
    have h3 := S.mul_mem_left
      (1 ⊗ₜ StendhalAlgebra.flip Q ![lam, mu] (Stendhal.insertDiagram x v)) h2
    rw [mul_sub, mul_one, one_tmul_flip_mul_capTensor, one_mul] at h3
    exact (congrArg (· ∈ S) (sub_add_cancel _ _)).mp (S.add_mem h3 h1)

end Stendhal

end FurtherTheory.WebsterCups
