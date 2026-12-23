/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.PatternIdentities
import Canon.Lemmas.StateSum.PivotalSwap
import Canon.Lemmas.StateSum.TracePairing

/-!
# Dual representatives

The duals of representatives of the simple objects of all degrees are representatives again.  With
the states of a triangle bent along its three sides, the weight of a tetrahedron is the weight of
the tetrahedron read backwards.

## Main definitions

* `HQFT.StateSum.Reps.Dual`: dual representatives.

## Main results

* `HQFT.StateSum.Reps.component_obj_iff`: the degree of the object of a label.
* `HQFT.StateSum.Reps.exists_dual`: dual representatives exist.
* `HQFT.StateSum.Reps.Dual.gp_eq`, `HQFT.StateSum.Reps.Dual.gn_eq`: tetrahedra read backwards.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork
open _root_.StateSum (TraceDual tracePairing sphericalTrace)

universe w w' v₁ u₁

noncomputable section

namespace TensorNetwork

/-- The vectors of a dual pair span. -/
theorem IsDualPair.finrank_le {k X Y ι : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k} {b : ι → X} {b' : ι → Y}
    (h : IsDualPair p b b') : Module.finrank k X ≤ Fintype.card ι := by
  have hb : Submodule.span k (Set.range b) = ⊤ := eq_top_iff.2 fun x _ => by
    rw [← h.1 x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rw [← finrank_top, ← hb]
  exact finrank_range_le_card b

end TensorNetwork

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- The degree of the object of a label. -/
theorem component_obj_iff (R : Reps k γ) {j : R.Label} {g : G} :
    γ.component g (R.obj j) ↔ j.1 = g := by
  have h := (R.isRepresentative j.1).mem j.2
  refine ⟨fun h' => by_contra fun hne => ?_, fun e => e ▸ h⟩
  exact Grading.id_ne_zero_of_end_bijective ((R.isRepresentative j.1).end_scalar j.2)
    (γ.eq_zero_of_ne hne h h' (𝟙 _))

/-- **Dual representatives**: the labels of a degree are duals of those of the inverse degree, and
the states are those of the triangles read backwards. -/
structure Dual (R R' : Reps k γ) where
  /-- The labels correspond. -/
  label : R'.Label ≃ R.Label
  /-- Corresponding labels have inverse degrees. -/
  label_fst : ∀ j, (label j).1 = j.1⁻¹
  /-- Corresponding labels are dual. -/
  dual : ∀ j, TraceDual (sphericalTrace k) (R.obj (label j)) (R'.obj j)
  /-- The vectors are the covectors of the triangle read backwards. -/
  B_eq : ∀ a b c i, R.B (label a) (label b) (label c) i =
    (dual c).unbendR ((dual b).bendL ((dual a).unbendR (R'.B' c b a i)))
  /-- The covectors are the vectors of the triangle read backwards. -/
  B'_eq : ∀ a b c i, R.B' (label a) (label b) (label c) i =
    (dual c).bendR ((dual b).unbendL ((dual a).bendR (R'.B c b a i)))

/-- The three exchanges of the corners of a triangle carry dual pairs to dual pairs. -/
theorem isDualPair_bend {a a' b b' c c' : C} (Da : TraceDual (sphericalTrace k) a a')
    (Db : TraceDual (sphericalTrace k) b b') (Dc : TraceDual (sphericalTrace k) c c') {ι : Type*}
    [Fintype ι] {x : ι → (b' ⟶ c' ⊗ a')} {y : ι → (c' ⊗ a' ⟶ b')}
    (h : IsDualPair (tracePairing (sphericalTrace k) b' (c' ⊗ a')) x y) :
    IsDualPair (tracePairing (sphericalTrace k) b (a ⊗ c))
      (fun i => Dc.unbendR (Db.bendL (Da.unbendR (y i))))
      fun i => Dc.bendR (Db.unbendL (Da.bendR (x i))) := by
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      sphericalTrace k X (f ≫ g) = sphericalTrace k Y (g ≫ f) := fun _ _ f g =>
    _root_.StateSum.sphericalTrace_comp_comm k f g
  exact Dc.isDualPair_unbendR_bendR hcyc (Db.isDualPair_unbendL_bendL hcyc
    (Da.isDualPair_unbendR_bendR hcyc h))

/-- Triangles with dual labels, read backwards, have equally many states. -/
theorem rank_eq_of_dual {R R' : Reps k γ} {a b c : R.Label} {a' b' c' : R'.Label}
    (Da : TraceDual (sphericalTrace k) (R.obj a) (R'.obj a'))
    (Db : TraceDual (sphericalTrace k) (R.obj b) (R'.obj b'))
    (Dc : TraceDual (sphericalTrace k) (R.obj c) (R'.obj c')) :
    R'.rank c' b' a' = R.rank a b c :=
  le_antisymm ((isDualPair_bend Dc.symm Db.symm Da.symm (R.isDualPair a b c)).finrank_le.trans_eq
    (Fintype.card_fin _)) ((isDualPair_bend Da Db Dc (R'.isDualPair c' b' a')).finrank_le.trans_eq
    (Fintype.card_fin _))

section Exists

variable (R : Reps k γ)

/-- A label and that of the reversed edge are dual. -/
def starDual (j : R.Label) : TraceDual (sphericalTrace k) (R.obj (R.star j)) (R.obj j) :=
  (_root_.StateSum.sphericalTrace_eq_scalarTraceForm k (C := C)).symm ▸
    (_root_.StateSum.traceDualOfIso k (R.starIso j)).symm

/-- A vector of a triangle, from a covector of the triangle read backwards. -/
def starVec (a b c : R.Label) (i : ℕ) : R.obj b ⟶ R.obj a ⊗ R.obj c :=
  (R.starDual c).symm.unbendR ((R.starDual b).symm.bendL ((R.starDual a).symm.unbendR
    (R.B' (R.star c) (R.star b) (R.star a) i)))

/-- A covector of a triangle, from a vector of the triangle read backwards. -/
def starCovec (a b c : R.Label) (i : ℕ) : R.obj a ⊗ R.obj c ⟶ R.obj b :=
  (R.starDual c).symm.bendR ((R.starDual b).symm.unbendL ((R.starDual a).symm.bendR
    (R.B (R.star c) (R.star b) (R.star a) i)))

/-- The triangles read backwards have as many states. -/
theorem rank_star (a b c : R.Label) :
    R.rank (R.star c) (R.star b) (R.star a) = R.rank a b c :=
  rank_eq_of_dual (R.starDual a).symm (R.starDual b).symm (R.starDual c).symm

/-- The vectors in terms of the covectors of the triangles read backwards. -/
theorem vec_star (a b c : R.Label) (i : ℕ) : R.B (R.star a) (R.star b) (R.star c) i =
    (R.starDual c).unbendR ((R.starDual b).bendL
      ((R.starDual a).unbendR (R.starCovec c b a i))) := by
  rw [starCovec, TraceDual.unbendR_symm_bendR, TraceDual.bendL_symm_unbendL]
  exact (TraceDual.unbendR_symm_bendR _ _).symm

/-- The covectors in terms of the vectors of the triangles read backwards. -/
theorem covec_star (a b c : R.Label) (i : ℕ) : R.B' (R.star a) (R.star b) (R.star c) i =
    (R.starDual c).bendR ((R.starDual b).unbendL ((R.starDual a).bendR (R.starVec c b a i))) := by
  rw [starVec, TraceDual.bendR_symm_unbendR, TraceDual.unbendL_symm_bendL]
  exact (TraceDual.bendR_symm_unbendR _ _).symm

/-- Beyond the number of states the vectors vanish. -/
theorem starVec_eq_zero {a b c : R.Label} {i : ℕ} (hi : R.rank a b c ≤ i) :
    R.starVec a b c i = 0 := by
  have h : ∀ y : R.obj (R.star c) ⊗ R.obj (R.star a) ⟶ R.obj (R.star b), y = 0 →
      (R.starDual c).symm.unbendR ((R.starDual b).symm.bendL ((R.starDual a).symm.unbendR y)) =
        0 := by
    rintro _ rfl
    simp [TraceDual.unbendR, TraceDual.bendL]
  exact h _ (R.B'_eq_zero _ _ _ _ ((R.rank_star a b c).trans_le hi))

/-- Beyond the number of states the covectors vanish. -/
theorem starCovec_eq_zero {a b c : R.Label} {i : ℕ} (hi : R.rank a b c ≤ i) :
    R.starCovec a b c i = 0 := by
  have h : ∀ x : R.obj (R.star b) ⟶ R.obj (R.star c) ⊗ R.obj (R.star a), x = 0 →
      (R.starDual c).symm.bendR ((R.starDual b).symm.unbendL ((R.starDual a).symm.bendR x)) =
        0 := by
    rintro _ rfl
    simp [TraceDual.bendR, TraceDual.unbendL]
  exact h _ (R.B_eq_zero _ _ _ _ ((R.rank_star a b c).trans_le hi))

/-- **Dual representatives exist.** -/
theorem exists_dual : ∃ R' : Reps k γ, Nonempty (R.Dual R') := by
  have key : ∀ a b c : R.Label, ∀ n, R.rank (R.star c) (R.star b) (R.star a) = n →
      IsDualPair (tracePairing (sphericalTrace k) (R.obj b) (R.obj a ⊗ R.obj c))
        (fun i : Fin n => R.starVec a b c i) fun i => R.starCovec a b c i := by
    rintro a b c _ rfl
    exact isDualPair_bend (R.starDual a).symm (R.starDual b).symm (R.starDual c).symm
      (R.isDualPair (R.star c) (R.star b) (R.star a))
  exact ⟨⟨R.n, R.S, R.isRepresentative, R.starVec, R.starCovec,
    fun a b c => key a b c _ (R.rank_star a b c), fun _ _ _ _ => R.starVec_eq_zero,
    fun _ _ _ _ => R.starCovec_eq_zero⟩,
    ⟨R.star, R.fst_star, R.starDual, R.vec_star, R.covec_star⟩⟩

end Exists

namespace Dual

variable {R R' : Reps k γ} (D : R.Dual R')

/-- Dual labels have the same weight. -/
theorem weight_label (j : R'.Label) : R.weight (D.label j) = R'.weight j :=
  ((D.dual j).tr_id_eq fun _ _ f g => _root_.StateSum.sphericalTrace_comp_comm k f g).symm

/-- Triangles read backwards have as many states. -/
theorem rank_label (a b c : R'.Label) :
    R.rank (D.label a) (D.label b) (D.label c) = R'.rank c b a :=
  (rank_eq_of_dual (D.dual a) (D.dual b) (D.dual c)).symm

/-- The labels of a degree correspond to those of the inverse degree. -/
theorem labelsOfDegree_inv (g : G) :
    R.labelsOfDegree g⁻¹ = (R'.labelsOfDegree g).map D.label.toEmbedding := by
  ext j
  obtain ⟨j, rfl⟩ := D.label.surjective j
  rw [R.mem_labelsOfDegree, D.label_fst, inv_inj, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    R'.mem_labelsOfDegree]

include D in
/-- The neutral components have the same dimension. -/
theorem categoryDim_eq : PivotalCategoryB.categoryDim k (R.S 1) =
    PivotalCategoryB.categoryDim k (R'.S 1) := by
  have h : ∀ R : Reps k γ, PivotalCategoryB.categoryDim k (R.S 1) =
      ∑ j ∈ R.labelsOfDegree 1, R.weight j ^ 2 := fun R => by
    rw [R.categoryDim_eq_sum, labelsOfDegree, Finset.sum_map]
    rfl
  have e := D.labelsOfDegree_inv 1
  rw [inv_one] at e
  rw [h, h, e, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (D.weight_label j)

/-- **The positive tetrahedron read backwards** has the same weight. -/
theorem gp_eq (a b c d e f : R'.Label) (i0 i1 i2 i3 : ℕ) :
    R.gp (D.label d) (D.label e) (D.label c) (D.label a) (D.label b) (D.label f) i3 i2 i1 i0 =
      R'.gp a b c d e f i0 i1 i2 i3 := by
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      sphericalTrace k X (f ≫ g) = sphericalTrace k Y (g ≫ f) := fun _ _ f g =>
    _root_.StateSum.sphericalTrace_comp_comm k f g
  symm
  refine (_root_.StateSum.posWeight_eq_negWeight_swap01 hcyc (D.dual a) _ _ _ _).trans ?_
  refine (_root_.StateSum.negWeight_eq_posWeight_swap12 (D.dual b) _ _ _ _).trans ?_
  refine (_root_.StateSum.posWeight_eq_negWeight_swap01 hcyc (D.dual c) _ _ _ _).trans ?_
  refine (_root_.StateSum.negWeight_eq_posWeight_swap23 hcyc (D.dual f) _ _ _ _).trans ?_
  refine (_root_.StateSum.posWeight_eq_negWeight_swap12 (D.dual e) _ _ _ _).trans ?_
  refine (_root_.StateSum.negWeight_eq_posWeight_swap01 hcyc (D.dual d) _ _ _ _).trans ?_
  exact congr (congr (congr (congrArg (_root_.StateSum.posWeight (sphericalTrace k) _ _ _ _ _ _)
    (D.B_eq a f e i2).symm) (D.B_eq c e d i0).symm) (D.B'_eq a b c i3).symm) (D.B'_eq b f d i1).symm

/-- **The negative tetrahedron read backwards** has the same weight. -/
theorem gn_eq (a b c d e f : R'.Label) (i0 i1 i2 i3 : ℕ) :
    R.gn (D.label d) (D.label e) (D.label c) (D.label a) (D.label b) (D.label f) i3 i2 i1 i0 =
      R'.gn a b c d e f i0 i1 i2 i3 := by
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      sphericalTrace k X (f ≫ g) = sphericalTrace k Y (g ≫ f) := fun _ _ f g =>
    _root_.StateSum.sphericalTrace_comp_comm k f g
  symm
  refine (_root_.StateSum.negWeight_eq_posWeight_swap01 hcyc (D.dual a) _ _ _ _).trans ?_
  refine (_root_.StateSum.posWeight_eq_negWeight_swap12 (D.dual b) _ _ _ _).trans ?_
  refine (_root_.StateSum.negWeight_eq_posWeight_swap01 hcyc (D.dual c) _ _ _ _).trans ?_
  refine (_root_.StateSum.posWeight_eq_negWeight_swap23 hcyc (D.dual f) _ _ _ _).trans ?_
  refine (_root_.StateSum.negWeight_eq_posWeight_swap12 (D.dual e) _ _ _ _).trans ?_
  refine (_root_.StateSum.posWeight_eq_negWeight_swap01 hcyc (D.dual d) _ _ _ _).trans ?_
  exact congr (congr (congr (congrArg (_root_.StateSum.negWeight (sphericalTrace k) _ _ _ _ _ _)
    (D.B_eq a b c i3).symm) (D.B_eq b f d i1).symm) (D.B'_eq a f e i2).symm) (D.B'_eq c e d i0).symm

end Dual

end HQFT.StateSum.Reps

end
