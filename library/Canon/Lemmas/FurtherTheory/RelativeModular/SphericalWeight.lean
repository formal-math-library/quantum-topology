/-
The weight of a graded finite semisimple spherical category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.GradedSpherical
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The weight of a graded finite semisimple spherical category

Let the simple objects of a semisimple spherical category of dimension `K` have degrees in a finite
abelian group `G`, every degree occurring, and let representatives be chosen. The squares of the
dimensions in one degree add up to `K / |G|`, and for `K ≠ 0` the function `|G| dim V / K` is a
weight for the state sum.

## Main results

* `FurtherTheory.GradedSpherical.isSplittingFamily`: the representatives split the category.
* `FurtherTheory.GradedSpherical.sum_finrank`: the dimensions in a tensor product.
* `FurtherTheory.GradedSpherical.card_mul_sum_eq`: the squares of the dimensions in one degree.
* `FurtherTheory.GradedSpherical.isStateSumWeight`: the weight.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory RelativeModular PivotalCategoryB
open ModifiedTrace (IsSimple)

universe w₁ w v u

namespace FurtherTheory.GradedSpherical

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C}

/-- The members of a degree. -/
noncomputable abbrev members (A : RepresentativeSystem k 𝒞 ∅) (g : G) : Finset C :=
  (A.finite g (Set.notMem_empty g)).toFinset

theorem mem_members {A : RepresentativeSystem k 𝒞 ∅} {g : G} {V : C} :
    V ∈ members A g ↔ V ∈ A.reps g :=
  (A.finite g (Set.notMem_empty g)).mem_toFinset

variable (hC : IsSemisimpleSpherical k C) (h𝒞 : IsGrading 𝒞)
  (hdeg : ∀ V : C, IsSimple k V → ∃ g, 𝒞 g V) (A : RepresentativeSystem k 𝒞 ∅)

include hC h𝒞 hdeg in
/-- The members of all degrees split the category. -/
theorem isSplittingFamily : IsSplittingFamily k fun V : Σ g, members A g => (V.2 : C) := by
  obtain ⟨J, hJ⟩ := hC.2.2
  have hs (V : Σ g, members A g) : IsSimple k (V.2 : C) := (A.mem _ _ (mem_members.1 V.2.2)).2
  refine hJ.of_complete hs (fun V W ⟨e⟩ => ?_) fun X hX => ?_
  · obtain ⟨g, V, hV⟩ := V
    obtain ⟨h, W, hW⟩ := W
    rw [mem_members] at hV hW
    by_cases hgh : g = h
    · subst hgh
      obtain rfl := A.eq_of_iso g V hV W hW e
      rfl
    · refine ((A.mem g V hV).2.id_ne_zero ?_).elim
      rw [← e.hom_inv_id, h𝒞.eq_zero_of_ne (A.mem g V hV).1 (A.mem h W hW).1 hgh e.hom, zero_comp]
  · obtain ⟨g, hg⟩ := hdeg X hX
    obtain ⟨W, hW, e⟩ := A.exists_iso g (Set.notMem_empty g) X hg hX
    exact ⟨⟨g, W, mem_members.2 hW⟩, e⟩

variable [Finite G]

include hC h𝒞 hdeg in
/-- In a tensor product with a member `W` of degree `h` the members of degree `g` that occur with
a member `V` of degree `g + h` have the dimension of `V ⊗ W` in all, on either side. -/
theorem sum_finrank {g h : G} {V W : C} (hV : V ∈ members A (g + h)) (hW : W ∈ members A h) :
    ∑ U ∈ members A g, scalarDim k U * (Module.finrank k (V ⟶ U ⊗ W) : k) =
        scalarDim k V * scalarDim k W ∧
      ∑ U ∈ members A g, scalarDim k U * (Module.finrank k (V ⟶ W ⊗ U) : k) =
        scalarDim k V * scalarDim k W := by
  have := hC.1
  have := Fintype.ofFinite G
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hS := isSplittingFamily hC h𝒞 hdeg A
  have hVd := (A.mem _ _ (mem_members.1 hV)).1
  have hWd := (A.mem _ _ (mem_members.1 hW)).1
  have key (F : C → C) (hF : ∀ g' U, 𝒞 g' U → 𝒞 (g' + h) (F U)) (Y : C)
      (e : ∀ U, Module.finrank k (V ⟶ F U) = Module.finrank k (Y ⟶ U)) :
      ∑ U ∈ members A g, scalarDim k U * (Module.finrank k (V ⟶ F U) : k) = scalarDim k Y := by
    rw [← StateSum.scalarTraceForm_id k hu, hS.tr_id_eq_sum (StateSum.scalarTraceForm k)
      (fun X Y f g => StateSum.scalarTraceForm_comp_comm k f g), Fintype.sum_sigma,
      Finset.sum_eq_single g]
    · simp only [StateSum.scalarTraceForm_id k hu, ← e]
      exact (Finset.sum_coe_sort _ fun U => scalarDim k U * (Module.finrank k (V ⟶ F U) : k)).symm
    · refine fun g' _ hg' => Finset.sum_eq_zero fun U _ => ?_
      have : Subsingleton (V ⟶ F U) := subsingleton_of_forall_eq 0 fun f =>
        h𝒞.eq_zero_of_ne hVd (hF _ _ (A.mem _ _ (mem_members.1 U.2)).1)
          (fun h' => hg' (add_right_cancel h').symm) f
      rw [← e, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    · simp
  refine ⟨?_, ?_⟩
  · let := leftDualPairing W
    refine (key (· ⊗ W) (fun _ _ hU => h𝒞.tensor_mem hU hWd) (V ⊗ (Wᘁ : C)) fun U =>
      (Semisimple.tensorRightHomLinearEquiv (k := k) V (Wᘁ : C) W U).finrank_eq.symm).trans ?_
    rw [scalarDim_tensor k hu, scalarDim_rightDual_of_isSpherical k hu]
  · refine (key (W ⊗ ·) (fun g' _ hU => add_comm h g' ▸ h𝒞.tensor_mem hWd hU) ((Wᘁ : C) ⊗ V)
      fun U => (Semisimple.tensorLeftHomLinearEquiv (k := k) V W (Wᘁ : C) U).finrank_eq.symm).trans
      ?_
    rw [scalarDim_tensor k hu, scalarDim_rightDual_of_isSpherical k hu, mul_comm]

include hC h𝒞 hdeg in
/-- If the degree `g + h` occurs, the squares of the dimensions have the same sum in the degrees `g`
and `h`. -/
theorem sum_sq_eq {g h : G} {V : C} (hV : V ∈ members A (g + h)) :
    ∑ U ∈ members A g, scalarDim k U ^ 2 = ∑ W ∈ members A h, scalarDim k W ^ 2 := by
  have := hC.1
  refine mul_right_cancel₀ (StateSum.scalarDim_ne_zero_of_isSimpleObject k
    IsAdditiveSpherical.algebraMap_bijective hC.2.1 (A.mem _ _ (mem_members.1 hV)).2) ?_
  have hV' : V ∈ members A (h + g) := add_comm g h ▸ hV
  calc (∑ U ∈ members A g, scalarDim k U ^ 2) * scalarDim k V
      = ∑ U ∈ members A g, scalarDim k U * ∑ W ∈ members A h,
          scalarDim k W * (Module.finrank k (V ⟶ U ⊗ W) : k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun U hU => by
          rw [(sum_finrank hC h𝒞 hdeg A hV' hU).2]
          ring
    _ = ∑ W ∈ members A h, scalarDim k W * ∑ U ∈ members A g,
          scalarDim k U * (Module.finrank k (V ⟶ U ⊗ W) : k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun W hW => by
          rw [(sum_finrank hC h𝒞 hdeg A hV hW).1]
          ring

variable (hne : ∀ g, ∃ V : C, 𝒞 g V ∧ IsSimple k V) [IsAdditiveSpherical k C]

include hC h𝒞 hdeg hne in
/-- The dimension of the category is the number of degrees times the sum of the squares of the
dimensions in one degree. -/
theorem card_mul_sum_eq (g : G) : (Nat.card G : k) * ∑ V ∈ members A g, scalarDim k V ^ 2 =
    IsAdditiveSpherical.categoryDim k C := by
  have := Fintype.ofFinite G
  have hS := isSplittingFamily hC h𝒞 hdeg A
  have key (h : G) :
      ∑ V ∈ members A h, scalarDim k V ^ 2 = ∑ V ∈ members A g, scalarDim k V ^ 2 := by
    obtain ⟨V, hV, hs⟩ := hne (h + g)
    obtain ⟨W, hW, -⟩ := A.exists_iso _ (Set.notMem_empty _) V hV hs
    exact sum_sq_eq hC h𝒞 hdeg A (mem_members.2 hW)
  rw [IsAdditiveSpherical.categoryDim_eq_finsum (fun V => hS.isSimpleObject V) hS.2.1
    fun V hV => hS.exists_iso hV, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  have hcoe (h : G) : ∑ V : members A h, scalarDim k (V : C) ^ 2 =
      ∑ V ∈ members A g, scalarDim k V ^ 2 :=
    (Finset.sum_coe_sort _ fun V => scalarDim k V ^ 2).trans (key h)
  simp only [hcoe, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

include hC h𝒞 hdeg hne in
/-- For `K ≠ 0` the function `|G| dim V / K` is a weight for the state sum. -/
theorem isStateSumWeight (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    IsStateSumWeight k 𝒞 ∅ fun V =>
      Nat.card G * scalarDim k V / IsAdditiveSpherical.categoryDim k C where
  eq_of_iso V W _ e := by rw [scalarDim_eq_of_iso k e]
  rightDual V _ := by
    rw [scalarDim_rightDual_of_isSpherical k IsAdditiveSpherical.algebraMap_bijective]
  fusion A g h hg hh _ V hV := by
    set K := IsAdditiveSpherical.categoryDim k C
    have hV' : V ∈ members A (h + g) := add_comm g h ▸ mem_members.2 hV
    calc Nat.card G * scalarDim k V / K
        = (Nat.card G / K) ^ 2 * (∑ U ∈ members A g, scalarDim k U ^ 2) * scalarDim k V := by
          have hD : _ = K := card_mul_sum_eq hC h𝒞 hdeg A hne g
          field_simp
          linear_combination -(Nat.card G * scalarDim k V) * hD
      _ = ∑ U ∈ members A g, (Nat.card G / K) ^ 2 * scalarDim k U * ∑ W ∈ members A h,
            scalarDim k W * (Module.finrank k (V ⟶ U ⊗ W) : k) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun U hU => by
            rw [(sum_finrank hC h𝒞 hdeg A hV' hU).2]
            ring
      _ = _ := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun W _ => by ring

end FurtherTheory.GradedSpherical
