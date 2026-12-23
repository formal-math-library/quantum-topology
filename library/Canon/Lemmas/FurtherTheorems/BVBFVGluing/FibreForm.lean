/-
Integrals of forms along one factor of a product as alternating maps.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.ProductForm.Slice
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Integrating a form along a compact factor

Let `Θ` be a form on `X × S`, with `S` compact and oriented, which is smooth at the pairs `(x, s)`
for one point `x`.  Its integral over `S` is an alternating map of the vectors at `x`.

## Main results

* `Manifold.isSmoothForm_sliceRight_of_forall`: smoothness of the slice at one point.
* `Manifold.exists_integral_sliceRight`: the alternating map.
* `Manifold.sliceRight_wedgeForms`, `Manifold.sliceRight_wedgeForms_function`: slices of products.
-/

open Module Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- A multilinear map on a space of finite dimension is continuous. -/
theorem MultilinearMap.continuous_of_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ} (f : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) :
    Continuous f := by
  set b := finBasis ℝ E
  have h : ⇑f = fun u => ∑ r : Fin q → Fin (finrank ℝ E),
      (∏ i, b.equivFunL (u i) (r i)) * f fun i => b (r i) := by
    funext u
    conv_lhs => rw [show u = fun i => ∑ j, b.equivFunL (u i) j • b j from
      funext fun i => (b.sum_equivFun (u i)).symm]
    rw [f.map_sum]
    exact Finset.sum_congr rfl fun r _ => f.map_smul_univ _ _
  rw [h]
  fun_prop

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {n : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {a l m : ℕ}
  {Θ : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin m]→L[ℝ] ℝ} {x : X}

/-- The slice at `x` of a form that is smooth at the pairs `(x, s)` is smooth. -/
theorem isSmoothForm_sliceRight_of_forall
    (hΘ : ∀ s : S, ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 n)) (x, s) Θ)
      (range (I.prod (𝓡 n))) (extChartAt (I.prod (𝓡 n)) (x, s) (x, s)))
    (h : a + l = m) (v : Fin a → TangentSpace I x) : IsSmoothForm (𝓡 n) (sliceRight Θ h x v) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun s => ?_
  set F := EuclideanSpace ℝ (Fin n)
  have hz : extChartAt (𝓡 n) s s ∈ (extChartAt (𝓡 n) s).target := mem_extChartAt_target s
  have hin : ContDiffWithinAt ℝ ∞ (fun z : F => (extChartAt I x x, z)) (range (𝓡 n))
      (extChartAt (𝓡 n) s s) := (contDiff_const.prodMk contDiff_id).contDiffWithinAt
  have hs : ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 n)) (x, s) Θ) (range (I.prod (𝓡 n)))
      (extChartAt I x x, extChartAt (𝓡 n) s s) := hΘ s
  have h1 := (insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots h)
    (ContinuousLinearMap.inl ℝ E F ∘ (show Fin a → E from v))).contDiff.contDiffAt
      |>.comp_contDiffWithinAt _ (hs.comp _ hin fun z _ => by
        rw [ModelWithCorners.range_prod]
        exact ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), by simp⟩)
  refine h1.congr_of_eventuallyEq_of_mem ?_ (extChartAt_target_subset_range s hz)
  filter_upwards [extChartAt_target_mem_nhdsWithin s] with z hz
  refine Eq.trans ?_
    (formInChartB_sliceRight h (show Fin a → E from v) hz (mem_extChartAt_source x))
  congr 2
  funext b
  exact (tangentCoordChange_self (I := I) (v := (show E from v b)) (mem_extChartAt_source x)).symm

omit [IsManifold I ∞ X] [IsManifold (𝓡 n) ∞ S] in
/-- Vectors of the factors in their places are those of the first followed by those of the
second. -/
theorem elimVectors_eq_append {x : X} {s : S} (h : a + l = m) (v : Fin a → TangentSpace I x)
    (w : Fin l → TangentSpace (𝓡 n) s) :
    elimVectors h v w = Fin.append (fun i => ((v i, 0) : E × EuclideanSpace ℝ (Fin n)))
      (fun j => ((0, w j) : E × EuclideanSpace ℝ (Fin n))) ∘ Fin.cast h.symm := by
  funext k
  obtain ⟨b | b, rfl⟩ := (appendSlots h).surjective k
  · exact (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans (Fin.append_left
      (fun i => ((v i, 0) : E × EuclideanSpace ℝ (Fin n))) (fun j => (0, w j)) b).symm
  · exact (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans (Fin.append_right
      (fun i => ((v i, 0) : E × EuclideanSpace ℝ (Fin n))) (fun j => (0, w j)) b).symm

omit [IsManifold I ∞ X] [IsManifold (𝓡 n) ∞ S] in
/-- The slice at `x` by fixing the first arguments. -/
theorem iteratedCurryLeft_eq_sliceRight {q : ℕ}
    (Θ : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin (n + q)]→L[ℝ] ℝ) (x : X)
    (u : Fin q → TangentSpace I x) :
    (fun s => ((show (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (n + q)]→L[ℝ] ℝ from
      Θ (x, s)).iteratedCurryLeft fun i => (u i, 0)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ (Fin n)))) =
      sliceRight Θ (Nat.add_comm q n) x u := by
  funext s
  refine ContinuousAlternatingMap.ext fun w => ?_
  exact (_root_.Orientation.iteratedCurryLeft_apply_append _ _ _).trans ((sliceRight_apply _ x s u
    w).trans (congrArg (Θ (x, s)) (elimVectors_eq_append (Nat.add_comm q n) u w))).symm

omit [IsManifold I ∞ X] [IsManifold (𝓡 n) ∞ S] in
/-- The slice of a product of forms on the factors. -/
theorem sliceRight_wedgeForms {q : ℕ} (β : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin n]→L[ℝ] ℝ)
    (α : (x : X) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (x : X) (u : Fin q → TangentSpace I x) :
    sliceRight (wedgeForms (pullback (I.prod (𝓡 n)) (𝓡 n) Prod.snd β)
      (pullback (I.prod (𝓡 n)) I Prod.fst α)) (Nat.add_comm q n) x u =
        ((-1) ^ (n * q) * α x u) • β := by
  rw [← iteratedCurryLeft_eq_sliceRight]
  funext s
  refine ContinuousAlternatingMap.ext fun w => ?_
  let F := EuclideanSpace ℝ (Fin n)
  refine (_root_.Orientation.iteratedCurryLeft_apply_append _ _ _).trans ?_
  have h₁ : pullback (I.prod (𝓡 n)) (𝓡 n) Prod.snd β (x, s) =
      (show F [⋀^Fin n]→L[ℝ] ℝ from β s).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F) :=
    congrArg (show F [⋀^Fin n]→L[ℝ] ℝ from β s).compContinuousLinearMap mfderiv_snd
  have h₂ : pullback (I.prod (𝓡 n)) I Prod.fst α (x, s) =
      (show E [⋀^Fin q]→L[ℝ] ℝ from α x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) :=
    congrArg (show E [⋀^Fin q]→L[ℝ] ℝ from α x).compContinuousLinearMap mfderiv_fst
  refine (WedgeAlgebra.wedgeAt_comm _ _ _).trans ?_
  rw [h₁, h₂]
  exact (congrArg ((-1 : ℝ) ^ (n * q) • ·) (WedgeAlgebra.wedgeAt_fst_snd (E := E) (F := F)
    (show E [⋀^Fin q]→L[ℝ] ℝ from α x) (show F [⋀^Fin n]→L[ℝ] ℝ from β s) u w)).trans
      (mul_assoc _ _ _).symm

omit [IsManifold I ∞ X] [IsManifold (𝓡 n) ∞ S] in
/-- The slice of a product of a form and a function. -/
theorem sliceRight_wedgeForms_function
    (A : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin n]→L[ℝ] ℝ)
    (f : (p : X × S) → TangentSpace (I.prod (𝓡 n)) p [⋀^Fin 0]→L[ℝ] ℝ) (x : X)
    (u : Fin 0 → TangentSpace I x) :
    sliceRight (wedgeForms A f) (Nat.add_comm 0 n) x u = fun s =>
      f (x, s) ![] • pullback (𝓡 n) (I.prod (𝓡 n)) (fun s => (x, s)) A s := by
  funext s
  refine ContinuousAlternatingMap.ext fun w => ?_
  let F := EuclideanSpace ℝ (Fin n)
  refine (sliceRight_apply _ _ _ _ _).trans ((congrArg _ (elimVectors_eq_append _ u w)).trans ?_)
  refine (WedgeAlgebra.wedgeAt_comm (E := E × F) _ _ _).trans ?_
  rw [Nat.mul_zero, pow_zero, one_smul, LocalCohomology.wedgeAt_degree_zero]
  refine congrArg (f (x, s) ![] * A (x, s) ·) (funext fun j => ?_)
  have h : mfderiv (𝓡 n) (I.prod (𝓡 n)) (fun s : S => (x, s)) s (w j) = ((0, w j) : E × F) :=
    DFunLike.congr_fun (mfderiv_prod_right (I := I) (I' := 𝓡 n) (x₀ := x) (y₀ := s)) (w j)
  refine Eq.trans ?_ h.symm
  exact (congrArg (Fin.append (fun i => ((u i, 0) : E × F)) fun j => ((0, w j) : E × F))
    (Fin.ext (Nat.zero_add _).symm)).trans (Fin.append_right _ _ j)

/-- **The integral over the second factor is an alternating map.** -/
theorem exists_integral_sliceRight [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S]
    (o : Orientation (𝓡 n) S)
    (hΘ : ∀ s : S, ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 n)) (x, s) Θ)
      (range (I.prod (𝓡 n))) (extChartAt (I.prod (𝓡 n)) (x, s) (x, s)))
    (h : a + n = m) : ∃ T : TangentSpace I x [⋀^Fin a]→L[ℝ] ℝ,
      ∀ u, T u = integral (𝓡 n) o (sliceRight Θ h x u) := by
  classical
  have hn : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hc := fun u => (isSmoothForm_sliceRight_of_forall hΘ h u).continuousInCharts (𝓡 n)
  have key : ∀ u s w, sliceRight Θ h x u s w = sliceLeft Θ h s w x u := fun u s w =>
    (sliceRight_apply h x s u w).trans (sliceLeft_apply h x s u w).symm
  let f : MultilinearMap ℝ (fun _ : Fin a => E) ℝ := MultilinearMap.mk'
    (fun u => integral (𝓡 n) o (sliceRight Θ h x u))
    (fun u i c d => (congrArg (integral (𝓡 n) o) (funext fun s =>
      ContinuousAlternatingMap.ext fun w => (key _ s w).trans
        (((sliceLeft Θ h s w x).map_update_add u i c d).trans
          (congrArg₂ (· + ·) (key _ s w).symm (key _ s w).symm)))).trans
      (integral_add_of_continuousInCharts (𝓡 n) o (hc _) (hc _) hn))
    (fun u i c d => (congrArg (integral (𝓡 n) o) (funext fun s =>
      ContinuousAlternatingMap.ext fun w => (key _ s w).trans
        (((sliceLeft Θ h s w x).map_update_smul u i c d).trans
          (congrArg (c • ·) (key _ s w).symm)))).trans (integral_smul_top o hn c _))
  exact ⟨⟨⟨f, f.continuous_of_finite⟩, fun u i j hij hne => BoundaryKernel.integral_eq_zero o
    fun s => ContinuousAlternatingMap.ext fun w => (key u s w).trans
      ((sliceLeft Θ h s w x).map_eq_zero_of_eq u hij hne)⟩, fun u => rfl⟩

end Manifold
