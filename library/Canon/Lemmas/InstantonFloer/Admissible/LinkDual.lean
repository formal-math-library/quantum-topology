/-
Every link in a 3-manifold has a dual class modulo two.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DualClass
import Canon.Lemmas.InstantonFloer.Admissible.DualNearCurve
import Canon.Lemmas.InstantonFloer.Admissible.LinkBoxes

/-!
# The class modulo two dual to a link exists

A link in a 3-manifold without boundary has a dual class modulo two.  The manifold need not be
orientable or compact.

## Main results

* `RefinedNotions.exists_isDualModTwo`: the class.
-/

open scoped Manifold ContDiff
open Set Topology AlgebraicTopology

noncomputable section

namespace RefinedNotions

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ}

/-- The differential of the chart at a point. -/
private def chartDeriv (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (x : Y) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt I x) x

private theorem injective_chartDeriv [IsManifold I ∞ Y] (x : Y) :
    Function.Injective (chartDeriv I x) :=
  (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective

/-- The derivative of the reading of a smooth map in the chart at one of its values. -/
private theorem hasStrictFDerivAt_extChartAt [IsManifold I ∞ Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Y} (hf : ContMDiff 𝓘(ℝ, E) I ∞ f) {a : E} {x : Y} (hx : f a = x) :
    HasStrictFDerivAt (fun y => extChartAt I x (f y)) ((chartDeriv I x).comp
      (show E →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, E) I f a)) a := by
  subst hx
  have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (extChartAt I (f a)) (f a) :=
    contMDiffAt_extChartAt
  have h2 := (contMDiffAt_iff_contDiffAt.1 (h1.comp a hf.contMDiffAt)).hasStrictFDerivAt (by simp)
  rwa [← mfderiv_eq_fderiv, mfderiv_comp a (h1.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))] at h2

/-- The points of a link in a manifold without boundary have small boxes. -/
theorem hasBoxes_carrier [BoundarylessManifold I Y] (L : Knot.Link I Y n) : HasBoxes L.carrier := by
  have := L.isManifold
  intro x hx W hW
  obtain ⟨k, t₀, rfl⟩ := mem_iUnion.1 hx
  have hγ := hasStrictFDerivAt_extChartAt (L.contMDiff k) (rfl : L k t₀ = _)
  set γ' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (chartDeriv I (L k t₀)).comp (mfderiv 𝓘(ℝ, ℝ) I (L k) t₀)
  have hv : γ' 1 ≠ 0 := fun h => L.mfderiv_ne_zero k t₀ <| ContinuousLinearMap.ext_ring <|
    injective_chartDeriv (I := I) _ (h.trans (map_zero _).symm)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℝ {γ' 1})
  have hQ2 : Module.finrank ℝ Q = 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hQ
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h1
    omega
  let A : (Fin 2 → ℝ) ≃ₗ[ℝ] Q := LinearEquiv.ofFinrankEq _ _ (by rw [hQ2, Module.finrank_fin_fun])
  let δ' : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Q.subtype ∘ₗ A.toLinearMap)
  have hinj : ∀ s y, γ' s + δ' y = 0 → s = 0 ∧ y = 0 := fun s y h => by
    have h1 : γ' s = s • γ' 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have h2 : δ' y = 0 := Submodule.disjoint_def.1 hQ.disjoint _ (by
      rw [eq_neg_of_add_eq_zero_right h, h1]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) (A y).2
    rw [h2, add_zero, h1, smul_eq_zero_iff_left hv] at h
    exact ⟨h, A.injective (Subtype.ext (h2.trans (by rw [map_zero]; rfl)))⟩
  obtain ⟨P, -, hP, hPW, hP0, -⟩ := exists_isBox L
    (δ := fun y => extChartAt I (L k t₀) (L k t₀) + δ' y) hγ (δ'.hasStrictFDerivAt.const_add _)
    (by simp) hinj hW Filter.univ_mem
  exact ⟨P, hP, ⟨0, hP0⟩, hPW⟩

/-- There is a local dual near the whole link. -/
private theorem hasLocalDual_carrier [BoundarylessManifold I Y] (L : Knot.Link I Y n) :
    HasLocalDual L.carrier L.carrier := by
  classical
  have := L.t2Space
  have hL := hasBoxes_carrier L
  have hZ := (isCompact_carrier L).isClosed
  have hc : ∀ k, IsCompact (range (L k)) := fun k => by
    rw [← (L.periodic k).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff k).continuous
  have h1 : ∀ s : Finset (Fin n), HasLocalDual L.carrier (⋃ k ∈ s, range (L k)) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, 0, isOpen_empty, by simp, by rw [map_zero]; exact isVanishingOn_zero _ _,
        isVanishingOn_zero _ _, fun P _ h => (h (mem_range_self 0)).elim⟩
    | insert j s hj ih =>
      have hd : range (L j) ∩ ⋃ k ∈ s, range (L k) = ∅ := eq_empty_of_forall_notMem fun y hy => by
        obtain ⟨⟨t, rfl⟩, hy⟩ := hy
        obtain ⟨k, hk, t', ht⟩ := mem_iUnion₂.1 hy
        exact hj ((L.injective ht).1 ▸ hk)
      rw [Finset.set_biUnion_insert]
      exact .union hZ hL (hc j) (s.isCompact_biUnion fun k _ => hc k) (hd ▸ finite_empty)
        (hd ▸ empty_subset _) (hL.hasLocalDual_range hZ Real.two_pi_pos (L.contMDiff j).continuous
          (L.periodic j) (fun s t h => (L.injective h).2)
          (subset_iUnion (fun i => range (L i)) j)) ih
  simpa [Knot.Link.carrier] using h1 Finset.univ

/-- **Every link** in a 3-manifold without boundary has a dual class modulo two. -/
theorem exists_isDualModTwo [BoundarylessManifold I Y] (L : Knot.Link I Y n) :
    ∃ c, IsDualModTwo L c := by
  have := L.isManifold
  have := L.t2Space
  obtain ⟨χ, hχ⟩ := (hasLocalDual_carrier L).exists_isLocalDual_univ (isCompact_carrier L).isClosed
  have hrel : χ ∈ relativeCocycles (ZMod 2) Y (ZMod 2) L.carrierᶜ 2 :=
    ⟨mem_relativeCochains_iff_forall.2 (hχ.2.1.mono (inter_univ _).ge),
      mem_singularCocycles_iff.2 (isVanishingOn_univ_iff.1 hχ.1)⟩
  refine ⟨_, Submodule.Quotient.mk ⟨χ, hrel⟩, rfl, fun D hD hD0 hDs hDt => ?_⟩
  obtain ⟨k, t₀, hk⟩ := mem_iUnion.1 hD0
  have hinj : ∀ s y, (chartDeriv I (L k t₀)).comp
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) I (L k) t₀) s +
        (chartDeriv I (L k t₀)).comp (show (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, Fin 2 → ℝ) I D 0) y = 0 → s = 0 ∧ y = 0 := fun s y h => by
    have h1 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
      (hDt k 0 t₀ hk.symm)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add, add_comm] at h
    have h2 := h1 (a₁ := (y, s)) (a₂ := 0)
      ((injective_chartDeriv (I := I) _ (h.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact ⟨congrArg Prod.snd h2, congrArg Prod.fst h2⟩
  have hN : D ⁻¹' (extChartAt I (L k t₀)).source ∈ 𝓝 0 :=
    D.continuous.continuousAt.preimage_mem_nhds (by rw [← hk]; exact extChartAt_source_mem_nhds _)
  obtain ⟨P, κ, hP, -, -, hκ, hκ0, hPκ⟩ := exists_isBox L
    (hasStrictFDerivAt_extChartAt (L.contMDiff k) rfl)
    (hasStrictFDerivAt_extChartAt hDs hk.symm) (by rw [hk]) hinj Filter.univ_mem hN
  have hPD : P.comp centralPlane = D.comp κ := ContinuousMap.ext fun y =>
    (hPκ y).trans ((extChartAt I (L k t₀)).left_inv (hκ (mem_range_self y)))
  refine eq_euclideanGenerator_of_ne_zero fun h => hχ.2.2 P hP (subset_univ _) ?_
  have hm : MapsTo (P.comp centralPlane) {0}ᶜ L.carrierᶜ := hP.mapsTo.comp mapsTo_centralPlane
  have hm' : MapsTo (D.comp κ) {0}ᶜ L.carrierᶜ := hD.comp hκ0
  have h1 : relativeCohomology.map (ZMod 2) (ZMod 2) 2 P hP.mapsTo
      (Submodule.Quotient.mk ⟨χ, hrel⟩) = 0 := by
    rw [← map_toPlane_map_centralPlane (relativeCohomology.map (ZMod 2) (ZMod 2) 2 P hP.mapsTo _),
      relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 P centralPlane _ _ _ hm,
      relativeCohomology.map_congr (ZMod 2) (ZMod 2) 2 hm hm' hPD,
      ← relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 D κ hD hκ0, h, map_zero, map_zero]
  rwa [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at h1

end RefinedNotions

end
