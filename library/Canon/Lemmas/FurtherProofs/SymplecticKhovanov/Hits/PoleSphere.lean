/-
A map of the strip with a pole is the sum of the map without it and a sphere.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.AttachedSphere
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleMap

/-!
# A pole adds a sphere

A map of the strip with a pole agrees off a disc with the map without it, so it is that map with a
sphere spliced in.  The identity of the coordinates of the blow-down exhibits this on the linearised
equations: it has one zero, a simple one, where the map without the pole meets the exceptional set.

## Main definitions

* `SeidelSmith.BlowDown.poleCoordinate`: the coordinate on the cokernel at the zero.

## Main results

* `SeidelSmith.BlowDown.IsPoleChange.isSphereSum`: a pole adds a sphere.
-/

open Filter Set HeegaardFloer SymplecticKhovanov FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {a c q : ℝ × ℝ} {r : ℝ} {κ : ℝ × ℝ → ℝ} {s m : ℂ}
  {Tα Tβ : Set X} {x y : X} {ρ ρ' : StripRep d X}

variable (B) in
/-- The derivative of the second coordinate, from those of the first one and the slope. -/
theorem snd_derivAt {z : X} (hz : z ∈ B.finite) (v : Fin d → ℂ) :
    B.snd (derivAt (E := Fin d → ℂ) B.toFun z v) =
      B.fst (derivAt (E := Fin d → ℂ) B.toFun z v) * B.slope z +
        B.fst (B.toFun z) * derivAt (E := Fin d → ℂ) B.slope z v := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hφ
  have h1 := hasFDerivAt_derivAt ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds
    (B.finite_subset hz))).mdifferentiableAt (by simp))
  have h2 := hasFDerivAt_derivAt ((B.contMDiffOn_slope.contMDiffAt
    (B.isOpen_finite.mem_nhds hz)).mdifferentiableAt (by simp))
  have h3 := (((B.fst.restrictScalars ℝ).hasFDerivAt.comp _ h1).mul h2).unique
    (((B.snd.restrictScalars ℝ).hasFDerivAt.comp _ h1).congr_of_eventuallyEq (by
      filter_upwards [(continuousAt_extChartAt_symm z).preimage_mem_nhds
        (B.isOpen_finite.mem_nhds (by rwa [extChartAt_to_inv]))] with p hp
      exact (B.snd_eq _ hp).symm))
  have h4 : B.fst (B.toFun (φ.symm (φ z))) * derivAt (E := Fin d → ℂ) B.slope z v +
      B.slope (φ.symm (φ z)) * B.fst (derivAt (E := Fin d → ℂ) B.toFun z v) =
        B.snd (derivAt (E := Fin d → ℂ) B.toFun z v) := DFunLike.congr_fun h3 v
  rw [hφ, extChartAt_to_inv] at h4
  rw [← h4]
  ring

/-- The derivative of the coordinates with the slope is onto. -/
theorem IsChart.exists_derivAt_eq (h : B.IsChart Θ) {z : X} (hz : z ∈ Θ.source) (y : F) :
    ∃ v : Fin d → ℂ, derivAt (E := Fin d → ℂ) B.toFun z v +
      (derivAt (E := Fin d → ℂ) B.slope z v - B.snd (derivAt (E := Fin d → ℂ) B.toFun z v)) •
        B.vector = y := by
  have hf := h.subset hz
  have h1 := hasFDerivAt_derivAt ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds
    (B.finite_subset hf))).mdifferentiableAt (by simp))
  have h2 := hasFDerivAt_derivAt ((B.contMDiffOn_slope.contMDiffAt
    (B.isOpen_finite.mem_nhds hf)).mdifferentiableAt (by simp))
  have hΘ : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) :=
    ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h3 := (h1.add ((h2.sub ((B.snd.restrictScalars ℝ).hasFDerivAt.comp _ h1)).smul_const
    B.vector)).unique ((hasFDerivAt_derivAt (hΘ.mdifferentiableAt hz)).congr_of_eventuallyEq (by
      filter_upwards [(continuousAt_extChartAt_symm z).preimage_mem_nhds
        (Θ.open_source.mem_nhds (by rwa [extChartAt_to_inv]))] with p hp
      exact (h.apply_eq _ hp).symm))
  obtain ⟨v, hv⟩ := (hΘ.mfderiv_bijective hz).2 y
  exact ⟨v, (DFunLike.congr_fun h3 v).trans hv⟩

/-- Where the first coordinate vanishes the derivatives of the blow-down and of the slope have as
values all vectors along the slope and all numbers. -/
theorem IsChart.exists_frameDeriv_eq (h : B.IsChart Θ)
    (hf : (ρ.frame q).comp (ρ.coframe q) = ContinuousLinearMap.id ℝ _ ∧
      (ρ.coframe q).comp (ρ.frame q) = ContinuousLinearMap.id ℝ _) (hq : ρ.map q ∈ Θ.source)
    (h0 : B.fst (B.toFun (ρ.map q)) = 0) {y : F} (hy : B.snd y = B.slope (ρ.map q) * B.fst y)
    (t : ℂ) : ∃ v, frameDeriv B.toFun ρ q v = y ∧ frameDeriv B.slope ρ q v = t := by
  obtain ⟨v, hv⟩ := h.exists_derivAt_eq hq (y + (t - B.snd y) • B.vector)
  have h1 := B.snd_derivAt (h.subset hq) v
  rw [h0, zero_mul, add_zero] at h1
  have h2 : ρ.frame q (ρ.coframe q v) = v := DFunLike.congr_fun hf.1 v
  set D : F := derivAt (E := Fin d → ℂ) B.toFun (ρ.map q) v with hD
  set S : ℂ := derivAt (E := Fin d → ℂ) B.slope (ρ.map q) v with hS
  have h3 : S - B.snd D = t - B.snd y := by
    have h4 := congrArg (fun z => B.snd z - B.slope (ρ.map q) * B.fst z) hv
    simp only [map_add, map_smul, B.fst_vector, B.snd_vector, smul_eq_mul, mul_one] at h4
    linear_combination h4 - h1 + hy
  rw [h3, add_right_cancel_iff] at hv
  rw [hv, sub_left_inj] at h3
  exact ⟨ρ.coframe q v, (congrArg (derivAt B.toFun (ρ.map q)) h2).trans hv,
    (congrArg (derivAt B.slope (ρ.map q)) h2).trans h3⟩

variable (B) in
/-- Along a holomorphic disc the blow-down carries the linearised equation to the flat one. -/
theorem variation_operator [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {φ : WhitneyClass Tα Tβ x y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hρ : ρ.IsOver φ)
    (hmap : ∀ q ∈ HeegaardFloer.strip, ρ.map q = stripForm u q) (hlin : ρ.IsLinearization J)
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (ht : q.1 ∈ B.times) (hs : ρ.map q ∈ B.source)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    fderiv ℝ (variation B.toFun ρ ξ) q (1, 0) +
        Complex.I • fderiv ℝ (variation B.toFun ρ ξ) q (0, 1) =
      variation B.toFun ρ (ρ.operator J ξ) q := by
  have h := (variation_equation (A := fun _ => Scaling.mulI F) hJ hu hρ (fun q hq => by
    rw [hmap q hq, Transverse.diskExtension_stripPoint]) hlin B.isOpen_source B.contMDiffOn_toFun hq
      hs (differentiableAt_const _)
      (fun x hx v => B.holomorphic q.1 ht x hx v) hξ).2
  rwa [fderiv_const_apply, zero_apply, zero_apply, add_zero] at h

variable (B a ρ ρ') in
/-- The coordinate on the cokernel of `poleMap` at the point `a`. -/
def poleCoordinate : (Fin d → ℂ) →L[ℝ] ℂ :=
  ((B.snd - B.slope (ρ.map a) • B.fst).restrictScalars ℝ).comp (frameDeriv B.toFun ρ' a)

/-- Its values. -/
theorem poleCoordinate_apply (v : Fin d → ℂ) : B.poleCoordinate a ρ ρ' v =
    B.snd (frameDeriv B.toFun ρ' a v) - B.slope (ρ.map a) * B.fst (frameDeriv B.toFun ρ' a v) :=
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {φ φ' : WhitneyClass Tα Tβ x y}

section Crossing

variable (h : B.IsPoleChange Θ c r κ s ρ.map ρ'.map) (ha : StripRep.distFrom c a < r)
  (ha0 : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a))
  (hρ' : ρ'.IsOver φ') (hρ : ρ.IsOver φ)
include h ha ha0 hρ' hρ

/-- At the crossing the cokernel of the map is a line. -/
theorem IsPoleChange.poleCoordinate_eq_zero_iff {w : Fin d → ℂ} :
    B.poleCoordinate a ρ ρ' w = 0 ↔ w ∈ range (B.poleMap c r ρ ρ' a) := by
  have h1 : StripRep.distFrom c a < 3 * r := by linarith [h.radius_pos]
  have h2 := (h.fst_eq_zero_iff ha ha0 h1.le).2 rfl
  have h3 := h.mem_chart a h1.le
  have h4 := hρ.2.1 a (h.mem_strip h1.le)
  constructor
  · intro hw
    obtain ⟨ξ, hξ, -⟩ := h.isChart.exists_frameDeriv_eq h4 h3 h2
      (y := frameDeriv B.toFun ρ' a w) (sub_eq_zero.1 hw) 0
    exact ⟨ξ, (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).injective
      ((h.frameDeriv_poleMap ha ha0 hρ' h1 ξ).trans hξ)⟩
  · rintro ⟨ξ, rfl⟩
    rw [poleCoordinate_apply, h.frameDeriv_poleMap ha ha0 hρ' h1, sub_eq_zero]
    have h5 := B.snd_derivAt (h.isChart.subset h3) (ρ.frame a ξ)
    rw [h2, zero_mul, add_zero, mul_comm] at h5
    exact h5

/-- The zero at the crossing is simple. -/
theorem IsPoleChange.exists_poleMap_eq_zero
    (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) ρ.map) m (Complex.equivRealProdCLM.symm a)) :
    ∃ w, B.poleMap c r ρ ρ' a w = 0 ∧ ∀ e : ℝ × ℝ, B.poleCoordinate a ρ ρ'
      (fderivWithin ℝ (B.poleMap c r ρ ρ') HeegaardFloer.strip a e w) =
        Complex.equivRealProdCLM.symm e * m := by
  have h1 : StripRep.distFrom c a < 3 * r := by linarith [h.radius_pos]
  have h2 := (h.fst_eq_zero_iff ha ha0 h1.le).2 rfl
  have hs := h.mem_strip h1.le
  have hn : HeegaardFloer.strip ∈ 𝓝 a :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h.interior a h1.le, mem_univ _⟩)
      (prod_mono_left Ioo_subset_Icc_self)
  obtain ⟨w, hw, hw'⟩ := h.isChart.exists_frameDeriv_eq (hρ.2.1 a hs) (h.mem_chart a h1.le) h2
    (y := 0) (by simp) 1
  have hM0 : B.poleMap c r ρ ρ' a w = 0 :=
    (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).injective (by
      rw [h.frameDeriv_poleMap ha ha0 hρ' h1, hw, map_zero])
  refine ⟨w, hM0, fun e => ?_⟩
  have hM := (((h.contDiffOn_poleMap ha ha0 hρ' hρ a hs).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have hT := (((contDiffWithinAt_frameDeriv hρ' B.isOpen_source B.contMDiffOn_toFun hs
    (h.mem_source a h1.le)).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hS := (((contDiffWithinAt_frameDeriv hρ B.isOpen_finite B.contMDiffOn_slope hs
    (h.isChart.subset (h.mem_chart a h1.le))).contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hσ : DifferentiableAt ℝ (B.slope ∘ ρ.map) a :=
    ((B.contMDiffOn_slope.contMDiffAt (B.isOpen_finite.mem_nhds (h.isChart.subset
      (h.mem_chart a h1.le)))).comp a ((Conjugation.contMDiffOn_map hρ).contMDiffAt hn)
        ).contDiffAt.differentiableAt (by simp)
  have hg : HasFDerivAt (B.fst ∘ B.toFun ∘ ρ.map) _ a :=
    (hder.hasFDerivAt.restrictScalars ℝ).comp a Complex.equivRealProdCLM.symm.hasFDerivAt
  have hY := hT.clm_apply (hM.clm_apply (hasFDerivAt_const w a))
  have h3 := (((B.snd.restrictScalars ℝ).hasFDerivAt.comp a hY).sub (hσ.hasFDerivAt.mul
    ((B.fst.restrictScalars ℝ).hasFDerivAt.comp a hY))).unique
      ((hg.mul (hS.clm_apply (hasFDerivAt_const w a))).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h1] with q hq
        have h4 := B.snd_derivAt (h.isChart.subset (h.mem_chart q (le_of_lt hq))) (ρ.frame q w)
        change B.snd (frameDeriv B.toFun ρ' q (B.poleMap c r ρ ρ' q w)) - B.slope (ρ.map q) *
            B.fst (frameDeriv B.toFun ρ' q (B.poleMap c r ρ ρ' q w)) =
          B.fst (B.toFun (ρ.map q)) * frameDeriv B.slope ρ q w
        rw [h.frameDeriv_poleMap ha ha0 hρ' hq]
        refine (sub_eq_of_eq_add' (h4.trans ?_))
        rw [mul_comm (B.slope (ρ.map q))]
        rfl))
  simp only [ContinuousLinearMap.comp_zero, zero_add, Function.comp_apply, hM0, h2, hw', map_zero,
    add_zero, one_smul] at h3
  set Y := frameDeriv B.toFun ρ' a (fderiv ℝ (B.poleMap c r ρ ρ') a e w) with hYe
  have h4 : B.snd Y - (B.slope (ρ.map a) * B.fst Y + 0 * fderiv ℝ (B.slope ∘ ρ.map) a e) =
      0 * fderiv ℝ (frameDeriv B.slope ρ) a e w + Complex.equivRealProdCLM.symm e * m :=
    DFunLike.congr_fun h3 e
  rw [zero_mul, zero_mul, add_zero, zero_add] at h4
  rwa [fderivWithin_of_mem_nhds hn, poleCoordinate_apply]

/-- The map carries the one linearised operator to the other. -/
theorem IsPoleChange.operator_poleMap {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hmap : ∀ q ∈ HeegaardFloer.strip, ρ'.map q = stripForm u q) (hlin' : ρ'.IsLinearization J)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d)
    (hlin : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), 2 * r < StripRep.distFrom c q →
      Orientation.IsLinearizedAt ρ J ξ q)
    (hop : ∀ q, StripRep.distFrom c q < 3 * r → fderiv ℝ (variation B.toFun ρ ξ) q (1, 0) +
      Complex.I • fderiv ℝ (variation B.toFun ρ ξ) q (0, 1) =
        variation B.toFun ρ (ρ.operator J ξ) q) :
    ρ'.operator J (fun q => B.poleMap c r ρ ρ' q (ξ q)) =
      fun q => B.poleMap c r ρ ρ' q (ρ.operator J ξ q) := by
  have hη := h.poleMap_mem_stripSections ha ha0 hρ' hρ hξ
  have hM := h.contDiffOn_poleMap ha ha0 hρ' hρ
  have hin : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ρ'.operator J
      (fun q => B.poleMap c r ρ ρ' q (ξ q)) q = B.poleMap c r ρ ρ' q (ρ.operator J ξ q) := by
    intro q hq
    have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
    rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h1 | h1
    · refine (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).injective ?_
      rw [h.frameDeriv_poleMap ha ha0 hρ' h1]
      have h2 := B.variation_operator hJ hu hρ' hmap hlin' hq (h.mem_times q h1.le)
        (h.mem_source q h1.le) hη
      have h3 : variation B.toFun ρ' (fun q => B.poleMap c r ρ ρ' q (ξ q)) =ᶠ[𝓝 q]
          variation B.toFun ρ ξ := by
        filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h1] with p hp
          using h.frameDeriv_poleMap ha ha0 hρ' hp (ξ p)
      rw [h3.fderiv_eq] at h2
      exact h2.symm.trans (hop q h1)
    · have h2 : 2 * r < StripRep.distFrom c q := by linarith [h.radius_pos]
      have h3 : ∀ᶠ p in 𝓝 q, p ∈ HeegaardFloer.strip ∧ 2 * r < StripRep.distFrom c p := by
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hq,
          (isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds h2] with p hp hp'
          using ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, hp'⟩
      have h4 := frame_operator_eq (h3.mono fun p hp => h.eq_outside p hp.1 hp.2.le)
        (h3.mono fun p hp => h.frame_poleMap ha ha0 hρ' hp.1 hp.2.le (ξ p)) (hlin q hq h2)
        (hlin' _ hη q hq)
      refine (ContinuousLinearMap.IsInvertible.of_inverse (hρ'.2.1 q hqs).1
        (hρ'.2.1 q hqs).2).injective (h4.trans ?_)
      exact (h.frame_poleMap ha ha0 hρ' hqs h2.le _).symm
  funext q
  by_cases hq : q ∈ HeegaardFloer.strip
  · exact EqOn.of_subset_closure hin (Orientation.continuousOn_operator hρ' hJ hη.1.2.1)
      (hM.continuousOn.clm_apply (Orientation.continuousOn_operator hρ hJ hξ.1.2.1))
      (prod_mono Ioo_subset_Icc_self Subset.rfl) Orientation.strip_subset_closure_interior hq
  · simp [StripRep.operator, hq]

end Crossing

/-- **A pole adds a sphere.** -/
theorem IsPoleChange.isSphereSum {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : B.IsPoleChange Θ c r κ s ρ.map ρ'.map)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hρ : ρ.IsOver φ) (hρ' : ρ'.IsOver φ')
    (hmap : ∀ q ∈ HeegaardFloer.strip, ρ'.map q = stripForm u q) (hlin' : ρ'.IsLinearization J)
    (hlin : ∀ ξ ∈ stripSections d, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      2 * r < StripRep.distFrom c q → Orientation.IsLinearizedAt ρ J ξ q)
    (hop : ∀ ξ ∈ stripSections d, ∀ q, StripRep.distFrom c q < 3 * r →
      fderiv ℝ (variation B.toFun ρ ξ) q (1, 0) +
        Complex.I • fderiv ℝ (variation B.toFun ρ ξ) q (0, 1) =
          variation B.toFun ρ (ρ.operator J ξ) q)
    (ha : StripRep.distFrom c a < r)
    (ha0 : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a)) (hm : m ≠ 0)
    (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) ρ.map) m (Complex.equivRealProdCLM.symm a)) :
    ρ.IsSphereSum (n := 1) J ρ' (B.poleMap c r ρ ρ') (fun _ => a)
      fun _ => B.poleCoordinate a ρ ρ' := by
  have h3 : StripRep.distFrom c a < 3 * r := by linarith [h.radius_pos]
  have has := h.mem_strip h3.le
  obtain ⟨S, hS⟩ := exists_isSpliced_of_eq (Conjugation.contMDiffOn_map hρ).continuousOn
    (Conjugation.contMDiffOn_map hρ').continuousOn (mul_pos two_pos h.radius_pos)
    (fun q hq => ⟨h.interior q (by linarith [h.radius_pos]), mem_univ _⟩) h.eq_outside
  obtain ⟨w₀, hw₀, hw₁⟩ := h.exists_poleMap_eq_zero ha ha0 hρ' hρ hder
  exact {
    almostComplex := fun s hs x w => hJ.1 s hs x w
    isFramed := ⟨⟨hρ.2.1, hρ.2.2.1⟩, hρ'.2.1, hρ'.2.2.1⟩
    exists_sphere := ⟨S, c, 2 * r, hS, fun _ => by linarith [h.radius_pos], fun q hq h2 =>
      ⟨h.eq_outside q hq h2, h.poleMap_eq ha ha0 hρ' hq h2⟩⟩
    injective := Function.injective_of_subsingleton _
    contDiffOn := h.contDiffOn_poleMap ha ha0 hρ' hρ
    map_complexStructure := fun q hq w => h.poleMap_structure ha ha0 hρ' hρ hq w
    bijective := fun q hq hqa => h.bijective_poleMap ha ha0 hρ' hρ hq fun e => hqa ⟨0, e.symm⟩
    surjective := fun _ z => by
      obtain ⟨η, hη⟩ := (h.isInvertible_frameDeriv ha ha0 hρ' h3.le).surjective (z • B.vector)
      refine ⟨η, ?_⟩
      rw [poleCoordinate_apply, hη]
      simp [B.fst_vector, B.snd_vector]
    eq_zero_iff := fun _ w => h.poleCoordinate_eq_zero_iff ha ha0 hρ' hρ
    simpleZero := fun _ => ⟨w₀, hw₀, by
      simpa [hw₁, Complex.equivRealProdCLM_symm_apply] using hm, by
      simp [hw₁, Complex.equivRealProdCLM_symm_apply]⟩
    apply_complexStructure := fun _ w => by
      rw [poleCoordinate_apply, poleCoordinate_apply, frameDeriv_structure (h.mem_times a h3.le)
        (h.mem_source a h3.le) (hρ'.2.1 a has).1]
      simp
      ring
    operator_comp := fun ξ hξ => h.operator_poleMap ha ha0 hρ' hρ hJ hu hmap hlin' hξ
      (hlin ξ hξ) (hop ξ hξ) }

end SeidelSmith.BlowDown
