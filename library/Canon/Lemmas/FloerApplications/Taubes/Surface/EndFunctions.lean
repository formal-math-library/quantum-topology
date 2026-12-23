/-
Functions on the ends of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Index

/-!
# Functions on the ends

A smooth function of the coordinate `S + i t` of an end with period one in `t` is, near the
puncture, the restriction of a smooth function on the punctured surface that vanishes near the
other punctures.  So there are potentials with given limits.

## Main results

* `FarFloer.Taubes.exists_eventually_eq_end`: functions near a puncture.
* `FarFloer.Taubes.exists_isSurfacePotential`: potentials with given limits.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {p : v.Domain}

/-- The logarithm has smooth branches. -/
private theorem exists_log_branch {w₀ : ℂ} (h0 : w₀ ≠ 0) : ∃ L : ℂ → ℂ, ContDiffAt ℝ ∞ L w₀ ∧
    ∀ᶠ w in 𝓝 w₀, ∃ n : ℤ, L w = log w + n * (2 * Real.pi * I) := by
  refine ⟨fun w => log (w / w₀) + log w₀, ?_, ?_⟩
  · have h1 : ContDiffAt ℂ ∞ log (w₀ / w₀) := by
      rw [div_self h0]
      exact contDiffAt_log one_mem_slitPlane
    exact (ContDiffAt.comp (f := fun w => w / w₀) w₀ (h1.restrict_scalars ℝ)
      (contDiffAt_id.div_const w₀)).add contDiffAt_const
  · filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    refine exp_eq_exp_iff_exists_int.1 ?_
    rw [exp_add, exp_log (div_ne_zero hw h0), exp_log h0, exp_log hw, div_mul_cancel₀ _ h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℂ → E}

/-- A smooth periodic function of the coordinate of an end is smooth. -/
theorem contMDiffAt_comp_endCoordinate [IsManifold 𝓘(ℂ) ω v.Domain] (hG : ContDiff ℝ ∞ G)
    (hp : ∀ ζ, G (ζ + I) = G ζ) (ε : ℤˣ) {z : v.Domain} (hz : z ∈ (chartAt ℂ p).source)
    (hzp : z ≠ p) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z => G (endCoordinate v p ε z)) z := by
  have h0 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) (sub_eq_zero.1 h))
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  obtain ⟨L, hL, h2⟩ := exists_log_branch h0
  have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => G (-(((ε : ℤ) : ℂ) / (2 * Real.pi)) *
      L (w - chartAt ℂ p p))) (chartAt ℂ p z) :=
    hG.contDiffAt.comp _ (contDiffAt_const.mul (ContDiffAt.comp (chartAt ℂ p z) hL
      (contDiffAt_id.sub contDiffAt_const)))
  have hperiod (n : ℤ) (ζ : ℂ) : G (ζ + n * I) = G ζ := by
    have h4 : Function.Periodic G I := hp
    simpa using h4.int_mul n ζ
  refine (h3.contMDiffAt.comp z h1).congr_of_eventuallyEq ?_
  have h4 : Tendsto (fun z => chartAt ℂ p z - chartAt ℂ p p) (𝓝 z)
      (𝓝 (chartAt ℂ p z - chartAt ℂ p p)) :=
    ((chartAt ℂ p).continuousAt hz).tendsto.sub_const _
  filter_upwards [h4.eventually h2] with y ⟨n, hn⟩
  rw [Function.comp_apply, hn, endCoordinate, ← hperiod (-ε * n)]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Functions near a puncture.** -/
theorem exists_eventually_eq_end [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hG : ContDiff ℝ ∞ G) (hper : ∀ ζ, G (ζ + I) = G ζ) (hp : p ∈ v.punctures) (ε : ℤˣ) :
    ∃ f : v.Domain → E, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f v.interior ∧
      (∀ᶠ z in 𝓝[≠] p, f z = G (endCoordinate v p ε z)) ∧ (∀ q ∈ v.punctures, f q = 0) ∧
        ∀ q ∈ v.punctures, q ≠ p → f =ᶠ[𝓝 q] 0 := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : SmoothBumpFunction 𝓘(ℝ, ℂ) p,
      tsupport χ ⊆ ((v.punctures.erase p : Finset v.Domain) : Set v.Domain)ᶜ := by
    have h := (v.punctures.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show p ∈ ((v.punctures.erase p : Finset v.Domain) : Set v.Domain)ᶜ by simp)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1 h
    exact ⟨f, hf⟩
  have hopen : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  refine ⟨fun z => if z ∈ v.punctures then 0 else χ z • G (endCoordinate v p ε z), fun z hz => ?_,
    ?_, fun q hq => if_pos hq, fun q hq hqp => ?_⟩
  · have h0 : ∀ᶠ y in 𝓝 z, (if y ∈ v.punctures then 0 else χ y • G (endCoordinate v p ε y)) =
        χ y • G (endCoordinate v p ε y) := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      exact if_neg hy
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ h0).contMDiffWithinAt
    by_cases h : z ∈ tsupport χ
    · exact χ.contMDiffAt.smul (contMDiffAt_comp_endCoordinate hG hper ε
        (χ.tsupport_subset_chartAt_source h) fun e => hz (e ▸ hp))
    · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · filter_upwards [eventually_mem_interior p, nhdsWithin_le_nhds χ.eventuallyEq_one] with z hz h1
    exact (if_neg hz).trans (by rw [h1, Pi.one_apply, one_smul])
  · have h1 : q ∉ tsupport χ := fun h => hχ h (by simpa using ⟨hq, hqp⟩)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
    rw [hy, Pi.zero_apply, zero_smul, ite_self, Pi.zero_apply]

/-- **Potentials with given limits.** -/
theorem exists_isSurfacePotential [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ∀ p ∈ v.punctures, Ends.IsSymmetricLoop (A p)) :
    ∃ T, IsSurfacePotential v σ l T A ∧ ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = A p (endCoordinate v p (σ p) z).im := by
  have hA' (p : v.punctures) := hA p p.2
  have h1 (p : v.punctures) : ContDiff ℝ ∞ fun ζ : ℂ =>
      exp (-(2 * Real.pi * l p * ζ.im * I)) • A p ζ.im :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).mul contDiff_const).neg.cexp.smul
      ((hA' p).contDiff.comp imCLM.contDiff)
  have h2 (p : v.punctures) (ζ : ℂ) : exp (-(2 * Real.pi * l p * (ζ + I).im * I)) • A p (ζ + I).im =
      exp (-(2 * Real.pi * l p * ζ.im * I)) • A p ζ.im := by
    have h3 : -(2 * Real.pi * l p * (ζ + I).im * I) =
        -(2 * Real.pi * l p * ζ.im * I) + (-l p : ℤ) * (2 * Real.pi * I) := by
      push_cast [add_im, I_im]
      ring
    rw [h3, exp_add, exp_int_mul_two_pi_mul_I, mul_one, add_im, I_im, (hA' p).periodic]
  choose f hf h3 _ h4 using fun p : v.punctures => exists_eventually_eq_end (h1 p) (h2 p) p.2 (σ p)
  have h5 (p : v.Domain) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • ∑ q, f q z = A p (endCoordinate v p (σ p) z).im := by
    have h6 : ∀ᶠ z in 𝓝 p, ∀ q : v.punctures, q ≠ ⟨p, hp⟩ → f q z = 0 :=
      eventually_all.2 fun q => by
        by_cases hq : q = ⟨p, hp⟩
        · exact .of_forall fun _ h => absurd hq h
        · exact (h4 q p hp fun h => hq (Subtype.ext h.symm)).mono fun z hz _ => hz
    filter_upwards [nhdsWithin_le_nhds h6, h3 ⟨p, hp⟩] with z h6 h7
    rw [Finset.sum_eq_single_of_mem ⟨p, hp⟩ (Finset.mem_univ _) fun q _ hq => h6 q hq, h7, endTurn,
      smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  refine ⟨fun z => ∑ q, f q z, ⟨contMDiffOn_finsetSum fun q _ => hf q, hA, fun p hp => ?_⟩, h5⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h5 p hp] with z hz
  rw [hz, sub_self]

end FarFloer.Taubes
