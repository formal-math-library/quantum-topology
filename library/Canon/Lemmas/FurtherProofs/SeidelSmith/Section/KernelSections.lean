/-
The kernel of the linearised operator along a holomorphic strip in a core.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedSubmanifold

/-!
# The kernel along a core

The solutions of the linearised equation along a holomorphic strip in the core of two subsets are
tangent to the core, and solve the linearised equation there.  So they are no more than in the core.

## Main results

* `SeidelSmith.IsCoreFor.exists_kernel_section`: the solutions.
* `SeidelSmith.IsCoreFor.not_linearIndependent`: their number.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open EmbeddedKahler (IsCutOutWithIndex)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- A framing without added unknowns and with `n` equations bounds the number of independent
elements of the kernel. -/
theorem not_linearIndependent_of_isFraming {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (h0 : (0 : T) ∈ T0) {b : Border U T} (hm : b.m = 0)
    {n : ℕ} (hn : b.n = n) (hb : b.IsFraming D U0 T0 Q0) {ξ : Fin (n + 1) → U}
    (hξ : ∀ i, ξ i ∈ U0 ∧ D (ξ i) = 0) : ¬ LinearIndependent ℝ ξ := by
  obtain ⟨m, n', ψ, Q, A⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n' = n := hn
  obtain ⟨-, -, hadd, hsmul, huniq⟩ := hb
  intro hli
  let K : Submodule ℝ U0 := LinearMap.ker (hD.mk' _)
  let L : K →ₗ[ℝ] Fin n' → ℝ :=
    { toFun := fun u => Q u.1.1
      map_add' := fun u w => hadd _ u.1.2 _ w.1.2
      map_smul' := fun c u => hsmul c _ u.1.2 }
  have hK : ∀ u : K, D u.1.1 = 0 := fun u => u.2
  have hL : Function.Injective L := fun u w huw => by
    have h1 : ∀ u : K, Border.extend D ψ Q A (u.1.1, 0) = (0, L u) := fun u =>
      Prod.ext (by simp [Border.extend, hK]) ((add_eq_left.2 (A.mulVec_zero)))
    have h2 := (huniq 0 h0 (L u)).unique (y₁ := (u.1.1, 0)) (y₂ := (w.1.1, 0)) ⟨u.1.2, h1 u⟩
      ⟨w.1.2, huw ▸ h1 w⟩
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst h2))
  let η : Fin (n' + 1) → K := fun i => ⟨⟨ξ i, (hξ i).1⟩, (hξ i).2⟩
  have hη : LinearIndependent ℝ η := by
    refine LinearIndependent.of_comp (U0.subtype.comp K.subtype) ?_
    exact hli
  have h1 := (hη.map' L (LinearMap.ker_eq_bot.2 hL)).fintype_card_le_finrank
  simp at h1

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}
  {r : StripRep d X} {r' : StripRep m Z} {x y : Z} {φ : WhitneyClass Tα Tβ (j x) (j y)}
  {φ' : WhitneyClass (j ⁻¹' Tα) (j ⁻¹' Tβ) x y} {v : C(closedBall (0 : ℂ) 1, Z)}

namespace IsCoreFor

variable (h : IsCoreFor J' J j π a V Tα Tβ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J') (hv : IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' v)
  (hvV : ∀ z, j (v z) ∈ V) (hx : j x ∈ V) (hy : j y ∈ V) (hr : r.IsOver φ)
  (hm : ∀ q ∈ strip, r.map q = diskExtension (j.comp v) (stripPoint q)) (hl : r.IsLinearization J)

include h hJ hJ' hv hvV hx hy hr hm hl

/-- **Solutions along a core.**  The solutions of the linearised equation along a holomorphic strip
in the core are the images of solutions in the core. -/
theorem exists_kernel_section (hr' : r'.IsOver φ')
    (hm' : ∀ q ∈ strip, r'.map q = diskExtension v (stripPoint q)) (hl' : r'.IsLinearization J')
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) (hk : r.operator J ξ = 0) :
    ∃ ξ' ∈ stripSections m, r'.operator J' ξ' = 0 ∧ ∀ q ∈ strip,
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map q) (r'.frame q (ξ' q)) : Fin d → ℂ) =
        r.frame q (ξ q) := by
  have hj : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j := h.isSmoothEmbedding.contMDiff
  have hu := (isHolomorphicDisk_comp_iff h.isSmoothEmbedding h.intertwinesPaths).2 hv
  have hπj := h.apply_section
  have hmj : ∀ q ∈ strip, r.map q = j (r'.map q) := fun q hq => by
    rw [hm q hq, hm' q hq]
    exact MaslovTransport.diskExtension_comp _ _ _
  have hrV : ∀ q ∈ strip, j (r'.map q) ∈ V := fun q hq => by
    rw [hm' q hq, diskExtension]
    split_ifs <;> exact hvV _
  have hmr : ∀ q ∈ strip, r'.map q = π (r.map q) := fun q hq => by
    rw [hmj q hq, hπj _ (hrV q hq)]
  set ξ' := carrySection π r r' ξ
  have hs : ξ' ∈ stripSections m := carrySection_mem_stripSections hr hr' h.isOpen
    h.contMDiffOn (fun q hq => hmj q hq ▸ hrV q hq) hx hy (hπj x hx) (hπj y hy) hmr h.subset_fst
    h.subset_snd h.mapsTo_fst h.mapsTo_snd hξ
  have hξξ' : ∀ q ∈ strip,
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map q) (r'.frame q (ξ' q)) : Fin d → ℂ) =
        r.frame q (ξ q) := fun q hq => by
    obtain ⟨w, hw⟩ := exists_mfderiv_eq_frame (K := {ζ | j ζ ∈ V}) h.exists_isNormalMap
      (hj.mdifferentiable (by simp)) h.im_fst h.im_snd hJ hu hr hm hl hx hy
      (fun q hq => ⟨hrV q hq, hmj q hq⟩) hξ hk hq
    have h1 : r'.frame q (ξ' q) = w := by
      have h2 := ContinuousLinearMap.ext_iff.1 (hr'.2.1 q hq).1 (mfderiv 𝓘(ℝ, Fin d → ℂ)
        𝓘(ℝ, Fin m → ℂ) π (r.map q) (r.frame q (ξ q)) : Fin m → ℂ)
      refine h2.trans ?_
      rw [← hw, hmj q hq]
      exact h.mfderiv_mfderiv (hrV q hq) w
    rw [h1]
    exact hw
  refine ⟨ξ', hs, ?_, hξξ'⟩
  · have h0 : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), r'.operator J' ξ' q = 0 := fun q hq => by
      have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, trivial⟩
      have h1 := mfderiv_frame_operator hj h.intertwinesPaths hJ hJ' hu hv hr hr' hm hm' hl hl' hmj
        hξ hs hξξ' hq
      rw [hk, Pi.zero_apply, map_zero] at h1
      have h2 := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j (r'.map q))) h1
      have h3 := (h.mfderiv_mfderiv (hrV q hqs) _).symm.trans (h2.trans (map_zero _))
      have h4 := ContinuousLinearMap.ext_iff.1 (hr'.2.1 q hqs).2 (r'.operator J' ξ' q)
      exact h4.symm.trans ((congrArg (r'.coframe q) h3).trans (map_zero _))
    have hc := continuousOn_operator hr' hJ' hs.1.2.1
    funext q
    by_cases hq : q ∈ strip
    · have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = strip := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
        rfl
      exact EqOn.of_subset_closure (g := fun _ => 0) h0 hc continuousOn_const
        (prod_mono_left Ioo_subset_Icc_self) hcl.ge hq
    · simp [StripRep.operator, hq]

/-- **The number of solutions along a core** is at most that in the core. -/
theorem not_linearIndependent {n : ℕ} (hcut : IsCutOutWithIndex J' φ' v n)
    {ξ : Fin (n + 1) → ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ i, ξ i ∈ stripSections d ∧ r.operator J (ξ i) = 0) : ¬ LinearIndependent ℝ ξ := by
  obtain ⟨r', b, hr', hm', hl', hbm, hbn, hb⟩ := hcut
  intro hli
  choose ξ' hξ' hk' hξξ' using fun i =>
    h.exists_kernel_section hJ hJ' hv hvV hx hy hr hm hl hr' hm' hl' (hξ i).1 (hξ i).2
  refine not_linearIndependent_of_isFraming (U0 := sectionSubmodule m)
    (isLinearMap_operator r' J') (targetSubmodule m).zero_mem hbm hbn hb
    (fun i => ⟨hξ' i, hk' i⟩) ?_
  rw [Fintype.linearIndependent_iff] at hli ⊢
  refine fun g hg => hli g (funext fun q => ?_)
  by_cases hq : q ∈ strip
  · let A : (Fin m → ℂ) →L[ℝ] Fin d → ℂ :=
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j (r'.map q)).comp (r'.frame q)
    have h1 : r.frame q ((∑ i, g i • ξ i) q) = 0 := by
      have h2 : A ((∑ i, g i • ξ' i) q) = 0 := by rw [hg, Pi.zero_apply, map_zero]
      rw [Finset.sum_apply, map_sum] at h2 ⊢
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, ← hξξ' i q hq]
      rfl
    have h2 := ContinuousLinearMap.ext_iff.1 (hr.2.1 q hq).2 ((∑ i, g i • ξ i) q)
    exact h2.symm.trans ((congrArg (r.coframe q) h1).trans (map_zero _))
  · simp [Finset.sum_apply, (hξ _).1.1.1 q hq]

end IsCoreFor

end SeidelSmith
