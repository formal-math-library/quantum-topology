/-
The maximum principle for functions with invariant norm, and the degree of their divisors.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Curve
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The degree of a function with invariant norm

A meromorphic vector function on the upper half-plane whose norm is invariant under a marking is a
section of a unitary flat bundle on the surface of the marking.  If its zeros were more than its
poles, some tensor power of it would have a multiple by a function on the surface without poles but
with a zero, against the maximum principle.

## Main definitions

* `LaszloTheta.tensorPower`: the tensor powers of a vector.

## Main results

* `LaszloTheta.eventually_eq_or_exists_frontier`: the maximum principle.
* `LaszloTheta.degree_nonpos`: there are at least as many poles as zeros.
-/

noncomputable section

open Set Filter Finsupp Function
open scoped InnerProductSpace Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops LowDimensionalTopology.TwistedHodge

namespace LaszloTheta

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A linear image of a meromorphic function is meromorphic. -/
theorem meromorphicAt_clm (L : E →L[ℂ] F) {f : ℂ → E} {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w => L (f w)) z := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, ((L.analyticAt _).comp hn).congr (Eventually.of_forall fun w => L.map_smul _ _)⟩
/-- A function of order at least `n` is the `n`-th power of the coordinate times an analytic one. -/
theorem le_meromorphicOrderAt_iff {f : ℂ → E} {z : ℂ} {n : ℤ} (hf : MeromorphicAt f z) :
    (n : WithTop ℤ) ≤ meromorphicOrderAt f z ↔
      ∃ u : ℂ → E, AnalyticAt ℂ u z ∧ ∀ᶠ w in 𝓝[≠] z, f w = (w - z) ^ n • u w := by
  have h1 : MeromorphicAt (fun w : ℂ => (w - z) ^ (-n)) z := by fun_prop
  have h2 : meromorphicOrderAt (fun w : ℂ => (w - z) ^ (-n)) z = (-n : ℤ) :=
    (meromorphicOrderAt_eq_int_iff h1).2 ⟨1, analyticAt_const, one_ne_zero, by simp⟩
  have h3 : 0 ≤ meromorphicOrderAt ((fun w : ℂ => (w - z) ^ (-n)) • f) z ↔
      (n : WithTop ℤ) ≤ meromorphicOrderAt f z := by
    rw [meromorphicOrderAt_smul h1 hf, h2]
    cases meromorphicOrderAt f z with
    | top => simp
    | coe k =>
      norm_cast
      omega
  rw [← h3, (h1.smul hf).meromorphicOrderAt_nonneg_iff]
  refine exists_congr fun u => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w - z ≠ 0 := sub_ne_zero.2 hw
  rw [Pi.smul_apply', zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero _ hw')]

end

variable {κ : Type*} [Fintype κ]

/-- The `m`-th tensor power of a vector. -/
def tensorPower (m : ℕ) (v : EuclideanSpace ℂ κ) : EuclideanSpace ℂ (Fin m → κ) :=
  WithLp.toLp 2 fun i => ∏ j, v (i j)

/-- The norm of a tensor power is the power of the norm. -/
theorem norm_tensorPower (m : ℕ) (v : EuclideanSpace ℂ κ) : ‖tensorPower m v‖ = ‖v‖ ^ m := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← pow_mul, mul_comm m, pow_mul,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_pow]
  simp [tensorPower, Finset.prod_pow]

/-- The inner product of two tensor powers. -/
theorem inner_tensorPower (m : ℕ) (u v : EuclideanSpace ℂ κ) :
    ⟪tensorPower m u, tensorPower m v⟫_ℂ = ⟪u, v⟫_ℂ ^ m := by
  simp only [PiLp.inner_apply, Fintype.sum_pow, tensorPower]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.prod_mul_distrib]

omit [Fintype κ] in
/-- The tensor power of a multiple. -/
theorem tensorPower_smul (m : ℕ) (a : ℂ) (v : EuclideanSpace ℂ κ) :
    tensorPower m (a • v) = a ^ m • tensorPower m v := by
  ext i
  simp [tensorPower, Finset.prod_mul_distrib]

/-- A tensor power of an analytic function is analytic. -/
theorem analyticAt_tensorPower (m : ℕ) {ω : ℂ → EuclideanSpace ℂ κ} {z : ℂ}
    (hω : AnalyticAt ℂ ω z) : AnalyticAt ℂ (fun w => tensorPower m (ω w)) z := by
  refine ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin m → κ => ℂ).symm.analyticAt _).comp
    (analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_prod fun j _ => ?_)
  exact ((EuclideanSpace.proj (i j) : EuclideanSpace ℂ κ →L[ℂ] ℂ).analyticAt _).comp hω

/-- The order of a tensor power. -/
theorem meromorphicAt_tensorPower (m : ℕ) {ω : ℂ → EuclideanSpace ℂ κ} {z : ℂ}
    (hω : MeromorphicAt ω z) {n : ℤ} (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt ω z) :
    MeromorphicAt (fun w => tensorPower m (ω w)) z ∧
      ((m * n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => tensorPower m (ω w)) z := by
  obtain ⟨u, hu, hωu⟩ := (le_meromorphicOrderAt_iff hω).1 hn
  have h1 : ∀ᶠ w in 𝓝[≠] z, tensorPower m (ω w) = (w - z) ^ (m * n : ℤ) • tensorPower m (u w) :=
    hωu.mono fun w hw => by rw [hw, tensorPower_smul, mul_comm, zpow_mul, zpow_natCast]
  have h2 := analyticAt_tensorPower m hu
  have h3 : MeromorphicAt (fun w : ℂ => (w - z) ^ (m * n : ℤ)) z := by fun_prop
  have h4 : MeromorphicAt (fun w => tensorPower m (ω w)) z :=
    (h3.fun_smul h2.meromorphicAt).congr (h1.mono fun w hw => hw.symm)
  exact ⟨h4, (le_meromorphicOrderAt_iff h4).2 ⟨_, h2, h1⟩⟩

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StrictConvexSpace ℝ E]

/-- **The maximum principle** for a meromorphic vector function on the half-plane with invariant
norm: if it has no pole over the complement of an open set `B` of the compact surface, then it is
constant or its norm there is at most one over the frontier of `B`. -/
theorem eventually_eq_or_exists_frontier [CompactSpace X] (hP : IsUniformisation h P) {T : ℂ → E}
    (hT : MeromorphicOn T upperHalfPlaneSet) (hinv : ∀ y (z : ℍ), ‖T (h y • z : ℍ)‖ = ‖T z‖)
    {B : Set X} (hB : IsOpen B) (hord : ∀ z : ℍ, P z ∉ B → 0 ≤ meromorphicOrderAt T z) {z₀ : ℍ}
    (hz₀ : P z₀ ∉ B) :
    (∃ a, ∀ z : ℍ, ∀ᶠ w in 𝓝[≠] (z : ℂ), T w = a) ∨ ∃ x ∈ frontier B, ∀ z : ℍ, P z = x →
      ‖toMeromorphicNFOn T upperHalfPlaneSet z₀‖ ≤ ‖toMeromorphicNFOn T upperHalfPlaneSet z‖ := by
  set S := toMeromorphicNFOn T upperHalfPlaneSet
  have hS : ∀ z : ℍ, S =ᶠ[𝓝[≠] (z : ℂ)] T := fun z =>
    hT.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos
  have han : ∀ z : ℍ, P z ∉ B → AnalyticAt ℂ S z := fun z hz => by
    rw [← (meromorphicNFOn_toMeromorphicNFOn T upperHalfPlaneSet
      z.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_congr (hS z)]
    exact hord z hz
  have hPinv : ∀ y (z : ℍ), P (h y • z : ℍ) = P z := fun y z => ((hP.eq_iff _ _).2 ⟨y, rfl⟩).symm
  have hSinv : ∀ y (z : ℍ), P z ∉ B → ‖S (h y • z : ℍ)‖ = ‖S z‖ := by
    intro y z hz
    have hm := (hasDerivAt_moebius (h y) z.im_pos).tendsto_nhdsNE
      (inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (h y) z.im_pos)))
    rw [moebius_coe] at hm
    have h1 := (han (h y • z) ((hPinv y z).symm ▸ hz)).continuousAt.norm.tendsto.comp
      (hm.mono_right nhdsWithin_le_nhds)
    refine tendsto_nhds_unique h1
      (((han z hz).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hS z, hm.eventually (hS (h y • z)),
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw hw' hwi
    rw [comp_apply, hw, hw', moebius_coe (h y) ⟨w, hwi⟩, hinv]
  obtain ⟨K, hK, hKi, hKc⟩ := hP.exists_isCompact
  have hK' : IsCompact (K ∩ P ⁻¹' Bᶜ) := hK.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun z hz => (hP.mdifferentiableAt ⟨z, hKi z hz⟩).continuousAt.continuousWithinAt)
      hK.isClosed hB.isClosed_compl) inter_subset_left
  obtain ⟨w₀, hw₀, hPw₀⟩ := hKc (P z₀)
  obtain ⟨z₁, ⟨hz₁K, hz₁B⟩, hmax⟩ := hK'.exists_isMaxOn ⟨w₀, hw₀, (hPw₀ ▸ hz₀ : P w₀ ∉ B)⟩
    (f := fun z => ‖S z‖) fun z hz =>
      (han ⟨z, hKi z hz.1⟩ hz.2).continuousAt.norm.continuousWithinAt
  have hmax' : ∀ z : ℍ, P z ∉ B → ‖S z‖ ≤ ‖S z₁‖ := fun z hz => by
    obtain ⟨w, hw, hPw⟩ := hKc (P z)
    obtain ⟨y, hy⟩ := (hP.eq_iff z ⟨w, hKi w hw⟩).1 hPw.symm
    rw [← hSinv y z hz, hy]
    exact hmax ⟨hw, (hPw ▸ hz : P w ∉ B)⟩
  by_cases hfr : P z₁ ∈ frontier B
  · refine Or.inr ⟨P z₁, hfr, fun z hz => (hmax' z₀ hz₀).trans (le_of_eq ?_)⟩
    obtain ⟨y, hy⟩ := (hP.eq_iff z ⟨z₁, hKi z₁ hz₁K⟩).1 hz
    rw [← hSinv y z (by rwa [hz]), hy]
  left
  have hnear : ∀ᶠ w in 𝓝 z₁, 0 < w.im ∧ P w ∉ B := by
    have h1 : P z₁ ∈ (closure B)ᶜ := fun hc => hfr ⟨hc, fun hi => hz₁B (interior_subset hi)⟩
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (hKi z₁ hz₁K),
      (hP.mdifferentiableAt ⟨z₁, hKi z₁ hz₁K⟩).continuousAt.eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds h1)] with w hw hw'
    exact ⟨hw, fun hb => hw' (subset_closure hb)⟩
  have hc := Complex.eventually_eq_of_isLocalMax_norm (f := S) (c := z₁)
    (hnear.mono fun w hw => (han ⟨w, hw.1⟩ hw.2).differentiableAt)
    (hnear.mono fun w hw => hmax' ⟨w, hw.1⟩ hw.2)
  refine ⟨S z₁, fun z => ?_⟩
  have hd : MeromorphicOn (fun w => T w - S z₁) upperHalfPlaneSet := fun w hw =>
    (hT w hw).sub (MeromorphicAt.const _ w)
  have h1 : meromorphicOrderAt (fun w => T w - S z₁) z₁ = ⊤ := meromorphicOrderAt_eq_top_iff.2 <| by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds, hS ⟨z₁, hKi z₁ hz₁K⟩] with w hw hw'
    rw [← hw', hw, sub_self]
  have h2 : meromorphicOrderAt (fun w => T w - S z₁) z = ⊤ := by
    by_contra hne
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (hKi z₁ hz₁K) hne h1
  exact (meromorphicOrderAt_eq_top_iff.1 h2).mono fun w hw => sub_eq_zero.1 hw


end

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}

/-- A section has tensor powers with prescribed further zeros and poles of large degree. -/
theorem exists_smul_tensorPower [ConnectedSpace X] (hP : IsUniformisation h P) {c : ℤ}
    (hX : StableMappingClass.Moduli.HasSharpSeries X c) {ω : ℂ → EuclideanSpace ℂ κ}
    (hω : MeromorphicOn ω upperHalfPlaneSet) (hinv : ∀ y (z : ℍ), ‖ω (h y • z : ℍ)‖ = ‖ω z‖)
    (h0 : ∀ z : ℍ, meromorphicOrderAt ω z ≠ ⊤) {D : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) ≤ meromorphicOrderAt ω z) (m : ℕ) {E : X →₀ ℤ}
    (hE : c ≤ E.degree) : ∃ f : X → ℂ,
      MeromorphicOn (fun z => f (P z) • tensorPower m (ω z)) upperHalfPlaneSet ∧
      (∀ y (z : ℍ), ‖f (P (h y • z : ℍ)) • tensorPower m (ω (h y • z : ℍ))‖ =
        ‖f (P z) • tensorPower m (ω z)‖) ∧
      ∀ z : ℍ, meromorphicOrderAt (fun z => f (P z) • tensorPower m (ω z)) z ≠ ⊤ ∧
        ((m * D (P z) - E (P z) : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt (fun z => f (P z) • tensorPower m (ω z)) z ∧
        (E (P z) ≤ 0 → AnalyticAt ℂ (fun z => f (P z)) z) := by
  obtain ⟨f', hf', hfE, hfx⟩ := hX (P UpperHalfPlane.I) E
    (by rwa [RiemannSurface.componentDegree_eq_degree])
  obtain ⟨f, hf, hfm, hfa, -⟩ := StableMappingClass.Moduli.exists_holomorphic_representative hf'
  have hm : MeromorphicOn (f ∘ P) upperHalfPlaneSet := fun z hz =>
    (hP.meromorphicAt_apply f ⟨z, hz⟩).1 (hfm _)
  have hle : ∀ z : ℍ, ((-E (P z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ P) z := fun z => by
    rw [← hP.order_apply, hf]
    exact hfE _
  have hne : ∀ z : ℍ, meromorphicOrderAt (f ∘ P) z ≠ ⊤ := fun z =>
    hm.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      UpperHalfPlane.I.im_pos z.im_pos (by
        rw [← hP.order_apply, hf, hfx]
        exact WithTop.coe_ne_top)
  have ht := fun z : ℍ => meromorphicAt_tensorPower m (hω z z.im_pos) (hD z)
  have hT : MeromorphicOn (fun z => f (P z) • tensorPower m (ω z)) upperHalfPlaneSet := fun z hz =>
    MeromorphicAt.fun_smul (hm z hz) (ht ⟨z, hz⟩).1
  refine ⟨f, hT, fun y z => ?_, fun z => ⟨?_, ?_, fun hz => ?_⟩⟩
  · rw [norm_smul, norm_smul, norm_tensorPower, norm_tensorPower, hinv,
      show P (h y • z : ℍ) = P z from ((hP.eq_iff _ _).2 ⟨y, rfl⟩).symm]
  · rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hT z z.im_pos)]
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm z z.im_pos)).1 (hne z),
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hω z z.im_pos)).1 (h0 z)] with w hw hw'
    refine smul_ne_zero hw (norm_ne_zero_iff.1 ?_)
    rw [norm_tensorPower]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hw')
  · refine le_trans (le_of_eq ?_) ((add_le_add (hle z) (ht z).2).trans
      (meromorphicOrderAt_smul (hm z z.im_pos) (ht z).1).ge)
    rw [← WithTop.coe_add]
    congr 1
    ring
  · refine (hm z z.im_pos).analyticAt (ContinuousAt.comp ?_ (hP.mdifferentiableAt z).continuousAt)
    refine (hfa _ (le_trans ?_ (hfE (P z)))).continuousAt
    exact WithTop.coe_le_coe.2 (neg_nonneg.2 hz)

/-- **The degree is not positive.** -/
theorem degree_nonpos [CompactSpace X] [ConnectedSpace X] (hP : IsUniformisation h P)
    {ω : ℂ → EuclideanSpace ℂ κ}
    (hω : MeromorphicOn ω upperHalfPlaneSet) (hinv : ∀ y (z : ℍ), ‖ω (h y • z : ℍ)‖ = ‖ω z‖)
    (h0 : ∀ z : ℍ, meromorphicOrderAt ω z ≠ ⊤) {D : X →₀ ℤ}
    (hD : ∀ z : ℍ, (D (P z) : WithTop ℤ) ≤ meromorphicOrderAt ω z) : D.degree ≤ 0 := by
  classical
  by_contra! hdeg
  obtain ⟨c, hX⟩ : ∃ c, StableMappingClass.Moduli.HasSharpSeries X c :=
    ⟨_, StableMappingClass.Moduli.hasSharpSeries⟩
  set z₀ := UpperHalfPlane.I
  set m := (c + 1).toNat
  have hE : c ≤ (m • D - single (P z₀) 1 : X →₀ ℤ).degree := by
    rw [map_sub, map_nsmul, degree_single, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * D.degree := mul_le_mul_of_nonneg_left hdeg (by positivity)
    have := Int.self_le_toNat (c + 1)
    omega
  obtain ⟨f, hT, hTinv, hTz⟩ := exists_smul_tensorPower hP hX hω hinv h0 hD m hE
  have hpos : ∀ z : ℍ, ((if P z₀ = P z then 1 else 0 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => f (P z) • tensorPower m (ω z)) z := fun z => by
    refine le_trans (le_of_eq ?_) (hTz z).2.1
    rw [Finsupp.sub_apply, Finsupp.smul_apply, single_apply]
    simp
  rcases eventually_eq_or_exists_frontier hP hT hTinv isOpen_empty (z₀ := z₀)
    (fun z _ => le_trans (WithTop.coe_le_coe.2 (by split_ifs <;> simp)) (hpos z))
    (notMem_empty _) with ⟨a, ha⟩ | ⟨x, hx, -⟩
  · have h1 := hpos z₀
    rw [if_pos rfl] at h1
    have h2 := tendsto_zero_of_meromorphicOrderAt_pos (lt_of_lt_of_le (by simp) h1)
    have h3 : a = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((ha z₀).mono fun w hw => hw.symm)) h2
    exact (hTz z₀).1 (meromorphicOrderAt_eq_top_iff.2 (h3 ▸ ha z₀))
  · simp at hx

end LaszloTheta
