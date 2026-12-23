/-
Smooth isotopy extension for a family of tubes.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Smooth isotopy extension for families of tubes

A *system of tubes* in a finite-dimensional real normed space `E` is a finite family of smooth
maps `K i : ℝ × F → E`, `2π`-periodic in the first variable, which on the open tubes `‖x‖ < ε`
are injective modulo the period, pairwise disjoint and have invertible derivative.  This file
proves the isotopy extension theorem for a smooth family `K u` of such systems: the closed
tubes `‖x‖ ≤ r`, `r < ε`, are carried along by a smooth family of diffeomorphisms of the
ambient space, which are the identity outside a given open set containing these closed tubes
at all times.

As for curves (`Knot.exists_diffeomorph_family_of_curveFamily`), no differential equation is
used.  Near a time `u₀` the displacement `K u - K u₀` is a smooth function on the open set
swept by the open tubes of time `u₀` (inverse function theorem); cut off near the closed tubes
it gives a small perturbation of the identity, hence a diffeomorphism.

## Main results

* `Knot.exists_diffeomorph_family_near_of_tubeFamily`: isotopy extension locally in time.
* `Knot.exists_diffeomorph_family_of_tubeFamily`: isotopy extension between the times `0` and
  `1` for a family which consists of systems of tubes for the times in `[0, 1]`.
-/

open Set Function Topology
open scoped ContDiff Manifold NNReal

namespace Knot

variable {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Isotopy extension for tubes, locally in time.**  Let `K u i : ℝ × F → E` be jointly
smooth in `(u, t, x)` and `2π`-periodic in `t`.  Suppose that at the time `u₀` the open tubes
`‖x‖ < ε` are injective modulo the period, pairwise disjoint and have invertible derivative,
and that the closed tubes `‖x‖ ≤ r`, `r < ε`, lie in the open set `W`.  Then `u₀` has a
neighbourhood such that for `a`, `b` in it the closed tubes of time `a` are carried to those
of time `b` by a smooth family of diffeomorphisms `ψ s` of the ambient space starting at the
identity, all equal to the identity outside `W`. -/
theorem exists_diffeomorph_family_near_of_tubeFamily {K : ℝ → ι → ℝ × F → E}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × F => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x))
    {ε r : ℝ} (hrε : r < ε) (u₀ : ℝ)
    (hinj : ∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε → K u₀ i (s, x) = K u₀ j (t, y) →
      i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hinv : ∀ i t x, ‖x‖ < ε →
      ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u₀ i) (t, x))
    {W : Set E} (hW : IsOpen W) (hKW : ∀ i t x, ‖x‖ ≤ r → K u₀ i (t, x) ∈ W) :
    ∃ δ > 0, ∀ a b, |a - u₀| < δ → |b - u₀| < δ →
      ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
        (∀ i t x, ‖x‖ ≤ r → ψ 1 (K a i (t, x)) = K b i (t, x)) ∧
        ∀ s, ∀ p ∉ W, ψ s p = p := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- periodicity for integer multiples of the period
  have hperZ : ∀ u i (k : ℤ) t x, K u i (t + k * (2 * Real.pi), x) = K u i (t, x) := by
    intro u i k t x
    have hp : Periodic (fun t => K u i (t, x)) (2 * Real.pi) := fun t => hper u i t x
    exact hp.int_mul k t
  have hK₀ : ∀ i, ContDiff ℝ ∞ (K u₀ i) := fun i =>
    (hK i).comp (contDiff_const.prodMk contDiff_id)
  -- a point of the open tubes of time `u₀` determines the corresponding point of time `u`
  have hwd : ∀ u i j s t x y, ‖x‖ < ε → ‖y‖ < ε → K u₀ i (s, x) = K u₀ j (t, y) →
      K u i (s, x) = K u j (t, y) := by
    intro u i j s t x y hx hy h
    obtain ⟨rfl, rfl, k, hk⟩ := hinj i j s t x y hx hy h
    have hs : s = t + k * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
        (le_sub_iff_add_le'.1 hk.ge)
    rw [hs, hperZ]
  -- the map carrying the tubes of time `u₀` to those of time `u`
  let G : ℝ × E → E := fun z =>
    if h : ∃ q : ι × ℝ × F, ‖q.2.2‖ < ε ∧ K u₀ q.1 q.2 = z.2 then
      K z.1 (Classical.choose h).1 (Classical.choose h).2 else 0
  have hG : ∀ u i t x, ‖x‖ < ε → G (u, K u₀ i (t, x)) = K u i (t, x) := by
    intro u i t x hx
    have h : ∃ q : ι × ℝ × F, ‖q.2.2‖ < ε ∧ K u₀ q.1 q.2 = K u₀ i (t, x) :=
      ⟨(i, t, x), hx, rfl⟩
    have hspec := Classical.choose_spec h
    simp only [G, dif_pos h]
    exact hwd u (Classical.choose h).1 i (Classical.choose h).2.1 t (Classical.choose h).2.2 x
      hspec.1 hx hspec.2
  -- the open set swept by the open tubes of time `u₀`, and smooth local inverses on it
  let U₀ : Set E := {p | ∃ q : ι × ℝ × F, ‖q.2.2‖ < ε ∧ K u₀ q.1 q.2 = p}
  have hloc : ∀ p₀ ∈ U₀, ∃ N : Set E, IsOpen N ∧ p₀ ∈ N ∧ N ⊆ U₀ ∧ ∃ (i₀ : ι) (g : E → ℝ × F),
      ContDiffAt ℝ ∞ g p₀ ∧ ∀ p ∈ N, ‖(g p).2‖ < ε ∧ K u₀ i₀ (g p) = p := by
    rintro p₀ ⟨⟨i₀, t₀, x₀⟩, hx₀, rfl⟩
    obtain ⟨e, he⟩ := hinv i₀ t₀ x₀ hx₀
    have hf : ContDiffAt ℝ ∞ (K u₀ i₀) (t₀, x₀) := (hK₀ i₀).contDiffAt
    have hf' : HasFDerivAt (K u₀ i₀) (e : ℝ × F →L[ℝ] E) (t₀, x₀) := by
      rw [he]
      exact ((hK₀ i₀).differentiable (by simp) _).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let Φ : OpenPartialHomeomorph (ℝ × F) E := hf.toOpenPartialHomeomorph (K u₀ i₀) hf' hn
    have hΦ : ∀ q, Φ q = K u₀ i₀ q := fun q => rfl
    let S : Set (ℝ × F) := Φ.source ∩ {q | ‖q.2‖ < ε}
    have hS : IsOpen S :=
      Φ.open_source.inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    refine ⟨Φ '' S, Φ.isOpen_image_of_subset_source hS inter_subset_left,
      ⟨(t₀, x₀), ⟨hf.mem_toOpenPartialHomeomorph_source hf' hn, hx₀⟩, rfl⟩, ?_, i₀, Φ.symm,
      hf.to_localInverse hf' hn, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(i₀, q), hq.2, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [Φ.left_inv hq.1]
      exact ⟨hq.2, rfl⟩
  have hU₀ : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨N, hN, hpN, hNU, -⟩ := hloc p hp
    exact Filter.mem_of_superset (hN.mem_nhds hpN) hNU
  have hGsm : ∀ u, ∀ p ∈ U₀, ContDiffAt ℝ ∞ G (u, p) := by
    intro u p hp
    obtain ⟨N, hN, hpN, -, i₀, g, hg, hgN⟩ := hloc p hp
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × E => K z.1 i₀ (g z.2)) (u, p) := by
      have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × E => (z.1, g z.2)) (u, p) :=
        contDiffAt_fst.prodMk (hg.comp (u, p) contDiffAt_snd)
      exact (hK i₀).contDiffAt.comp (u, p) h2
    refine h1.congr_of_eventuallyEq ?_
    have hmem : (univ : Set ℝ) ×ˢ N ∈ 𝓝 (u, p) :=
      prod_mem_nhds Filter.univ_mem (hN.mem_nhds hpN)
    filter_upwards [hmem] with z hz
    obtain ⟨h3, h4⟩ := hgN z.2 hz.2
    have h5 := hG z.1 i₀ (g z.2).1 (g z.2).2 h3
    simp only [Prod.mk.eta] at h5
    rw [h4] at h5
    exact h5
  -- the compact set of the closed tubes of time `u₀`
  let C₀ : Set E := ⋃ i, K u₀ i '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 r)
  have hC₀ : IsCompact C₀ := isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_closedBall 0 r)).image (hK₀ i).continuous
  have hC₀mem : ∀ i t x, ‖x‖ ≤ r → K u₀ i (t, x) ∈ C₀ := by
    intro i t x hx
    have hmod := toIcoMod_mem_Ico h2pi 0 t
    refine mem_iUnion.2 ⟨i, (toIcoMod h2pi 0 t, x), ⟨⟨hmod.1, ?_⟩, by simpa using hx⟩, ?_⟩
    · exact sub_nonpos.1 (sub_le_iff_le_add.2 hmod.2.le)
    · have h1 : toIcoMod h2pi 0 t = t + ((-toIcoDiv h2pi 0 t : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
        push_cast
        ring
      rw [h1, hperZ]
  have hC₀sub : C₀ ⊆ U₀ ∩ W := by
    intro p hp
    obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    obtain ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩ := hp
    have hx' : ‖x‖ ≤ r := by simpa using hx
    exact ⟨⟨(i, t, x), lt_of_le_of_lt hx' hrε, rfl⟩, hKW i t x hx'⟩
  -- a cut-off function equal to one on the closed tubes, with compact support in `U₀ ∩ W`
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC₀ (hU₀.inter hW) hC₀sub
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (s := (interior L)ᶜ) (t := C₀) isOpen_interior.isClosed_compl hC₀.isClosed
    (disjoint_left.2 fun p hp hp' => hp (hCL hp'))
  have hχsm : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hχL : ∀ p, p ∉ L → χ p = 0 := fun p hp => by
    simpa using hχ0 (show p ∈ (interior L)ᶜ from fun h => hp (interior_subset h))
  -- the displacement from time `u₀` to time `u`, cut off
  let H : ℝ × E → E := fun z => χ z.2 • (G z - z.2)
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨u, p⟩
    by_cases hp : p ∈ U₀
    · exact ((hχsm.comp contDiff_snd).contDiffAt).smul ((hGsm u p hp).sub contDiffAt_snd)
    · have hpL : p ∉ L := fun h => hp (hLU h).1
      have hev : H =ᶠ[𝓝 (u, p)] fun _ => (0 : E) := by
        have hmem : (univ : Set ℝ) ×ˢ Lᶜ ∈ 𝓝 (u, p) :=
          prod_mem_nhds Filter.univ_mem (hL.isClosed.isOpen_compl.mem_nhds hpL)
        filter_upwards [hmem] with z hz
        simp only [H, hχL z.2 hz.2, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hH0 : ∀ p, H (u₀, p) = 0 := by
    intro p
    by_cases hp : p ∈ U₀
    · obtain ⟨⟨i, t, x⟩, hx, rfl⟩ := hp
      have h1 := hG u₀ i t x hx
      simp only [H]
      rw [h1, sub_self, smul_zero]
    · simp only [H, hχL p fun h => hp (hLU h).1, zero_smul]
  have hHL : ∀ u p, p ∉ L → H (u, p) = 0 := fun u p hp => by
    simp only [H, hχL p hp, zero_smul]
  have hHK : ∀ u i t x, ‖x‖ ≤ r → H (u, K u₀ i (t, x)) = K u i (t, x) - K u₀ i (t, x) := by
    intro u i t x hx
    have h1 : χ (K u₀ i (t, x)) = 1 := by simpa using hχ1 (hC₀mem i t x hx)
    have h2 := hG u i t x (lt_of_le_of_lt hx hrε)
    simp only [H, h1, one_smul]
    rw [h2]
  obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH hL hHL hH0
    (c := 1 / 2) (by norm_num)
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hsm : ∀ u, ContDiff ℝ ∞ fun x => H (u, x) := fun u =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  -- a smooth time change with values between `a` and `b`
  let τ : ℝ → ℝ := fun s => a + (b - a) * Real.smoothTransition s
  have hτ : ∀ s, |τ s - u₀| < δ := by
    intro s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rw [abs_lt] at ha hb ⊢
    simp only [τ]
    rcases le_total a b with hab | hab
    · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
      have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
      constructor <;> nlinarith
    · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
      have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
      constructor <;> nlinarith
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  -- the diffeomorphism `p ↦ p + H (u, p)` carries the closed tubes of time `u₀` to time `u`
  let φ : ∀ u, |u - u₀| < δ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun u hu =>
    SmoothPerturbation.diffeomorph (fun x => H (u, x)) (hLip u hu) hc (hsm u)
  have hφ : ∀ u hu x, φ u hu x = x + H (u, x) := fun u hu x => rfl
  have hφsymm : ∀ x, x ∉ L → (φ a ha).symm x = x := by
    intro x hx
    have h1 : φ a ha x = x := by rw [hφ a ha, hHL a x hx, add_zero]
    nth_rewrite 1 [← h1]
    exact (φ a ha).symm_apply_apply x
  have hφK : ∀ i t x, ‖x‖ ≤ r → (φ a ha).symm (K a i (t, x)) = K u₀ i (t, x) := by
    intro i t x hx
    have h1 : φ a ha (K u₀ i (t, x)) = K a i (t, x) := by
      rw [hφ a ha, hHK a i t x hx]
      abel
    rw [← h1]
    exact (φ a ha).symm_apply_apply _
  refine ⟨fun s => (φ a ha).symm.trans (φ (τ s) (hτ s)), ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ (φ a ha).symm := contMDiff_iff_contDiff.mp (φ a ha).symm.contMDiff
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E => (τ p.1, (φ a ha).symm p.2) :=
      (hτsm.comp contDiff_fst).prodMk (h1.comp contDiff_snd)
    change ContDiff ℝ ∞ fun p : ℝ × E => (φ a ha).symm p.2 + H (τ p.1, (φ a ha).symm p.2)
    exact (h1.comp contDiff_snd).add (hH.comp h2)
  · ext x
    have hτ0 : τ 0 = a := by simp [τ, Real.smoothTransition.zero]
    change (φ a ha).symm x + H (τ 0, (φ a ha).symm x) = x
    rw [hτ0, ← hφ a ha]
    exact (φ a ha).apply_symm_apply x
  · intro i t x hx
    have hτ1 : τ 1 = b := by simp [τ, Real.smoothTransition.one]
    change (φ a ha).symm (K a i (t, x)) + H (τ 1, (φ a ha).symm (K a i (t, x))) = K b i (t, x)
    rw [hφK i t x hx, hτ1, hHK b i t x hx]
    abel
  · intro s p hp
    have hpL : p ∉ L := fun h => hp (hLU h).2
    change (φ a ha).symm p + H (τ s, (φ a ha).symm p) = p
    rw [hφsymm p hpL, hHL _ p hpL, add_zero]

/-- **Isotopy extension for a family of tubes.**  Let `K u i : ℝ × F → E` be jointly smooth in
`(u, t, x)` and `2π`-periodic in `t`, with `E` and `F` finite-dimensional.  Suppose that for
every time `u` in `[0, 1]` the open tubes `‖x‖ < ε` are injective modulo the period, pairwise
disjoint and have invertible derivative, and that the closed tubes `‖x‖ ≤ r`, `0 < r < ε`,
lie in the open set `W`.  Then there is a family of diffeomorphisms `ψ s` of `E`, smooth in
`(s, p)`, with `ψ 0` the identity, `ψ 1 (K 0 i (t, x)) = K 1 i (t, x)` for `‖x‖ ≤ r`, and
`ψ s` the identity outside `W` for every `s`. -/
theorem exists_diffeomorph_family_of_tubeFamily {K : ℝ → ι → ℝ × F → E}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × F => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x))
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε → K u i (s, x) = K u j (t, y) →
      i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ < ε →
      ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ (K u i) (t, x))
    {W : Set E} (hW : IsOpen W)
    (hKW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ ≤ r → K u i (t, x) ∈ W) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (∀ i t x, ‖x‖ ≤ r → ψ 1 (K 0 i (t, x)) = K 1 i (t, x)) ∧
      ∀ s, ∀ p ∉ W, ψ s p = p := by
  -- the positivity of `r` plays no role
  have _ := hr
  -- run through the family by a smooth function with values in `[0, 1]`
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let K' : ℝ → ι → ℝ × F → E := fun u => K (Real.smoothTransition u)
  have hK' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × F => K' p.1 i p.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × F => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hK i).comp h
  have hper' : ∀ u i t x, K' u i (t + 2 * Real.pi, x) = K' u i (t, x) := fun u => hper _
  -- the relation between two times asserted by the statement is reflexive and transitive
  let Rel : ℝ → ℝ → Prop := fun a b =>
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (∀ i t x, ‖x‖ ≤ r → ψ 1 (K' a i (t, x)) = K' b i (t, x)) ∧
      ∀ s, ∀ p ∉ W, ψ s p = p
  have hrefl : ∀ a, Rel a a := fun a =>
    ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, E) E ∞, contDiff_snd, rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  have htrans : ∀ a b c, Rel a b → Rel b c → Rel a c := by
    rintro a b c ⟨ψ, hψ, hψ0, hψ1, hψW⟩ ⟨ψ', hψ', hψ'0, hψ'1, hψ'W⟩
    refine ⟨fun s => (ψ s).trans (ψ' s), ?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ ∞ fun p : ℝ × E => ψ' p.1 (ψ p.1 p.2)
      exact hψ'.comp (contDiff_fst.prodMk hψ)
    · change (ψ 0).trans (ψ' 0) = _
      rw [hψ0, hψ'0, Diffeomorph.trans_refl]
    · intro i t x hx
      change ψ' 1 (ψ 1 (K' a i (t, x))) = K' c i (t, x)
      rw [hψ1 i t x hx, hψ'1 i t x hx]
    · intro s p hp
      change ψ' s (ψ s p) = p
      rw [hψW s p hp, hψ'W s p hp]
  have hnear : ∀ u₀ : ℝ, ∃ δ > 0, ∀ a b, |a - u₀| < δ → |b - u₀| < δ → Rel a b := fun u₀ =>
    exists_diffeomorph_family_near_of_tubeFamily hK' hper' hrε u₀ (hinj _ (hφ u₀))
      (hinv _ (hφ u₀)) hW (hKW _ (hφ u₀))
  -- the set of times reachable from `0` is open and closed
  have hclopen : IsClopen {b | Rel 0 b} := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := hnear b
      obtain ⟨c, hc, hcb⟩ := Metric.mem_closure_iff.mp hb δ hδ
      refine htrans 0 c b hc (hloc c b ?_ (by simpa using hδ))
      rw [← Real.dist_eq, dist_comm]
      exact hcb
    · rw [Metric.isOpen_iff]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := hnear b
      refine ⟨δ, hδ, fun c hc => htrans 0 b c hb (hloc b c (by simpa using hδ) ?_)⟩
      rw [← Real.dist_eq]
      exact hc
  have huniv : {b | Rel 0 b} = univ := hclopen.eq_univ ⟨0, hrefl 0⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, hψW⟩ := Set.eq_univ_iff_forall.mp huniv 1
  refine ⟨ψ, hψ, hψ0, fun i t x hx => ?_, hψW⟩
  have h := hψ1 i t x hx
  simp only [K', Real.smoothTransition.zero, Real.smoothTransition.one] at h
  exact h

end Knot
