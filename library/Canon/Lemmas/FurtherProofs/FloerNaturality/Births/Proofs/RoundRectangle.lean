/-
The closed curve round a rectangle whose upper side runs through the handle dies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundDuals

/-!
# Rectangles at a dual circle

Two dual circles in round position are the halves of the core of a band of the capped surface. The
closed curve that runs along the lower boundary of the band between the feet and back through the
handle is homotopic to the first dual circle. So it dies in every body in which this circle bounds.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.IsRound.mem_of_rectangle`: the curve dies.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The transport of a path in the image of a convex set depends only on its ends. -/
theorem _root_.PathTransport.exists_potential_convex {X : Type} [TopologicalSpace X] {G : Type*}
    [Group G] (τ : PathTransport X G) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {f : ℝ × ℝ → X}
    (hf : ContinuousOn f C) : ∃ u : ℝ × ℝ → G, ∀ {x y : X} (γ : Path x y) {a b : ℝ × ℝ}
      (c : I → ℝ × ℝ), Continuous c → c 0 = a → c 1 = b → (∀ t, c t ∈ C ∧ γ t = f (c t)) →
        τ.toFun γ = (u a)⁻¹ * u b := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, fun γ _ _ c _ _ _ h => (h 0).1.elim⟩
  have := hC.contractibleSpace hne
  set F : C(C, X) := ⟨C.domRestrict f, hf.domRestrict⟩
  obtain ⟨z₀⟩ : Nonempty C := hne.to_subtype
  refine ⟨fun z => if hz : z ∈ C then
    (τ.comap F).toFun (PathConnectedSpace.somePath z₀ ⟨z, hz⟩) else 1, ?_⟩
  rintro x y γ - - c hc rfl rfl h
  have hcC := fun t => (h t).1
  let p : Path (⟨c 0, hcC 0⟩ : C) ⟨c 1, hcC 1⟩ := ⟨⟨fun t => ⟨c t, hcC t⟩, by fun_prop⟩, rfl, rfl⟩
  have h1 : (τ.comap F).toFun p = τ.toFun γ := τ.toFun_congr _ _ fun t => (h t).2.symm
  beta_reduce
  rw [← h1, eq_inv_mul_iff_mul_eq, dif_pos (hcC 0), dif_pos (hcC 1), ← PathTransport.map_trans]
  exact PathTransport.map_homotopic _ (SimplyConnectedSpace.paths_homotopic _ _)

/-- The values at the corners of a hexagon. -/
private theorem mul_inv_eq_of_hexagon {G : Type*} [Group G] {A A' P P' E E' b b' e e' : G}
    (h : b⁻¹ * e = A⁻¹ * E) (h' : b'⁻¹ * e' = A'⁻¹ * E') (hE : E⁻¹ * E' * (e'⁻¹ * e) = 1) :
    P⁻¹ * A * (b⁻¹ * b') * (A'⁻¹ * P') = P⁻¹ * P' := by
  have h1 : b = e * E⁻¹ * A := by rw [← inv_inj, ← mul_left_inj e, h]; group
  have h2 : b' = e' * E'⁻¹ * A' := by rw [← inv_inj, ← mul_left_inj e', h']; group
  have h3 : e = e' * E'⁻¹ * E := by
    rw [← mul_right_inj (E⁻¹ * E' * e'⁻¹), mul_assoc _ _ e, hE]
    group
  rw [h1, h2, h3]
  group

variable {F : BasedSurface}

namespace Cut.Dual.IsRound

variable {L : Cut F} {a a' : L.Dual} {B : ℝ × ℝ → L.base} (h : a.IsRound a' B)
include h

/-- The feet are the only points of the band that are centres of the caps. -/
theorem exists_eq_half {z : ℝ × ℝ} (hz : B z ∈ L.cap.centres) : z.2 = 0 ∧ ∃ m : ℤ, z.1 = m / 2 := by
  have h1 : L.cap.disc₁ 0 = B (0, 0) := by simpa using h.disc₁.self_of_nhds
  have h2 : L.cap.disc₂ 0 = B (1 / 2, 0) := by simpa using h.disc₂.self_of_nhds
  rcases hz with hz | hz
  · obtain ⟨h3, m, h4⟩ := h.isAnnularBand.injective_mod _ _ (h1.symm.trans hz.symm)
    exact ⟨h3.symm, 2 * m, by rw [h4]; push_cast; ring⟩
  · obtain ⟨h3, m, h4⟩ := h.isAnnularBand.injective_mod _ _ (h2.symm.trans hz.symm)
    exact ⟨h3.symm, 2 * m + 1, by rw [h4]; push_cast; ring⟩

/-- There is no foot strictly between the two. -/
theorem notMem_centres {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) (1 / 2)) : B z ∉ L.cap.centres := by
  intro hc
  obtain ⟨-, m, hm⟩ := h.exists_eq_half hc
  rw [hm] at hz
  have h3 : (0 : ℝ) < m := by linarith [hz.1]
  have h4 : (m : ℝ) < 1 := by linarith [hz.2]
  norm_cast at h3 h4
  omega

/-- Near the feet the strip of the cut is the band in polar coordinates. -/
theorem exists_polar : ∃ δ > 0, δ ≤ 1 / 8 ∧ ∀ θ s : ℝ, 0 < s → s ≤ δ →
    L.cap.band (θ, s) = L.cap.invFun
        (B (s * Real.cos (2 * Real.pi * θ), s * Real.sin (2 * Real.pi * θ))) ∧
      L.cap.band (θ, -s) = L.cap.invFun
        (B (1 / 2 - s * Real.cos (2 * Real.pi * θ), s * Real.sin (2 * Real.pi * θ))) := by
  have hpol : ∀ θ s : ℝ, turnPolar (θ, s) 0 = s * Real.cos (2 * Real.pi * θ) ∧
      turnPolar (θ, s) 1 = s * Real.sin (2 * Real.pi * θ) := fun θ s => by
    constructor <;> simp [turnPolar, Complex.exp_re, Complex.exp_im]
  obtain ⟨ε, hε, hd⟩ := Metric.eventually_nhds_iff.1 (h.disc₁.and h.disc₂)
  refine ⟨min (ε / 2) (1 / 8), by positivity, min_le_right _ _, fun θ s hs hs' => ?_⟩
  obtain ⟨h1, h2⟩ := hd (y := turnPolar (θ, s)) (by
    rw [dist_zero_right, norm_turnPolar, abs_of_pos hs]
    linarith [min_le_left (ε / 2) (1 / 8)])
  have h3 := L.cap.toFun_band_neg (θ, -s) (neg_neg_iff_pos.2 hs)
  rw [neg_neg] at h3
  rw [← (hpol θ s).1, ← (hpol θ s).2, ← h1, ← h2, ← h3, ← L.cap.toFun_band_pos (θ, s) hs]
  exact ⟨(L.cap.leftInvOn (L.band_notMem hs.ne')).symm,
    (L.cap.leftInvOn (L.band_notMem (neg_ne_zero.2 hs.ne'))).symm⟩

/-- Between the feet the core of the band is the dual circle. -/
theorem invFun_mem_range {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    L.cap.invFun (B (x, 0)) ∈ a.curve.range := by
  rcases (h.arc ▸ ⟨(x, 0), ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩, rfl⟩ : B (x, 0) ∈ a.arc) with
    h1 | ⟨y, hy, hyB⟩
  · exact (h.notMem_centres hx h1).elim
  · rw [← hyB, L.cap.leftInvOn hy.2]
    exact hy.1

end Cut.Dual.IsRound

/-- **The closed curve round a rectangle** of the band, whose upper side runs through the handle,
dies in every body in which the dual circle bounds. -/
theorem Cut.Dual.IsRound.mem_of_rectangle {L : Cut F} {a a' : L.Dual} {B : ℝ × ℝ → L.base}
    (h : a.IsRound a' B) {M : Body F} (hM : M.Normal) (ha : M.Bounds a.curve) {x y : F}
    (p q : Path x y) (hp : ∀ t, p t = L.cap.invFun (B (t / 2, -1)))
    (hq : ∀ t : unitInterval, (t : ℝ) < 1 / 2 → q t = L.cap.invFun (B (0, 2 * t - 1)))
    (hq' : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → q t = L.cap.invFun (B (1 / 2, 1 - 2 * t)))
    (u : Path F.point x) :
    FundamentalGroup.fromPath (.mk (((u.trans p).trans q.symm).trans u.symm)) ∈ M := by
  have he := L.cap.isAnnularBand_band
  set f : ℝ × ℝ → F := fun z => L.cap.invFun (B z) with hf
  obtain ⟨δ, hδ, hδ1, hb⟩ := h.exists_polar
  -- the region below the feet
  have hH : Convex ℝ {z : ℝ × ℝ | z.2 ≤ 0 ∧ z.2 ≤ z.1 - δ ∧ z.2 ≤ 1 / 2 - z.1 - δ} := by
    rintro z ⟨hz, hz', hz''⟩ w ⟨hw, hw', hw''⟩ r s hr hs hrs
    obtain rfl : r = 1 - s := by linarith
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hfH : ContinuousOn f {z : ℝ × ℝ | z.2 ≤ 0 ∧ z.2 ≤ z.1 - δ ∧ z.2 ≤ 1 / 2 - z.1 - δ} := by
    refine L.cap.contMDiffOn_invFun.continuousOn.comp
      h.isAnnularBand.contMDiff.continuous.continuousOn fun z hz hc => ?_
    obtain ⟨h0, h1, h2⟩ := hz
    rw [(h.exists_eq_half hc).1] at h1 h2
    exact h.notMem_centres ⟨by linarith, by linarith⟩ hc
  obtain ⟨τ, hτ, hτM⟩ := M.exists_transport
  obtain ⟨u₁, hu₁⟩ := τ.exists_potential_convex hH hfH
  obtain ⟨u₂, hu₂⟩ := τ.exists_potential_convex convex_univ he.contMDiff.continuous.continuousOn
  -- quarter circles about the feet
  have hang : ∀ t : I, 0 ≤ Real.cos (2 * Real.pi * (t / 4 - 1 / 4)) ∧
      Real.sin (2 * Real.pi * (t / 4 - 1 / 4)) ≤ 0 ∧ 1 ≤ Real.cos (2 * Real.pi * (t / 4 - 1 / 4)) -
        Real.sin (2 * Real.pi * (t / 4 - 1 / 4)) := fun t => by
    have h1 := Real.pi_pos
    have h2 : 2 * Real.pi * (t / 4 - 1 / 4) ≤ 0 := by nlinarith [t.2.2]
    have h3 : -(Real.pi / 2) ≤ 2 * Real.pi * (t / 4 - 1 / 4) := by nlinarith [t.2.1]
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h3 (by linarith)
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 (by linarith)
    exact ⟨hc, hs, by nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t / 4 - 1 / 4))]⟩
  have hcos : Real.cos (2 * Real.pi * (0 / 4 - 1 / 4)) = 0 ∧
      Real.sin (2 * Real.pi * (0 / 4 - 1 / 4)) = -1 := by
    rw [show 2 * Real.pi * (0 / 4 - 1 / 4) = -(Real.pi / 2) by ring]
    simp
  have hquarter : ∀ s : ℝ, ∃ γ : Path (L.cap.band (-1 / 4, s)) (L.cap.band (0, s)),
      ∀ t : I, γ t = L.cap.band (t / 4 - 1 / 4, s) := fun s =>
    ⟨⟨⟨fun t => L.cap.band (t / 4 - 1 / 4, s), he.contMDiff.continuous.comp (by fun_prop)⟩,
      by norm_num, by norm_num⟩, fun _ => rfl⟩
  have hA : (u₂ (-1 / 4, δ))⁻¹ * u₂ (0, δ) = (u₁ (0, -δ))⁻¹ * u₁ (δ, 0) := by
    obtain ⟨γ, hγ⟩ := hquarter δ
    rw [← hu₂ γ (fun t => (t / 4 - 1 / 4, δ)) (by fun_prop) (by norm_num) (by norm_num)
      fun t => ⟨mem_univ _, hγ t⟩]
    refine hu₁ γ (fun t => (δ * Real.cos (2 * Real.pi * (t / 4 - 1 / 4)),
      δ * Real.sin (2 * Real.pi * (t / 4 - 1 / 4)))) (by fun_prop) ?_ ?_ fun t => ⟨?_, ?_⟩
    · simp only [Icc.coe_zero, hcos, mul_zero, mul_neg_one]
    · simp
    · obtain ⟨h1, h2, h3⟩ := hang t
      have h4 := Real.cos_le_one (2 * Real.pi * (t / 4 - 1 / 4))
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exact (hγ t).trans (hb _ _ hδ le_rfl).1
  have hA' : (u₂ (-1 / 4, -δ))⁻¹ * u₂ (0, -δ) = (u₁ (1 / 2, -δ))⁻¹ * u₁ (1 / 2 - δ, 0) := by
    obtain ⟨γ, hγ⟩ := hquarter (-δ)
    rw [← hu₂ γ (fun t => (t / 4 - 1 / 4, -δ)) (by fun_prop) (by norm_num) (by norm_num)
      fun t => ⟨mem_univ _, hγ t⟩]
    refine hu₁ γ (fun t => (1 / 2 - δ * Real.cos (2 * Real.pi * (t / 4 - 1 / 4)),
      δ * Real.sin (2 * Real.pi * (t / 4 - 1 / 4)))) (by fun_prop) ?_ ?_ fun t => ⟨?_, ?_⟩
    · simp only [Icc.coe_zero, hcos, mul_zero, mul_neg_one, sub_zero]
    · simp
    · obtain ⟨h1, h2, h3⟩ := hang t
      have h4 := Real.cos_le_one (2 * Real.pi * (t / 4 - 1 / 4))
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exact (hγ t).trans (hb _ _ hδ le_rfl).2
  -- the dual circle
  have hpos : ∀ s, 0 < s → s ≤ δ → L.cap.band (0, s) = f (s, 0) ∧
      L.cap.band (0, -s) = f (1 / 2 - s, 0) := fun s hs hs' => by
    simpa using hb 0 s hs hs'
  have hband : ∀ s ∈ Icc (-δ) δ, L.cap.band (0, s) ∈ a.curve.range := fun s hs => by
    have hcl : IsClosed {s : ℝ | L.cap.band (0, s) ∈ a.curve.range} :=
      a.curve.isCompact_range.isClosed.preimage (he.contMDiff.continuous.comp (by fun_prop))
    have hp : ∀ s, 0 < s → s ≤ δ → L.cap.band (0, s) ∈ a.curve.range := fun s hs hs' =>
      (hpos s hs hs').1 ▸ h.invFun_mem_range ⟨hs, by linarith⟩
    rcases lt_trichotomy s 0 with h0 | rfl | h0
    · rw [← neg_neg s, (hpos (-s) (by linarith) (by linarith [hs.1])).2]
      exact h.invFun_mem_range ⟨by linarith [hs.1], by linarith⟩
    · refine closure_minimal (s := Ioo 0 δ) (fun s hs => hp s hs.1 hs.2.le) hcl ?_
      rw [closure_Ioo hδ.ne]
      exact left_mem_Icc.2 hδ.le
    · exact hp s h0 hs.2
  have hB : (u₁ (δ, 0))⁻¹ * u₁ (1 / 2 - δ, 0) * ((u₂ (0, -δ))⁻¹ * u₂ (0, δ)) = 1 := by
    have hmem : ∀ t : I, (δ + t * (1 / 2 - 2 * δ), (0 : ℝ)) ∈
        {z : ℝ × ℝ | z.2 ≤ 0 ∧ z.2 ≤ z.1 - δ ∧ z.2 ≤ 1 / 2 - z.1 - δ} := fun t =>
      ⟨le_rfl, by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    let r₁ : Path (L.cap.band (0, δ)) (L.cap.band (0, -δ)) :=
      ⟨⟨fun t => f (δ + t * (1 / 2 - 2 * δ), 0), hfH.comp_continuous (by fun_prop) hmem⟩,
        by simp [(hpos δ hδ le_rfl).1], by
          rw [(hpos δ hδ le_rfl).2]
          exact congrArg f (Prod.ext (by simp; ring) rfl)⟩
    let r₂ : Path (L.cap.band (0, -δ)) (L.cap.band (0, δ)) :=
      ⟨⟨fun t => L.cap.band (0, 2 * δ * t - δ), he.contMDiff.continuous.comp (by fun_prop)⟩,
        by simp, by simp; ring_nf⟩
    obtain ⟨c⟩ := a.curve.nonempty_cutAndCap
    have h1 : τ.toFun r₁ = (u₁ (δ, 0))⁻¹ * u₁ (1 / 2 - δ, 0) :=
      hu₁ r₁ (fun t => (δ + t * (1 / 2 - 2 * δ), 0)) (by fun_prop) (by simp)
        (Prod.ext (by simp; ring) rfl) fun t => ⟨hmem t, rfl⟩
    have h2 : τ.toFun r₂ = (u₂ (0, -δ))⁻¹ * u₂ (0, δ) :=
      hu₂ r₂ (fun t => (0, 2 * δ * t - δ)) (by fun_prop) (by simp)
        (Prod.ext rfl (by simp; ring)) fun t => ⟨mem_univ _, rfl⟩
    rw [← h1, ← h2, ← τ.map_trans]
    refine hτ _ c ha _ fun t => ?_
    obtain ⟨s, hs⟩ : (r₁.trans r₂) t ∈ a.curve.range := by
      rcases Path.trans_range r₁ r₂ ▸ mem_range_self t with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ h.invFun_mem_range ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
      · exact hs ▸ hband _ ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
    exact ⟨(s, 0), (c.band_core s).trans hs⟩
  -- the passage through the handle
  have hq0 : ∀ s : I, (1 - δ) / 2 ≤ s → s ≤ (1 + δ) / 2 → (s : ℝ) ≠ 1 / 2 →
      q s = L.cap.band (-1 / 4, 1 - 2 * s) := fun s hs hs' hne => by
    have hc : Real.cos (2 * Real.pi * (-1 / 4)) = 0 ∧ Real.sin (2 * Real.pi * (-1 / 4)) = -1 := by
      simpa [neg_div] using hcos
    rcases hne.lt_or_gt with h | h
    · rw [hq s h, (hb _ _ (by linarith) (by linarith)).1, hc.1, hc.2, mul_zero]
      exact congrArg f (Prod.ext rfl (by simp only; ring))
    · rw [hq' s h, show 1 - 2 * (s : ℝ) = -(2 * s - 1) by ring,
        (hb _ _ (by linarith) (by linarith)).2, hc.1, hc.2, mul_zero, sub_zero]
      exact congrArg f (Prod.ext rfl (by simp only; ring))
  have hmid : ∀ s : I, (1 - δ) / 2 ≤ s → s ≤ (1 + δ) / 2 →
      q s = L.cap.band (-1 / 4, 1 - 2 * s) := fun s hs hs' => by
    by_cases hne : (s : ℝ) = 1 / 2
    · have hcl : IsClosed {r : ℝ | q.extend r = L.cap.band (-1 / 4, 1 - 2 * r)} :=
        isClosed_eq q.continuous_extend (he.contMDiff.continuous.comp (by fun_prop))
      have hsub : Ioo ((1 - δ) / 2) (1 / 2) ⊆
          {r : ℝ | q.extend r = L.cap.band (-1 / 4, 1 - 2 * r)} := fun r hr => by
        have hr' : r ∈ I := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact (q.extend_apply hr').trans
          (hq0 ⟨r, hr'⟩ hr.1.le (by simp only; linarith [hr.2]) hr.2.ne)
      have h1 := closure_minimal hsub hcl
        ((closure_Ioo (by linarith : (1 - δ) / 2 ≠ 1 / 2)).symm ▸ ⟨hs, hne.le⟩ : (s : ℝ) ∈ _)
      exact (q.extend_apply s.2).symm.trans h1
    · exact hq0 s hs hs' hne
  let t₁ : I := ⟨(1 - δ) / 2, by linarith, by linarith⟩
  let t₂ : I := ⟨(1 + δ) / 2, by linarith, by linarith⟩
  have hC : τ.toFun q = (u₁ (0, -1))⁻¹ * u₁ (0, -δ) * ((u₂ (-1 / 4, δ))⁻¹ * u₂ (-1 / 4, -δ)) *
      ((u₁ (1 / 2, -δ))⁻¹ * u₁ (1 / 2, -1)) := by
    have h1 : τ.toFun q = τ.toFun (q.subpath 0 1) :=
      τ.toFun_congr _ _ fun t => by simp [Path.subpath]
    rw [h1, ← τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath q 0 t₂ 1⟩, τ.map_trans,
      ← τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath q 0 t₁ t₂⟩, τ.map_trans]
    have hI : ∀ t : I, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := fun t => t.2
    congr 1
    · congr 1
      · refine hu₁ _ (fun t => (0, 2 * (Icc.convexComb 0 t₁ t : ℝ) - 1)) (by fun_prop) (by simp)
          (by simp [t₁]; ring) fun t => ?_
        have h2 : (Icc.convexComb 0 t₁ t : ℝ) ≤ (1 - δ) / 2 := by
          simp only [Icc.coe_convexComb, Icc.coe_zero, t₁]
          nlinarith [hI t]
        exact ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩,
          hq _ (by linarith)⟩
      · refine hu₂ _ (fun t => (-1 / 4, 1 - 2 * (Icc.convexComb t₁ t₂ t : ℝ))) (by fun_prop)
          (by simp [t₁]; ring) (by simp [t₂]; ring) fun t => ⟨mem_univ _, hmid _ ?_ ?_⟩
        all_goals
          simp only [Icc.coe_convexComb, t₁, t₂]
          nlinarith [hI t]
    · refine hu₁ _ (fun t => (1 / 2, 1 - 2 * (Icc.convexComb t₂ 1 t : ℝ))) (by fun_prop)
          (by simp [t₂]; ring) (by simp; ring) fun t => ?_
      have h2 : (1 + δ) / 2 ≤ (Icc.convexComb t₂ 1 t : ℝ) := by
        simp only [Icc.coe_convexComb, Icc.coe_one, t₂]
        nlinarith [hI t]
      exact ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩,
        hq' _ (by linarith)⟩
  have hD : τ.toFun p = (u₁ (0, -1))⁻¹ * u₁ (1 / 2, -1) :=
    hu₁ p (fun t => (t / 2, -1)) (by fun_prop) (by simp) (by simp) fun t =>
      ⟨⟨by simp, by simp only; linarith [t.2.1], by simp only; linarith [t.2.2]⟩, hp t⟩
  refine hτM _ ?_
  have hsymm : ∀ {a b : F} (r : Path a b), τ.toFun r * τ.toFun r.symm = 1 := fun r => by
    rw [← τ.map_trans, τ.map_homotopic ⟨(Path.Homotopy.reflTransSymm r).symm⟩, τ.map_refl]
  have h : τ.toFun p = τ.toFun q := by rw [hC, hD, mul_inv_eq_of_hexagon hA hA' hB]
  rw [τ.map_trans, τ.map_trans, τ.map_trans, h, mul_assoc (τ.toFun u), hsymm, mul_one, hsymm]

end FurtherProofs.FloerNaturality

end
