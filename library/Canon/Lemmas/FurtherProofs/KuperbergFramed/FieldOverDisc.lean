/-
Extension of vector fields over a disc between two forbidden directions.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Extension of vector fields over a disc

A homotopy of vector fields without zeros on a disc in three-space is given on the boundary of the
disc and at both ends, and never has one of two directions, which point to different sides of the
disc. The projection along these directions makes it a map to the plane without zeros. It is given
on the boundary of a cylinder, which is a sphere, so it has a logarithm there, which extends.

## Main results

* `FurtherProofs.KuperbergFramed.exists_extension_cylinder`: maps to the plane without zeros.
* `FurtherProofs.KuperbergFramed.exists_extension_between`: vectors off two directions.
-/

open Set Metric
open scoped Topology Real unitInterval

namespace FurtherProofs.KuperbergFramed

variable {r : ℝ} {Z : Set (ℝ × ℂ)}

/-- A map without zeros on a disc has a logarithm. -/
theorem exists_log_disc (hr : 0 < r) {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 r))
    (h0 : ∀ z ∈ closedBall 0 r, f z ≠ 0) :
    ∃ L : C(ℂ, ℂ), ∀ z ∈ closedBall 0 r, Complex.exp (L z) = f z := by
  have hret : ∀ w : ℂ, (max 1 (‖w‖ / r))⁻¹ • w ∈ closedBall 0 r := fun w => by
    have h1 : 0 < max 1 (‖w‖ / r) := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1]
    exact (div_le_iff₀ hr).1 (le_max_right 1 (‖w‖ / r))
  have hc : Continuous fun w : ℂ => (max 1 (‖w‖ / r))⁻¹ • w :=
    ((continuous_const.max (continuous_norm.div_const r)).inv₀ fun w =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun w => f ((max 1 (‖w‖ / r))⁻¹ • w), hf.comp_continuous hc hret⟩ (a₀ := 0)
    (e₀ := Complex.log (f 0)) (by simp [Complex.exp_log (h0 0 (by simpa using hr.le))])
    fun w => h0 _ (hret w)
  refine ⟨L, fun z hz => (congrFun hL z).trans ?_⟩
  have h1 : max 1 (‖z‖ / r) = 1 := max_eq_left ((div_le_one hr).2 (mem_closedBall_zero_iff.1 hz))
  simp [h1]

/-- **A map without zeros on the boundary of a cylinder extends to a map without zeros.** -/
theorem exists_extension_cylinder (hr : 0 < r)
    (hZ : Z = {q ∈ Icc 0 1 ×ˢ closedBall 0 r | q.1 = 0 ∨ q.1 = 1 ∨ ‖q.2‖ = r}) {f : ℝ × ℂ → ℂ}
    (hf : ContinuousOn f Z) (h0 : ∀ q ∈ Z, f q ≠ 0) :
    ∃ F : C(ℝ × ℂ, ℂ), (∀ q, F q ≠ 0) ∧ ∀ q ∈ Z, F q = f q := by
  subst hZ
  -- logarithms on the two discs
  have hdisc : ∀ t : ℝ, t = 0 ∨ t = 1 →
      ∃ L : C(ℂ, ℂ), ∀ z ∈ closedBall 0 r, Complex.exp (L z) = f (t, z) := fun t ht => by
    have hmem : ∀ z ∈ closedBall (0 : ℂ) r,
        (t, z) ∈ {q : ℝ × ℂ | q ∈ Icc 0 1 ×ˢ closedBall 0 r ∧ (q.1 = 0 ∨ q.1 = 1 ∨ ‖q.2‖ = r)} :=
      fun z hz => ⟨⟨by rcases ht with rfl | rfl <;> simp, hz⟩, ht.imp_right .inl⟩
    exact exists_log_disc hr (hf.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      hmem) fun z hz => h0 _ (hmem z hz)
  obtain ⟨L₀, hL₀⟩ := hdisc 0 (.inl rfl)
  obtain ⟨L₁, hL₁⟩ := hdisc 1 (.inr rfl)
  -- the logarithm on the side
  have hball : ∀ u : sphere (0 : ℂ) r, (u : ℂ) ∈ closedBall 0 r := fun u =>
    sphere_subset_closedBall u.2
  have hside : ∀ q : I × sphere (0 : ℂ) r, ((q.1 : ℝ), (q.2 : ℂ)) ∈
      {q : ℝ × ℂ | q ∈ Icc 0 1 ×ˢ closedBall 0 r ∧ (q.1 = 0 ∨ q.1 = 1 ∨ ‖q.2‖ = r)} := fun q =>
    ⟨⟨q.1.2, hball q.2⟩, .inr (.inr (mem_sphere_zero_iff_norm.1 q.2.2))⟩
  let H : C(I × sphere (0 : ℂ) r, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨f (q.1, q.2), h0 _ (hside q)⟩, Continuous.subtype_mk (hf.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) hside) _⟩
  obtain ⟨L, hL, hL0⟩ : ∃ L : C(I × sphere (0 : ℂ) r, ℂ),
      (∀ q, Complex.exp (L q) = f (q.1, q.2)) ∧ ∀ u, L (0, u) = L₀ u := by
    have hH : ∀ u, H (0, u) = ⟨_, Complex.exp_ne_zero (L₀ u)⟩ := fun u =>
      Subtype.ext (hL₀ _ (hball u)).symm
    exact ⟨Complex.isCoveringMap_exp.liftHomotopy H (L₀.comp ⟨_, continuous_subtype_val⟩) hH,
      fun q => congrArg Subtype.val
        (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ hH) q),
      fun u => Complex.isCoveringMap_exp.liftHomotopy_zero H _ hH u⟩
  -- the two logarithms on the upper rim differ by a constant
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ u : sphere (0 : ℂ) r, L (1, u) = L₁ u + n * (2 * π * Complex.I) := by
    have hint : ∀ u : sphere (0 : ℂ) r, ∃ n : ℤ, L (1, u) = L₁ u + n * (2 * π * Complex.I) :=
      fun u => Complex.exp_eq_exp_iff_exists_int.1 (by rw [hL, hL₁ _ (hball u), Icc.coe_one])
    choose n hn using hint
    have h1 : ∀ u, (n u : ℝ) = (L (1, u) - L₁ u).im / (2 * π) := fun u => by
      rw [hn, add_sub_cancel_left]
      simp [Real.pi_ne_zero]
    have h2 : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 (by
      simp only [Function.comp_def, h1]
      fun_prop)
    have : PreconnectedSpace (sphere (0 : ℂ) r) := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 r)
    exact ⟨n ⟨r, by simp [hr.le]⟩, fun u => by rw [hn, PreconnectedSpace.constant this h2]⟩
  -- together they are continuous
  classical
  let ℓ : ℝ × ℂ → ℂ := fun z => if h : z.2 ∈ sphere (0 : ℂ) r then
    L (projIcc 0 1 zero_le_one z.1, ⟨z.2, h⟩) else
    if z.1 = 0 then L₀ z.2 else L₁ z.2 + n * (2 * π * Complex.I)
  have hs : ∀ z : ℝ × ℂ, ∀ h : z.2 ∈ sphere (0 : ℂ) r,
      ℓ z = L (projIcc 0 1 zero_le_one z.1, ⟨z.2, h⟩) := fun z h => dif_pos h
  have e0 : ∀ z : ℝ × ℂ, z.1 = 0 → ℓ z = L₀ z.2 := fun z hz => by
    by_cases h : z.2 ∈ sphere (0 : ℂ) r
    · rw [hs z h, hz, projIcc_left]
      exact hL0 _
    · simp only [ℓ, dif_neg h, if_pos hz]
  have e1 : ∀ z : ℝ × ℂ, z.1 = 1 → ℓ z = L₁ z.2 + n * (2 * π * Complex.I) := fun z hz => by
    by_cases h : z.2 ∈ sphere (0 : ℂ) r
    · rw [hs z h, hz, projIcc_right]
      exact hn _
    · have : z.1 ≠ 0 := hz ▸ one_ne_zero
      simp only [ℓ, dif_neg h, if_neg this]
  have hc : ∀ t : ℝ, IsClosed {z : ℝ × ℂ | z.1 = t} := fun t =>
    isClosed_eq continuous_fst continuous_const
  have hcs : IsClosed {z : ℝ × ℂ | z.2 ∈ sphere (0 : ℂ) r} :=
    isClosed_sphere.preimage continuous_snd
  have hℓ : ContinuousOn ℓ (({z | z.1 = 0} ∪ {z | z.1 = 1}) ∪ {z | z.2 ∈ sphere (0 : ℂ) r}) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      ((L₀.continuous.comp continuous_snd).continuousOn.congr e0)
      (((L₁.continuous.comp continuous_snd).add continuous_const).continuousOn.congr e1) (hc 0)
      (hc 1)) ?_ ((hc 0).union (hc 1)) hcs
    rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp ((continuous_projIcc.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk
        (continuous_snd.comp continuous_subtype_val) fun z => z.2))).congr fun z => (hs z z.2).symm
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (((hc 0).union (hc 1)).union hcs)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hℓ⟩
  refine ⟨⟨fun z => Complex.exp (g z), Complex.continuous_exp.comp g.continuous⟩,
    fun z => Complex.exp_ne_zero _, fun z hz => ?_⟩
  have h1 : g z = ℓ z := by
    refine DFunLike.congr_fun hg ⟨z, ?_⟩
    rcases hz.2 with h | h | h
    exacts [.inl (.inl h), .inl (.inr h), .inr (mem_sphere_zero_iff_norm.2 h)]
  change Complex.exp (g z) = f z
  rw [h1]
  rcases hz.2 with h | h | h
  · rw [e0 z h, hL₀ _ hz.1.2, ← h]
  · rw [e1 z h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hL₁ _ hz.1.2, ← h]
  · rw [hs z (mem_sphere_zero_iff_norm.2 h), hL, projIcc_of_mem _ hz.1.1]

/-- The projection of a vector to the plane along two directions, one on either side. -/
noncomputable def planePart (V W b : ℂ × ℝ) : ℂ :=
  b.1 - (max b.2 0 / V.2) • V.1 - (min b.2 0 / W.2) • W.1

/-- The projection vanishes on the two directions only. -/
theorem planePart_ne_zero_iff {V W b : ℂ × ℝ} (hV : 0 < V.2) (hW : W.2 < 0) :
    planePart V W b ≠ 0 ↔ ∀ c : ℝ, 0 ≤ c → b ≠ c • V ∧ b ≠ c • W := by
  constructor
  · rintro h c hc
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> refine h ?_
    · have h1 : 0 ≤ c * V.2 := mul_nonneg hc hV.le
      simp [planePart, max_eq_left h1, min_eq_right h1, mul_div_cancel_right₀ c hV.ne']
    · have h1 : c * W.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hW.le
      simp [planePart, max_eq_right h1, min_eq_left h1, mul_div_cancel_right₀ c hW.ne]
  · intro h h0
    rcases le_total 0 b.2 with h1 | h1
    · refine (h (b.2 / V.2) (div_nonneg h1 hV.le)).1 (Prod.ext ?_ ?_)
      · simpa [planePart, max_eq_left h1, min_eq_right h1, sub_eq_zero] using h0
      · simp [hV.ne']
    · refine (h (b.2 / W.2) (div_nonneg_of_nonpos h1 hW.le)).2 (Prod.ext ?_ ?_)
      · simpa [planePart, max_eq_right h1, min_eq_left h1, sub_eq_zero] using h0
      · simp [hW.ne]

/-- **Extension over a disc between two directions**, which point to different sides of it. -/
theorem exists_extension_between (hr : 0 < r) {V₁ V₂ b : ℝ × ℂ → ℂ × ℝ}
    (hV₁ : ContinuousOn V₁ (Icc 0 1 ×ˢ closedBall 0 r))
    (hV₂ : ContinuousOn V₂ (Icc 0 1 ×ˢ closedBall 0 r))
    (h₁ : ∀ q ∈ Icc 0 1 ×ˢ closedBall 0 r, 0 < (V₁ q).2)
    (h₂ : ∀ q ∈ Icc 0 1 ×ˢ closedBall 0 r, (V₂ q).2 < 0)
    (hZ : Z = {q ∈ Icc 0 1 ×ˢ closedBall 0 r | q.1 = 0 ∨ q.1 = 1 ∨ ‖q.2‖ = r})
    (hb : ContinuousOn b Z)
    (hbV : ∀ q ∈ Z, ∀ c : ℝ, 0 ≤ c → b q ≠ c • V₁ q ∧ b q ≠ c • V₂ q) :
    ∃ b' : ℝ × ℂ → ℂ × ℝ, ContinuousOn b' (Icc 0 1 ×ˢ closedBall 0 r) ∧ (∀ q ∈ Z, b' q = b q) ∧
      ∀ q ∈ Icc 0 1 ×ˢ closedBall 0 r, ∀ c : ℝ, 0 ≤ c → b' q ≠ c • V₁ q ∧ b' q ≠ c • V₂ q := by
  have hsub : Z ⊆ Icc 0 1 ×ˢ closedBall 0 r := hZ ▸ sep_subset _ _
  have hcl : IsClosed Z := by
    subst hZ
    exact (isClosed_Icc.prod isClosed_closedBall).inter
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_fst continuous_const).union
          (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)))
  obtain ⟨S, hS⟩ := ContinuousMap.exists_restrict_eq hcl
    ⟨_, continuousOn_iff_continuous_domRestrict.1 (continuous_snd.comp_continuousOn hb)⟩
  have hS' : ∀ q ∈ Z, S q = (b q).2 := fun q hq => DFunLike.congr_fun hS ⟨q, hq⟩
  have hpart : ∀ {s : ℝ × ℂ → ℝ} {Q : Set (ℝ × ℂ)}, Q ⊆ Icc 0 1 ×ˢ closedBall 0 r →
      ContinuousOn s Q → ContinuousOn (fun q => (max (s q) 0 / (V₁ q).2) • (V₁ q).1) Q ∧
        ContinuousOn (fun q => (min (s q) 0 / (V₂ q).2) • (V₂ q).1) Q := fun hQ hs =>
    ⟨(((continuous_id.max continuous_const).comp_continuousOn hs).div
        (continuous_snd.comp_continuousOn (hV₁.mono hQ)) fun q hq => (h₁ q (hQ hq)).ne').smul
        (continuous_fst.comp_continuousOn (hV₁.mono hQ)),
      (((continuous_id.min continuous_const).comp_continuousOn hs).div
        (continuous_snd.comp_continuousOn (hV₂.mono hQ)) fun q hq => (h₂ q (hQ hq)).ne).smul
        (continuous_fst.comp_continuousOn (hV₂.mono hQ))⟩
  obtain ⟨h3, h4⟩ := hpart hsub (continuous_snd.comp_continuousOn hb)
  obtain ⟨T, hT0, hT⟩ := exists_extension_cylinder hr hZ
    (f := fun q => planePart (V₁ q) (V₂ q) (b q))
    (((continuous_fst.comp_continuousOn hb).sub h3).sub h4)
    fun q hq => (planePart_ne_zero_iff (h₁ q (hsub hq)) (h₂ q (hsub hq))).2 (hbV q hq)
  obtain ⟨h5, h6⟩ := hpart Subset.rfl S.continuous.continuousOn
  refine ⟨fun q => (T q + (max (S q) 0 / (V₁ q).2) • (V₁ q).1 +
    (min (S q) 0 / (V₂ q).2) • (V₂ q).1, S q), ((T.continuous.continuousOn.add h5).add h6).prodMk
      S.continuous.continuousOn, fun q hq => Prod.ext ?_ (hS' q hq), fun q hq => ?_⟩
  · simp only [hT q hq, hS' q hq, planePart]
    abel
  · rw [← planePart_ne_zero_iff (h₁ q hq) (h₂ q hq)]
    convert hT0 q using 1
    simp only [planePart]
    abel

end FurtherProofs.KuperbergFramed
