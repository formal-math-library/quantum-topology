/-
A vector field without zeros is turned to a given one on parts of some discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOverDiscs

/-!
# Turning a vector field on discs

A vector field without zeros is nowhere a non-negative multiple of a field `V`, which is given on
one side of a surface, cut along discs, and points away from the discs. It is turned through such
fields to one which has prescribed values on parts of the discs, tangent to them, and is `-V` on a
given part of the side.

## Main definitions

* `FurtherProofs.KuperbergFramed.discSide U e ε`: one side of a disc.

## Main results

* `FurtherProofs.KuperbergFramed.exists_field_turn_disc`: the turn on one disc.
* `FurtherProofs.KuperbergFramed.exists_field_turn_side`: the turn on the side.
* `FurtherProofs.KuperbergFramed.exists_field_turn_discs`: the turn on the discs and the side.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set M}
  {V b : M → E} {s : ℝ}

/-- The projection along two directions determines a vector, together with its last coordinate. -/
theorem planePart_add (V W : ℂ × ℝ) (x : ℂ) (t : ℝ) :
    planePart V W (x + (max t 0 / V.2) • V.1 + (min t 0 / W.2) • W.1, t) = x := by
  simp only [planePart]
  abel

/-- The side `ε` of the disc of the chart `e` in the open set `U`. -/
def discSide (U : Set M) (e : OpenPartialHomeomorph (ℂ × ℝ) M) (ε : ℝ) : Set M :=
  {p | p ∈ U ∧ 0 < ε * (e.symm p).2}

/-- The points of a disc are limits of points on both sides. -/
theorem mem_closure_discSide {e : OpenPartialHomeomorph (ℂ × ℝ) M} {z : ℂ}
    (he : (z, (0 : ℝ)) ∈ e.source) (hUn : ∀ᶠ s : ℝ in 𝓝[≠] 0, e (z, s) ∈ U) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : e (z, 0) ∈ closure (discSide U e ε) := by
  have h1 : Tendsto (fun s : ℝ => ε * s) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h2 : Continuous fun s : ℝ => ε * s := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rcases hε with rfl | rfl <;> simp [(mem_Ioi.1 hs).ne']
  have h2 : Tendsto (fun s : ℝ => (z, ε * s)) (𝓝[>] 0) (𝓝 (z, 0)) :=
    tendsto_const_nhds.prodMk_nhds (h1.mono_right nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun s => e (z, ε * s))
    ((e.continuousAt he).tendsto.comp h2) ?_
  filter_upwards [h1.eventually hUn, h2.eventually (e.open_source.mem_nhds he),
    self_mem_nhdsWithin] with s h3 h4 hs
  refine ⟨h3, ?_⟩
  rw [e.left_inv h4]
  rcases hε with rfl | rfl <;> simpa using hs

/-- **A field is turned to a given one on a disc**, as far as a function `μ` says, which vanishes
near the circle and near a given set `C`. On the disc it is nowhere a non-negative multiple of the
limits of `V` from both sides. -/
theorem exists_field_turn_disc [T2Space M] [NormalSpace M] [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : closedBall 0 1 ×ˢ {0} ⊆ e.source)
    (hUn : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ z, ‖z‖ < 1 → e (z, s) ∈ U) {L : M → E ≃L[ℝ] ℂ × ℝ}
    (hL : ContinuousOn (fun p => (L p : E →L[ℝ] ℂ × ℝ)) e.target) (hb : Continuous b)
    {v : ℝ → ℂ → E} (hv : ∀ z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      Tendsto V (𝓝[discSide U e ε] e (z, 0)) (𝓝 (v ε z)) ∧ 0 < ε * (L (e (z, 0)) (v ε z)).2 ∧
        ∀ c : ℝ, 0 ≤ c → b (e (z, 0)) ≠ c • v ε z)
    (hs0 : 0 < s) (hs : s < 1) {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 s))
    (hw0 : ∀ z ∈ closedBall 0 s, w z ≠ 0) {μ : M → ℝ} (hμ : Continuous μ)
    (hμs : ∀ z, s ≤ ‖z‖ → ‖z‖ ≤ 1 → μ (e (z, 0)) = 0) {C : Set M} (hC : IsClosed C)
    (hμC : ∀ᶠ p in 𝓝ˢ C, μ p = 0) :
    ∃ (K : Set M) (δ : I × M → E), IsClosed K ∧ Disjoint K C ∧
      K ⊆ U ∪ e '' (closedBall 0 s ×ˢ {0}) ∧ Continuous δ ∧ (∀ t, ∀ p ∉ K, δ (t, p) = 0) ∧
      (∀ p, δ (0, p) = 0) ∧
      (∀ z, ‖z‖ ≤ 1 → μ (e (z, 0)) = 1 →
        b (e (z, 0)) + δ (1, e (z, 0)) = (L (e (z, 0))).symm (w z, 0)) ∧
      ∀ t z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ c : ℝ, 0 ≤ c →
        b (e (z, 0)) + δ (t, e (z, 0)) ≠ c • v ε z := by
  have hsrc (z : ℂ) (hz : ‖z‖ ≤ 1) : (z, (0 : ℝ)) ∈ e.source :=
    he ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hball : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
  have hec : ContinuousOn (fun z : ℂ => e (z, 0)) (closedBall 0 1) :=
    e.continuousOn.comp (by fun_prop) fun z hz => hsrc _ (mem_closedBall_zero_iff.1 hz)
  have hecs := hec.mono (closedBall_subset_closedBall hs.le)
  have htgt : MapsTo (fun z : ℂ => e (z, 0)) (closedBall 0 s) e.target := fun z hz =>
    e.map_source (hsrc z (mem_ball_zero_iff.1 (hball hz)).le)
  have hLs := hL.comp hecs htgt
  -- the limits of `V` are continuous
  have hvc (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ContinuousOn (v ε) (ball 0 1) := by
    have hcl (z : ℂ) (hz : ‖z‖ < 1) : e (z, 0) ∈ closure (discSide U e ε) :=
      mem_closure_discSide (hsrc z hz.le) (hUn.mono fun s h => h z hz) hε
    refine ContinuousOn.congr (f := fun z => extendFrom (discSide U e ε) V (e (z, 0))) ?_
      fun z hz => (extendFrom_eq (hcl z (mem_ball_zero_iff.1 hz))
        (hv z (mem_ball_zero_iff.1 hz) ε hε).1).symm
    refine (continuousOn_extendFrom (B := {p | ∃ z, ‖z‖ < 1 ∧ p = e (z, 0)}) ?_ ?_).comp
      (hec.mono ball_subset_closedBall) fun z hz => ⟨z, mem_ball_zero_iff.1 hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hcl z hz
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (hv z hz ε hε).1⟩
  have hsign : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have hsign' : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  -- the coordinates of the fields
  let B : ℂ → ℂ × ℝ := fun z => L (e (z, 0)) (b (e (z, 0)))
  let W : ℝ → ℂ → ℂ × ℝ := fun ε z => L (e (z, 0)) (v ε z)
  have hB : ContinuousOn B (closedBall 0 s) := hLs.clm_apply (hb.comp_continuousOn hecs)
  have hW (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ContinuousOn (W ε) (closedBall 0 s) :=
    hLs.clm_apply ((hvc ε hε).mono hball)
  have hW₁ (z : ℂ) (hz : ‖z‖ < 1) : 0 < (W 1 z).2 := by simpa using (hv z hz 1 hsign).2.1
  have hW₂ (z : ℂ) (hz : ‖z‖ < 1) : (W (-1) z).2 < 0 := by simpa using (hv z hz (-1) hsign').2.1
  have hpart {X : Type} [TopologicalSpace X] {Q : Set X} {a : X → ℝ} {f : X → ℂ}
      (ha : ContinuousOn a Q) (hf : ContinuousOn f Q) (hfs : MapsTo f Q (closedBall 0 s)) :
      ContinuousOn (fun x => (max (a x) 0 / (W 1 (f x)).2) • (W 1 (f x)).1) Q ∧
        ContinuousOn (fun x => (min (a x) 0 / (W (-1) (f x)).2) • (W (-1) (f x)).1) Q :=
    ⟨(((continuous_id.max continuous_const).comp_continuousOn ha).div
        ((hW 1 hsign).comp hf hfs).snd fun x hx =>
          (hW₁ _ (mem_ball_zero_iff.1 (hball (hfs hx)))).ne').smul ((hW 1 hsign).comp hf hfs).fst,
      (((continuous_id.min continuous_const).comp_continuousOn ha).div
        ((hW (-1) hsign').comp hf hfs).snd fun x hx =>
          (hW₂ _ (mem_ball_zero_iff.1 (hball (hfs hx)))).ne).smul
            ((hW (-1) hsign').comp hf hfs).fst⟩
  obtain ⟨hB₁, hB₂⟩ := hpart hB.snd continuousOn_id (mapsTo_id _)
  -- logarithms of the two plane fields
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_log_disc hs0 (f := fun z => planePart (W 1 z) (W (-1) z) (B z))
    ((hB.fst.sub hB₁).sub hB₂) fun z hz => by
      have h1 := mem_ball_zero_iff.1 (hball hz)
      refine (planePart_ne_zero_iff (hW₁ z h1) (hW₂ z h1)).2 fun c hc => ?_
      simp only [B, W, ← map_smul, (L (e (z, 0))).injective.ne_iff]
      exact ⟨(hv z h1 1 hsign).2.2 c hc, (hv z h1 (-1) hsign').2.2 c hc⟩
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_log_disc hs0 hw hw0
  let τ : ℂ → ℝ := fun z => μ (e (z, 0))
  have hτ : ContinuousOn (fun q : I × ℂ => (q.1 : ℝ) * τ q.2) (univ ×ˢ closedBall 0 s) :=
    ContinuousOn.mul (by fun_prop)
      ((hμ.comp_continuousOn hecs).comp continuousOn_snd fun q hq => hq.2)
  let S : I × ℂ → ℝ := fun q => (1 - q.1 * τ q.2) * (B q.2).2
  let β : I × ℂ → ℂ × ℝ := fun q =>
    (Complex.exp ((1 - q.1 * τ q.2 : ℝ) * ℓ₀ q.2 + (q.1 * τ q.2 : ℝ) * ℓ₁ q.2) +
      (max (S q) 0 / (W 1 q.2).2) • (W 1 q.2).1 + (min (S q) 0 / (W (-1) q.2).2) • (W (-1) q.2).1,
      S q)
  have hS : ContinuousOn S (univ ×ˢ closedBall 0 s) :=
    (continuousOn_const.sub hτ).mul (hB.snd.comp continuousOn_snd fun q hq => hq.2)
  have hβ : ContinuousOn β (univ ×ˢ closedBall 0 s) := by
    obtain ⟨h1, h2⟩ := hpart hS continuousOn_snd fun q hq => hq.2
    refine ((ContinuousOn.add ?_ h1).add h2).prodMk hS
    exact (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hτ)).mul
      (by fun_prop)).add ((Complex.continuous_ofReal.comp_continuousOn hτ).mul (by fun_prop))).cexp
  have hβB (t : I) (z : ℂ) (hz : z ∈ closedBall 0 s) (h : (t : ℝ) * τ z = 0) : β (t, z) = B z := by
    have h1 : S (t, z) = (B z).2 := by simp only [S, h, sub_zero, one_mul]
    refine Prod.ext ?_ h1
    simp only [β, h1, h, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero, hℓ₀ z hz, planePart]
    abel
  -- the change over the disc
  have := FiniteDimensional.complete ℝ E
  let m : I × ℂ → E := fun q => (L (e (q.2, 0))).symm (β q) - b (e (q.2, 0))
  have hm : ContinuousOn m (univ ×ˢ closedBall 0 s) := by
    have h1 : ContinuousOn (fun q : I × ℂ => ((L (e (q.2, 0))).symm : ℂ × ℝ →L[ℝ] E))
        (univ ×ˢ closedBall 0 s) := by
      have h2 : ContinuousOn (fun q : I × ℂ =>
          ContinuousLinearMap.inverse (L (e (q.2, 0)) : E →L[ℝ] ℂ × ℝ)) (univ ×ˢ closedBall 0 s) :=
        fun q hq =>
          (contDiffAt_map_inverse (n := 0) (L (e (q.2, 0)))).continuousAt.comp_continuousWithinAt
            (f := fun q : I × ℂ => (L (e (q.2, 0)) : E →L[ℝ] ℂ × ℝ))
            (hLs.comp continuousOn_snd (fun q hq => hq.2) q hq)
      simpa only [ContinuousLinearMap.inverse_equiv] using h2
    exact (h1.clm_apply hβ).sub (hb.comp_continuousOn (hecs.comp continuousOn_snd fun q hq => hq.2))
  have hm0 (t : I) (z : ℂ) (hz : z ∈ closedBall 0 s) (h : (t : ℝ) * τ z = 0) : m (t, z) = 0 := by
    simp only [m, hβB t z hz h, B, ContinuousLinearEquiv.symm_apply_apply, sub_self]
  let ρ : ℂ → ℂ := fun z => (max 1 (‖z‖ / s))⁻¹ • z
  have hρ : Continuous ρ := ((continuous_const.max (continuous_norm.div_const s)).inv₀ fun w =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hρs (z : ℂ) : ρ z ∈ closedBall 0 s := by
    have h1 : 0 < max 1 (‖z‖ / s) := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1]
    exact (div_le_iff₀ hs0).1 (le_max_right 1 (‖z‖ / s))
  have hρ1 (z : ℂ) (hz : ‖z‖ ≤ s) : ρ z = z := by
    simp [ρ, max_eq_left ((div_le_one hs0).2 hz)]
  have hρ2 (z : ℂ) (hz : s ≤ ‖z‖) : ‖ρ z‖ = s := by
    have h1 : ‖z‖ ≠ 0 := (hs0.trans_le hz).ne'
    simp only [ρ]
    rw [max_eq_right ((one_le_div hs0).2 hz), norm_smul, norm_inv, norm_div, norm_norm,
      Real.norm_of_nonneg hs0.le, inv_div, div_mul_cancel₀ _ h1]
  have hmρ : Continuous fun q : I × ℂ => m (q.1, ρ q.2) :=
    hm.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, hρs q.2⟩
  have hmρ0 (t : I) (z : ℂ) (hz : s ≤ ‖z‖) : m (t, ρ z) = 0 :=
    hm0 t _ (hρs z) (by
      simp only [τ, hμs _ (hρ2 z hz).ge ((hρ2 z hz).trans_le hs.le), mul_zero])
  -- a box around the disc
  obtain ⟨x₀, hx₀, hbox, hboxU⟩ : ∃ x₀ > 0,
      closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℝ) x₀ ⊆ e.source ∧
        ∀ z ∈ closedBall (0 : ℂ) s, ∀ x ∈ closedBall (0 : ℝ) x₀, x ≠ 0 → e (z, x) ∈ U := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) s, (z, x) ∈ e.source :=
      (isCompact_closedBall 0 s).eventually_forall_of_forall_eventually fun z hz =>
        (continuous_snd.prodMk continuous_fst).continuousAt.eventually_mem (x := ((0 : ℝ), z))
          (e.open_source.mem_nhds (hsrc z (mem_ball_zero_iff.1 (hball hz)).le))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (eventually_nhdsWithin_iff.1 hUn))
    refine ⟨ε / 2, half_pos hε, fun q hq => ?_, fun z hz x hx hx0 => ?_⟩
    · exact (h2 ((mem_closedBall.1 hq.2).trans_lt (half_lt_self hε))).1 q.1 hq.1
    · exact (h2 ((mem_closedBall.1 hx).trans_lt (half_lt_self hε))).2 hx0 z
        (mem_ball_zero_iff.1 (hball hz))
  have hK : IsCompact (e '' (closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℝ) x₀)) :=
    ((isCompact_closedBall 0 s).prod (isCompact_closedBall 0 x₀)).image_of_continuousOn
      (e.continuousOn.mono hbox)
  -- nothing is changed near the given set
  obtain ⟨O₂, hO₂, hCO₂, hμO₂⟩ := eventually_nhdsSet_iff_exists.1 hμC
  obtain ⟨O₁, hO₁, hCO₁, hO₁₂⟩ := normal_exists_closure_subset hC hO₂ hCO₂
  obtain ⟨κ, hκ0, hκ1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hO₂.isClosed_compl (disjoint_compl_right_iff_subset.2 hO₁₂)
  classical
  let δ : I × M → E := fun q => if q.2 ∈ e.target then
    max 0 (1 - |(e.symm q.2).2| / x₀) • m (q.1, ρ (e.symm q.2).1) else 0
  have hδ0 (t : I) (p : M) (hp : p ∉ e '' (closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℝ) x₀)) :
      δ (t, p) = 0 := by
    by_cases hpe : p ∈ e.target
    · simp only [δ, if_pos hpe]
      by_cases h1 : s ≤ ‖(e.symm p).1‖
      · rw [hmρ0 _ _ h1, smul_zero]
      · rw [max_eq_left, zero_smul]
        by_contra! h2
        refine hp ⟨e.symm p, ⟨mem_closedBall_zero_iff.2 (not_le.1 h1).le,
          mem_closedBall_zero_iff.2 ?_⟩, e.right_inv hpe⟩
        rw [sub_pos, div_lt_one hx₀] at h2
        exact h2.le
    · simp only [δ, if_neg hpe]
  have hδ : Continuous δ := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q.2 ∈ e.target
    · have h1 : ContinuousAt (fun q : I × M => e.symm q.2) q :=
        (e.continuousAt_symm hq).comp continuousAt_snd
      have h2 : ContinuousAt (fun q : I × M => m (q.1, ρ (e.symm q.2).1)) q :=
        hmρ.continuousAt.comp (f := fun q : I × M => (q.1, (e.symm q.2).1))
          (continuousAt_fst.prodMk h1.fst)
      have h3 : ContinuousAt (fun q : I × M => max 0 (1 - |(e.symm q.2).2| / x₀)) q :=
        continuousAt_const.max (continuousAt_const.sub (h1.snd.abs.div_const x₀))
      refine (h3.smul h2).congr ?_
      filter_upwards [continuousAt_snd.eventually (e.open_target.mem_nhds hq)] with w hw using
        (if_pos hw).symm
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      have h1 : q.2 ∉ e '' (closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℝ) x₀) := fun h =>
        hq (by obtain ⟨x, hx, h⟩ := h; exact h ▸ e.map_source (hbox hx))
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds h1)] with w hw
      exact (hδ0 w.1 w.2 hw).symm
  -- on the disc
  have hδm (t : I) (z : ℂ) (hz : ‖z‖ ≤ 1) : κ (e (z, 0)) • δ (t, e (z, 0)) = m (t, ρ z) := by
    have h1 : δ (t, e (z, 0)) = m (t, ρ z) := by
      simp only [δ, if_pos (e.map_source (hsrc z hz)), e.left_inv (hsrc z hz)]
      simp
    by_cases hz2 : e (z, 0) ∈ O₂
    · have h2 : m (t, ρ z) = 0 := by
        rcases le_or_gt s ‖z‖ with h | h
        · exact hmρ0 t z h
        · rw [hρ1 z h.le]
          exact hm0 t z (mem_closedBall_zero_iff.2 h.le) (by simp only [τ, hμO₂ _ hz2, mul_zero])
      rw [h1, h2, smul_zero]
    · rw [h1, hκ1 hz2, Pi.one_apply, one_smul]
  refine ⟨e '' (closedBall (0 : ℂ) s ×ˢ closedBall (0 : ℝ) x₀) ∩ O₁ᶜ, fun q => κ q.2 • δ q,
    hK.isClosed.inter hO₁.isClosed_compl, disjoint_left.2 fun p hp hpC => hp.2 (hCO₁ hpC), ?_,
    (κ.continuous.comp continuous_snd).smul hδ, fun t p hp => ?_, fun p => ?_, fun z hz hz1 => ?_,
    fun t z hz ε hε c hc => ?_⟩
  · rintro _ ⟨⟨⟨z, x⟩, hx, rfl⟩, -⟩
    by_cases h : x = 0
    · subst h
      exact .inr ⟨(z, 0), ⟨hx.1, rfl⟩, rfl⟩
    · exact .inl (hboxU z hx.1 x hx.2 h)
  · by_cases h : p ∈ O₁
    · simp only [hκ0 (subset_closure h), Pi.zero_apply, zero_smul]
    · simp only [hδ0 t p fun h' => hp ⟨h', h⟩, smul_zero]
  · by_cases hpe : p ∈ e.target
    · simp only [δ, if_pos hpe]
      rw [hm0 _ _ (hρs _) (by simp), smul_zero, smul_zero]
    · simp only [δ, if_neg hpe, smul_zero]
  · have h1 : ‖z‖ < s := by
      by_contra! h
      exact zero_ne_one ((hμs z h hz).symm.trans hz1)
    have h2 : z ∈ closedBall 0 s := mem_closedBall_zero_iff.2 h1.le
    simp only [hδm 1 z hz]
    rw [hρ1 z h1.le]
    have h3 : β (1, z) = (w z, 0) := by
      have h4 : S (1, z) = 0 := by simp [S, τ, hz1]
      simp only [β, h4]
      simp [τ, hz1, hℓ₁ z h2]
    simp only [m, h3]
    abel
  · simp only [hδm t z hz.le]
    rcases le_or_gt s ‖z‖ with h | h
    · rw [hmρ0 t z h, add_zero]
      exact (hv z hz ε hε).2.2 c hc
    · rw [hρ1 z h.le]
      have h1 : planePart (W 1 z) (W (-1) z) (β (t, z)) ≠ 0 := by
        rw [planePart_add]
        exact Complex.exp_ne_zero _
      have h2 := (planePart_ne_zero_iff (hW₁ z hz) (hW₂ z hz)).1 h1 c hc
      simp only [m, add_sub_cancel]
      rw [Ne, ContinuousLinearEquiv.symm_apply_eq, map_smul]
      rcases hε with rfl | rfl
      exacts [h2.1, h2.2]

/-- **A homotopy of fields is changed so that it ends in the field `-V`** on a given part `A` of
`U`, where near the rest `C` and at the start it is nowhere a non-negative multiple of `V`. -/
theorem exists_field_turn_side [CompactSpace M] [T2Space M] (hU : IsOpen U) (hV : ContinuousOn V U)
    (hV0 : ∀ p ∈ U, V p ≠ 0) {a : I × M → E} (ha : Continuous a)
    (h0 : ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → a (0, p) ≠ c • V p) {C A : Set M} (hC : IsClosed C)
    (hUC : ∀ p ∉ U, p ∈ C) (hA : IsClosed A) (hAC : Disjoint A C)
    (hZ : ∀ t, ∀ p ∈ C, a (t, p) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (t, p), q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → a q ≠ c • V q.2) :
    ∃ b' : I × M → E, Continuous b' ∧ (∀ q, b' q ≠ 0) ∧ (∀ p, b' (0, p) = a (0, p)) ∧
      (∀ p ∈ C, ∀ᶠ q in 𝓝 p, ∀ t, b' (t, q) = a (t, q)) ∧
      (∀ t, ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b' (t, p) ≠ c • V p) ∧ ∀ p ∈ A, b' (1, p) = -V p := by
  have hVc : ∀ z : I × M, z.2 ∈ U → ContinuousAt (fun z : I × M => V z.2) z := fun z hz =>
    (hV.continuousAt (hU.mem_nhds hz)).comp continuousAt_snd
  let Z : Set (I × M) := {z | z.2 ∈ C ∨ z.1 = 0}
  have hZc : IsClosed Z :=
    (hC.preimage continuous_snd).union (isClosed_eq continuous_fst continuous_const)
  have hG : ∀ᶠ z in 𝓝ˢ Z, (a z ≠ 0 ∧ (z.2 ∈ U → ∀ c : ℝ, 0 ≤ c → a z ≠ c • V z.2)) ∧
      ¬(z.1 = 1 ∧ z.2 ∈ A) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [eventually_nhdsSet_iff_forall]
      rintro ⟨t, p⟩ hz
      by_cases hp : p ∈ C
      · exact (ha.continuousAt.eventually_ne (hZ t p hp).1).and (hZ t p hp).2
      · have hpU : p ∈ U := by_contra fun h => hp (hUC p h)
        obtain rfl : t = 0 := hz.resolve_left hp
        have h3 := ((hVc (0, p) hpU).norm.smul ha.continuousAt).sub
          (ha.norm.continuousAt.smul (hVc (0, p) hpU))
        filter_upwards [h3.eventually_ne ((forall_ne_smul_iff (hV0 p hpU)).1 (h0 p hpU)),
          (hU.preimage continuous_snd).mem_nhds hpU] with w hw hwU
        have h4 := (forall_ne_smul_iff (hV0 w.2 hwU)).2 hw
        exact ⟨fun h => h4 0 le_rfl (by rw [h, zero_smul]), fun _ => h4⟩
    · have h1 : IsClosed {z : I × M | z.1 = 1 ∧ z.2 ∈ A} :=
        (isClosed_eq continuous_fst continuous_const).inter (hA.preimage continuous_snd)
      refine h1.isOpen_compl.mem_nhdsSet.2 ?_
      rintro ⟨t, p⟩ hz ⟨ht, hp⟩
      obtain rfl : t = 1 := ht
      exact hz.elim (disjoint_left.1 hAC hp) one_ne_zero
  obtain ⟨G, hGo, hZG, hG⟩ := eventually_nhdsSet_iff_exists.1 hG
  obtain ⟨O, hO, hZO, hOG⟩ := normal_exists_closure_subset hZc hGo hZG
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hGo.isClosed_compl (disjoint_compl_right_iff_subset.2 hOG)
  have hlO : ∀ z ∈ O, l z = 0 := fun z hz => hl0 (subset_closure hz)
  have heq : ∀ z ∈ O, (1 - l z) • a z - l z • V z.2 = a z := fun z hz => by simp [hlO z hz]
  have hlU : ∀ z, l z ≠ 0 → z.2 ∈ U := fun z hz => by
    by_contra h
    exact hz (hlO z (hZO (.inl (hUC _ h))))
  have key : ∀ z, (z.2 ∈ U → ∀ c : ℝ, 0 ≤ c → (1 - l z) • a z - l z • V z.2 ≠ c • V z.2) ∧
      (1 - l z) • a z - l z • V z.2 ≠ 0 := fun z => by
    have h1 : z.2 ∈ U → ∀ c : ℝ, 0 ≤ c → (1 - l z) • a z - l z • V z.2 ≠ c • V z.2 :=
        fun hzU c hc h => by
      rcases (hl z).2.eq_or_lt with h2 | h2
      · rw [h2, sub_self, zero_smul, zero_sub, one_smul] at h
        have h3 : (1 + c) • V z.2 = 0 := by rw [add_smul, one_smul, ← h, add_neg_cancel]
        exact smul_ne_zero (by positivity) (hV0 z.2 hzU) h3
      · have hz : z ∈ G := by
          by_contra hz
          exact h2.ne (hl1 hz)
        have h3 : a z = ((c + l z) / (1 - l z)) • V z.2 := by
          rw [div_eq_inv_mul, mul_smul, add_smul, ← sub_eq_iff_eq_add.1 h,
            inv_smul_smul₀ (sub_pos.2 h2).ne']
        exact (hG z hz).1.2 hzU _ (div_nonneg (add_nonneg hc (hl z).1) (sub_pos.2 h2).le) h3
    refine ⟨h1, fun h => ?_⟩
    by_cases hzU : z.2 ∈ U
    · exact h1 hzU 0 le_rfl (by rw [h, zero_smul])
    · have h2 : z ∈ O := hZO (.inl (hUC _ hzU))
      exact (hG z (hOG (subset_closure h2))).1.1 ((heq z h2).symm.trans h)
  refine ⟨fun z => (1 - l z) • a z - l z • V z.2, continuous_iff_continuousAt.2 fun z => ?_,
    fun z => (key z).2, fun p => heq _ (hZO (.inr rfl)), fun p hp => ?_,
    fun t p hp => (key (t, p)).1 hp, fun p hp => ?_⟩
  · by_cases hz : z.2 ∈ U
    · exact ((continuous_const.sub l.continuous).smul ha).continuousAt.sub
        (l.continuous.continuousAt.smul (hVc z hz))
    · exact ha.continuousAt.congr (eventually_of_mem (hO.mem_nhds (hZO (.inl (hUC _ hz))))
        fun w hw => (heq w hw).symm)
  · have h1 : ∀ᶠ q in 𝓝 p, ∀ t ∈ (univ : Set I), (t, q) ∈ O :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
        (continuous_snd.prodMk continuous_fst).continuousAt.eventually_mem (x := (p, t))
          (hO.mem_nhds (hZO (.inl hp)))
    filter_upwards [h1] with q hq t using heq _ (hq t (mem_univ t))
  · have h1 : ((1 : I), p) ∉ G := fun h => (hG _ h).2 ⟨rfl, hp⟩
    have h2 : l (1, p) = 1 := hl1 h1
    simp [h2]

/-- **A field is turned to a given one on discs** and to `-V` on a part `A` of the side, while it
stays as it is near a given set `C`, which contains the surface. -/
theorem exists_field_turn_discs [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, closedBall 0 1 ×ˢ {0} ⊆ (e j).source)
    (hd : Pairwise fun i j =>
      Disjoint (e i '' (closedBall 0 1 ×ˢ {0})) (e j '' (closedBall 0 1 ×ˢ {0})))
    (hU : IsOpen U) (hUd : ∀ j, Disjoint U (e j '' (closedBall 0 1 ×ˢ {0})))
    (hUn : ∀ j, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ z, ‖z‖ < 1 → e j (z, s) ∈ U)
    {L : Fin g → M → E ≃L[ℝ] ℂ × ℝ}
    (hL : ∀ j, ContinuousOn (fun p => (L j p : E →L[ℝ] ℂ × ℝ)) (e j).target)
    (hb : Continuous b) (hb0 : ∀ p, b p ≠ 0) (hV : ContinuousOn V U) (hV0 : ∀ p ∈ U, V p ≠ 0)
    (hbV : ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b p ≠ c • V p) {v : Fin g → ℝ → ℂ → E}
    (hv : ∀ j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      Tendsto V (𝓝[discSide U (e j) ε] e j (z, 0)) (𝓝 (v j ε z)) ∧
        0 < ε * (L j (e j (z, 0)) (v j ε z)).2 ∧ ∀ c : ℝ, 0 ≤ c → b (e j (z, 0)) ≠ c • v j ε z)
    {w : Fin g → ℂ → ℂ} (hw : ∀ j, ContinuousOn (w j) (ball 0 1))
    (hw0 : ∀ j, ∀ z ∈ ball 0 1, w j z ≠ 0) {C A : Set M} (hC : IsClosed C)
    (hCd : ∀ j z, ‖z‖ = 1 → e j (z, 0) ∈ C)
    (hUC : ∀ p ∉ U, p ∈ C ∨ ∃ j z, ‖z‖ < 1 ∧ e j (z, 0) = p) {μ : M → ℝ} (hμ : Continuous μ)
    (hμC : ∀ᶠ p in 𝓝ˢ C, μ p = 0) (hA : IsClosed A) (hAU : A ⊆ U) (hAC : Disjoint A C) :
    ∃ b' : I × M → E, Continuous b' ∧ (∀ q, b' q ≠ 0) ∧ (∀ p, b' (0, p) = b p) ∧
      (∀ p ∈ C, ∀ᶠ q in 𝓝 p, ∀ t, b' (t, q) = b q) ∧
      (∀ t, ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b' (t, p) ≠ c • V p) ∧
      (∀ t j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ c : ℝ, 0 ≤ c →
        b' (t, e j (z, 0)) ≠ c • v j ε z) ∧
      (∀ j z, ‖z‖ ≤ 1 → μ (e j (z, 0)) = 1 →
        b' (1, e j (z, 0)) = (L j (e j (z, 0))).symm (w j z, 0)) ∧
      ∀ p ∈ A, b' (1, p) = -V p := by
  have hec (j : Fin g) (z : ℂ) (hz : ‖z‖ ≤ 1) : (z, (0 : ℝ)) ∈ (e j).source :=
    he j ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  -- near the circles nothing is changed
  have hrim (j : Fin g) : ∃ s, 0 < s ∧ s < 1 ∧ ∀ z, s ≤ ‖z‖ → ‖z‖ ≤ 1 → μ (e j (z, 0)) = 0 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 1, ∀ z ∈ sphere (0 : ℂ) 1, μ (e j (s • z, 0)) = 0 := by
      refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun z hz => ?_
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have h2 : ContinuousAt (fun x : ℝ × ℂ => e j (x.1 • x.2, 0)) (1, z) :=
        ContinuousAt.comp_of_eq (g := e j) (y := (z, 0)) ((e j).continuousAt (hec j z hz1.le))
          (by fun_prop) (by simp)
      refine h2.eventually (p := fun q => μ q = 0) ?_
      simpa using eventually_nhdsSet_iff_forall.1 hμC _ (hCd j z hz1)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max (1 / 2) (1 - ε / 2), by positivity, by simp [hε]; norm_num, fun z h3 h4 => ?_⟩
    have h5 : 1 / 2 ≤ ‖z‖ ∧ 1 - ε / 2 ≤ ‖z‖ := max_le_iff.1 h3
    have h6 : ‖z‖ ≠ 0 := by linarith [h5.1]
    have h7 := h2 (y := ‖z‖) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h5.2])
      (‖z‖⁻¹ • z) (by simp [h6])
    simpa only [smul_smul, mul_inv_cancel₀ h6, one_smul] using h7
  choose s hs0 hs hμs using hrim
  have hs1 (j : Fin g) : closedBall (0 : ℂ) (s j) ⊆ ball 0 1 := closedBall_subset_ball (hs j)
  choose K δ hK hKC hKU hδ hδK hδ0 hδw hδv using fun j =>
    exists_field_turn_disc (he j) (hUn j) (hL j) hb (hv j) (hs0 j) (hs j) ((hw j).mono (hs1 j))
      (fun z hz => hw0 j z (hs1 j hz)) hμ (hμs j) hC hμC
  let a : I × M → E := fun q => b q.2 + ∑ j, δ j q
  have ha : Continuous a :=
    (hb.comp continuous_snd).add (continuous_finsetSum _ fun j _ => hδ j)
  have hdisc {j : Fin g} {z : ℂ} (hz : ‖z‖ < 1) : e j (z, 0) ∈ e j '' (closedBall 0 1 ×ˢ {0}) :=
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hfix (p : M) (hp : p ∈ C) : ∀ᶠ q in 𝓝 p, ∀ t, a (t, q) = b q := by
    have h1 : ∀ᶠ q in 𝓝 p, ∀ j, q ∉ K j := eventually_all.2 fun j =>
      (hK j).isOpen_compl.mem_nhds (disjoint_right.1 (hKC j) hp)
    filter_upwards [h1] with q hq t
    simp only [a, Finset.sum_eq_zero fun j _ => hδK j t q (hq j), add_zero]
  -- near the discs
  have hnear (t : I) (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) :
      ∀ᶠ q in 𝓝 (t, e j (z, 0)), a q = b q.2 + δ j q := by
    have h1 : ∀ᶠ q in 𝓝 (t, e j (z, 0)), ∀ i ≠ j, q.2 ∉ K i := eventually_all.2 fun i => by
      by_cases hij : i = j
      · exact .of_forall fun q h => (h hij).elim
      · refine (continuousAt_snd.eventually ((hK i).isOpen_compl.mem_nhds fun h => ?_)).mono
          fun q hq _ => hq
        refine (hKU i h).elim (fun h => disjoint_left.1 (hUd j) h (hdisc hz)) fun h => ?_
        exact disjoint_left.1 (hd hij)
          (image_mono (prod_mono_left ((hs1 i).trans ball_subset_closedBall)) h) (hdisc hz)
    filter_upwards [h1] with q hq
    simp only [a]
    rw [Finset.sum_eq_single j (fun i _ hi => hδK i q.1 q.2 (hq i hi)) (by simp)]
  have hav (t : I) (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (c : ℝ)
      (hc : 0 ≤ c) : a (t, e j (z, 0)) ≠ c • v j ε z := by
    rw [(hnear t j z hz).self_of_nhds]
    exact hδv j t z hz ε hε c hc
  have hoff (t : I) (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) :
      ∀ᶠ q in 𝓝 (t, e j (z, 0)), q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → a q ≠ c • V q.2 := by
    have h1 (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∀ᶠ q in 𝓝 (t, e j (z, 0)), q.2 ∈ discSide U (e j) ε →
        ∀ c : ℝ, 0 ≤ c → a q ≠ c • V q.2 := by
      obtain ⟨h5, h5', -⟩ := hv j z hz ε hε
      have h6 : v j ε z ≠ 0 := fun h6 => by simp [h6] at h5'
      have h7 : Tendsto (fun q : I × M => V q.2)
          (𝓝[{q | q.2 ∈ discSide U (e j) ε}] (t, e j (z, 0))) (𝓝 (v j ε z)) :=
        h5.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin)
      have h8 := (h7.norm.smul (ha.tendsto _ |>.mono_left nhdsWithin_le_nhds)).sub
        ((ha.norm.tendsto _ |>.mono_left nhdsWithin_le_nhds).smul h7)
      have h9 := eventually_nhdsWithin_iff.1 ((h8.eventually_ne
        ((forall_ne_smul_iff h6).1 (hav t j z hz ε hε))).and (h7.eventually_ne h6))
      filter_upwards [h9] with q hq hqW
      exact (forall_ne_smul_iff (hq hqW).2).2 (hq hqW).1
    have h2 : ∀ᶠ q : I × M in 𝓝 (t, e j (z, 0)), q.2 ∈ (e j).target ∧ ‖((e j).symm q.2).1‖ < 1 := by
      have h5 := (e j).map_source (hec j z hz.le)
      have h6 : ContinuousAt (fun q : I × M => (e j).symm q.2) (t, e j (z, 0)) :=
        ContinuousAt.comp (g := (e j).symm) (f := Prod.snd) (x := (t, e j (z, 0)))
          ((e j).continuousAt_symm h5) continuousAt_snd
      refine (continuousAt_snd.eventually ((e j).open_target.mem_nhds h5)).and
        (h6.fst.norm.eventually_lt continuousAt_const ?_)
      rw [(e j).left_inv (hec j z hz.le)]
      exact hz
    filter_upwards [h1 1 (.inl rfl), h1 (-1) (.inr rfl), h2] with q h6 h7 h8 hqU
    rcases lt_trichotomy ((e j).symm q.2).2 0 with h9 | h9 | h9
    · exact h7 ⟨hqU, by linarith⟩
    · refine (disjoint_left.1 (hUd j) hqU ?_).elim
      have h10 := hdisc (j := j) h8.2
      rwa [show (((e j).symm q.2).1, (0 : ℝ)) = (e j).symm q.2 from Prod.ext rfl h9.symm,
        (e j).right_inv h8.1] at h10
    · exact h6 ⟨hqU, by linarith⟩
  have ha0 (p : M) : a (0, p) = b p := by
    simp only [a, Finset.sum_eq_zero fun j _ => hδ0 j p, add_zero]
  obtain ⟨b', hb', hb'0, h0, h1, h2, h3⟩ := exists_field_turn_side hU hV hV0 ha
    (fun p hp c hc => by rw [ha0]; exact hbV p hp c hc) (C := Uᶜ ∪ C) (hU.isClosed_compl.union hC)
    (fun p hp => .inl hp) hA
    (disjoint_union_right.2 ⟨disjoint_compl_right_iff_subset.2 hAU, hAC⟩) fun t p hp => by
      by_cases h : p ∈ C
      · have h1 := hfix p h
        refine ⟨by rw [h1.self_of_nhds]; exact hb0 p, ?_⟩
        filter_upwards [continuousAt_snd.eventually h1] with q hq hqU c hc
        rw [hq q.1]
        exact hbV _ hqU c hc
      · obtain ⟨j, z, hz, rfl⟩ := (hUC p (hp.resolve_right h)).resolve_left h
        exact ⟨fun h => hav t j z hz 1 (.inl rfl) 0 le_rfl (by rw [h, zero_smul]), hoff t j z hz⟩
  have hbd (t : I) (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) : b' (t, e j (z, 0)) = a (t, e j (z, 0)) :=
    (h1 _ (.inl fun h => disjoint_left.1 (hUd j) h (hdisc hz))).self_of_nhds t
  refine ⟨b', hb', hb'0, fun p => (h0 p).trans (ha0 p), fun p hp => ?_, h2,
    fun t j z hz ε hε c hc => ?_, fun j z hz hz1 => ?_, h3⟩
  · filter_upwards [h1 p (.inr hp), hfix p hp] with q hq hq' t
    rw [hq t, hq' t]
  · rw [hbd t j z hz]
    exact hav t j z hz ε hε c hc
  · have hz' : ‖z‖ < 1 := by
      by_contra! h
      exact zero_ne_one ((hμs j z ((hs j).le.trans h) hz).symm.trans hz1)
    rw [hbd 1 j z hz', (hnear 1 j z hz').self_of_nhds]
    exact hδw j z hz hz1

end FurtherProofs.KuperbergFramed
