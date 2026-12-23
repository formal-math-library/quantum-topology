/-
The small triangle at a crossing of the first curve with a lower circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleWindowRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallStrip

/-!
# The small triangle at a crossing of the meridian's curve

A crossing of the first curve lies in the strip of one window: a crossing of a strand in the zone
of the turns of its window, a crossing of a place and a residue in the gap before the next one.
For a small translation it bounds with the corner of that window and the matched crossing of the
second curve a triangle in the strip.

## Main definitions

* `KnotFloer.SurgeryFormula.smallStrand`: the strand of the window of a crossing.
* `KnotFloer.SurgeryFormula.cornerParam`: the parameter of the corner on a strand.
* `KnotFloer.SurgeryFormula.stripRegion`: the strips.

## Main results

* `KnotFloer.SurgeryFormula.exists_crossing_region`: the triangle.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The strand in the window of the corner of a crossing: its own, or the one that follows the gap
of its residue. -/
def smallStrand {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {F : WindingFrame S (d + 1)} {L : ℤ → ℝ → ℝ} {q : ℕ} (n : ℤ) {P : Type*} :
    Crossing F L q P → ℤ
  | .inl z => z.1.2.1
  | .inr z => (z.2 : ℕ) + n

/-- The parameter of the first corner on the strand `j` of the first curve. -/
def cornerParam (a₀ δ₀ : ℝ) (q : ℕ) (n : ℤ) (m a : ℕ) (c : ℝ) (j : ℤ) : Circle :=
  strandParam a₀ δ₀ q n j (cornerHeight m a c)

/-- The strips: the points between the axis and the graphs, lower than `r`, from the height
`-5 / 8` of a window to the corner of the next. -/
def stripRegion {S : Type} (G : ℝ × ℝ → S) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (m a : ℕ)
    (ε b c ρ r : ℝ) : Set S :=
  {p | ∃ (w : ℤ) (x : ℝ × ℝ), G x = p ∧
    (q : ℝ) * x.1 ∈ stripZone a₀ δ₀ (cornerHeight m a c) w ∧
    a₀ + (w - 1) * (2 * π) + δ₀ * (5 / 8) ≤ q * x.1 ∧
    |x.2| ≤ |stripHeight a₀ δ₀ σ q n m a ε b c ρ w x.1| ∧ |x.2| < r}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ ρ : ℝ} {γ δ : Circle → S}
  {G : ℝ × ℝ → S}

/-- **The triangle at a crossing in a strip.**  For a crossing in the strip of the window `w`
with margins and a bound `e`, and a small translation, a region runs from it to the corner and to
a crossing of the second curve with the same lower circle nearer than `e`. -/
theorem exists_region_of_window (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G) {r₀ : ℝ} (hr₀ : 0 < r₀) {y : ℝ}
    {w : ℤ} (hy : (q : ℝ) * y ∈
      Icc (a₀ + (w - 1) * (2 * π) + δ₀ * (3 / 4)) (a₀ + w * (2 * π) - δ₀ * (5 / 8)))
    {i : Fin (t + 1)} (hi : G (y, 0) ∈ range (F.lower i)) {e : ℝ} (he : 0 < e) :
    ∃ c₁ > 0, ∀ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ → -c < c₁ →
      ∃ (y₁ : ℝ) (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φc : OpenPartialHomeomorph S ℂ),
        |y₁ - y| < e ∧ δ (Circle.exp y₁) ∈ range (F.lower i) ∧
        HS.IsTranslateRegion (circleSet F.lower) (F.lower i) γ δ K E Φ Ψ φc ∧
        K ⊆ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧ Ψ (-Complex.I) = G (y, 0) ∧
        Ψ Complex.I = δ (Circle.exp y₁) ∧
        Ψ (-1) = G ((a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) / q, 0) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hγ.strands.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hγ.strands.pos
  have hδ := hγ.frame.pos
  have hπ := Real.pi_gt_three
  have hS := (hγ.strands.isAngleStrands hγ.frame hγ.injective).isSlopeLevel (a₀ := a₀)
    hγ.frame.pos hγ.frame.le_one
  have hax : ∀ s, γ (Circle.exp s) = G (s, 0) :=
    hG.apply_zero hγ.injective hS hγ.curve.apply_eq
  obtain ⟨u₀, hu₀⟩ := hi
  obtain ⟨v₀, rfl⟩ := Circle.exp_surjective u₀
  -- the crossing is transverse
  obtain ⟨η', P', hle, hP'⟩ := hγ.gap.exists_band
  have hcr := hγ.curve.crosses_lower hγ.strands hγ.frame hγ.injective hP'
    (fun j => (hγ.slots j).imp fun k hk => hk.trans_le hle) hγ.steep (hu₀.trans (hax y).symm)
  have hlow : IsCurveFamily F.lower := F.isCurveFamily_lower
  have htr : signedArea (curveVelocity (fun θ => F.lower i (Circle.exp θ)) v₀)
      (Isotopy.bandDeriv G (y, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0 := by
    rw [RegionIndex.curveVelocity_comp_exp (hlow.contMDiff i), ← hG.isBand.velocity_eq
      ((hγ.curve.isSmoothEmbedding.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (q := fun s => (s, (0 : ℝ))) ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ)))
      (Eventually.of_forall hax), ← im_conj_mul_eq_signedArea]
    exact hcr
  have hb : 0 < δ₀ / (8 * q) := by positivity
  obtain ⟨σ', η₁, r₁, Ls, hη₁, -, hσ⟩ :=
    exists_isStrand_band hG.isBand hlow hu₀ htr (lt_min he hb)
  have hη₁b : (q : ℝ) * η₁ ≤ δ₀ / 8 := by
    have := mul_le_mul_of_nonneg_left (hη₁.trans (min_le_right _ _)) hq.le
    rwa [show (q : ℝ) * (δ₀ / (8 * q)) = δ₀ / 8 by field_simp] at this
  have hη₁0 := hσ.width_pos
  set r := min r₁ (min r₀ (1 / 2))
  have hr : 0 < r := lt_min hσ.height_pos (lt_min hr₀ (by norm_num))
  have hr1 : r < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  set M := min r (1 / (|Ls| + 1))
  obtain ⟨c₁, hc₁, hsmall⟩ :=
    exists_stripHeight_small hγ hε hεq hG.pos (lt_min hr (by positivity) : 0 < M)
  refine ⟨c₁, hc₁, fun m a c φ δ D hc => ?_⟩
  set θ₀ := cornerHeight m a c
  obtain ⟨hθ₀, -⟩ := D.cornerHeight_spec
  set h := stripHeight a₀ δ₀ σ q n m a ε b c ρ w with hh
  set yΘ := (a₀ + w * (2 * π) - δ₀ * θ₀) / q with hyΘ
  have hqyΘ : (q : ℝ) * yΘ = a₀ + w * (2 * π) - δ₀ * θ₀ := mul_div_cancel₀ _ hq.ne'
  have hθ₀' : δ₀ * θ₀ < δ₀ * (1 / 2) := mul_lt_mul_of_pos_left hθ₀.2 hδ
  have hyR : y + η₁ < yΘ := lt_of_mul_lt_mul_left
    (by rw [mul_add, hqyΘ]; linarith [hy.2]) hq.le
  have hzone : ∀ s ∈ Icc (y - η₁) yΘ, (q : ℝ) * s ∈ stripZone a₀ δ₀ θ₀ w ∧
      a₀ + (w - 1) * (2 * π) + δ₀ * (5 / 8) ≤ q * s := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_left hs.1 hq.le
    have h2 := mul_le_mul_of_nonneg_left hs.2 hq.le
    rw [hqyΘ] at h2
    rw [mul_sub] at h1
    exact ⟨⟨by linarith [hy.1], h2⟩, by linarith [hy.1]⟩
  have hh1 : ∀ s ∈ Icc (y - η₁) yΘ, |h s| < r := fun s hs =>
    (((hsmall m a c φ δ D hc w s).1) (hzone s hs).1).trans_le (min_le_left _ _)
  have hh1' : ∀ s ∈ Icc (y - η₁) yΘ, |h s| < 1 := fun s hs => (hh1 s hs).trans hr1
  obtain ⟨h0, hslope⟩ := D.deriv_stripHeight_corner_pos hG hqyΘ
  have hhd := D.contDiff_stripHeight (ρ := ρ) w
  have hlowall : ∀ (w : ℤ) (s : ℝ), (q : ℝ) * s ∈ stripZone a₀ δ₀ θ₀ w →
      |stripHeight a₀ δ₀ σ q n m a ε b c ρ w s| < 1 := fun w' s hs =>
    ((hsmall m a c φ δ D hc w' s).1 hs).trans_le ((min_le_left _ _).trans hr1.le)
  have hσr := hσ.mono hr (min_le_left _ _)
  -- the second vertex
  have hsub : ∀ s ∈ Icc (y - η₁) (y + η₁), s ∈ Icc (y - η₁) yΘ := fun s hs =>
    ⟨hs.1, hs.2.trans hyR.le⟩
  have hσc : ContinuousOn σ' (Ioo (-r) r) := fun s hs =>
    (hσr.differentiableAt s hs).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun s => s - σ' (h s)) (Icc (y - η₁) (y + η₁)) :=
    continuousOn_id.sub (hσc.comp hhd.continuous.continuousOn fun s hs =>
      abs_lt.1 (hh1 s (hsub s hs)))
  have hnear : ∀ s ∈ Icc (y - η₁) (y + η₁), |σ' (h s) - y| < η₁ := fun s hs =>
    hσr.near _ (abs_lt.1 (hh1 s (hsub s hs)))
  obtain ⟨y₁, hy₁, hy₁0⟩ := intermediate_value_Ioo (by linarith) hfc
    (show (0 : ℝ) ∈ Ioo ((y - η₁) - σ' (h (y - η₁))) ((y + η₁) - σ' (h (y + η₁))) from
      ⟨by linarith [(abs_lt.1 (hnear (y - η₁) ⟨le_rfl, by linarith⟩)).1],
        by linarith [(abs_lt.1 (hnear (y + η₁) ⟨by linarith, le_rfl⟩)).2]⟩)
  simp only at hy₁0
  have hy₁abs : |y₁ - y| < η₁ := abs_lt.2 ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  have hy₁I := hsub y₁ (Ioo_subset_Icc_self hy₁)
  have hδy₁ : δ (Circle.exp y₁) = G (y₁, h y₁) := D.second_apply hG (hh1' y₁ hy₁I)
  have hp₁a : G (y₁, h y₁) ∈ range (F.lower i) := by
    have := hσr.mem (h y₁) (abs_lt.1 (hh1 y₁ hy₁I))
    rwa [show σ' (h y₁) = y₁ by linarith] at this
  -- the region
  set lo := y - η₁ - δ₀ / (4 * q)
  set hi' := yΘ + δ₀ / (4 * q)
  have hd4 : (q : ℝ) * (δ₀ / (4 * q)) = δ₀ / 4 := by field_simp
  have hd40 : 0 < δ₀ / (4 * q) := by positivity
  have hlen : hi' - lo < 2 * π := by
    refine lt_of_mul_lt_mul_left ?_ hq.le
    have h1 : (q : ℝ) * (hi' - lo) =
        q * yΘ - q * y + q * η₁ + 2 * (q * (δ₀ / (4 * q))) := by ring
    rw [h1, hqyΘ, hd4]
    nlinarith [hy.1, hθ₀.1]
  obtain ⟨R, E, Φ, Ψ, φc, hR, hRsub, hx, hv, hΘ⟩ := exists_windowRegion (G := G) (lo := lo)
    (hi := hi') (L := y - η₁) (R := yΘ) (ρ := (1 : ℝ))
    (fun p hp => hG.isBand.isLocalDiffeomorphAt p (abs_lt.2 hp.2))
    (fun p hp p' hp' e' => hG.isBand.eq_of_abs_lt (abs_lt.2 hp.2) (abs_lt.2 hp'.2) e'
      (abs_lt.2 ⟨by linarith [hp.1.1, hp'.1.2], by linarith [hp.1.2, hp'.1.1]⟩))
    (fun p hp => hG.bandArea_pos hγ.frame hγ.injective
      (hγ.strands.isAngleStrands hγ.frame hγ.injective) (abs_lt.2 hp.2))
    (by linarith) (by linarith) hlow hσr hr1
    (fun s hs => hsub s hs) (θ := yΘ) ⟨by linarith, le_rfl⟩
    (by rw [abs_of_neg (by linarith)]; linarith) (h := h) (hhd.of_le (by simp)) h0 hslope
    (fun s hs hne => by
      have hlt : s < yΘ := hs.2.lt_of_ne hne
      obtain ⟨h1, h2⟩ := D.stripHeight_nonpos hG.pos (hzone s hs).1
      refine mul_pos_of_neg_of_neg (sub_neg.2 hlt) (h1.lt_of_ne fun e' => hne ?_)
      have := h2.1 e'
      rw [← hqyΘ] at this
      exact mul_left_cancel₀ hq.ne' this)
    hh1
    (fun s hs => by
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      have h1 := mul_lt_mul_of_pos_left hs1 hq
      have h2 := mul_lt_mul_of_pos_left hs2 hq
      have hM := ((hsmall m a c φ δ D hc w s).2 ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_le
        (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_left (le_abs_self Ls) (abs_nonneg _)).trans_lt ?_
      rw [lt_div_iff₀ (by positivity), mul_add, mul_one] at hM
      linarith [abs_nonneg (deriv h s)])
    (β := γ) (γ := δ)
    (fun s _ => HS.runsAlong_of_graph (w := fun _ => (0 : ℝ)) (Eventually.of_forall hax)
      (hasDerivAt_const s 0))
    (fun s hs => HS.runsAlong_of_graph
      ((hhd.continuous.abs.continuousAt.eventually_lt_const (hh1' s hs)).mono
        fun z hz => D.second_apply hG hz)
      ((hhd.differentiable (by simp) s).hasDerivAt))
    (fun p hp hpβ => D.first_only hG ((abs_lt.2 hp.2).trans hr1) hpβ)
    (fun p hp hpγ => D.eq_stripHeight_of_mem hG hlowall (hzone p.1 hp.1).1
      ((abs_lt.2 hp.2).trans hr1) hpγ)
    (p₁ := (y₁, h y₁)) hy₁abs (hh1 y₁ hy₁I) hp₁a ⟨_, hδy₁⟩
  refine ⟨y₁, R, E, Φ, Ψ, φc, hy₁abs.trans_le (hη₁.trans (min_le_left _ _)), hδy₁ ▸ hp₁a, hR,
    fun p hp => ?_, hx, hv.trans hδy₁.symm, hΘ⟩
  obtain ⟨x, ⟨hxI, hxh, hxr⟩, rfl⟩ := hRsub hp
  exact ⟨w, x, rfl, (hzone x.1 hxI).1, (hzone x.1 hxI).2, hxh,
    hxr.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩

variable {P : Type*} [Finite P] {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}

/-- **The small triangle at a crossing** of the meridian's curve with a lower circle. -/
theorem exists_crossing_region (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P) {i : Fin (t + 1)}
    (hi : γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z) ∈
      range (F.lower i)) :
    ∃ c₁ > 0, ∀ (m a : ℕ) [NeZero m] (c φ : ℝ) (δ : Circle → S)
      (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ), -c < c₁ →
      ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φc : OpenPartialHomeomorph S ℂ),
        HS.IsTranslateRegion (circleSet F.lower) (F.lower i) γ δ K E Φ Ψ φc ∧
        K ⊆ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧
        Ψ (-Complex.I) =
          γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z) ∧
        Ψ (-1) = γ (cornerParam a₀ δ₀ q n m a c (smallStrand n z)) ∧
        Ψ Complex.I = δ (crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
          (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inl z))) := by
  by_cases hex : ∃ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ
  swap
  · exact ⟨1, one_pos, fun m a _ c φ δ D _ => absurd ⟨m, a, c, φ, δ, D⟩ hex⟩
  obtain ⟨m₁, a₁, c₀, φ₁, δ₁, D₀⟩ := hex
  have hq : (0 : ℝ) < q := by exact_mod_cast hγ.strands.pos
  have hδ := hγ.frame.pos
  have hb0 : ∀ r : Fin q, |b - F.s₀ + ε * (r : ℕ)| ≤ η / 2 := fun r => by
    simpa using D₀.residue_near hη (d := 0) ⟨D₀.neg.le, le_rfl⟩ r
  have hS := (hγ.strands.isAngleStrands hγ.frame hγ.injective).isSlopeLevel (a₀ := a₀)
    hγ.frame.pos hγ.frame.le_one
  have hax : ∀ s, γ (Circle.exp s) = G (s, 0) :=
    hG.apply_zero hγ.injective hS hγ.curve.apply_eq
  have hcorner : ∀ (w : ℤ) {j l : ℤ}, j = n * w + l * q → ∀ θ,
      G ((a₀ + w * (2 * π) - δ₀ * θ) / q, 0) = γ (strandParam a₀ δ₀ q n j θ) :=
    fun w j l hj θ => by
      rw [← hax, strandParam, show a₀ + w * (2 * π) - δ₀ * θ = a₀ - δ₀ * θ + w * (2 * π) by ring,
        hγ.exp_window_eq hj]
      congr 2
      ring
  rcases z with ⟨⟨w₀, j, θ⟩, hθ, hlev, hl⟩ | ⟨p, r⟩
  · -- a strand in the zone of the turns
    obtain ⟨i', hi'⟩ := hlev
    simp only at hl hi' hθ
    set x := coreLevel F.s₀ w₀
    have hx : x ∈ F.level F.μ i :=
      ((hγ.crossingParam_mem hX hb0 (.inl ⟨(w₀, j, θ), hθ, ⟨i', hi'⟩, hl⟩)).1 i _ rfl).1 hi
    obtain ⟨hθ', -⟩ := D₀.turn_cases hi' (d := 0) ⟨D₀.neg.le, le_rfl⟩ (j := j) (θ := θ)
      (by simpa using hl)
    set W := strandWindow q n j
    set y := (a₀ + W * (2 * π) - δ₀ * θ) / q
    have hqy : (q : ℝ) * y = a₀ + W * (2 * π) - δ₀ * θ := mul_div_cancel₀ _ hq.ne'
    obtain ⟨g, hg, hiso⟩ := Metric.eventually_nhds_iff.1 ((F.isRadial F.μ).discrete i x hx)
    obtain ⟨e₁, he₁, hlev₁⟩ := Metric.continuousAt_iff.1
      ((contDiff_turnLevel (q := q) (n := n) (ε := ε) (j := j)).continuous.continuousAt (x := θ))
      (g / 2) (half_pos hg)
    set e₂ := min e₁ (min (θ - 5 / 8) (3 / 4 - θ))
    have he₂ : 0 < e₂ := lt_min he₁ (lt_min (by linarith [hθ'.1]) (by linarith [hθ'.2]))
    obtain ⟨c₁, hc₁, hreg⟩ := exists_region_of_window hγ D₀.width_pos D₀.width_le hG hr₀
      (y := y) (w := W) (by
        rw [hqy]
        constructor <;> nlinarith [hθ'.1, hθ'.2, Real.pi_gt_three, hγ.frame.le_one])
      (i := i) (by rw [← hax]; exact hi) (e := δ₀ * e₂ / q) (by positivity)
    refine ⟨min c₁ (g / 2), lt_min hc₁ (half_pos hg), fun m a _ c φ δ D hc => ?_⟩
    obtain ⟨y₁, R, E, Φ, Ψ, φc, hy₁, hy₁i, hR, hsub, hv0, hv1, hvΘ⟩ :=
      hreg m a c φ δ D (hc.trans_le (min_le_left _ _))
    set θ₁ := -((q : ℝ) * y₁ - a₀ - W * (2 * π)) / δ₀
    have hθ₁θ : |θ₁ - θ| < e₂ := by
      have h1 : θ₁ - θ = -(q * (y₁ - y)) / δ₀ := by
        rw [mul_sub, hqy]
        simp only [θ₁]
        field_simp
        ring
      rw [h1, abs_div, abs_neg, abs_mul, abs_of_pos hq, abs_of_pos hδ, div_lt_iff₀ hδ,
        mul_comm e₂, mul_comm (q : ℝ), ← lt_div_iff₀ hq]
      exact hy₁
    have hθ₁ : θ₁ ∈ Ioo (5 / 8 : ℝ) (3 / 4) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hθ₁θ.trans_le (min_le_right _ _))
      exact ⟨by linarith [min_le_left (θ - 5 / 8) (3 / 4 - θ)],
        by linarith [min_le_right (θ - 5 / 8) (3 / 4 - θ)]⟩
    have habs : |θ₁| < 3 / 4 := abs_lt.2 ⟨by linarith [hθ₁.1], hθ₁.2⟩
    have hexp : Circle.exp y₁ = strandParam a₀ δ₀ q (n + q * m) (j + m * q) θ₁ := by
      have e := D.second.exp_window_eq (n := W) (l := strandTurns q n j + m - m * W)
        (j := j + m * q) (by linear_combination -(strandWindow_spec hγ.strands.coprime j))
        (a₀ - δ₀ * θ₁)
      rw [strandParam, show a₀ + (strandWindow q (n + q * m) (j + m * q)) * (2 * π) - δ₀ * θ₁ =
        a₀ - δ₀ * θ₁ + (strandWindow q (n + q * m) (j + m * q)) * (2 * π) by ring, ← e]
      congr 1
      simp only [θ₁]
      field_simp
      ring
    have hlev' : b + c + turnLevel q n ε j θ₁ ∈ F.level F.μ i := by
      rw [hexp, D.second.apply_strandParam _ habs.le,
        twistLevel_of_ge hγ.strands.pos (by linarith [hθ₁.1]), add_sub_cancel_right] at hy₁i
      exact ((F.isRadial F.μ).mem_iff i (_, θ₁) (habs.trans (by norm_num))).1 hy₁i
    have heq : b + c + turnLevel q n ε j θ₁ = x := hiso (by
      rw [Real.dist_eq, ← hl]
      have h1 := hlev₁ (x := θ₁) (by rw [Real.dist_eq]; exact hθ₁θ.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at h1
      obtain ⟨a1, a2⟩ := abs_lt.1 h1
      refine abs_lt.2 ⟨?_, ?_⟩ <;>
        linarith [hc.trans_le (min_le_right c₁ (g / 2)), D.neg]) hlev'
    refine ⟨R, E, Φ, Ψ, φc, hR, hsub, hv0.trans (hax y).symm, ?_, hv1.trans ?_⟩
    · rw [hvΘ]
      exact hcorner W (j := j) (l := strandTurns q n j)
        (strandWindow_spec hγ.strands.coprime j).symm _
    · rw [hexp]
      simp only [IsTwistedSystem.twistCrossing, crossingParam]
      have hu : x - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n)) := by
        simpa using (D.turn_cases hi' (d := 0) ⟨D.neg.le, le_rfl⟩ (j := j) (θ := θ)
          (by simpa using hl)).2
      obtain ⟨h1, h2⟩ := D.turnHeight_spec hi' hu
      rw [twistLevel_of_ge hγ.strands.pos (by linarith [h1.1]), add_sub_cancel_right] at h2
      rw [(existsUnique_turnLevel ((D.translate_mem_uIoo hi').2 hu)).unique ⟨hθ₁, heq⟩ ⟨h1, h2⟩]
  · -- a place between the windows
    set u := b - F.s₀ + ε * (r : ℕ) with hu
    set X₀ := X p u
    have hX₀ := hX.mem p u (hb0 r)
    have hlow : γ (gapParam q n r X₀) ∈ range (F.lower i) := hi
    -- a place is inside the gap
    set W := strandWindow q n (r : ℕ)
    have hend : ∀ (w : ℤ) (j l : ℤ) (θ : ℝ), |θ| ≤ 3 / 4 → j = n * w + l * q →
        gapParam q n r X₀ = Circle.exp ((a₀ + w * (2 * π) - δ₀ * θ) / q) →
        turnLevel q n ε j θ = slotLevel q ε (r : ℕ) → False := by
      intro w j l θ hθ hj hpar hlev
      rw [hpar, hax, hcorner w hj, hγ.apply_strandParam j hθ] at hlow
      have := ((F.isRadial F.μ).mem_iff i (_, θ) (hθ.trans_lt (by norm_num))).1 hlow
      simp only at this
      rw [hlev] at this
      exact D₀.slot_notMem_level _ i this
    have hXlo : a₀ + δ₀ * (3 / 4) < X₀ := hX₀.1.lt_of_ne fun e => hend W (r : ℕ)
      (strandTurns q n (r : ℕ)) (-(3 / 4)) (by norm_num)
      (strandWindow_spec hγ.strands.coprime _).symm
      (by rw [gapParam, show X₀ = a₀ + δ₀ * (3 / 4) from e.symm]; congr 2; ring)
      (turnLevel_of_le (by norm_num))
    have hXhi : X₀ < a₀ + 2 * π - δ₀ * (3 / 4) := hX₀.2.lt_of_ne fun e => hend (W + 1)
      ((r : ℕ) + n) (strandTurns q n (r : ℕ)) (3 / 4) (by norm_num)
      (by linear_combination -(strandWindow_spec hγ.strands.coprime ((r : ℕ) : ℤ)))
      (by rw [gapParam, show X₀ = a₀ + 2 * π - δ₀ * (3 / 4) from e]; congr 2; push_cast; ring)
      (by rw [turnLevel_of_ge le_rfl, add_sub_cancel_right])
    -- the places are apart
    obtain ⟨g, hg, hsep⟩ : ∃ g > 0, ∀ p', |X p' u - X₀| < g → p' = p := by
      have : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ p', |X p' u - X₀| < g → p' = p :=
        eventually_all.2 fun p' => by
          by_cases hp : p' = p
          · exact Eventually.of_forall fun _ _ => hp
          · have hne : 0 < |X p' u - X₀| := abs_pos.2 (sub_ne_zero.2 fun e =>
              hp (hX.injective p' p u (hb0 r) e))
            filter_upwards [Ioo_mem_nhdsGT hne] with g hg h
            linarith [hg.2]
      obtain ⟨g, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨g, h2, h1⟩
    obtain ⟨g', hg', hmove⟩ : ∃ g' > 0, ∀ p' u', |u'| ≤ η / 2 → |u' - u| < g' →
        |X p' u' - X p' u| < g / 2 := by
      have : ∀ᶠ g' in 𝓝[>] (0 : ℝ), ∀ p' u', |u'| ≤ η / 2 → |u' - u| < g' →
          |X p' u' - X p' u| < g / 2 :=
        eventually_all.2 fun p' => by
          obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1
            (hX.continuous p' u (abs_le.1 (hb0 r))) (g / 2) (half_pos hg)
          filter_upwards [Ioo_mem_nhdsGT hd] with g' hg' u' hu' huu
          have h := hd' (abs_le.1 hu') (by rw [Real.dist_eq]; exact huu.trans hg'.2)
          rwa [Real.dist_eq] at h
      obtain ⟨g', h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨g', h2, h1⟩
    set y := (X₀ + W * (2 * π)) / q
    have hqy : (q : ℝ) * y = X₀ + W * (2 * π) := mul_div_cancel₀ _ hq.ne'
    set e₂ := min (g / 2) (min (X₀ - a₀ - δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4) - X₀))
    have he₂ : 0 < e₂ := lt_min (half_pos hg) (lt_min (by linarith) (by linarith))
    obtain ⟨c₁, hc₁, hreg⟩ := exists_region_of_window hγ D₀.width_pos D₀.width_le hG hr₀
      (y := y) (w := W + 1) (by
        rw [hqy]
        push_cast
        constructor <;> linarith)
      (i := i) (by rw [← hax]; exact hi) (e := e₂ / q) (by positivity)
    refine ⟨min c₁ g', lt_min hc₁ hg', fun m a _ c φ δ D hc => ?_⟩
    obtain ⟨y₁, R, E, Φ, Ψ, φc, hy₁, hy₁i, hR, hsub, hv0, hv1, hvΘ⟩ :=
      hreg m a c φ δ D (hc.trans_le (min_le_left _ _))
    set x₁ := (q : ℝ) * y₁ - W * (2 * π)
    have hx₁ : |x₁ - X₀| < e₂ := by
      rw [show x₁ - X₀ = q * (y₁ - y) by rw [mul_sub, hqy]; ring, abs_mul, abs_of_pos hq,
        mul_comm, ← lt_div_iff₀ hq]
      exact hy₁
    have hx₁I : x₁ ∈ gapInterval a₀ δ₀ := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hx₁.trans_le (min_le_right _ _))
      exact ⟨by linarith [min_le_left (X₀ - a₀ - δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4) - X₀)],
        by linarith [min_le_right (X₀ - a₀ - δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4) - X₀)]⟩
    have hexp : Circle.exp y₁ = gapParam q (n + q * m) r x₁ := by
      have e := D.second.exp_window_eq (n := W) (l := strandTurns q n (r : ℕ) - m * W)
        (j := ((r : ℕ) : ℤ))
        (by linear_combination -(strandWindow_spec hγ.strands.coprime ((r : ℕ) : ℤ))) x₁
      rw [gapParam, ← e]
      congr 1
      simp only [x₁]
      field_simp
      ring
    set u' := b + c - F.s₀ + ε * (r : ℕ)
    have hu' : |u'| ≤ η / 2 := D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r
    rw [hexp] at hy₁i
    obtain ⟨p', hp'⟩ := hX.exhaust x₁ u' _ i hx₁I hu' (D.second.apply_gapParam r hx₁I) hy₁i
    obtain rfl : p' = p := hsep p' (by
      have h1 := hmove p' u' hu' (by
        rw [show u' - u = c by simp only [u', hu]; ring, abs_of_neg D.neg]
        linarith [min_le_right c₁ g'])
      rw [hp'] at h1
      obtain ⟨a1, a2⟩ := abs_lt.1 h1
      obtain ⟨b1, b2⟩ := abs_lt.1 (hx₁.trans_le (min_le_left _ _))
      exact abs_lt.2 ⟨by linarith, by linarith⟩)
    refine ⟨R, E, Φ, Ψ, φc, hR, hsub, hv0.trans (hax y).symm, ?_, hv1.trans ?_⟩
    · rw [hvΘ]
      exact hcorner (W + 1) (j := (r : ℕ) + n) (l := strandTurns q n (r : ℕ))
        (by linear_combination -(strandWindow_spec hγ.strands.coprime ((r : ℕ) : ℤ))) _
    · rw [hexp]
      simp only [IsTwistedSystem.twistCrossing, crossingParam]
      rw [hp']

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
