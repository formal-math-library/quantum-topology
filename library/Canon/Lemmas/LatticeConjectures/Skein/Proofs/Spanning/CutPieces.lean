/-
Parameters and framings for the pieces of ribbons cut by boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CutArcs

/-!
# Curves of the pieces outside boxes

A piece of a ribbon outside the boxes is run through by an increasing parameter of `[0, 1]`, with
a framing that is, up to positive multiples and tangent vectors, that of the ribbon, so that at a
crossing it leaves the box vertically at unit speed and at a coupon its framing is unchanged.

## Main results

* `LatticeConjectures.Skein.exists_interval_profile`: a parameter and a framing with given ends.
* `LatticeConjectures.Skein.IsCutData.exists_piece_curve`: the curve of a piece.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open RibbonGraphB.SurfaceDiagram (pieceEnd)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A framing along an interval and framings near its ends that differ from it by positive
multiples and multiples of the velocity glue to one of this kind. -/
theorem exists_framing_glue {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    {F D W₀ W₁ : ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (hW₀ : ContDiff ℝ ∞ W₀)
    (hW₁ : ContDiff ℝ ∞ W₁)
    (h₀ : ∀ t ∈ Ico 0 (δ / 2), ∃ b > (0 : ℝ), ∃ c : ℝ, W₀ t = b • F t + c • D t)
    (h₁ : ∀ t ∈ Ioc (1 - δ / 2) 1, ∃ b > (0 : ℝ), ∃ c : ℝ, W₁ t = b • F t + c • D t) :
    ∃ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ν ∧ ν =ᶠ[𝓝 0] W₀ ∧ ν =ᶠ[𝓝 1] W₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ, ν t = b • F t + c • D t := by
  set χ₀ : ℝ → ℝ := fun t => 1 - smoothStep (δ / 4) (δ / 2) t with hχ₀
  set χ₁ : ℝ → ℝ := smoothStep (1 - δ / 2) (1 - δ / 4) with hχ₁
  set ν : ℝ → ℝ × ℝ × ℝ := fun t => F t + χ₀ t • (W₀ t - F t) + χ₁ t • (W₁ t - F t) with hν
  refine ⟨ν, (hF.add ((contDiff_const.sub (contDiff_smoothStep _ _)).smul (hW₀.sub hF))).add
    ((contDiff_smoothStep _ _).smul (hW₁.sub hF)), ?_, ?_, fun t ht => ?_⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < δ / 4 by linarith)] with s hs
    rw [mem_Iio] at hs
    simp only [hν, hχ₀, hχ₁, smoothStep_of_le (show δ / 4 < δ / 2 by linarith) hs.le,
      smoothStep_of_le (show 1 - δ / 2 < 1 - δ / 4 by linarith)
        (show s ≤ 1 - δ / 2 by linarith), sub_zero, one_smul, zero_smul, add_zero]
    abel
  · filter_upwards [Ioi_mem_nhds (show 1 - δ / 4 < (1 : ℝ) by linarith)] with s hs
    rw [mem_Ioi] at hs
    simp only [hν, hχ₀, hχ₁,
      smoothStep_of_ge (show δ / 4 < δ / 2 by linarith) (show δ / 2 ≤ s by linarith),
      smoothStep_of_ge (show 1 - δ / 2 < 1 - δ / 4 by linarith) hs.le,
      sub_self, zero_smul, one_smul, add_zero]
    abel
  have hmix : ∀ {χ b : ℝ}, 0 ≤ χ → χ ≤ 1 → 0 < b → 0 < 1 + χ * (b - 1) := fun {χ b} h h' hb => by
    rcases h.eq_or_lt with rfl | h
    · simp
    · nlinarith [mul_pos h hb]
  rcases lt_or_ge t (δ / 2) with h1 | h1
  · obtain ⟨b, hb, c, hW⟩ := h₀ t ⟨ht.1, h1⟩
    have h0 : χ₁ t = 0 := smoothStep_of_le (by linarith) (by linarith)
    refine ⟨1 + χ₀ t * (b - 1), hmix (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _)) hb, χ₀ t * c, ?_⟩
    simp only [hν, h0, hW]
    module
  have h0 : χ₀ t = 0 := by simp [hχ₀, smoothStep_of_ge (show δ / 4 < δ / 2 by linarith) h1]
  rcases le_or_gt t (1 - δ / 2) with h2 | h2
  · have h0' : χ₁ t = 0 := smoothStep_of_le (by linarith) h2
    exact ⟨1, one_pos, 0, by simp [hν, h0, h0']⟩
  · obtain ⟨b, hb, c, hW⟩ := h₁ t ⟨h2, ht.2⟩
    refine ⟨1 + χ₁ t * (b - 1), hmix (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _) hb,
      χ₁ t * c, ?_⟩
    simp only [hν, h0, hW]
    module

/-- Profiles at both ends of an interval of parameters extend to an increasing parameter of the
interval and a framing along it. -/
theorem exists_interval_profile {S : Shape C} {r : Fin S.graph.ribbons}
    (hF : ContDiff ℝ ∞ (S.framing r)) {p : ℝ × ℝ} (hp : p.1 < p.2) {g : Bool → ℝ → ℝ}
    {W : Bool → ℝ → ℝ × ℝ × ℝ} (hend : ∀ e, IsEndProfile S r e (pieceEnd p e) (g e) (W e)) :
    ∃ (φ : ℝ → ℝ) (ν : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ν ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧
      (∀ e, φ =ᶠ[𝓝 (level e)] g e ∧ ν =ᶠ[𝓝 (level e)] W e) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
        ν t = b • S.framing r (φ t) + c • deriv (S.strand r) (φ t) := by
  obtain ⟨hg0, hW0, hx0, hd0, hr0⟩ := hend false
  obtain ⟨hg1, hW1, hx1, hd1, hr1⟩ := hend true
  simp only [pieceEnd, level, Bool.false_eq_true, ↓reduceIte] at hx0 hx1 hd0 hd1 hr0 hr1
  have hlow : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv (g false) t ∧ g false t < (p.1 + p.2) / 2 ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, W false t =
        b • S.framing r (g false t) + c • deriv (S.strand r) (g false t) :=
    ((hg0.continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds hd0)).and
      ((hg0.continuous.continuousAt.eventually
        (eventually_lt_nhds (b := (p.1 + p.2) / 2) (by rw [hx0]; linarith))).and hr0)
  have hhigh : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < deriv (g true) t ∧ (p.1 + p.2) / 2 < g true t ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, W true t =
        b • S.framing r (g true t) + c • deriv (S.strand r) (g true t) :=
    ((hg1.continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds hd1)).and
      ((hg1.continuous.continuousAt.eventually
        (eventually_gt_nhds (b := (p.1 + p.2) / 2) (by rw [hx1]; linarith))).and hr1)
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.eventually_nhds_iff.1 hlow
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hhigh
  obtain ⟨δ, hδ, hδ0, hδ1, hδ3⟩ : ∃ δ > (0 : ℝ), δ ≤ ε₀ ∧ δ ≤ ε₁ ∧ δ ≤ 1 / 3 :=
    ⟨min (min ε₀ ε₁) (1 / 3), lt_min (lt_min hε₀ hε₁) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have near0 : ∀ {t : ℝ}, -δ < t → t < δ → dist t 0 < ε₀ := fun h h' => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have near1 : ∀ {t : ℝ}, 1 - δ < t → t < 1 + δ → dist t 1 < ε₁ := fun h h' => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨φ, hφ, hφpos, hφlow, hφhigh⟩ := exists_smooth_glue_of_deriv_pos hg0 hg1
    (a := δ / 2) (a₀ := 3 * δ / 4) (b₀ := 1 - 3 * δ / 4) (b := 1 - δ / 2)
    (by linarith) (by linarith) (by linarith)
    (fun t ht => (hb₀ (near0 (by linarith [ht.1]) (by linarith [ht.2]))).1)
    (fun t ht => (hb₁ (near1 (by linarith [ht.1]) (by linarith [ht.2]))).1)
    ((hb₀ (near0 (by linarith) (by linarith))).2.1.trans
      (hb₁ (near1 (by linarith) (by linarith))).2.1)
  obtain ⟨ν, hνs, hν₀, hν₁, hν⟩ := exists_framing_glue hδ hδ3 (F := fun t => S.framing r (φ t))
    (D := fun t => deriv (S.strand r) (φ t)) (hF.comp hφ) hW0 hW1
    (fun t ht => by
      simp only [hφlow t ht.2.le]
      exact (hb₀ (near0 (by linarith [ht.1]) (by linarith [ht.2]))).2.2)
    (fun t ht => by
      simp only [hφhigh t ht.1.le]
      exact (hb₁ (near1 (by linarith [ht.1]) (by linarith [ht.2]))).2.2)
  refine ⟨φ, ν, hφ, hνs, fun t ht => ?_, fun e => ?_, hν⟩
  · rcases lt_or_ge t (δ / 2) with h1 | h1
    · have he : φ =ᶠ[𝓝 t] g false := by
        filter_upwards [Iio_mem_nhds h1] with s hs using hφlow s (le_of_lt hs)
      rw [he.deriv_eq]
      exact (hb₀ (near0 (by linarith [ht.1]) (by linarith))).1
    rcases le_or_gt t (1 - δ / 2) with h2 | h2
    · exact hφpos t ⟨h1, h2⟩
    · have he : φ =ᶠ[𝓝 t] g true := by
        filter_upwards [Ioi_mem_nhds h2] with s hs using hφhigh s (le_of_lt hs)
      rw [he.deriv_eq]
      exact (hb₁ (near1 (by linarith) (by linarith [ht.2]))).1
  · cases e
    · refine ⟨?_, hν₀⟩
      filter_upwards [Iio_mem_nhds (show level false < δ / 2 by simp [level]; linarith)]
        with s hs using hφlow s (le_of_lt hs)
    · refine ⟨?_, hν₁⟩
      filter_upwards [Ioi_mem_nhds (show 1 - δ / 2 < level true by simp [level]; linarith)]
        with s hs using hφhigh s (le_of_lt hs)

variable {ι : Type} {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A : ι → Boundary C} {η : ℝ} {S : Shape C}

/-- **The curve of a piece.** A parameter and a framing that make the piece leave the boxes
vertically at its crossings and keep the framing at the coupons. -/
theorem IsCutData.exists_piece_curve (h : IsCutData σ A η S) {r : Fin S.graph.ribbons}
    {p : ℝ × ℝ} (hp : IsCutPiece σ A S r p) :
    ∃ (φ : ℝ → ℝ) (ν : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ν ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧ (∀ e, φ (level e) = pieceEnd p e) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
        ν t = b • S.framing r (φ t) + c • deriv (S.strand r) (φ t)) ∧
      (IsCutLoop σ S r → (∀ t, φ t = t) ∧ ν = S.framing r) ∧
      (∀ e, ¬ IsCrossing σ A (S.strand r (pieceEnd p e)) →
        ν (level e) = S.framing r (pieceEnd p e)) ∧
      ∀ e, ¬ IsCutLoop σ S r → IsCrossing σ A (S.strand r (pieceEnd p e)) →
        ∃ j top, ∃ a ∈ (A j).pts, S.colouring.ribbon r = a.2.2.1 ∧
          a.2.2.2 = ((e == S.graph.dir r) == !top) ∧
            IsOuterEnd (σ j) (fun s => S.strand r (φ s)) ν e top a.1 a.2.1 := by
  rcases hp with ⟨hl, rfl⟩ | ⟨harc, -⟩
  · refine ⟨id, S.framing r, contDiff_id, h.loose.framing_contDiff r, fun t _ => by simp,
      fun e => by cases e <;> simp [pieceEnd, level],
      fun t _ => ⟨1, one_pos, 0, by simp⟩, fun _ => ⟨fun _ => rfl, rfl⟩,
      fun e _ => by cases e <;> simp [pieceEnd, level], fun e hn => absurd hl hn⟩
  · have hmem : ∀ e, pieceEnd p e ∈ paramDomain S r := fun e => by
      cases e
      exacts [harc.mem_left, harc.mem_right]
    have hex : ∀ e, ∃ (g : ℝ → ℝ) (W : ℝ → ℝ × ℝ × ℝ), IsEndProfile S r e (pieceEnd p e) g W ∧
        (¬ IsCrossing σ A (S.strand r (pieceEnd p e)) →
          W (level e) = S.framing r (pieceEnd p e)) ∧
        (IsCrossing σ A (S.strand r (pieceEnd p e)) →
          ∃ j top, ∃ a ∈ (A j).pts, S.colouring.ribbon r = a.2.2.1 ∧
            a.2.2.2 = ((e == S.graph.dir r) == !top) ∧
              IsOuterEnd (σ j) (fun s => S.strand r (g s)) W e top a.1 a.2.1) := by
      intro e
      by_cases hc : IsCrossing σ A (S.strand r (pieceEnd p e))
      · have hout : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
            S.strand r (pieceEnd p e - outward e * τ) ∉ filledBoxes σ := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 harc.lt)] with τ hτ
          refine harc.outside _ ?_
          cases e <;> simp only [pieceEnd, outward, Bool.false_eq_true, ↓reduceIte] <;>
            constructor <;> linarith [hτ.1, hτ.2]
        obtain ⟨j, top, a, ha, hcol, hsgn, g, W, hg, ho⟩ := h.exists_profile (hmem e) hc e hout
        exact ⟨g, W, hg, fun hn => absurd hc hn, fun _ => ⟨j, top, a, ha, hcol, hsgn, ho⟩⟩
      · refine ⟨fun t => pieceEnd p e - level e + t,
          fun t => S.framing r (pieceEnd p e - level e + t),
          ⟨contDiff_const.add contDiff_id,
            (h.loose.framing_contDiff r).comp (contDiff_const.add contDiff_id), by ring,
            by simp, Eventually.of_forall fun t => ⟨1, one_pos, 0, by simp⟩⟩,
          fun _ => by simp, fun h' => absurd h' hc⟩
    choose g W hgW hleg hcross using hex
    obtain ⟨φ, ν, hφ, hν, hpos, heq, hrel⟩ :=
      exists_interval_profile (h.loose.framing_contDiff r) harc.lt hgW
    refine ⟨φ, ν, hφ, hν, hpos, fun e => (heq e).1.self_of_nhds.trans (hgW e).2.2.1, hrel,
      fun hl => absurd hl harc.not_isCutLoop,
      fun e hn => (heq e).2.self_of_nhds.trans (hleg e hn), fun e _ hc => ?_⟩
    obtain ⟨j, top, a, ha, hcol, hsgn, ho⟩ := hcross e hc
    refine ⟨j, top, a, ha, hcol, hsgn, ?_⟩
    have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) :=
      (continuous_fromEnd e).tendsto' 0 _ (fromEnd_zero e)
    filter_upwards [ho, ht.eventually (heq e).1, ht.eventually (heq e).2] with t h1 h2 h3
    exact ⟨(congrArg (S.strand r) h2).trans h1.1, h3.trans h1.2⟩

end LatticeConjectures.Skein
