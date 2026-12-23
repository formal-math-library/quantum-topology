/-
The sides of the boundary of a twisted curve at a puncture at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SheetLog

/-!
# The profile next to a puncture at east infinity

The boundary of a simple twisted curve next to a puncture with the chord `c` lies on two rays at the
puncture: on that of the beginning of `c` below the height of the puncture, on that of the end
above it.  An end profile there has the sides of these two ends.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.eventually_endSign`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sides next to a puncture.**  Below its height the boundary is on the ray of the beginning
of the chord, above it on that of the end. -/
theorem IsCurveData.eventually_endSign (h : IsCurveData H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) {τ : ℝ}
    (hτ : v q = 1 + τ * Complex.I) {f : ℂ → ℝ} (hf : IsEndProfile H.1 f)
    (hfull : ∀ᶠ w in 𝓝[closedStrip] v q, {p | p ∉ Pm ∪ Pp ∧ v p = w}.ncard = H.genus) :
    ∀ᶠ p in 𝓝 q, p ∈ (𝓡∂ 2).boundary X → p ≠ q → (v p).im ≠ τ ∧
      f (H.endChart (u p)) = endSign Z (if τ < (v p).im then c.2 else c.1) := by
  have h0 : East.eastPoint τ 0 = v q := by simp [hτ, East.eastPoint]
  obtain ⟨R₀, hR₀, hcount⟩ := Metric.mem_nhdsWithin_iff.1
    (show {w | {p | p ∉ Pm ∪ Pp ∧ v p = w}.ncard = H.genus} ∈ 𝓝[closedStrip] v q from hfull)
  set R := min R₀ 1
  have hR : 0 < R := lt_min hR₀ one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  have hD : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {p | p ∉ Pm ∪ Pp ∧ v p = East.eastPoint τ ζ}.ncard = H.genus := fun ζ hζ => by
    refine hcount ⟨?_, ?_⟩
    · rw [← h0, mem_ball, dist_eq_norm, East.eastPoint, East.eastPoint, mul_zero, add_zero,
        add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
      exact (mem_ball_zero_iff.1 hζ.1).trans_le (min_le_left _ _)
    · simpa [closedStrip] using East.eastPoint_mem_strip τ
        ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2
  obtain ⟨S, hS, -, hall⟩ := East.exists_sheets h hR hR1 hD
  have hqP : q ∉ Pm ∪ Pp := fun hP => disjoint_left.1 h.punctures.2.2.2 hP hq
  obtain ⟨i, hi⟩ := hall 0 ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩ q hqP h0.symm
  subst hi
  obtain ⟨r, hr, hrR, g, -, hgre, hlog⟩ := East.IsSheet.exists_log_at (hS i) h hR hR1 hV hJ hq hc
  filter_upwards [East.IsSheet.image_mem_nhds (hS i) h (ζ := 0) ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
    (ball_mem_nhds (0 : ℂ) hr)] with p hp hpb hne
  obtain ⟨ζ, ⟨hζr, hζD⟩, rfl⟩ := hp
  have him : ζ.im = 0 := (East.IsSheet.mem_boundary_iff (hS i) h hR1 hζD).1 hpb
  have hζ0 : ζ ≠ 0 := fun e => hne (by rw [e])
  have hre : ζ.re ≠ 0 := fun e => hζ0 (Complex.ext e him)
  have hheight : (v (S i ζ)).im = τ + ζ.re := by rw [((hS i).lifts ζ hζD).2, East.eastPoint_im]
  refine ⟨fun e => hre (by linarith), ?_⟩
  rw [hheight, (hlog ζ ⟨hζr, hζD.2⟩).2 hζ0]
  set L := upperLog ζ
  set θ := H.angle c.2 + East.exponent H.1 c * L.im
  have hexp : Complex.exp ((H.angle c.2 : ℂ) * Complex.I + (East.exponent H.1 c : ℂ) * L + g ζ) =
      ((Real.exp (East.exponent H.1 c * L.re + (g ζ).re) : ℝ) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    refine congrArg _ (Complex.ext ?_ ?_) <;> simp [θ, hgre ζ hζr him]
  rcases hre.lt_or_gt with hlt | hgt
  · have hθ : θ = H.angle c.1 := by
      simp only [θ, L, upperLog_im_of_neg him hlt, East.exponent]
      field_simp
      ring
    rw [hexp, hθ, if_neg (by linarith), hf.ray _ _ (Real.exp_pos _)]
  · have hθ : θ = H.angle c.2 := by simp [θ, L, upperLog_im_of_pos him hgt]
    rw [hexp, hθ, if_pos (by linarith), hf.ray _ _ (Real.exp_pos _)]

end BorderedFloer.Isotopy
