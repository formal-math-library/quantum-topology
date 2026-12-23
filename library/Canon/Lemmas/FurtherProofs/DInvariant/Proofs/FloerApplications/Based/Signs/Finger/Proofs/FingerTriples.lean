import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Signs.Finger.Step
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# The triples of a small finger

Across a small finger the lower circles and the two waves, in either order, make an admissible
triple of based families; the top crossings of the two waves are a generator of the middle pair,
the generators of that pair are joined, and the circles of either wave are combinations of those
of the other.  These are the inputs of the triangle maps of a finger (Ozsváth and Szabó, the proof
of Theorem 7.3).

## Main definitions

* `FurtherProofs.DInvariant.FarFloer.Based.IsMoveTriple`: what a triple needs for its triangle
  map.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.eventually_fingerTriples`: both triples of a small
  finger.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis

open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave topPoint topPoint_mem)

open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower inter_waves_eq_empty
  isAdmissible_waveTriple)

open FarFloer.Signs (IsTangencyAt)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

variable {D : BasedDiagram} {a b c : Fin D.d → Circle → D.Surface}

/-- The families `a`, `b`, `c` make an admissible triple with `θ` a common point of the last two
tori, the generators of these are joined, and the circles of either are combinations of those of
the other. -/
structure IsMoveTriple (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c) (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (θ : SymmetricProductSpace D.Surface D.d) : Prop where
  /-- The triple is admissible. -/
  admissible : (withTriple ha hb hc hab hbc hac h3).IsAdmissible
  /-- The point is a generator of the middle pair. -/
  mem : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c)
  /-- The circles of the last family are combinations of those of the middle one. -/
  span : ∀ m, ∃ e : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
    Circle.degree (u.comp ⟨c m, (hc.isSmoothEmbedding m).isEmbedding.continuous⟩) =
      ∑ k, e k * Circle.degree (u.comp ⟨b k, (hb.isSmoothEmbedding k).isEmbedding.continuous⟩)
  /-- The circles of the middle family are combinations of those of the last one. -/
  span' : ∀ m, ∃ e : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
    Circle.degree (u.comp ⟨b m, (hb.isSmoothEmbedding m).isEmbedding.continuous⟩) =
      ∑ k, e k * Circle.degree (u.comp ⟨c k, (hc.isSmoothEmbedding k).isEmbedding.continuous⟩)
  /-- The generators of the middle pair are joined. -/
  joined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace D.Surface D.d) y')

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- Two waves that agree only at the sines' zeros, near the cores and each other. -/
private theorem exists_moveTriple {v v' : ℝ × ℝ} (hG : IsBandFamily (range D.w ∪ Q) G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hsum : |v.1| + |v.2| + (|v'.1 - v.1| + |v'.2 - v.2|) < 1) (hne : v ≠ v')
    (hzero : ∀ i t, wave (v - v') t = 0 → G i (t, wave v' t) ∉ circleSet D.lower)
    (hb : IsDiagramFamily D (bandCurve G v)) (hc : IsDiagramFamily D (bandCurve G v'))
    (hab : CurveFamily.Crosses D.lower (bandCurve G v))
    (hac : CurveFamily.Crosses D.lower (bandCurve G v'))
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G v)) :
    ∃ (hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v'))
      (h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅),
      IsMoveTriple (isDiagramFamily_lower D) hb hc hab hbc hac h3
        (SymmetricProductSpace.mk (topPoint G v v')) := by
  refine ⟨(hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent
    (hG.isCircleSystem_waveGraph hv) (hG.isCircleSystem_waveGraph hv'),
    inter_waves_eq_empty hG hv hv' hzero, ?_⟩
  exact
    { admissible := isAdmissible_waveTriple hG hsum _ hb hc hab _ hac _ hwit
      mem := ⟨⟨_, fun k => (topPoint_mem hG v v' k).1, rfl⟩,
        ⟨_, fun k => (topPoint_mem hG v v' k).2, rfl⟩⟩
      span := Signs.exists_sum_degree_of_range_eq hG hv hv'
        (fun k => (hb.isSmoothEmbedding k).isEmbedding) _ (fun _ => rfl) fun _ => rfl
      span' := Signs.exists_sum_degree_of_range_eq hG hv' hv
        (fun k => (hc.isSmoothEmbedding k).isEmbedding) _ (fun _ => rfl) fun _ => rfl
      joined := fun y y' =>
        Signs.nonempty_whitneyClass_bandCurve hG hv hv' y.2.1 y.2.2 y'.2.1 y'.2.2 }

/-- **The triples of a small finger**: lower circles, one wave and the other, in both orders. -/
theorem eventually_fingerTriples (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (∃ hXY h3, IsMoveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3
        (SymmetricProductSpace.mk (topPoint G (-(c * a), 0) (c * a, 0)))) ∧
      ∃ hYX h3, IsMoveTriple (isDiagramFamily_lower D) hY hX hxY hYX hxX h3
        (SymmetricProductSpace.mk (topPoint G (c * a, 0) (-(c * a), 0))) := by
  have hKc : IsClosed (range D.w ∪ Q) := ((finite_range D.w).union hQ).isClosed
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| * 3 < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a| * 3) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  filter_upwards [hsmall, self_mem_nhdsWithin] with c hc (hc0 : 0 < c) hX hxX hY hxY
  have hca : c * a ≠ 0 := mul_ne_zero hc0.ne' ha
  have habs := abs_nonneg (c * a)
  have key : ∀ s : ℝ, s = c * a ∨ s = -(c * a) → ∀ i t, wave ((s, 0) - (-s, 0) : ℝ × ℝ) t = 0 →
      G i (t, wave ((-s, 0) : ℝ × ℝ) t) ∉ circleSet D.lower := by
    intro s hs i t ht hm
    have hsin : Real.sin t = 0 := by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp [hca]
      simp only [wave, Prod.fst_sub, Prod.snd_sub] at ht
      have h2 : s * 2 * Real.sin t = 0 := by linarith
      simpa [hs0] using h2
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
    refine W.ne_of_eq_zero i j σ t (by simp [hsin]) ?_
    simpa [wave, hsin] using hz
  refine ⟨exists_moveTriple hG ?_ ?_ ?_ ?_ (by simpa using key (-(c * a)) (Or.inr rfl)) hX hY hxX hxY
      (hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) ?_)),
    exists_moveTriple hG ?_ ?_ ?_ ?_ (by simpa using key (c * a) (Or.inl rfl)) hY hX hxY hxX
      (hwit.move hKc subset_rfl (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) ?_))⟩
  all_goals first
    | (intro h; have := congrArg Prod.fst h; simp only at this; exact hca (by linarith))
    | (simp only [abs_neg, abs_zero, add_zero, sub_zero, sub_neg_eq_add]
       first
        | linarith
        | (rw [show -(c * a) - c * a = -(c * a + c * a) by ring, abs_neg]
           linarith [abs_add_le (c * a) (c * a)])
        | linarith [abs_add_le (c * a) (c * a)])

end FurtherProofs.DInvariant.FarFloer.Based

end
