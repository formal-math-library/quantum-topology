/-
Maps of the triangle that are near a splice.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.GLUA.GluableIsometry
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces

/-!
# Near a splice

Let maps of the triangle converge to a triangle off the vertices, stay near its values at the first
two vertices and, far out at the third vertex, near its value there up to a time and then near a
disc moved to a later time.  Then they are uniformly near the splice of the triangle and the disc.
When the later time is large, triangles near the splice have its class, and no map is near two
splices.

## Main results

* `FloerAnalysis.MultiAnalyticData.eventually_isSplicedAt`: the uniform estimate.
* `FloerAnalysis.MultiDiagram.exists_class_eq_of_isSplicedAt`: the class.
* `FloerAnalysis.exists_not_isSplicedAt`: no map is near two splices.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open GLUB (IsSplicedAt stripCurve)

/-- **The class near a splice.**  For large `T` a triangle near the triangle `U` followed at the
time `2T` by the disc `w` has the class of their splice. -/
theorem MultiDiagram.exists_class_eq_of_isSplicedAt {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e) {x y v' v : SymmetricProductSpace D.Surface D.d}
    {U w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v' U)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v' v w) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v u),
      IsSplicedAt (stripCurve e U) (stripCurve e w) ε 0 (2 * T) (stripCurve e u) →
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x y v) =
          spliceThird (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨w, hw⟩) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨V, hVo, hVd, hV⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨ε, hε, T₁, h⟩ := exists_triangleClass_eq_spliceThird hV hVo hVd hU hw
  refine ⟨ε, hε, (eventually_gt_atTop T₁).mono fun T hT u hu hs => h T hT u hu fun s t _ => ?_⟩
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have key : dist (stripCurve id u s t)
      (GLUB.splice (stripCurve id U) (stripCurve id w) 0 (2 * T) s t) ≤ ε := by
    have h' := hs.2 s t
    by_cases ht : t ≤ (0 + 2 * T) / 2
    · rw [GLUB.splice, if_pos ht] at h' ⊢
      exact (hisom.dist_eq _ _).symm.trans_le h'
    · rw [GLUB.splice, if_neg ht] at h' ⊢
      exact (hisom.dist_eq _ _).symm.trans_le h'
  exact key

/-- **No map is near two splices** of different curves, when the second pieces come late. -/
theorem exists_not_isSplicedAt {σ X : Type*} [MetricSpace X] {f₁ f₂ g₁ g₂ : σ → ℝ → X}
    (h : f₁ = g₁ → f₂ ≠ g₂) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ u, IsSplicedAt f₁ f₂ ε 0 (2 * T) u →
      ¬ IsSplicedAt g₁ g₂ ε 0 (2 * T) u := by
  have key : ∀ {a b c : X}, a ≠ b → dist c a ≤ dist a b / 3 → ¬ dist c b ≤ dist a b / 3 :=
    fun {a b c} hab h₁ h₂ => by linarith [dist_pos.2 hab, dist_triangle_left a b c]
  by_cases h₁ : f₁ = g₁
  · have h₂ := h h₁
    simp only [ne_eq, funext_iff, not_forall] at h₂
    obtain ⟨s, t, hst⟩ := h₂
    refine ⟨_, div_pos (dist_pos.2 hst) three_pos, (eventually_gt_atTop (-t)).mono
      fun T hT u hu hu' => ?_⟩
    have hT' : ¬ t + 2 * T ≤ (0 + 2 * T) / 2 := by linarith
    have e := hu.2 s (t + 2 * T)
    have e' := hu'.2 s (t + 2 * T)
    rw [GLUB.splice, if_neg hT', add_sub_cancel_right] at e e'
    exact key hst e e'
  · simp only [funext_iff, not_forall] at h₁
    obtain ⟨s, t, hst⟩ := h₁
    refine ⟨_, div_pos (dist_pos.2 hst) three_pos, (eventually_ge_atTop t).mono
      fun T hT u hu hu' => ?_⟩
    have hT' : t ≤ (0 + 2 * T) / 2 := by linarith
    have e := hu.2 s t
    have e' := hu'.2 s t
    rw [GLUB.splice, if_pos hT', sub_zero] at e e'
    exact key hst e e'

namespace MultiAnalyticData

open GLUB (IsSplicedAt stripCurve apply_stripPointIn)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {Tα Tβ Tγ : Set
    (SymmetricProductSpace D.Surface D.d)} {x y v v' : SymmetricProductSpace D.Surface D.d}
  {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {U w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {T : ℕ → ℝ} {δ : ℝ}

/-- **Uniformly near the splice.** -/
theorem eventually_isSplicedAt (he : Continuous e) (hT : Tendsto T atTop atTop) (hδ : 0 < δ)
    (hU : IsWhitneyTriangle Tα Tβ Tγ x y v' U) (hu : ∀ n, IsWhitneyTriangle Tα Tβ Tγ x y v (u n))
    (hcore : Δ.IsBubbledCore (range D.w) e u U ∅) {R : ℝ}
    (hend : ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ t →
      dist (e (cornerForm 1 (diskExtension (u n)) (s, -t))) (e x) < δ ∧
      dist (e (cornerForm (-I) (diskExtension (u n)) (s, -t))) (e y) < δ ∧
      (t ≤ T n → dist (e (cornerForm 1 (diskExtension (u n)) (s, t))) (e v') < δ) ∧
      (T n ≤ t → dist (e (cornerForm 1 (diskExtension (u n)) (s, t)))
        (e (stripForm w (s, t - 2 * T n))) < 2 * δ)) :
    ∀ᶠ n in atTop,
      IsSplicedAt (stripCurve e U) (stripCurve e w) (2 * δ) 0 (2 * T n) (stripCurve e (u n)) := by
  obtain ⟨R₁, hR₁⟩ := exists_halfLine_dist_lt_of_vertex he U norm_one (Or.inr rfl) (x := x)
    (fun z hz => hU.1 z (by rw [hz]; push_cast; ring)) hδ
  obtain ⟨R₂, hR₂⟩ := exists_halfLine_dist_lt_of_vertex he U (show ‖(-I : ℂ)‖ = 1 by simp)
    (Or.inr rfl) (x := y)
    (fun z hz => hU.2.1 z (by rw [hz]; push_cast; linear_combination I_mul_I)) hδ
  obtain ⟨R₃, hR₃⟩ := exists_halfLine_dist_lt_of_vertex he U norm_one (Or.inl rfl) (x := v')
    (fun z hz => hU.2.2.1 z (by rw [hz]; push_cast; ring)) hδ
  obtain ⟨ε, hε, -, hε1, hεc⟩ := exists_regions_of_core (max R R₂) one_pos
  set K : ℝ := max R (max R₁ R₃)
  have hKR : R ≤ K := le_max_left _ _
  have hK₁ : R₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : R₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hM : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-K) K) \ ball (0 : ℝ × ℝ) ε) :=
    (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hM).1
    (hcore.tendsto.mono fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h0 => hp.2 (by
      rw [(or_iff_right (notMem_empty p)).1 h0]
      exact mem_ball_self hε)⟩)
  filter_upwards [hend, Metric.tendstoUniformlyOn_iff.1 hunif (2 * δ) (by positivity),
    hT.eventually_gt_atTop ((2 * δ)⁻¹ / 2), hT.eventually_ge_atTop R] with n hn hcn hTn hTR
  refine ⟨by linarith, fun s t => ?_⟩
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) t,
      stripCurve e f s t = e (cornerForm 1 (diskExtension f) (s, t)) := fun f t => by
    rw [stripCurve, apply_stripPointIn, stripForm_eq_cornerForm]
  have hclose : ∀ {a b c : W}, dist a c < δ → dist b c < δ → dist a b ≤ 2 * δ :=
    fun {a b c} h₁ h₂ => by linarith [dist_triangle_right a b c]
  by_cases ht : t ≤ (0 + 2 * T n) / 2
  · rw [GLUB.splice, if_pos ht, sub_zero, hval, hval]
    rw [zero_add, mul_div_cancel_left₀ _ two_ne_zero] at ht
    rcases le_or_gt t (-K) with h₁ | h₁
    · have := (hn s s.2 (-t) (hKR.trans (le_neg.2 h₁))).1
      rw [neg_neg] at this
      exact hclose this (hR₁ _ ⟨s.2, show R₁ ≤ -1 * t by linarith⟩)
    rcases le_or_gt K t with h₃ | h₃
    · exact hclose ((hn s s.2 t (hKR.trans h₃)).2.2.1 ht) (hR₃ _ ⟨s.2, show R₃ ≤ 1 * t by linarith⟩)
    by_cases hb : ((s : ℝ), t) ∈ ball (0 : ℝ × ℝ) ε
    · -- near the second vertex
      by_cases h0 : ((s : ℝ), t) = 0
      · obtain ⟨hs0, rfl⟩ := Prod.ext_iff.1 h0
        rw [← stripForm_eq_cornerForm, ← stripForm_eq_cornerForm, ← apply_stripPointIn,
          ← apply_stripPointIn, Prod.snd_zero, hU.apply_stripPointIn_zero s hs0,
          (hu n).apply_stripPointIn_zero s hs0, dist_self]
        positivity
      have hp : ((s : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨s.2, mem_univ _⟩
      have hlt := hεc _ hp h0 (mem_ball.1 hb).le
      have h1 : ((s : ℝ), t) ≠ (1, 0) := fun h => by
        rw [h, mem_ball] at hb
        simp at hb
        exact hε1.not_ge hb.le
      obtain ⟨hq, heq, -⟩ := turnCoord_I_spec hp h0 h1
      have hf : ∀ f : ℂ → SymmetricProductSpace D.Surface D.d,
          cornerForm 1 f ((s : ℝ), t) = cornerForm (-I) f (turnCoord I ((s : ℝ), t)) := fun f =>
        congrArg f heq.symm
      have h₂ := (hn _ hq.1 (-(turnCoord I ((s : ℝ), t)).2)
        ((le_max_left R R₂).trans (le_neg.2 hlt.le))).2.1
      rw [neg_neg] at h₂
      rw [hf, hf]
      exact hclose h₂ (hR₂ _ ⟨hq.1, show R₂ ≤ -1 * _ by linarith [le_max_right R R₂]⟩)
    · rw [dist_comm]
      exact (hcn _ ⟨⟨s.2, h₁.le, h₃.le⟩, hb⟩).le
  · rw [GLUB.splice, if_neg ht, hval, stripCurve, apply_stripPointIn]
    rw [zero_add, mul_div_cancel_left₀ _ two_ne_zero, not_le] at ht
    exact ((hn s s.2 t (hTR.trans ht.le)).2.2.2 ht.le).le

end MultiAnalyticData

end FloerAnalysis
