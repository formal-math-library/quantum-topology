/-
Twisted curves whose tuples are near a broken pair approximate its two levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenApproximation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.StorySequences
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Approximation

/-!
# Near a broken pair

If the tautological maps of twisted curves, moved back, converge at the points of part of the disc
to that of an embedded curve, then the translated curves approximate it there.  If they are near a
broken pair, then over the long neck they have values near every crossing of the generator at which
the levels meet.

## Main results

* `BorderedFloer.Isotopy.isEmbeddedApproximationOn_translate`: the approximations.
* `BorderedFloer.Isotopy.apply_topPoint_eq_bottomPoint`: the tuples of facing ends.
* `BorderedFloer.Isotopy.exists_radius_crossings`: values near the crossings.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y z x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **The approximations.**  If the tautological maps of embedded curves, moved back by `c`,
converge at the points of part of the disc to that of an embedded curve, the translated curves
approximate it there. -/
theorem isEmbeddedApproximationOn_translate (h : H.IsCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1.1 Pm Pp u v w) {c : ℕ → ℝ}
    (hn : ∀ n, (H.late n).IsCurve (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n)
      fun q => vn n q - c n * Complex.I)
    (hwn : ∀ n, IsTautological H.1.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hJ : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) Jn atTop (𝓝 J))
    {O : Set ℂ} (hO : O ⊆ closedBall 0 1)
    (hlim : ∀ p : closedBall (0 : ℂ) 1, Complex.I * p ∈ O →
      Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => FloerAnalysis.translate (c a.1) (wn a.1) a.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (w p))) :
    IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un
      fun n q => vn n q - c n * Complex.I := by
  classical
  refine ⟨⟨isSimpleCurve_of_isCurve h, hw, fun n => isSimpleCurve_of_isCurve (hn n),
    fun n => FloerAnalysis.translate (c n) (wn n), fun n => ?_, fun ζ hζ => ?_⟩, h, hn, hJ⟩
  · simpa [sub_eq_add_neg] using (hwn n).translate (c n)
  have hmem : ∀ e : ℂ, e ∈ closedBall (0 : ℂ) 1 → -(Complex.I * e) ∈ closedBall (0 : ℂ) 1 :=
    fun e he => by simpa using he
  set P : ℂ → closedBall (0 : ℂ) 1 := fun e =>
    if he : e ∈ closedBall (0 : ℂ) 1 then ⟨_, hmem e he⟩ else ⟨_, hmem ζ (hO hζ)⟩
  have hP : Tendsto P (𝓝[closedBall 0 1] ζ) (𝓝 (P ζ)) := by
    refine tendsto_subtype_rng.2 ((show Tendsto (fun e : ℂ => -(Complex.I * e))
      (𝓝[closedBall 0 1] ζ) (𝓝 (P ζ : ℂ)) from ?_).congr' ?_)
    · simp only [P, dif_pos (hO hζ)]
      exact ((continuous_const.mul continuous_id).neg.tendsto ζ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      simp only [P, dif_pos he]
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (e : ℂ),
      e ∈ closedBall (0 : ℂ) 1 → fibreValues H.1.1 f e = f (P e) := fun f e he => by
    rw [fibreValues, StripDisc.diskExtension_apply (hmem e he)]
    simp only [P, dif_pos he]
  have hl := (hlim (P ζ) (by
    simp only [P, dif_pos (hO hζ), mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    exact hζ)).comp (tendsto_fst.prodMk (hP.comp (tendsto_snd (f := (atTop : Filter ℕ)))))
  rw [hval w ζ (hO hζ)]
  refine hl.congr' ?_
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with a ha
  exact (hval _ _ ha).symm

section Stories

variable {S : TwoStories Z} {s : ℕ → ℝ} {J : S.StructureFamily} {Jn : ℕ → S.StructureFamily}
  {x y z x' y' : S.Generator} {u : X → S.Surface}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {un : ∀ n, Xn n → S.Surface}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}

/-- Two tautological maps have at facing ends the tuple of the generator at which the curves
meet. -/
theorem apply_topPoint_eq_bottomPoint {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] {J' : S.StructureFamily} {Pm' Pp' E' : Set X'}
    {u' : X' → S.Surface} {v' : X' → ℂ}
    {w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
    (h : IsSimpleCurve S.first J x z ρs Pm Pp E u v) (hw : IsTautological S.1 Pm Pp u v w)
    (h' : IsSimpleCurve S.second J' z y ρs' Pm' Pp' E' u' v')
    (hw' : IsTautological S.1 Pm' Pp' u' v' w') :
    w StripPath.topPoint = w' StripPath.bottomPoint ∧
      ∀ a, a ∈ SymmetricProductSpace.points (w StripPath.topPoint) ↔ a ∈ z.1 := by
  have := h.source.2
  have := h'.source.2
  obtain ⟨w₀, hw₀, -, -, -, htn, ht⟩ := h.exists_isTautological
  obtain ⟨w₀', hw₀', -, -, ⟨hbn, hb⟩, -⟩ := h'.exists_isTautological
  rw [← hw.unique hw₀, StripDisc.diskExtension_apply (by simp : Complex.I ∈ closedBall (0 : ℂ) 1)]
    at htn ht
  rw [← hw'.unique hw₀',
    StripDisc.diskExtension_apply (by simp : -Complex.I ∈ closedBall (0 : ℂ) 1)] at hbn hb
  exact ⟨SymmetricProductSpace.ext ((htn.ext hbn).2 fun a => (ht a).trans (hb a).symm), ht⟩

/-- **Values near the crossings.**  Curves whose tuples in a long interval of heights are near a
tuple of the crossings of a generator have there a value near each of them. -/
theorem exists_radius_crossings
    (hn : ∀ n, IsSimpleCurve (S.glued (s n)) (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological S.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    {Q : SymmetricProductSpace S.Surface S.genus}
    (hQ : ∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ z.1) {c₁ c₂ : ℕ → ℝ}
    (hmid : ∀ O ∈ 𝓝 Q, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), c₁ n + R ≤ t → t ≤ c₂ n - R →
      wn n (StripPath.stripPoint (t, s)) ∈ O)
    (O : S.Surface → Set S.Surface) (hO : ∀ a ∈ z.1, O a ∈ 𝓝 a) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c₁ n + R ≤ c.im → c.im ≤ c₂ n - R →
      ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a := by
  obtain ⟨R, hR⟩ := hmid _ (((CurvePunctures.finite_generator z).isOpen_biInter fun a _ =>
    Bubble.isOpen_setOf_exists_mem (d := S.genus) (isOpen_interior (s := O a))).mem_nhds
      (mem_iInter₂.2 fun a ha => ⟨a, (hQ a).2 ha, mem_interior_iff_mem_nhds.2 (hO a ha)⟩))
  refine ⟨R, hR.mono fun n h c hc h1 h2 a ha => ?_⟩
  have := (hn n).source.2
  obtain ⟨w₀, hw₀, hpts, -⟩ := (hn n).exists_isTautological
  obtain ⟨b, hb, hbO⟩ := mem_iInter₂.1 (h ⟨c.re, hc⟩ c.im h1 h2) a ha
  rw [show wn n (StripPath.stripPoint (c.im, ⟨c.re, hc⟩)) = stripForm (wn n) (c.re, c.im) from
    GLUB.apply_stripPointIn (wn n) ⟨c.re, hc⟩ c.im, (hwn n).unique hw₀, hpts _ hc] at hb
  obtain ⟨q, hq, hv, rfl⟩ := hb
  exact ⟨q, hq, hv.trans (Complex.re_add_im c), interior_subset hbO⟩

end Stories

end BorderedFloer.Isotopy
