/-
Rectangles with a bound at the marked points do not bubble.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.LimitWinding
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleBubbleExclusion

/-!
# Small squares of rectangles of bounded domain

Rectangles with heights tending to a positive number that bubble leave a rectangle whose class has
an index less by at least two and winds at most as often about every marked point.  So when the
rectangles bounded by `β` at the marked points have index at least minus one, sequences of them in
classes of index at most zero have little energy on small squares (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Section 8.4).

## Main results

* `Associativity.exists_deficit_class`: the rectangle that is left.
* `Associativity.hasSmallRectangleSquares_of_windsUpTo`: no bubbles.
-/

open Bundle Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → D.PathOn} {δ : ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)
  {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l)
  (hjo : j ≠ o)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  (h₀P : D.HasPositiveIndex i j (P 0)) (h₁P : D.HasPositiveIndex j l (P 1))
  (h₂P : D.HasPositiveIndex l o (P 2)) (h₃P : D.HasPositiveIndex i o (P 3))
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k)

include hJ hij hjl hlo hio hil hjo hP h₀P h₁P h₂P h₃P he m₀

/-- **The rectangle that bubbling leaves.**  Without small squares some rectangle of the sequence
has an index at least two more than that of the class of a rectangle of the family, which winds at
most as often about every marked point. -/
theorem exists_deficit_class {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {h : ℕ → ℝ} {h₀ : ℝ}
    (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) {R : ℕ → D.RectClass x y z v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, (h n, u n) ∈ rectangleModuli J (R n)) {b : ℤ}
    (hb : ∀ n, WindsUpTo Δ b (R n)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ HasSmallRectangleSquares e h (fun n => δ (h n)) u) :
    ∃ (k : ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (z' : D.Generator l o)
      (v' : D.Generator i o) (R₀ : D.RectClass x' y' z' v') (μ₀ μ : ℤ),
      (rectangleModuli J R₀).Nonempty ∧
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ₀ ∧
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R k) μ ∧
      μ₀ + 2 ≤ μ ∧ ∀ q ∈ Δ.marked, ∀ r r', HasRectangleWinding q R₀ r →
        HasRectangleWinding q (R k) r' → r ≤ r' := by
  classical
  choose hhp hbd hsol hcls using hu
  dsimp only at hhp hbd hsol hcls
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hoff : ∀ a k, D.w m₀ ∉ (range ∘ D.curve a) k := fun a => D.w_notMem_circle' m₀ a
  -- along a subsequence the windings are constant
  choose a ha _ using fun n => existsUnique_hasRectangleWinding (hoff i) (hoff j) (hoff l)
    (hoff o) (R n)
  have hnn : ∀ n, 0 ≤ a n := fun n => Δ.winding_nonneg_of_rectangleModuli hJ (R n)
    ⟨⟨(h n, u n), hhp n, hbd n, hsol n, hcls n⟩⟩ _ (Δ.w_mem m₀) _ (ha n)
  obtain ⟨g, hturn⟩ := D.exists_rectangle_turn_maps hij hjl hlo hio hil hjo m₀
  obtain ⟨φ₀, x', y', z', v', U, F, K₀, K₁, K₂, K₃, hφ₀, hU, hUval, hK, hconc⟩ :=
    Δ.exists_rectangle_bubbling hJ hij hjl hlo hio hil hP hh hh₀ hsol G he hA g
      (fun n => apply_rectangleVertex (hbd n)) hnot
  have hfin : (range fun k => a (φ₀ k)).Finite := (finite_Icc (0 : ℤ) b).subset <|
    range_subset_iff.2 fun k => ⟨hnn _, hb _ _ (Δ.w_mem m₀) _ (ha _)⟩
  obtain ⟨M, hM⟩ : ∃ M, ∃ᶠ k in atTop, a (φ₀ k) = M := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := ((eventually_all_finite hfin).2 fun c _ => hno c).exists
    exact hk _ (mem_range_self k) rfl
  obtain ⟨χ, hχ, hχa⟩ := extraction_of_frequently_atTop hM
  set φ : ℕ → ℕ := fun k => φ₀ (χ k) with hφ
  let L₀ := K₀.compSubseq hχ
  let L₁ := K₁.compSubseq hχ
  let L₂ := K₂.compSubseq hχ
  let L₃ := K₃.compSubseq hχ
  have hF := hK.comp_subseq hχ
  have hhφ : Tendsto (fun k => h (φ k)) atTop (𝓝 h₀) :=
    hh.comp (hφ₀.comp hχ).tendsto_atTop
  have hdφ : Tendsto (fun k => δ (h (φ k))) atTop (𝓝 (δ h₀)) :=
    (hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)).tendsto.comp hhφ
  -- the class of the limit
  have hbU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x'.1 y'.1 z'.1 v'.1) U := hU.boundaryIn hUval x'.2.2 v'.2.2
  set R₀ : D.RectClass x' y' z' v' := rectangleClassAt (tanh_heights hh₀) U hbU with hR₀
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.pair i j hij).crosses (D.pair j l hjl).crosses (D.pair l o hlo).crosses
    (D.pair i o hio).crosses R₀
  obtain ⟨n₀, hn₀, -⟩ := existsUnique_hasRectangleWinding (hoff i) (hoff j) (hoff l) (hoff o) R₀
  choose M₀ hM₀ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff j)
    (Quot.mk _ ⟨L₀.disc k, L₀.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₀.source k) (L₀.target k))
  choose M₁ hM₁ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff j) (hoff l)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₁.source k) (L₁.target k))
  choose M₂ hM₂ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff l) (hoff o)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) (L₂.source k) (L₂.target k))
  choose M₃ hM₃ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff o)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) (L₃.source k) (L₃.target k))
  -- the windings near the basepoint and the count
  have hnear := Δ.eventually_forall_hasDiscWinding m₀
  have hrect : ∀ {c : ℝ} {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) c (fun w => J (c, w))
        (diskExtension q) →
      ∀ w ∈ sphere (0 : ℂ) 1, ∃ a, diskExtension q w ∈ torus (range ∘ D.curve a) :=
    fun hf w hw => by
      rcases hf.mem_edge (mem_sphere_zero_iff_norm.1 hw) with ((h' | h') | h') | h'
      exacts [⟨i, h'⟩, ⟨j, h'⟩, ⟨l, h'⟩, ⟨o, h'⟩]
  have hdisc : ∀ {a b : Fin N} {p p' : SymmetricProductSpace D.Surface D.d}
      {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      (hq : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p p' q) {n : ℤ},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
        (D.w m₀) (Quot.mk _ ⟨q, hq⟩) n →
      ∀ᶠ s in 𝓝 (D.w m₀), HasDiscWinding SymmetricProductSpace.mk s (diskExtension q) n :=
    fun {a b p p' q} hq {n} hn => hnear.mono fun s hs => hs q n (fun w hw => by
      rw [diskExtension, dif_pos (sphere_subset_closedBall hw)]
      rcases le_total 0 w.re with hre | hre
      exacts [⟨a, hq.2.2.1 _ (mem_sphere_zero_iff_norm.1 hw) hre⟩,
        ⟨b, hq.2.2.2 _ (mem_sphere_zero_iff_norm.1 hw) hre⟩])
      (hasDiscWinding_of_hasClassMultiplicity (hoff a) (hoff b) hq hn)
  have hU₀ : HasDiscWinding SymmetricProductSpace.mk (D.w m₀) (diskExtension U) n₀ :=
    (hasRectangleWinding_rectangleClassAt_iff (hoff i) (hoff j) (hoff l) (hoff o)
      (tanh_heights hh₀) hbU).1 hn₀
  have hcount := Δ.winding_add_sum_le_of_bubbledRectangle hJ m₀ hhφ hh₀ (fun k => hhp (φ k))
    hdφ (fun k => hsol (φ k)) hU (he i j hij).isClosedEmbedding.isInducing hF L₀.windows
    L₁.windows L₂.windows L₃.windows (M := M)
    (hnear.mono fun s hs k => hs _ _ (hrect (hsol (φ k))) (by
      have := ha (φ k)
      rw [← hcls (φ k), show a (φ k) = M from hχa k,
        hasRectangleWinding_rectangleClassAt_iff (hoff i) (hoff j) (hoff l) (hoff o)] at this
      exact this))
    (hnear.mono fun s hs => hs U n₀ (hrect hU) hU₀)
    (fun q => hdisc _ (hM₀ q)) (fun q => hdisc _ (hM₁ q)) (fun q => hdisc _ (hM₂ q))
    (fun q => hdisc _ (hM₃ q))
  have hone : (1 : ℤ) ≤ F.ncard + ∑ q, ((L₀.points q).ncard : ℤ) +
      ∑ q, ((L₁.points q).ncard : ℤ) + ∑ q, ((L₂.points q).ncard : ℤ) +
      ∑ q, ((L₃.points q).ncard : ℤ) := by
    have hpos : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, (∀ q, (B q).Finite) →
        (∃ q, (B q).Nonempty) → (1 : ℤ) ≤ ∑ q, ((B q).ncard : ℤ) := by
      rintro m B hB ⟨q, hq⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun q => ((B q).ncard : ℤ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ q))
      exact_mod_cast (ncard_pos (hB q)).2 hq
    have h0' : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ q, ((B q).ncard : ℤ) :=
      fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have := h0' L₀.points
    have := h0' L₁.points
    have := h0' L₂.points
    have := h0' L₃.points
    rcases hconc with h' | h' | h' | h' | h'
    · have : (1 : ℤ) ≤ F.ncard := by exact_mod_cast (ncard_pos hF.finite).2 h'
      linarith
    all_goals have := Nat.cast_nonneg (α := ℤ) F.ncard
    · linarith [hpos L₀.windows.finite h']
    · linarith [hpos L₁.windows.finite h']
    · linarith [hpos L₂.windows.finite h']
    · linarith [hpos L₃.windows.finite h']
  simp only [Finset.sum_add_distrib] at hcount
  have hsub : ∀ {a b : Fin N} {m L : ℕ} {ι : Fin L → Fin m}
      {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
      {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      (hw : ∀ q, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) (xs q)
        (ys q) (w q)) (_ : ∀ q, Bubble.IsHolomorphicIn Δ.nearDiagonal (w q))
      {n : Fin m → ℤ} (_ : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
        (range ∘ D.curve b) (D.w m₀) (Quot.mk _ ⟨w q, hw q⟩) (n q)),
      Function.Injective ι → 0 ≤ ∑ q, n (ι q) ∧ ∑ q, n (ι q) ≤ ∑ q, n q :=
    fun {a b m L ι xs ys w} hw hhol {n} hn hι => by
      have h0 := fun q => Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m₀) (hw q) (hhol q) (hn q)
      refine ⟨Finset.sum_nonneg fun q _ => h0 _, ?_⟩
      rw [← Finset.sum_image (f := n) fun a _ b _ h => hι h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => h0 q
  have s₀ := hsub L₀.windows.whitney L₀.windows.holo hM₀ L₀.chain.injective
  have s₁ := hsub L₁.windows.whitney L₁.windows.holo hM₁ L₁.chain.injective
  have s₂ := hsub L₂.windows.whitney L₂.windows.holo hM₂ L₂.chain.injective
  have s₃ := hsub L₃.windows.whitney L₃.windows.holo hM₃ L₃.chain.injective
  -- the composite and its turns
  choose ΘU hΘU using fun a => Bubble.exists_angle_closedBall ((g a).comp U)
  have hpre : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hT : HasRectangleTurns g R₀ fun a k => ΘU a (rectangleVertex h₀ k) :=
    ⟨_, _, tanh_heights hh₀, U, hbU, rfl, fun a Θ hΘ => by
      obtain ⟨C, hC⟩ : ∃ C, ∀ w, Θ w = ΘU a w + C :=
        ⟨Θ (rectangleVertex h₀ 0) - ΘU a (rectangleVertex h₀ 0), fun w => by
          linarith [Bubble.sub_eq_sub_of_exp_eq Θ.continuous (ΘU a).continuous
            (fun s => (hΘ s).trans (hΘU a s).symm) w (rectangleVertex h₀ 0)]⟩
      exact ⟨C, boundaryIn_vertexValues_add (boundaryIn_vertexValues h₀ (ΘU a)) hC⟩⟩
  choose f₀ hf₀ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₀.disc k))
  choose f₁ hf₁ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₁.disc k))
  choose f₂ hf₂ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₂.disc k))
  choose f₃ hf₃ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₃.disc k))
  obtain ⟨c₀, ⟨ν₀, hν₀, l₀⟩, hw₀, hT₀⟩ := MultiDiagram.exists_spliceRectangleFirst_chain hij
    hoff h₀P L₀.chain L₀.windows.whitney hM₀ hμ₀ hn₀ hf₀ hT
  obtain ⟨c₁, ⟨ν₁, hν₁, l₁⟩, hw₁, hT₁⟩ := MultiDiagram.exists_spliceRectangleSecond_chain hjl
    hoff h₁P L₁.chain L₁.windows.whitney hM₁ hν₀ hw₀ hf₁ hT₀
  obtain ⟨c₂, ⟨ν₂, hν₂, l₂⟩, hw₂, hT₂⟩ := MultiDiagram.exists_spliceRectangleThird_chain hlo
    hoff h₂P L₂.chain L₂.windows.whitney hM₂ hν₁ hw₁ hf₂ hT₁
  obtain ⟨c₃, ⟨ν₃, hν₃, l₃⟩, hw₃, lc, mc, hlc, uc, huc, hcq, hT₃⟩ :=
    MultiDiagram.exists_spliceRectangleLast_chain hio hoff h₃P L₃.chain L₃.windows.whitney hM₃
      hν₂ hw₂ hf₃ hT₂
  -- late in the sequence the rectangles turn between the vertices as the composite does
  have hlim := tendstoLocallyUniformlyOn_ball_of_vertices (S := range (rectangleVertex h₀))
    (fun w ⟨q, hq⟩ => by
      rw [← hq]
      fin_cases q <;> simp [rectangleVertex, endVertex, heightPoint, norm_stripMap_of_re_eq_zero])
    hF.tendsto
  have hFi : (Subtype.val '' F).Finite := hF.finite.image _
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hinj : ∀ c d : ℝ, Function.Injective (vertexMove c d) := fun c d =>
    Function.LeftInverse.injective (vertexBack_vertexMove c d)
  have hball : ∀ c d : ℝ, ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ < 1 →
      ‖(vertexMove c d w : ℂ)‖ < 1 := fun c d w => norm_vertexMove_lt c d
  have hm := (tendsto_vertexMove hhφ hdφ).1
  have hbot : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) → (V : ℂ) = -I :=
    fun V hV => by rw [hV]; simp
  have hv₀ : ∀ (c : ℝ) (V : closedBall (0 : ℂ) 1), (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      V = rectangleVertex c 0 := fun c V hV => Subtype.ext (by
        rw [hbot V hV]; simp [rectangleVertex, endVertex])
  have hv₁ : ∀ (c : ℝ) (V : closedBall (0 : ℂ) 1), (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      vertexMove 0 0 V = rectangleVertex c 1 := fun c V hV => vertexMove_bottom 0 0 (hbot V hV)
  have hv₂ : ∀ (c d : ℝ) (V : closedBall (0 : ℂ) 1), (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      vertexMove c d V = rectangleVertex c 2 := fun c d V hV => vertexMove_bottom c d (hbot V hV)
  have hv₃ : ∀ (c : ℝ) (V : closedBall (0 : ℂ) 1), (V : ℂ) = 1 * ((1 : ℝ) * I) →
      V = rectangleVertex c 3 := fun c V hV => Subtype.ext (by
        rw [hV]; simp [rectangleVertex, endVertex])
  have hval := fun k => apply_rectangleVertex (hbd (φ k))
  have h01 := fun a => Bubble.HasEndTurns.eventually_end_eq_moved hemb
    (M := fun _ => ContinuousMap.id _) (M' := fun _ => vertexMove 0 0) tendsto_const_nhds
    tendsto_const_nhds Function.injective_id (hinj 0 0) (fun _ h => h) (hball 0 0)
    L₀.turns L₁.turns norm_one norm_one (Or.inr rfl) (Or.inr rfl)
    (p := fun k => (L₀.corner k).1) (p' := fun k => (L₁.corner k).1)
    (U := U) (fun k => ⟨((L₀.windows.whitney _).1 _ rfl).trans (L₀.chain.source k),
      ((L₀.windows.whitney _).2.1 _ rfl).trans (L₀.chain.target k)⟩)
    (fun k => ⟨((L₁.windows.whitney _).1 _ rfl).trans (L₁.chain.source k),
      ((L₁.windows.whitney _).2.1 _ rfl).trans (L₁.chain.target k)⟩)
    (fun V hV => Or.inr ⟨rfl, by
      rw [L₀.chain.last]; exact (congrArg U (hv₀ h₀ V hV)).trans (hUval 0), fun n => by
      rw [L₀.chain.first]; exact (congrArg _ (hv₀ (h (φ n)) V hV)).trans (hval n 0)⟩)
    (fun V hV => Or.inr ⟨rfl, by
      rw [L₁.chain.last]; exact (congrArg U (hv₁ h₀ V hV)).trans (hUval 1), fun n => by
      rw [L₁.chain.first]; exact (congrArg _ (hv₁ (h (φ n)) V hV)).trans (hval n 1)⟩)
    hFi hlim a
  have h02 := fun a => Bubble.HasEndTurns.eventually_end_eq_moved hemb
    (M := fun _ => ContinuousMap.id _) (M' := fun k => vertexMove (h (φ k)) (δ (h (φ k))))
    tendsto_const_nhds hm Function.injective_id (hinj _ _) (fun _ h => h) (hball _ _)
    L₀.turns L₂.turns norm_one norm_one (Or.inr rfl) (Or.inr rfl)
    (p := fun k => (L₀.corner k).1) (p' := fun k => (L₂.corner k).1)
    (U := U) (fun k => ⟨((L₀.windows.whitney _).1 _ rfl).trans (L₀.chain.source k),
      ((L₀.windows.whitney _).2.1 _ rfl).trans (L₀.chain.target k)⟩)
    (fun k => ⟨((L₂.windows.whitney _).1 _ rfl).trans (L₂.chain.source k),
      ((L₂.windows.whitney _).2.1 _ rfl).trans (L₂.chain.target k)⟩)
    (fun V hV => Or.inr ⟨rfl, by
      rw [L₀.chain.last]; exact (congrArg U (hv₀ h₀ V hV)).trans (hUval 0), fun n => by
      rw [L₀.chain.first]; exact (congrArg _ (hv₀ (h (φ n)) V hV)).trans (hval n 0)⟩)
    (fun V hV => Or.inr ⟨rfl, by
      rw [L₂.chain.last]; exact (congrArg U (hv₂ h₀ _ V hV)).trans (hUval 2), fun n => by
      rw [L₂.chain.first]; exact (congrArg _ (hv₂ (h (φ n)) _ V hV)).trans (hval n 2)⟩)
    hFi hlim a
  have h03 := fun a => Bubble.HasEndTurns.eventually_end_eq hemb L₀.turns L₃.turns norm_one
    norm_one (Or.inr rfl) (Or.inl rfl)
    (p := fun k => (L₀.corner k).1) (p' := fun k => (L₃.corner k).1)
    (U := U) (fun k => ⟨((L₀.windows.whitney _).1 _ rfl).trans (L₀.chain.source k),
      ((L₀.windows.whitney _).2.1 _ rfl).trans (L₀.chain.target k)⟩)
    (fun k => ⟨((L₃.windows.whitney _).1 _ rfl).trans (L₃.chain.source k),
      ((L₃.windows.whitney _).2.1 _ rfl).trans (L₃.chain.target k)⟩)
    (fun V hV => Or.inr ⟨rfl, by
      rw [L₀.chain.last]; exact (congrArg U (hv₀ h₀ V hV)).trans (hUval 0), fun n => by
      rw [L₀.chain.first]; exact (congrArg _ (hv₀ (h (φ n)) V hV)).trans (hval n 0)⟩)
    (fun V hV => Or.inl ⟨rfl, by
      rw [L₃.chain.first]; exact (congrArg U (hv₃ h₀ V hV)).trans (hUval 3), fun n => by
      rw [L₃.chain.last]; exact (congrArg _ (hv₃ (h (φ n)) V hV)).trans (hval n 3)⟩)
    hFi hlim a
  obtain ⟨k, hk, hwind⟩ := ((eventually_all.2 fun a => ((h01 a).and (h02 a)).and (h03 a)).and
    (eventually_winding_le Δ hJ hh₀ (fun n => ⟨hhp (φ n), hbd (φ n), hsol (φ n), hcls (φ n)⟩)
      (⟨hh₀, hbU, hU, rfl⟩ : (h₀, U) ∈ rectangleModuli J R₀) hemb.isInducing hF)).exists
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.pair i j hij).crosses (D.pair j l hjl).crosses (D.pair l o hlo).crosses
    (D.pair i o hio).crosses (R (φ k))
  have hMk : a (φ k) = M := hχa k
  have key := hturn x y z v lc mc 0 (Real.tanh (π * h (φ k))) hlc (tanh_heights (hhp (φ k))) uc
    (u (φ k)) huc (hbd (φ k)) ν₃ μ _ M (hcq ▸ hν₃) ((hcls (φ k)).symm ▸ hμ) (hcq ▸ hw₃)
    ((hcls (φ k)).symm ▸ hMk ▸ ha (φ k)) (fun a Θc Θ hΘc hΘ e he cs cs' ψs ψs' h1 h2 h3 h4 => by
      obtain ⟨⟨e01, e02⟩, e03⟩ := hk a
      obtain ⟨C, hC⟩ := hT₃ a Θc hΘc
      choose Θ₀ hΘ₀ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₀.disc (L₀.place q)))
      choose Θ₁ hΘ₁ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₁.disc (L₁.place q)))
      choose Θ₂ hΘ₂ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₂.disc (L₂.place q)))
      choose Θ₃ hΘ₃ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₃.disc (L₃.place q)))
      have hB : (StripPath.bottomPoint : ℂ) = 1 * ((-1 : ℝ) * I) := by
        show (-I : ℂ) = _; simp
      have hI : (StripPath.topPoint : ℂ) = 1 * ((1 : ℝ) * I) := by
        show (I : ℂ) = _; simp
      have q01 := e01 Θ (ΘU a) hΘ (hΘU a) Θ₀ hΘ₀ Θ₁ hΘ₁ _ _ hB hB
      have q02 := e02 Θ (ΘU a) hΘ (hΘU a) Θ₀ hΘ₀ Θ₂ hΘ₂ _ _ hB hB
      have q03 := e03 Θ (ΘU a) hΘ (hΘU a) Θ₀ hΘ₀ Θ₃ hΘ₃ _ _ hB hI
      simp only [hf₀ _ a _ (hΘ₀ _), hf₁ _ a _ (hΘ₁ _), hf₂ _ a _ (hΘ₂ _), hf₃ _ a _ (hΘ₃ _),
        ContinuousMap.id_apply] at q01 q02 q03
      simp only [congrArg Θ (hv₁ (h (φ k)) _ hB), congrArg (ΘU a) (hv₁ h₀ _ hB),
        congrArg Θ (hv₂ (h (φ k)) (δ (h (φ k))) _ hB), congrArg (ΘU a) (hv₂ h₀ (δ h₀) _ hB),
        congrArg Θ (hv₀ (h (φ k)) _ hB), congrArg (ΘU a) (hv₀ h₀ _ hB),
        congrArg Θ (hv₃ (h (φ k)) _ hI), congrArg (ΘU a) (hv₃ h₀ _ hI)] at q01 q02 q03
      have key : ∀ {a : Fin 5} {p q : closedBall (0 : ℂ) 1},
          (p : ℂ) = cexp (Polygon.rectangleTimes lc mc a * I) →
          (q : ℂ) = cexp (Polygon.rectangleTimes 0 (Real.tanh (π * h (φ k))) a * I) →
          Θ q - Θc p = Θ (rectangleVertex (h (φ k)) 0) -
            ΘU _ (rectangleVertex h₀ 0) + ∑ t, f₀ (L₀.place t) _ - C :=
        fun {a p q} hp hq => by
          have hc := apply_rectangleTimes hlc hC a hp
          have hn := apply_rectangleTimes (tanh_heights (hhp (φ k)))
            (boundaryIn_vertexValues (h (φ k)) Θ) a hq
          fin_cases a <;> simp at hc hn <;> rw [hc, hn] <;> simp <;> linarith
      have r₁ := key (a := ⟨e, by omega⟩) h1 h3
      have r₂ := key (a := ⟨e + 1, by omega⟩) h2 h4
      linarith)
  exact ⟨φ k, x', y', z', v', R₀, μ₀, μ, ⟨(h₀, U), hh₀, hbU, hU, rfl⟩, hμ₀, hμ, by linarith, hwind⟩

/-- **No bubbles at positive height.**  When the rectangles of the family bounded by `β` at the
marked points have index at least minus one, such rectangles of bounded energy and index at most
zero, of heights tending to a positive number, have small squares. -/
theorem hasSmallRectangleSquares_of_windsUpTo {β : ℤ}
    (hlow : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
      Nonempty ↥(rectangleModuli J R) → ∀ ν,
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν → -1 ≤ ν)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    {R : ℕ → D.RectClass x y z v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, (h n, u n) ∈ rectangleModuli J (R n)) (hb : ∀ n, WindsUpTo Δ β (R n))
    (hμ : ∀ n, ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    HasSmallRectangleSquares e h (fun n => δ (h n)) u := by
  by_contra hnot
  obtain ⟨k, x', y', z', v', R₀, μ₀, μ, hne, hμ₀, hμk, hle, hwind⟩ :=
    exists_deficit_class Δ hJ hij hjl hlo hio hil hjo hP h₀P h₁P h₂P h₃P G he m₀ hh hh₀ hu hb hA
      hnot
  obtain ⟨ν, hν, hνk⟩ := hμ k
  have h1 := MultiAnalyticData.rectangleClassIndex_unique hij hjl hlo hio hμk hνk
  have h2 := hlow _ _ _ _ R₀ (fun q hq r hr => by
    obtain ⟨r', hr', -⟩ := existsUnique_winding Δ hq (R k)
    exact (hwind q hq r r' hr hr').trans (hb k q hq r' hr')) (nonempty_coe_sort.2 hne) μ₀ hμ₀
  omega

end FurtherTheory.FloerNaturality.Associativity
