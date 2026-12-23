/-
Plumbed rectangles of growing height and of index at most zero do not bubble.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.BoundedCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.NeckCoreTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.RectangleTurnIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectangleNeckBubbling
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectangleNeckWindowCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectanglePairTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.RectangleSpliceTurns

/-!
# No bubbles in a growing neck

Rectangles of growing height in a family plumbed from two families over triangles that bubble
leave two triangles and chains of discs whose composite is a pair of triangles along which maps
to the circle turn as along a rectangle of the sequence and which winds less about the basepoint.
When non-constant discs of the five paths have positive index and triangles of the two families
non-negative index, the index of that rectangle is thus at least two, so rectangles of index at
most zero have small squares (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.exists_hasTurns_mk`: the turns of a triangle.
* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_isHolomorphicRectangle`,
  `FloerAnalysis.MultiAnalyticData.sum_multiplicity_comp_le`: positivity at a basepoint.
* `FloerAnalysis.MultiAnalyticData.exists_two_le_index_of_neck`: bubbles force index two.
* `FloerAnalysis.MultiAnalyticData.hasSmallRectangleSquares_of_neck_of_index_le_zero`: no bubbles.
-/

open Bundle Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open FloerAnalysis.FamilySpace (Family)

/-- The angles along a triangle have increases between its vertices. -/
theorem exists_hasTurns_mk {X : Type*} [TopologicalSpace X] {κ : Type*} (h : κ → C(X, Circle))
    {Ta Tb Tc : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) :
    ∃ t : κ → ℝ × ℝ, HasTurns h (Quot.mk _ ⟨u, hu⟩) t ∧
      ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (u z)) →
        ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -1 →
          (Θ z - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) =
            t a := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  choose L hL using fun a => Bubble.exists_angle_closedBall ((h a).comp u)
  let p : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have key : ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (u z)) →
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -1 →
        (Θ z - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) =
          (L a p - L a StripPath.bottomPoint,
            L a StripPath.topPoint - L a StripPath.bottomPoint) := fun a Θ hΘ z hz => by
    obtain rfl : z = p := Subtype.ext hz
    have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous (L a).continuous
      (fun s => (hΘ s).trans (hL a s).symm)
    refine Prod.ext ?_ ?_
    · show Θ p - Θ StripPath.bottomPoint = L a p - L a StripPath.bottomPoint
      linarith [heq p StripPath.bottomPoint]
    · show Θ StripPath.topPoint - Θ StripPath.bottomPoint =
        L a StripPath.topPoint - L a StripPath.bottomPoint
      linarith [heq StripPath.topPoint StripPath.bottomPoint]
  exact ⟨_, ⟨u, hu, rfl, key⟩, key⟩

/-- Finite sets, one of which has a point, have at least one point in all. -/
theorem one_le_sum_ncard {ι α : Type*} [Fintype ι] {B : ι → Set α} (hB : ∀ q, (B q).Finite)
    (h : ∃ q, (B q).Nonempty) : (1 : ℤ) ≤ ∑ q, ((B q).ncard : ℤ) := by
  obtain ⟨q, hq⟩ := h
  refine le_trans ?_ (Finset.single_le_sum (f := fun q => ((B q).ncard : ℤ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ q))
  exact_mod_cast (ncard_pos (hB q)).2 hq

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Some of finitely many holomorphic discs cover the basepoint at most as often as all. -/
theorem sum_multiplicity_comp_le {m₀ : Fin D.k} {a b : Fin N} {m L : ℕ} {ι : Fin L → Fin m}
    {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : ∀ q, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) (xs q)
      (ys q) (w q)) (hhol : ∀ q, Bubble.IsHolomorphicIn Δ.nearDiagonal (w q)) {n : Fin m → ℤ}
    (hn : ∀ q, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
      (range ∘ D.curve b) (D.w m₀) (Quot.mk _ ⟨w q, hw q⟩) (n q))
    (hι : Function.Injective ι) : ∑ q, n (ι q) ≤ ∑ q, n q := by
  rw [← Finset.sum_image (f := n) fun a _ b _ h => hι h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
    Δ.multiplicity_nonneg_of_holomorphicIn (Δ.w_mem m₀) (hw q) (hhol q) (hn q)

/-- A holomorphic rectangle of nearly symmetric fields winds non-negatively about a basepoint. -/
theorem winding_nonneg_of_isHolomorphicRectangle {i j l o : Fin N} {h : ℝ}
    {J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : ∀ w ∈ ball (0 : ℂ) 1, ∀ p ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J w p a = I • a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h J (diskExtension u))
    {p₀ p₁ p₂ p₃ : SymmetricProductSpace D.Surface D.d}
    (hbd : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) p₀ p₁ p₂ p₃) u)
    (hpos : 0 < h) (m₀ : Fin D.k) {M : ℤ}
    (hM : HasRectangleWinding (D.w m₀) (rectangleClassAt (tanh_heights hpos) u hbd) M) :
    0 ≤ M := by
  have hoff : ∀ a k, D.w m₀ ∉ (range ∘ D.curve a) k := fun a => D.w_notMem_circle' m₀ a
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have hball : ∀ w ∈ ball (0 : ℂ) 1, w ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h :=
    fun w hw => ⟨ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hw⟩
  exact (discWinding_nonneg_and_le (N := ⋃ a, familySet D.curve a) (B := Δ.marked)
    (Δ.meetsEveryRegion) hV hB hJ (hu.smooth.mono fun w hw => hball w hw) hu.holomorphic
    (fun w hw q hq => mem_circles_of_boundaryIn hbd hw hq)
    (Δ.marked_finite_and_off.2 _ (Δ.w_mem m₀))
    ((hasRectangleWinding_rectangleClassAt_iff (hoff i) (hoff j) (hoff l) (hoff o) _ hbd).1 hM)).1

end MultiAnalyticData

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l) (hjo : j ≠ o)
  {P : Fin 4 → D.PathOn}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {Pm : D.PathOn}
  (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm)
  (h₀P : D.HasPositiveIndex i j (P 0)) (h₁P : D.HasPositiveIndex j l (P 1))
  (h₂P : D.HasPositiveIndex l o (P 2)) (h₃P : D.HasPositiveIndex i o (P 3))
  (hmP : D.HasPositiveIndex i l Pm) {T : ℝ}
  {F₁ F₂ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (P 0) (P 1) Pm T F₁)
  (hF₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric Pm (P 2) (P 3) T F₂)
  (h0₁ : ∀ (a : D.Generator i j) (b : D.Generator j l) (c : D.Generator i l)
    (ψ : D.TriClass a b c) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁ ψ).Nonempty →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)
  (h0₂ : ∀ (a : D.Generator i l) (b : D.Generator l o) (c : D.Generator i o)
    (ψ : D.TriClass a b c) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂ ψ).Nonempty →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ μ → 0 ≤ μ)
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k)

set_option maxHeartbeats 800000 in
include hij hjl hlo hio hil hjo hP hPm h₀P h₁P h₂P h₃P hmP hF₁ hF₂ h0₁ h0₂ he in
/-- **Bubbles force index two.**  Without small squares some rectangle of a sequence of plumbed
rectangles of growing height, bounded winding and bounded energy has index at least two. -/
theorem exists_two_le_index_of_neck {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hbig : ∀ n, 2 * |T| + 10 ≤ h n) {Jr : RectangleFields D.Surface D.d}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → Jr (h n, z) = rectangleFamily (h n / 2) F₁ F₂ z)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, (h n, u n) ∈ rectangleModuli Jr (R n)) {b : ℕ}
    (hb : ∀ n M, HasRectangleWinding (D.w m₀) (R n) M → M ≤ (b : ℤ)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ HasSmallRectangleSquares e h (fun _ => 0) u) :
    ∃ n μ, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ ∧
      2 ≤ μ := by
  classical
  choose hhp hbd hsol hcls using hu
  dsimp only at hhp hbd hsol hcls
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hpre : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hoff : ∀ a k, D.w m₀ ∉ (range ∘ D.curve a) k := fun a => D.w_notMem_circle' m₀ a
  set J : ℕ → ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p :=
    fun n w => Jr (h n, w) with hJdef
  obtain ⟨_, _, -, htame, -⟩ :=
    Δ.exists_neck_estimates G hP hPm hF₁ hF₂ hbig hsol he hij (J := J) hJ hA
  -- along a subsequence the windings are constant
  choose a ha _ using fun n => existsUnique_hasRectangleWinding (hoff i) (hoff j) (hoff l)
    (hoff o) (R n)
  have hnn : ∀ n, 0 ≤ a n := fun n => Δ.winding_nonneg_of_isHolomorphicRectangle
    (fun w hw => (htame n w hw).2) (hsol n) (hbd n) (hhp n) m₀ ((hcls n).symm ▸ ha n)
  obtain ⟨g, hturn⟩ := D.exists_rectangle_turn_maps hij hjl hlo hio hil hjo m₀
  obtain ⟨φ₀, x', y', w₁, w₂, z', v', C₁, C₂, U₁, U₂, B₁, B₂, K₁, K₂, K₃, K₄, K, hφ₀, hU₁, hU₂,
      hK₁, hK₂, hconc⟩ :=
    Δ.exists_rectangle_neck_bubbling G hij hjl hlo hio hil hP hPm hF₁ hF₂ hh hbig (J := J) hJ
      hsol he hA g (fun n => apply_rectangleVertex (hbd n)) hnot
  obtain ⟨M, hM⟩ : ∃ M, ∃ᶠ k in atTop, a (φ₀ k) = M := by
    by_contra hno
    push Not at hno
    have hfin : (range fun k => a (φ₀ k)).Finite := (finite_Icc (0 : ℤ) b).subset <|
      range_subset_iff.2 fun k => ⟨hnn _, hb _ _ (ha _)⟩
    obtain ⟨k, hk⟩ := ((eventually_all_finite hfin).2 fun c _ => hno c).exists
    exact hk _ (mem_range_self k) rfl
  obtain ⟨χ, hχ, hχa⟩ := extraction_of_frequently_atTop hM
  set φ : ℕ → ℕ := fun k => φ₀ (χ k) with hφ
  let L₁ := K₁.compSubseq hχ
  let L₂ := K₂.compSubseq hχ
  let L₃ := K₃.compSubseq hχ
  let L₄ := K₄.compSubseq hχ
  let L := K.compSubseq hχ
  have hcore₁ := hK₁.comp_subseq hχ
  have hcore₂ := hK₂.comp_subseq hχ
  -- the multiplicities and the count
  obtain ⟨n₁, hn₁, -⟩ := existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) C₁
  obtain ⟨n₂, hn₂, -⟩ := existsUnique_isTriangleMultiplicity (hoff i) (hoff l) (hoff o) C₂
  choose M₁ hM₁ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff j)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.source k) (L₁.target k))
  choose M₂ hM₂ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff j) (hoff l)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.source k) (L₂.target k))
  choose M₃ hM₃ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff l) (hoff o)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) (L₃.source k) (L₃.target k))
  choose M₄ hM₄ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff o)
    (Quot.mk _ ⟨L₄.disc k, L₄.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) (L₄.source k) (L₄.target k))
  choose Mn hMn _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l)
    (Quot.mk _ ⟨L.disc k, L.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L.source k) (L.target k))
  have hcount := Δ.multiplicity_add_sum_le_of_neck m₀ hF₁ hF₂
    (hh.comp (hφ₀.comp hχ).tendsto_atTop) (fun k => hhp (φ k))
    (J := fun k => J (φ k)) (fun k w hw => (htame (φ k) w hw).2) (fun k => hsol (φ k))
    (fun k => hbd (φ k)) (M := M)
    (fun k => by rw [hcls (φ k), ← hχa k]; exact ha (φ k))
    (he i j hij).isClosedEmbedding.isInducing hU₁ hU₂ hn₁ hn₂ hcore₁ hcore₂ L₁.windows
    L₂.windows L.windows L.before L₃.windows L₄.windows hM₁ hM₂ hMn hM₃ hM₄
  simp only [Finset.sum_add_distrib] at hcount
  have h0' : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), (0 : ℤ) ≤ ∑ q, ((B q).ncard : ℤ) :=
    fun B => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hone : (1 : ℤ) ≤ B₁.ncard + B₂.ncard + ∑ q, ((L₁.points q).ncard : ℤ) +
      ∑ q, ((L₂.points q).ncard : ℤ) + ∑ q, ((L₃.points q).ncard : ℤ) +
      ∑ q, ((L₄.points q).ncard : ℤ) + ∑ q, ((L.points q).ncard : ℤ) := by
    have := h0' L₁.points
    have := h0' L₂.points
    have := h0' L₃.points
    have := h0' L₄.points
    have := h0' L.points
    have hB₁ := Nat.cast_nonneg (α := ℤ) B₁.ncard
    have hB₂ := Nat.cast_nonneg (α := ℤ) B₂.ncard
    rcases hconc with h' | h' | h' | h' | h' | h' | h'
    · have : (1 : ℤ) ≤ B₁.ncard := by exact_mod_cast (ncard_pos hcore₁.finite).2 h'
      linarith
    · have : (1 : ℤ) ≤ B₂.ncard := by exact_mod_cast (ncard_pos hcore₂.finite).2 h'
      linarith
    · linarith [one_le_sum_ncard L₁.windows.finite (EndBreaking.exists_nonempty_points hχ h')]
    · linarith [one_le_sum_ncard L₂.windows.finite (EndBreaking.exists_nonempty_points hχ h')]
    · linarith [one_le_sum_ncard L₃.windows.finite (EndBreaking.exists_nonempty_points hχ h')]
    · linarith [one_le_sum_ncard L₄.windows.finite (EndBreaking.exists_nonempty_points hχ h')]
    · linarith [one_le_sum_ncard L.windows.finite h']
  have s₁ := Δ.sum_multiplicity_comp_le L₁.windows.whitney L₁.windows.holo hM₁
    L₁.chain.injective
  have s₂ := Δ.sum_multiplicity_comp_le L₂.windows.whitney L₂.windows.holo hM₂
    L₂.chain.injective
  have s₃ := Δ.sum_multiplicity_comp_le L₃.windows.whitney L₃.windows.holo hM₃
    L₃.chain.injective
  have s₄ := Δ.sum_multiplicity_comp_le L₄.windows.whitney L₄.windows.holo hM₄
    L₄.chain.injective
  have sn := Δ.sum_multiplicity_comp_le L.windows.whitney L.windows.holo hMn
    L.chain.injective
  -- the two triangles with their chains
  choose f₁ hf₁ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₁.disc k))
  choose f₂ hf₂ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₂.disc k))
  choose f₃ hf₃ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₃.disc k))
  choose f₄ hf₄ using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L₄.disc k))
  choose fn hfn using fun k a => Bubble.exists_forall_turn_eq ((g a).comp (L.disc k))
  have hU₁' := hU₁
  have hU₂' := hU₂
  obtain ⟨hW₁, hC₁, -, -⟩ := hU₁
  obtain ⟨hW₂, hC₂, -, -⟩ := hU₂
  obtain ⟨t₁, hT₁, ht₁⟩ := exists_hasTurns_mk g hW₁
  obtain ⟨t₂, hT₂, ht₂⟩ := exists_hasTurns_mk g hW₂
  rw [hC₁] at hT₁
  rw [hC₂] at hT₂
  have hI₁ : D.IndexAtLeast C₁ 0 := by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) C₁
    exact ⟨ν, hν, h0₁ _ _ _ _ _ ⟨U₁, hU₁'⟩ hν⟩
  have hI₂ : D.IndexAtLeast C₂ 0 := by
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse i l hil)
      (D.transverse l o hlo) (D.transverse i o hio) C₂
    exact ⟨ν, hν, h0₂ _ _ _ _ _ ⟨U₂, hU₂'⟩ hν⟩
  have hq : ∀ (_ : Unit) a k, D.w m₀ ∉ (range ∘ D.curve a) k := fun _ => hoff
  obtain ⟨a₁, ha₁, hm₁, hTa₁⟩ := MultiDiagram.exists_spliceFirst_chain hij hjl hil hq h₀P
    L₁.chain L₁.windows.whitney (fun _ => hM₁) hI₁ (fun _ => hn₁) hf₁ hT₁
  obtain ⟨a₂, ha₂, hm₂, hTa₂⟩ := MultiDiagram.exists_spliceSecond_chain hij hjl hil hq h₁P
    L₂.chain L₂.windows.whitney (fun _ => hM₂) ha₁ hm₁ hf₂ hTa₁
  obtain ⟨a₃, ⟨ν, hν, hν0⟩, hm₃, hTa₃⟩ := MultiDiagram.exists_spliceThird_chain hij hjl hil hq hmP
    L.chain L.windows.whitney (fun _ => hMn) ha₂ hm₂ hfn hTa₂
  obtain ⟨b₁, hb₁, hk₁, hTb₁⟩ := MultiDiagram.exists_spliceSecond_chain hil hlo hio hq h₂P
    L₃.chain L₃.windows.whitney (fun _ => hM₃) hI₂ (fun _ => hn₂) hf₃ hT₂
  obtain ⟨b₂, ⟨ν', hν', hν0'⟩, hk₂, hTb₂⟩ := MultiDiagram.exists_spliceThird_chain hil hlo hio hq
    h₃P L₄.chain L₄.windows.whitney (fun _ => hM₄) hb₁ hk₁ hf₄ hTb₁
  obtain ⟨lc, mc, hlc, uc, huc, hcq, hT⟩ := hTa₃.spliceFirstPair hTb₂
  have hμc := Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.pair i j hij).crosses (D.pair j l hjl).crosses (D.pair i l hil).crosses
    (D.pair l o hlo).crosses (D.pair i o hio).crosses hν hν'
  have hwc := hasRectangleWinding_spliceFirstPair (hoff i) (hoff j) (hoff l) (hoff o) (hm₃ ())
    (hk₂ ())
  -- late in the sequence the rectangles turn between the vertices as the composite does
  let gs : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun k => (u (φ k)).comp (diskShift (h (φ k)))
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hlim₁ := Bubble.tendstoLocallyUniformlyOn_ball_of_strip hcore₁.tendsto
  have hlim₂ := Bubble.tendstoLocallyUniformlyOn_ball_of_strip hcore₂.tendsto
  have hFi₁ : ((fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B₁).Finite :=
    hcore₁.finite.image _
  have hFi₂ : ((fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B₂).Finite :=
    hcore₂.finite.image _
  let pm : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  have hbot : ∀ {V : closedBall (0 : ℂ) 1}, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      V = StripPath.bottomPoint := fun hV => Subtype.ext (hV.trans (by
        show (1 : ℂ) * ((-1 : ℝ) * I) = -I
        simp))
  have hmid : ∀ {V : closedBall (0 : ℂ) 1}, (V : ℂ) = -I * ((-1 : ℝ) * I) → V = pm :=
    fun hV => Subtype.ext (hV.trans (by
      show -I * ((-1 : ℝ) * I) = -1
      simp))
  have htop : ∀ {V : closedBall (0 : ℂ) 1}, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      V = StripPath.topPoint := fun hV => Subtype.ext (hV.trans (by
        show (1 : ℂ) * ((1 : ℝ) * I) = I
        simp))
  have hr₀ : ∀ c, rectangleVertex c 0 = StripPath.bottomPoint := fun c => Subtype.ext (by
    simp [rectangleVertex, endVertex, StripPath.bottomPoint])
  have hr₃ : ∀ c, rectangleVertex c 3 = StripPath.topPoint := fun c => Subtype.ext (by
    simp [rectangleVertex, endVertex, StripPath.topPoint])
  have hpm : heightPoint 0 = pm := Subtype.ext (by
    rw [heightPoint_zero (hσ := Or.inr rfl)]
    simp [endVertex, circleNegI, pm])
  have hsh : ∀ c : ℝ, diskShift c StripPath.bottomPoint = StripPath.bottomPoint ∧
      diskShift c StripPath.topPoint = StripPath.topPoint ∧ diskShift c pm = heightPoint c :=
    fun c => by
      obtain ⟨e₁, e₂, e₃⟩ := diskShift_endVertex c
      rw [show StripPath.bottomPoint = endVertex 1 (-1) (Or.inr rfl) from Subtype.ext (by
          simp [endVertex, StripPath.bottomPoint]),
        show StripPath.topPoint = endVertex 1 1 (Or.inl rfl) from Subtype.ext (by
          simp [endVertex, StripPath.topPoint]),
        show pm = endVertex circleNegI (-1) (Or.inr rfl) from Subtype.ext (by
          simp [endVertex, circleNegI, pm])]
      exact ⟨e₁, e₂, e₃⟩
  have hval := fun k => apply_rectangleVertex (hbd (φ k))
  have hvx : ∀ k, u (φ k) StripPath.bottomPoint = x.1 ∧ u (φ k) pm = y.1 ∧
      gs k pm = z.1 ∧ gs k StripPath.topPoint = v.1 := fun k => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hr₀ (h (φ k))]; exact hval k 0
    · rw [← hpm]; exact hval k 1
    · show u (φ k) (diskShift _ pm) = z.1
      rw [(hsh _).2.2]; exact hval k 2
    · show u (φ k) (diskShift _ StripPath.topPoint) = v.1
      rw [(hsh _).2.1, ← hr₃ (h (φ k))]; exact hval k 3
  have hw₁ : U₁ StripPath.topPoint = w₁.1 := hW₁.2.2.1 _ rfl
  have hV₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U₁ V = (L₁.corner 0).1 ∧
          (∀ n, u (φ n) V = (L₁.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U₁ V = (L₁.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₁.corner 0).1 := fun V hV => by
    obtain rfl := hbot hV
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₁.chain.last]; exact hW₁.1 _ rfl
    · rw [L₁.chain.first]; exact (hvx n).1
  have hV₂ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U₁ V = (L₂.corner 0).1 ∧
          (∀ n, u (φ n) V = (L₂.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U₁ V = (L₂.corner (Fin.last _)).1 ∧
          ∀ n, u (φ n) V = (L₂.corner 0).1 := fun V hV => by
    obtain rfl := hmid hV
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₂.chain.last]; exact hW₁.2.1 _ rfl
    · rw [L₂.chain.first]; exact (hvx n).2.1
  have hV₃ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ U₂ V = (L₃.corner 0).1 ∧ (∀ n, gs n V = (L₃.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ U₂ V = (L₃.corner (Fin.last _)).1 ∧
          ∀ n, gs n V = (L₃.corner 0).1 := fun V hV => by
    obtain rfl := hmid hV
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₃.chain.last]; exact hW₂.2.1 _ rfl
    · rw [L₃.chain.first]; exact (hvx n).2.2.1
  have hV₄ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      (1 : ℝ) = 1 ∧ U₂ V = (L₄.corner 0).1 ∧ (∀ n, gs n V = (L₄.corner (Fin.last _)).1) ∨
        (1 : ℝ) = -1 ∧ U₂ V = (L₄.corner (Fin.last _)).1 ∧
          ∀ n, gs n V = (L₄.corner 0).1 := fun V hV => by
    obtain rfl := htop hV
    refine Or.inl ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₄.chain.first]; exact hW₂.2.2.1 _ rfl
    · rw [L₄.chain.last]; exact (hvx n).2.2.2
  have hcorner : ∀ {a b : Fin N} {Q : D.PathOn} {x₀ x₁ : D.Generator a b} {m L : ℕ}
      {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
      {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {ι : Fin L → Fin m} {p : Fin (L + 1) → D.Generator a b}
      (_ : ∀ q, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) (xs q)
        (ys q) (w q)), MultiDiagram.IsDiscChain D Q x₀ x₁ xs ys w ι p →
      ∀ k, (w ∘ ι) k StripPath.bottomPoint = (p k.castSucc).1 ∧
        (w ∘ ι) k StripPath.topPoint = (p k.succ).1 :=
    fun hw hch k => ⟨((hw _).1 _ rfl).trans (hch.source k), ((hw _).2.1 _ rfl).trans (hch.target k)⟩
  have h12 := fun o => L₁.turns.eventually_end_eq hemb L₂.turns norm_one (by simp) (Or.inr rfl)
    (Or.inr rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₂.corner k).1)
    (hcorner L₁.windows.whitney L₁.chain) (hcorner L₂.windows.whitney L₂.chain) hV₁ hV₂
    hFi₁ hlim₁ o
  have hNk : Bubble.HasNeckTurns g (fun k => h (φ k)) (fun k => u (φ k))
      (U₁ StripPath.topPoint) (L.disc ∘ L.place) := hw₁.symm ▸ L.turns
  have h13 := fun o => hNk.eventually_cross_eq hemb L₁.turns L₃.turns norm_one (by simp) norm_one
    (Or.inr rfl) (Or.inr rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₃.corner k).1)
    (q := fun k => (L.corner k).1) (U' := U₂) (rg := 1)
    (hcorner L₁.windows.whitney L₁.chain) (hcorner L₃.windows.whitney L₃.chain)
    (hcorner L.windows.whitney L.chain) (by rw [L.chain.first, hw₁])
    (fun V hV => by rw [L.chain.last]; exact (hW₂.1 V (by simpa using hV)).symm)
    hV₁ hV₃ hFi₁ hFi₂ hlim₁ hlim₂ o
  have h14 := fun o => hNk.eventually_cross_eq hemb L₁.turns L₄.turns norm_one norm_one norm_one
    (Or.inr rfl) (Or.inl rfl) (p := fun k => (L₁.corner k).1) (p' := fun k => (L₄.corner k).1)
    (q := fun k => (L.corner k).1) (U' := U₂) (rg := 1)
    (hcorner L₁.windows.whitney L₁.chain) (hcorner L₄.windows.whitney L₄.chain)
    (hcorner L.windows.whitney L.chain) (by rw [L.chain.first, hw₁])
    (fun V hV => by rw [L.chain.last]; exact (hW₂.1 V (by simpa using hV)).symm)
    hV₁ hV₄ hFi₁ hFi₂ hlim₁ hlim₂ o
  obtain ⟨k, hk⟩ := (eventually_all.2 fun o => ((h12 o).and (h13 o)).and (h14 o)).exists
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.pair i j hij).crosses (D.pair j l hjl).crosses (D.pair l o hlo).crosses
    (D.pair i o hio).crosses (R (φ k))
  have key := hturn x y z v lc mc 0 (Real.tanh (π * h (φ k))) hlc (tanh_heights (hhp (φ k))) uc
    (u (φ k)) huc (hbd (φ k)) _ μ _ M (hcq ▸ hμc) ((hcls (φ k)).symm ▸ hμ) (hcq ▸ hwc)
    ((hcls (φ k)).symm ▸ (show a (φ k) = M from hχa k) ▸ ha (φ k))
    (fun a Θc Θ hΘc hΘ e he cs cs' ψs ψs' h1 h2 h3 h4 => by
      obtain ⟨⟨e12, e13⟩, e14⟩ := hk a
      obtain ⟨Λ₁, hΛ₁⟩ := Bubble.exists_angle_closedBall ((g a).comp U₁)
      obtain ⟨Λ₂, hΛ₂⟩ := Bubble.exists_angle_closedBall ((g a).comp U₂)
      choose Θ₁ hΘ₁ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₁.disc (L₁.place q)))
      choose Θ₂ hΘ₂ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₂.disc (L₂.place q)))
      choose Θ₃ hΘ₃ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₃.disc (L₃.place q)))
      choose Θ₄ hΘ₄ using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L₄.disc (L₄.place q)))
      choose Θn hΘn using fun q => Bubble.exists_angle_closedBall
        ((g a).comp (L.disc (L.place q)))
      set Θg : C(closedBall (0 : ℂ) 1, ℝ) := Θ.comp (diskShift (h (φ k))) with hΘg
      have hg : ∀ w, Circle.exp (Θg w) = g a (gs k w) := fun w => hΘ _
      have hglue : ∀ (w w' : closedBall (0 : ℂ) 1), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
          (w : ℂ) = discChart 1 (s + (t : ℝ) * I) →
          (w' : ℂ) = discChart 1 (s + (t - h (φ k) : ℝ) * I) → Θ w = Θg w' :=
        fun w w' s hs t hw hw' => congrArg Θ (Subtype.ext (by
          rw [coe_diskShift_eq_stripShift, hw', hw,
            stripShift_discChart_one _ (p := (s, t - h (φ k))) ⟨hs, mem_univ _⟩]
          simp))
      have hB : (StripPath.bottomPoint : ℂ) = 1 * ((-1 : ℝ) * I) := by
        show (-I : ℂ) = _; simp
      have hP' : (pm : ℂ) = -I * ((-1 : ℝ) * I) := by show (-1 : ℂ) = _; simp
      have hT' : (StripPath.topPoint : ℂ) = 1 * ((1 : ℝ) * I) := by
        show (I : ℂ) = _; simp
      have hN' : (StripPath.bottomPoint : ℂ) = 1 * -I := by
        show (-I : ℂ) = _; simp
      have q12 := e12 Θ Λ₁ hΘ hΛ₁ Θ₁ hΘ₁ Θ₂ hΘ₂ _ _ hB hP'
      have q13 := e13 Θ Θg Λ₁ Λ₂ hΘ hg hglue hΛ₁ hΛ₂ Θ₁ hΘ₁ Θ₃ hΘ₃ Θn hΘn _ _ _ hB hP' hN'
      have q14 := e14 Θ Θg Λ₁ Λ₂ hΘ hg hglue hΛ₁ hΛ₂ Θ₁ hΘ₁ Θ₄ hΘ₄ Θn hΘn _ _ _ hB hT' hN'
      simp only [hf₁ _ a _ (hΘ₁ _), hf₂ _ a _ (hΘ₂ _), hf₃ _ a _ (hΘ₃ _), hf₄ _ a _ (hΘ₄ _),
        hfn _ a _ (hΘn _), hΘg, ContinuousMap.comp_apply, (hsh _).2.1, (hsh _).2.2]
        at q12 q13 q14
      have d₁ := Prod.ext_iff.1 (ht₁ a Λ₁ hΛ₁ pm rfl)
      have d₂ := Prod.ext_iff.1 (ht₂ a Λ₂ hΛ₂ pm rfl)
      simp only at d₁ d₂
      have hrel : ∀ {c : Fin 5} {p q : closedBall (0 : ℂ) 1},
          (p : ℂ) = cexp (Polygon.rectangleTimes lc mc c * I) →
          (q : ℂ) = cexp (Polygon.rectangleTimes 0 (Real.tanh (π * h (φ k))) c * I) →
          Θ q - Θc p = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint :=
        fun {c p q} hp hq => by
          have hc := hT a Θc hΘc c p hp
          have hn := apply_rectangleTimes (tanh_heights (hhp (φ k)))
            (boundaryIn_vertexValues (h (φ k)) Θ) c hq
          have e₀ : Θ (rectangleVertex (h (φ k)) 0) = Θ StripPath.bottomPoint :=
            congrArg Θ (hr₀ _)
          have e₁ : Θ (rectangleVertex (h (φ k)) 1) = Θ pm := congrArg Θ hpm
          have e₂ : Θ (rectangleVertex (h (φ k)) 2) = Θ (heightPoint (h (φ k))) := rfl
          have e₃ : Θ (rectangleVertex (h (φ k)) 3) = Θ StripPath.topPoint :=
            congrArg Θ (hr₃ _)
          fin_cases c <;> simp at hc hn <;> linarith
      have r₁ := hrel (c := ⟨e, by omega⟩) h1 h3
      have r₂ := hrel (c := ⟨e + 1, by omega⟩) h2 h4
      linarith)
  exact ⟨φ k, μ, hμ, by linarith⟩

include hij hjl hlo hio hil hjo hP hPm h₀P h₁P h₂P h₃P hmP hF₁ hF₂ h0₁ h0₂ he m₀ in
/-- **No bubbles in a growing neck.**  When non-constant discs of the five paths have positive
index and triangles of the two families non-negative index, plumbed rectangles of growing height,
bounded winding, index at most zero and bounded energy have small squares. -/
theorem hasSmallRectangleSquares_of_neck_of_index_le_zero {h : ℕ → ℝ}
    (hh : Tendsto h atTop atTop) (hbig : ∀ n, 2 * |T| + 10 ≤ h n)
    {Jr : RectangleFields D.Surface D.d}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → Jr (h n, z) = rectangleFamily (h n / 2) F₁ F₂ z)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, (h n, u n) ∈ rectangleModuli Jr (R n)) {b : ℕ}
    (hb : ∀ n M, HasRectangleWinding (D.w m₀) (R n) M → M ≤ (b : ℤ))
    (hμ : ∀ n μ, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (R n) μ → μ ≤ 0)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    HasSmallRectangleSquares e h (fun _ => 0) u := by
  by_contra hnot
  obtain ⟨n, μ, hn, h2⟩ := Δ.exists_two_le_index_of_neck hij hjl hlo hio hil hjo hP hPm h₀P h₁P
    h₂P h₃P hmP hF₁ hF₂ h0₁ h0₂ G he m₀ hh hbig hJ hu hb hA hnot
  linarith [hμ n μ hn]

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
