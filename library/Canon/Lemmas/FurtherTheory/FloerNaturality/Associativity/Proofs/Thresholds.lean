/-
Rectangles of large and of small height with a bound at the marked points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Pieces
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleGrowingSquares
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVanishingSquares
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerIndexEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckIndexEnd

/-!
# Thresholds for rectangles of bounded domain

The rectangles of a tamed family that wind at most `β` times about each marked point have bounded
energy, without any admissibility.  Where the family is plumbed from two regular families over
triangles, those of index at most zero are therefore regular of index zero beyond one height, and
below one height in the turned reading (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 8.4).

## Main results

* `Associativity.exists_energy_bound`: the bound on the energy.
* `Associativity.exists_height_isRegularRectangle`: large heights.
* `Associativity.exists_height_isRegularRectangle_turned`: small heights.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {Jr : RectangleFields D.Surface D.d} {β : ℕ}

/-- **Rectangles bounded at the marked points have bounded energy,** of all heights and between all
generators, when the family is tamed with one constant. -/
theorem exists_energy_bound (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ} (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q))
    (β : ℕ) :
    ∃ E : ℝ≥0, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
      ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E := by
  obtain ⟨K, hK⟩ := Δ.exists_energy_le_rectangle G (a := i) (b := j) (e := l) (o := o) C
  refine ⟨K * β, fun x y z v R hR a ha => ?_⟩
  have hfin := Δ.energy_ne_top_of_rectangleModuli hij hjl hlo hio hJ hP G ha
  obtain ⟨h, u⟩ := a
  obtain ⟨hh, hu, hf, rfl⟩ := ha
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (h, w) ∈ rectangleDomain := fun w hw =>
    ⟨hh, ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  exact hK β x y z v 0 (Real.tanh (π * h)) (fun w => Jr (h, w)) u hu
    (fun w hw => ⟨htame _ (hball w hw),
      (hJ.nearlySymmetric _ (hball w hw)).2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
    (hf.smooth.mono fun w hw => (hball w hw).2) hf.holomorphic hfin fun q hq r hr => by
      have hoff := D.notMem_circle (Δ.marked_finite_and_off.2 q hq)
      exact hR q hq r ((hasRectangleWinding_rectangleClassAt_iff (hoff i) (hoff j) (hoff l)
        (hoff o) (tanh_heights hh) hu).2 hr)

/-- A triangle of a regular family has index at least zero. -/
theorem indexAtLeast_of_regular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : Fin N → Fin N → D.PathOn}
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    {a b c : Fin N} (hab : a < b) (hbc : b < c) {T : ℝ} {K : D.FamilyOn}
    (hK : IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) Δ.marked
      Δ.nearDiagonal Δ.metric (J a b) (J b c) (J a c) T K)
    (hR : HasRegularTriangles (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c) p K)
    {r : D.Generator a b} {s : D.Generator b c} {w : D.Generator a c} (k : D.TriClass r s w)
    (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Nonempty) : D.IndexAtLeast k 0 := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.isCurveFamily_curve c) (D.transverse a b hab.ne)
    (D.transverse b c hbc.ne) (D.transverse a c (hab.trans hbc).ne) k
  exact ⟨ν, hν, Δ.index_nonneg_of_mem (J := ⟨K, hK⟩) hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
    (hJ b c) (hJ a c) (Δ.hasTriangleFredholmIndex hab.ne hbc.ne (hab.trans hbc).ne (hJ a b)
      (hJ b c) (hJ a c) hp hp' T) hν hR hu⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) [Subsingleton (Fin D.k)]
  (m : Fin D.k) {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b)) {K₁ K₂ : D.FamilyOn} {σ : ℝ → ℝ}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e) {E : ℝ≥0}
  (hE : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
    ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)

omit [Subsingleton (Fin D.k)] in
/-- Rectangles bounded at the marked points are bounded at the basepoints. -/
theorem isSequenceUpTo_of_windsUpTo {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {R : ℕ → D.RectClass x y z v}
    (hR : ∀ n, WindsUpTo Δ β (R n))
    (hi : ∀ n, ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ)
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) : D.IsSequenceUpTo Jr β x y z v q := fun n =>
  ⟨R n, hq n, fun m => hR n _ (Δ.w_mem m), hi n⟩

include hp hp' m hJ hpos hJr he hE

/-- **Beyond one height rectangles of index at most zero bounded at the marked points are regular
of index zero.** -/
theorem exists_height_isRegularRectangle (hij : i < j) (hjl : j < l) (hlo : l < o) {T TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hreg₁ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K₁)
    (hreg₂ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) p K₂)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z) :
    ∃ H : ℝ, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, H ≤ q.1 →
        μ = 0 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hlow₁ : ∀ (a : D.Generator i j) (b : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m =>
    indexAtLeast_of_regular Δ hp hp' hJ hij hjl hK₁ hreg₁
  have hlow₂ : ∀ (a : D.Generator i l) (b : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m =>
    indexAtLeast_of_regular Δ hp hp' hJ hil hlo hK₂ hreg₂
  -- one bound for each of the finitely many tuples of vertices
  suffices h : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ H : ℝ, ∀ R : D.RectClass x y z v, WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, H ≤ q.1 →
        μ = 0 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
    have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
    have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
    choose H hH using h
    obtain ⟨H₀, hH₀⟩ := (finite_range fun t : D.Generator i j × D.Generator j l ×
      D.Generator l o × D.Generator i o => H t.1 t.2.1 t.2.2.1 t.2.2.2).bddAbove
    exact ⟨H₀, fun x y z v R hR μ hμ hi q hq hle =>
      hH x y z v R hR μ hμ hi q hq ((hH₀ ⟨(x, y, z, v), rfl⟩).trans hle)⟩
  intro x y z v
  by_contra hcon
  push Not at hcon
  choose R hR μ hμ hi q hq hge hbad using fun n : ℕ =>
    hcon (max (n : ℝ) (max (2 * TJ + 1) (2 * |T| + 10)))
  have hh : Tendsto (fun n => (q n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (hge n)) tendsto_natCast_atTop_atTop
  have hge' : ∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1 := fun n =>
    (le_max_right _ _).trans (hge n)
  have hidx := fun n => (⟨μ n, hμ n, hi n⟩ : ∃ ν ≤ 0,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) ν)
  have hEn := fun n => hE x y z v _ (hR n) _ (hq n)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨s, hs, w', ψ, ψ', hψi, hψi', h0, hsp, U, hU, U', hU', hev⟩ :=
    Δ.exists_subseq_rectangle_index_pair hK₁ hK₂ hJT hJ hpos G he hij hjl hlo hlow₁ hlow₂ hidx hq hh
      hge' hEn (Δ.hasSmallRectangleSquares_of_growingUpTo m hij hjl hlo hJ hpos hlow₁ hlow₂ G he
        hK₁ hK₂ hJT (isSequenceUpTo_of_windsUpTo Δ hR hidx hq) hh hge' hEn)
  obtain ⟨ε, hε, hregular⟩ := Δ.exists_forall_isRegularRectangle_of_mem_neckEndSet hij.ne hjl.ne
    hil.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l) (hJ l o) (hJ i o) (F₁ := ⟨K₁, hK₁⟩)
    (F₂ := ⟨K₂, hK₂⟩) hp hp' (Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
    (Δ.hasTriangleCoefficients hil.ne hlo.ne _ _ _ T)
    (Δ.hasTriangleFredholm hij.ne hjl.ne hil.ne (hJ i j) (hJ j l) (hJ i l) hp hp' T)
    (Δ.hasTriangleFredholm hil.ne hlo.ne hio.ne (hJ i l) (hJ l o) (hJ i o) hp hp' T)
    (Δ.hasTriangleFredholmIndex hij.ne hjl.ne hil.ne (hJ i j) (hJ j l) (hJ i l) hp hp' T)
    (Δ.hasTriangleFredholmIndex hil.ne hlo.ne hio.ne (hJ i l) (hJ l o) (hJ i o) hp hp' T) hP
    (Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne _ _) hJr hJT hψi hψi' rfl hU hU'
    (hreg₁ _ _ _ _ _ hU) (hreg₂ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
  obtain ⟨n, hn⟩ := (hev ε hε).exists
  exact hbad (s n) (MultiAnalyticData.rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne
    (hsp n ▸ hi (s n)) h0) (hregular ⟨q (s n), hsp n ▸ hq (s n)⟩ hn)

/-- **Below one height the turns of rectangles of index at most zero bounded at the marked points
are regular of index zero.** -/
theorem exists_height_isRegularRectangle_turned (hij : i < j) (hjl : j < l) (hlo : l < o)
    {T lo : ℝ} (hlo0 : 0 < lo)
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₁)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₂)
    (hreg₃ : HasRegularTriangles (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) p K₁)
    (hreg₄ : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) p K₂)
    (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₁ K₂ z) :
    ∃ L > 0, ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ L → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hlow₃ : ∀ (a : D.Generator j l) (b : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m =>
    indexAtLeast_of_regular Δ hp hp' hJ hjl hlo hK₃ hreg₃
  have hlow₄ : ∀ (a : D.Generator i j) (b : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass a b m), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      D.IndexAtLeast c 0 := fun a b m =>
    indexAtLeast_of_regular Δ hp hp' hJ hij hjo hK₄ hreg₄
  -- one bound for each of the finitely many tuples of vertices
  suffices h : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o), ∃ L > 0, ∀ R : D.RectClass x y z v, WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ≤ L → μ = 0 ∧
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q) by
    have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
    have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
    have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
    choose L hL0 hL using h
    obtain ⟨b, hb⟩ := (finite_range fun t : D.Generator i j × D.Generator j l ×
      D.Generator l o × D.Generator i o => (L t.1 t.2.1 t.2.2.1 t.2.2.2)⁻¹).bddAbove
    refine ⟨(max b 1)⁻¹, by positivity, fun x y z v R hR μ hμ hi q hq hle =>
      hL x y z v R hR μ hμ hi q hq (hle.trans ?_)⟩
    exact inv_le_of_inv_le₀ (hL0 x y z v) ((hb ⟨(x, y, z, v), rfl⟩).trans (le_max_left _ _))
  intro x y z v
  by_contra hcon
  push Not at hcon
  choose R hR μ hμ hi q hq hle hbad using fun n : ℕ =>
    hcon (min lo (((n : ℝ) + 1)⁻¹)) (lt_min hlo0 (by positivity))
  have hpq : ∀ n, 0 < (q n).1 := fun n => (hq n).1
  have hh : Tendsto (fun n => (q n).1) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hpq n).le) (fun n => (hle n).trans (min_le_right _ _))
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hh.eventually_le_const (lt_min hlo0 one_pos)).and
    ((tendsto_two_mul_dualModulus.comp
      (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpq⟩)).eventually_ge_atTop
        (2 * |T| + 10)))
  have hge := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  have hidx := fun n => (⟨μ (n + n₀), hμ _, hi _⟩ : ∃ ν ≤ 0,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R (n + n₀)) ν)
  have hEn := fun n => hE x y z v _ (hR (n + n₀)) _ (hq (n + n₀))
  have hh' := hh.comp (tendsto_add_atTop_nat n₀)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨s, hs, w', ψ, ψ', hψi, hψi', h0, hsp, U, hU, U', hU', hev⟩ :=
    Δ.exists_subseq_flipped_index_pair hK₃ hK₄ hJT hJ hpos G he hij hjl hlo hlow₃ hlow₄ hidx
      (fun n => hq (n + n₀)) hh' (fun n => (hge n).1) (fun n => (hge n).2) hEn
      (Δ.hasSmallFlippedSquares_of_vanishingUpTo m hij hjl hlo hJ hpos hlow₃ hlow₄ G he hK₃ hK₄ hJT
        (isSequenceUpTo_of_windsUpTo Δ (fun n => hR (n + n₀)) hidx fun n => hq (n + n₀)) hh'
        (fun n => (hge n).symm) hEn)
  obtain ⟨ε, hε, hregular⟩ := Δ.exists_forall_isRegularRectangle_of_mem_lowerNeckEndSet hij.ne
    hjl.ne hjo.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ j o) (hJ l o) (hJ i o)
    (F₃ := ⟨K₁, hK₃⟩) (F₄ := ⟨K₂, hK₄⟩) hp hp' (Δ.hasTriangleCoefficients hjl.ne hlo.ne _ _ _ T)
    (Δ.hasTriangleCoefficients hij.ne hjo.ne _ _ _ T)
    (Δ.hasTriangleFredholm hjl.ne hlo.ne hjo.ne (hJ j l) (hJ l o) (hJ j o) hp hp' T)
    (Δ.hasTriangleFredholm hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) hp hp' T)
    (Δ.hasTriangleFredholmIndex hjl.ne hlo.ne hjo.ne (hJ j l) (hJ l o) (hJ j o) hp hp' T)
    (Δ.hasTriangleFredholmIndex hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) hp hp' T) hP
    (Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne' _ _) hJr hlo0
    (fun h h0 hh => hJT h h0 hh.le) hψi hψi' rfl hU hU' (hreg₃ _ _ _ _ _ hU)
    (hreg₄ _ _ _ _ _ hU') (he i j hij.ne).isClosedEmbedding.isEmbedding
  obtain ⟨n, hn⟩ := (hev ε hε).exists
  exact hbad (s n + n₀) (MultiAnalyticData.rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne
    (hsp n ▸ hi (s n + n₀)) h0) (hregular ⟨q (s n + n₀), hsp n ▸ hq (s n + n₀)⟩ hn)

end FurtherTheory.FloerNaturality.Associativity
