/-
Finiteness of the rectangles of index minus one with a bound at the marked points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Bubbles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassFinite
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCountedFinite
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedRectangles

/-!
# Finitely many rectangles of bounded domain

Let the rectangles that wind at most `β` times about each marked point have bounded energy, be
regular in index at most zero and, in index at most minus one, have heights in a compact interval
of positive numbers, and let non-constant discs have index at least one.  Then finitely many of
them have index minus one (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Section 8.4).

## Main definitions

* `Associativity.HasRegularRectanglesWithin`: the regularity.

## Main results

* `Associativity.neg_one_le_rectangleIndex`: no smaller index.
* `Associativity.finite_rectangles_of_windsUpTo`: the finiteness.
-/

open Filter Metric Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- The rectangles of the classes of index at most `0` that wind at most `β` times about each
marked point are regular in their frame or in the turned one. -/
def HasRegularRectanglesWithin (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j l o : Fin N)
    (Jr : RectangleFields D.Surface D.d) (β : ℤ) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q)

variable {Δ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jr : RectangleFields D.Surface D.d}

/-- **No rectangle of a regular family has a bounded class of index less than `-1`.** -/
theorem neg_one_le_rectangleIndex {β : ℤ} (hij : i ≠ j) (hio : i ≠ o)
    (hreg : HasRegularRectanglesWithin Δ p i j l o Jr β) {x : D.Generator i j}
    {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hR : WindsUpTo Δ β R) (hne : Nonempty ↥(rectangleModuli Jr R)) {ν : ℤ}
    (hν : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν) :
    -1 ≤ ν := by
  by_contra! hlt
  exact hlt.not_ge (index_add_one_nonneg_of_family (hreg x y z v R hR ν (by omega) hν) hν
    (hν.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve o)
      (D.pair i j hij).crosses (D.pair i o hio).crosses) (nonempty_coe_sort.1 hne))

variable (Δ) (hij : i < j) (hjl : j < l) (hlo : l < o) {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {β : ℤ} {E : ℝ≥0}
  (hE : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R →
    ∀ a ∈ rectangleModuli Jr R, energy G (ball 0 1) (diskExtension a.2) ≤ E)
  (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
  {a b : ℝ} (ha : 0 < a)
  (hbounds : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ -1 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b)
  (hp : 2 < p) (hp' : p ≠ ⊤) (hreg : HasRegularRectanglesWithin Δ p i j l o Jr β)
  [Subsingleton (Fin D.k)] (m : Fin D.k)

include hij hjl hlo hJr hJ he hpos hreg m

/-- Sequences of bounded rectangles of a regular family have small squares at positive heights. -/
theorem hasSmallRectangleSquares_of_regular {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {h₀ : ℝ} {R : ℕ → D.RectClass x y z v}
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hh : Tendsto (fun n => (q n).1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hb : ∀ n, WindsUpTo Δ β (R n))
    (hμ : ∀ n, ∃ μ ≤ 0,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) (R n) μ)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ A) :
    HasSmallRectangleSquares e (fun n => (q n).1) (fun n => σ (q n).1) fun n => (q n).2 :=
  have hio := (hij.trans hjl).trans hlo
  hasSmallRectangleSquares_of_windsUpTo Δ hJr hij.ne hjl.ne hlo.ne hio.ne (hij.trans hjl).ne
    (hjl.trans hlo).ne (fun m => by fin_cases m <;> exact hJ _ _) (hpos i j hij) (hpos j l hjl)
    (hpos l o hlo) (hpos i o hio) G he m
    (fun _ _ _ _ _ hR hne _ hν => neg_one_le_rectangleIndex hij.ne hio.ne hreg hR hne hν)
    hh hh₀ hq hb hμ hA

include hE ha hbounds hp hp'

/-- **Finitely many rectangles in a bounded class** of index minus one. -/
theorem finite_rectangleModuli_of_windsUpTo {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hβ : WindsUpTo Δ β R) : Finite ↥(rectangleModuli Jr R) := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have := Δ.discreteTopology_rectangleModuli hij.ne hjl.ne hlo.ne hio.ne hJr hP hp hp' hμ
    (hreg x y z v R hβ (-1) (by norm_num) hμ)
  refine not_infinite_iff_finite.1 fun hinf => ?_
  let f := Infinite.natEmbedding ↥(rectangleModuli Jr R)
  obtain ⟨h₀, hh₀, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq
    fun n => hbounds x y z v R hβ (-1) le_rfl hμ (f n).1 (f n).2
  have hEn := fun n => hE x y z v R hβ _ (f (s n)).2
  obtain ⟨t, ht, ⟨q, hq⟩ | ⟨h0, -⟩⟩ := exists_subseq_tendsto_or_end Δ hij hjl hlo hJr hJ hpos
    (fun _ _ _ _ _ hc hne _ hν => neg_one_le_rectangleIndex hij.ne hio.ne hreg hc hne hν)
    (by norm_num : (-1 : ℤ) ≤ 0) hμ hβ G he (f ∘ s) hlim (ha.trans_le hh₀.1) hEn
    (hasSmallRectangleSquares_of_regular Δ hij hjl hlo hJr hJ G he hpos hreg m hlim
      (ha.trans_le hh₀.1) (fun n => (f (s n)).2) (fun _ => hβ) (fun _ => ⟨-1, by norm_num, hμ⟩) hEn)
  · rw [nhds_discrete] at hq
    obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_pure.1 hq)
    exact (Nat.lt_succ_self M).ne
      ((hs.comp ht).injective (f.injective ((hM M le_rfl).trans (hM (M + 1) M.le_succ).symm)))
  · omega

/-- **Finitely many rigid rectangles** wind at most `β` times about each marked point. -/
theorem finite_rectangles_of_windsUpTo (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) :
    {t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v |
      WindsUpTo Δ β t.1.1}.Finite := by
  have hio := (hij.trans hjl).trans hlo
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hS : {R | R ∈ {R : D.RectClass x y z v | WindsUpTo Δ β R ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1)} ∧
      ∃ q ∈ rectangleModuli Jr R, q.1 ∈ Icc a b}.Finite :=
    Δ.finite_rectangleClasses_Icc_of_squares hij.ne hjl.ne hlo.ne hio.ne (hij.trans hjl).ne hJr
      hP G he _ (fun R hR => hE x y z v R hR.1) (fun R q hR hq h₀ hh₀ hh =>
        hasSmallRectangleSquares_of_regular Δ hij hjl hlo hJr hJ G he hpos hreg m hh hh₀ hq
          (fun n => (hR n).1) (fun n => ⟨-1, by norm_num, (hR n).2⟩)
          fun n => hE x y z v _ (hR n).1 _ (hq n)) ha
  have : Finite {R : {R : D.RectClass x y z v // Polygon.IsRectangleClassIndex (D.curve i)
      (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      WindsUpTo Δ β R.1 ∧ Nonempty ↥(rectangleModuli Jr R.1)} := by
    refine ((hS.preimage Subtype.val_injective.injOn).subset ?_).to_subtype
    exact fun R ⟨hR, ⟨q⟩⟩ =>
      ⟨⟨hR, R.2⟩, q.1, q.2, hbounds x y z v R.1 hR _ le_rfl R.2 q.1 q.2⟩
  have := fun R : {R : {R : D.RectClass x y z v // Polygon.IsRectangleClassIndex (D.curve i)
      (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      WindsUpTo Δ β R.1 ∧ Nonempty ↥(rectangleModuli Jr R.1)} =>
    finite_rectangleModuli_of_windsUpTo Δ hij hjl hlo hJr hJ G he hE hpos ha hbounds hp hp' hreg m
      R.1.2 R.2.1
  refine ((Set.finite_univ (α := Σ R : {R : {R : D.RectClass x y z v //
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1)} //
      WindsUpTo Δ β R.1 ∧ Nonempty ↥(rectangleModuli Jr R.1)}, ↥(rectangleModuli Jr R.1.1))).image
    fun t => ⟨t.1.1, t.2⟩).subset fun t ht => ⟨⟨⟨t.1, ht, ⟨t.2⟩⟩, t.2⟩, trivial, rfl⟩

end FurtherTheory.FloerNaturality.Associativity
