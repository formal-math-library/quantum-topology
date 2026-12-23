/-
The pieces of rectangles that wind a bounded number of times about the marked points.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndsBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquaresUpTo

/-!
# Rectangles of bounded domain

A diagram that is admissible for one `Spinᶜ` structure only does not bound the energy of all
rectangles of one multiplicity at the basepoint.  But the rectangles that wind at most `β` times
about each marked point have bounded energy in every diagram, and so do the pieces into which they
split.  When non-constant discs have index at least one and rectangles bounded by `β` index at least
minus one, a class of index at most zero bounded by `β` takes at most one disc, of index one, and
leaves a rectangle of index minus one bounded by `β` (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 8.4).

## Main definitions

* `Associativity.WindsUpTo`: the classes bounded by `β`.
* `Associativity.IndexAtLeastWithin`: a bound on the index of such classes.

## Main results

* `Associativity.exists_subseq_tendsto_or_end`: rectangles of converging height
  converge or enter one end.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o a b : Fin N}

/-- The class winds at most `β` times about each marked point. -/
def WindsUpTo (β : ℤ) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (R : D.RectClass x y z v) : Prop :=
  ∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q R r → r ≤ β

/-- The class winds non-negatively about the marked points and, if it winds at most `β` times about
each, has index at least `μ`. -/
def IndexAtLeastWithin (β μ : ℤ) {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (R : D.RectClass x y z v) : Prop :=
  (∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q R r → 0 ≤ r) ∧ (WindsUpTo Δ β R →
    ∃ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν ∧ μ ≤ ν)

/-- No holomorphic disc has a negative multiplicity off the circles. -/
theorem disc_multiplicity_nonneg (hab : a ≠ b) {J₁ : D.PathOn}
    (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
    {p p' : D.Generator a b} {φ : D.DiscClass p p'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ)
    {q : D.Surface} (hq : q ∉ ⋃ e, familySet D.curve e) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      q φ n) : 0 ≤ n := by
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  refine hasClassMultiplicity_nonneg
    (fun k => (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed)
    (fun k => (isCompact_range ((D.isCurveFamily_curve b).continuous k)).isClosed)
    (Δ.pairData a b hab).meetsEveryRegion hV hBV hJ₁.2.1 hu ?_ hn
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun k => ⟨D.notMem_circle hq a k, D.notMem_circle hq b k⟩

/-- The winding of a class about a marked point is unique. -/
theorem existsUnique_winding {q : D.Surface} (hq : q ∈ Δ.marked) {x : D.Generator i j}
    {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} (R : D.RectClass x y z v) :
    ∃! r, HasRectangleWinding q R r :=
  have hoff := D.notMem_circle (Δ.marked_finite_and_off.2 q hq)
  existsUnique_hasRectangleWinding (hoff i) (hoff j) (hoff l) (hoff o) R

variable {J₁ : D.PathOn} {p p' : D.Generator a b} {φ : D.DiscClass p p'}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x x' : D.Generator i j} {y y' : D.Generator j l} {z z' : D.Generator l o}
  {v v' : D.Generator i o} {R : D.RectClass x' y' z' v'} {k : D.RectClass x y z v} {β : ℤ}
  (hab : a ≠ b)
  (hJ₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
  (hadd : ∀ q, q ∉ (⋃ e, familySet D.curve e) → ∀ n r,
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b) q φ n →
    HasRectangleWinding q R r → HasRectangleWinding q k (n + r))

include hab hJ₁ hadd

/-- The rectangle of a splice is bounded as the splice is. -/
theorem WindsUpTo.of_splice
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 p'.1 φ) (hk : WindsUpTo Δ β k) : WindsUpTo Δ β R := by
  intro q hq r hr
  have hoff := Δ.marked_finite_and_off.2 q hq
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.notMem_circle hoff a)
    (D.notMem_circle hoff b) φ
  have h1 := disc_multiplicity_nonneg Δ hab hJ₁ hu hoff hn
  have h2 := hk q hq _ (hadd q hoff n r hn hr)
  omega

variable (hpos : D.HasPositiveIndex a b J₁)
  (hidx : ∀ ρ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ ρ →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k (ρ + ν))
  (hd : ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.curve a))
    (torus (range ∘ D.curve b)) p.1 p'.1 φ, ∃ c c', w c ≠ w c')

include hpos hidx hd

/-- **A non-constant holomorphic disc adds at least one to the bound.** -/
theorem IndexAtLeastWithin.splice {μ : ℤ} (hc : IndexAtLeastWithin Δ β μ R) :
    IndexAtLeastWithin Δ β (μ + 1) k := by
  obtain ⟨w, hw, hne⟩ := hd
  refine ⟨fun q hq s hs => ?_, fun hk => ?_⟩
  · have hoff := Δ.marked_finite_and_off.2 q hq
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.notMem_circle hoff a)
      (D.notMem_circle hoff b) φ
    obtain ⟨r, hr, -⟩ := existsUnique_winding Δ hq R
    rw [(existsUnique_winding Δ hq k).unique hs (hadd q hoff n r hn hr)]
    exact add_nonneg (disc_multiplicity_nonneg Δ hab hJ₁ hw hoff hn) (hc.1 q hq r hr)
  obtain ⟨ν, hν, hle⟩ := hc.2 (hk.of_splice Δ hab hJ₁ hadd hw)
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.transverse a b hab) φ
  exact ⟨ρ + ν, hidx ρ ν hρ hν, by linarith [hpos _ _ φ w hw hne ρ hρ]⟩

/-- **The pieces of a class of index at most zero.**  The disc has index one and the rectangle
index minus one, and the class has index zero. -/
theorem IndexAtLeastWithin.index_of_splice (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hR : IndexAtLeastWithin Δ β (-1) R) (hk : WindsUpTo Δ β k) {μ : ℤ} (hμ : μ ≤ 0)
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ) :
    μ = 0 ∧ IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1 ∧
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) := by
  obtain ⟨w, hw, hne⟩ := hd
  obtain ⟨ν, hν, hle⟩ := hR.2 (hk.of_splice Δ hab hJ₁ hadd hw)
  obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.transverse a b hab) φ
  have hρ1 := hpos _ _ φ w hw hne ρ hρ
  have hsum := MultiAnalyticData.rectangleClassIndex_unique hij hjl hlo hio hkμ (hidx ρ ν hρ hν)
  obtain rfl : ρ = 1 := by omega
  obtain rfl : ν = -1 := by omega
  exact ⟨by omega, hρ, hν⟩

omit hab hJ₁ hadd hpos hidx hd

/-- **Rectangles of converging height converge or enter one end.**  Let non-constant discs of the
four paths have index at least one and rectangles bounded by `β` index at least minus one.  Then
rectangles of a class of index `μ ≤ 0` bounded by `β`, with bounded energy and little of it on small
squares, of heights tending to a positive one, have a subsequence that converges in the space of
the class, or `μ` is zero and it enters every neighbourhood of one end at a vertex. -/
theorem exists_subseq_tendsto_or_end (hij : i < j) (hjl : j < l) (hlo : l < o)
    {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b))
    (hlow : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), WindsUpTo Δ β c →
      Nonempty ↥(rectangleModuli Jr c) → ∀ ν,
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν → -1 ≤ ν)
    {μ : ℤ} (hμ : μ ≤ 0)
    (hkμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k μ)
    (hkβ : WindsUpTo Δ β k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k)) {h₀ : ℝ}
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E)
    (hsq : HasSmallRectangleSquares e (fun n => (w n).1.1) (fun n => σ (w n).1.1)
      fun n => (w n).1.2) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ((∃ p, Tendsto (w ∘ s) atTop (𝓝 p)) ∨ μ = 0 ∧
      ((∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleFirst φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 0 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleSecond φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 1 q.1 q.2 (Duality.halfTurn u) ε) ∨
      (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
        IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleThird φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 2 q.1 q.2 (Duality.halfTurn u) ε) ∨
      ∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 ∧
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
        spliceRectangleLast R φ = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∃ q ∈ rectangleModuli Jr R,
        ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
          (fun a => a.1.1) 3 q.1 q.2 u ε)) := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hd := D.isCurveFamily_curve o
  have off : ∀ {q : D.Surface}, q ∉ (⋃ e, familySet D.curve e) → ∀ e c,
      q ∉ (range ∘ D.curve e) c := fun hq e c => D.notMem_circle hq e c
  have hbase : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), Nonempty ↥(rectangleModuli Jr c) →
      IndexAtLeastWithin Δ β (-1) c := fun p q r m c hne => by
    refine ⟨Δ.winding_nonneg_of_rectangleModuli hJr c hne, fun hfree => ?_⟩
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isRectangleClassIndex ha hb hc hd
      (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse l o hlo.ne)
      (D.transverse i o hio.ne) c
    exact ⟨ν, hν, hlow p q r m c hfree hne ν hν⟩
  have hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 := fun n => by omega
  obtain ⟨s, hs, hcases⟩ := Δ.exists_subseq_rectangle_tendsto_or_breaking_once hij.ne hjl.ne
    hlo.ne hio.ne hil.ne hJr (fun m => by fin_cases m <;> exact hJ _ _) G he w hh hh₀ hE hsq
    (fun n p q r m c => IndexAtLeastWithin Δ β ((n : ℤ) - 1) c)
    (fun p q r m c ⟨u, hu⟩ => by simpa using hbase p q r m c ⟨⟨_, hu⟩⟩)
    (fun n p p' q r m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ IndexAtLeastWithin.splice Δ hij.ne
      (hJ i j) (fun t ht n s => hasRectangleWinding_spliceRectangleFirst (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos i j hij)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q q' r m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ IndexAtLeastWithin.splice Δ hjl.ne
      (hJ j l) (fun t ht n s => hasRectangleWinding_spliceRectangleSecond (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos j l hjl)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q r r' m φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ IndexAtLeastWithin.splice Δ hlo.ne
      (hJ l o) (fun t ht n s => hasRectangleWinding_spliceRectangleThird (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos l o hlo)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird hc hd
        (D.transverse l o hlo.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hcb)
    (fun n p q r m m' φ c ⟨u, hu, hne⟩ hcb => hstep n ▸ IndexAtLeastWithin.splice Δ hio.ne
      (hJ i o) (fun t ht n s hn hs' => add_comm n s ▸
        hasRectangleWinding_spliceRectangleLast (off ht i) (off ht j) (off ht l) (off ht o) hs' hn)
      (hpos i o hio)
      (fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast ha hd
        (D.transverse i o hio.ne) h₂ h₁)
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩ hcb)
    (fun n hn => by
      obtain ⟨ν, hν, hle⟩ := hn.2 hkβ
      have := MultiAnalyticData.rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hkμ hν
      omega)
  refine ⟨s, hs, ?_⟩
  rcases hcases with h | ⟨x', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨y', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ | ⟨z', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩ |
    ⟨v', φ, R, hsp, u, hu, hne, q, hq, -, hev⟩
  · exact Or.inl h
  · obtain ⟨h0, h1, h2⟩ := IndexAtLeastWithin.index_of_splice Δ hij.ne (hJ i j)
      (fun t ht n r => hasRectangleWinding_spliceRectangleFirst (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos i j hij)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hij.ne hjl.ne hlo.ne hio.ne
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inl ⟨x', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩⟩
  · obtain ⟨h0, h1, h2⟩ := IndexAtLeastWithin.index_of_splice Δ hjl.ne (hJ j l)
      (fun t ht n r => hasRectangleWinding_spliceRectangleSecond (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos j l hjl)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hij.ne hjl.ne hlo.ne hio.ne
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inl ⟨y', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩)⟩
  · obtain ⟨h0, h1, h2⟩ := IndexAtLeastWithin.index_of_splice Δ hlo.ne (hJ l o)
      (fun t ht n r => hasRectangleWinding_spliceRectangleThird (off ht i)
        (off ht j) (off ht l) (off ht o)) (hpos l o hlo)
      (fun ρ ν => Polygon.isRectangleClassIndex_spliceRectangleThird hc hd
        (D.transverse l o hlo.ne))
      ⟨u, hu, exists_apply_ne_apply (Or.inr hu.2.choose.2.1) hne⟩ hij.ne hjl.ne hlo.ne hio.ne
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inl ⟨z', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩))⟩
  · obtain ⟨h0, h1, h2⟩ := IndexAtLeastWithin.index_of_splice Δ hio.ne (hJ i o)
      (fun t ht n r hn hr => add_comm n r ▸
        hasRectangleWinding_spliceRectangleLast (off ht i) (off ht j) (off ht l) (off ht o) hr hn)
      (hpos i o hio)
      (fun ρ ν h₁ h₂ => add_comm ρ ν ▸ Polygon.isRectangleClassIndex_spliceRectangleLast ha hd
        (D.transverse i o hio.ne) h₂ h₁)
      ⟨u, hu, exists_apply_ne_apply (Or.inl hu.2.choose.1) hne⟩ hij.ne hjl.ne hlo.ne hio.ne
      (hbase _ _ _ _ R ⟨⟨q, hq⟩⟩) (hsp ▸ hkβ) hμ (hsp ▸ hkμ)
    exact Or.inr ⟨h0, Or.inr (Or.inr (Or.inr ⟨v', φ, R, h1, h2, hsp, u, hu, q, hq, hev⟩))⟩

end FurtherTheory.FloerNaturality.Associativity
