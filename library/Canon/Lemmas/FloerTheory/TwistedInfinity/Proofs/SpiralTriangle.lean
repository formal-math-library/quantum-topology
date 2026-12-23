/-
The small triangle from a crossing of a winding to that of the winding with one index less.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralFactors
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.OneTriangle

/-!
# The small triangle of taking one index out

From a generator of a winding of `A` with its crossing at `j` on the rising piece to the generator
of `A - j` near by there is a triangle through the distinguished point, of index zero, that vanishes
at the basepoint, at all turn points and at given points away from it.  The classes that vanish
where it does have eventually exactly one triangle.

## Main results

* `FloerTheory.TwistedInfinity.eventually_exists_spiralTriangle`
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3 FloerAnalysis
open FloerTheory.TorsionNonvanishing FloerTheory.TorsionNonvanishing.WindFrame

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The small triangle and its count.**  Its class has index zero and multiplicity zero at the
basepoint, at the turn points and at the points of `Z`, and the classes that vanish where it does
have eventually exactly one triangle. -/
theorem eventually_exists_spiralTriangle (hh : F.IsSmallTranslate n h) (hj : j ∈ A)
    {ψ : ℝ} (hψ : ∀ q, ∀ m : ℤ,
      F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower)
    (c : F.GeneratorIndex A n) {x : ℝ} {l : ℤ}
    (hc : c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l)
    (hmono : ∀ u ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x l),
      deriv (F.windAngle n h j) u < 0)
    {Z : Set X} (hZ : Z.Finite) (hZA : Disjoint Z (circleSet (F.family A n h)))
    (hZj : Disjoint Z (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4)
      (F.crossingHeight n h j Piece.rise x l)})) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
      (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
      (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ),
      (hs.triple hd hA hA').IsAdmissible →
      ∀ (g : (hs.triple hd hA hA').Generator 0 1) (θ : (hs.triple hd hA hA').Generator 1 2)
        (g' : (hs.triple hd hA hA').Generator 0 2),
        g.1 = SymmetricProductSpace.mk (fun q => F.crossingPoint A n h q (c.1.2 q)) →
        θ.1 = F.thetaPoint A j n h ψ →
        g'.1 = SymmetricProductSpace.mk (fun q =>
          F.crossingPoint (A.erase j) n (F.shiftHeights j h η ψ) q
            (if q = F.idx j then Crossing.straight x else c.1.2 q)) →
        ∃ e : (hs.triple hd hA hA').TriClass g θ g',
          IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
            (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e 0 ∧
          IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) F.z e 0 ∧
          (∀ i, IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) (F.turnLeft i) e 0 ∧
            IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) (F.turnRight i) e 0) ∧
          (∀ p ∈ Z, IsTriangleMultiplicity (S := (hs.triple hd hA hA').Surface) p e 0) ∧
          ∀ Δ : MultiAnalyticData (hs.triple hd hA hA'),
            HasOneTriangleAt Δ 0 1 2 g.1 θ.1 g'.1
              {p | (∀ m, p ∉ circleSet ((hs.triple hd hA hA').curve m)) ∧
                IsTriangleMultiplicity p e 0} := by
  obtain ⟨-, -, hxI, hxP, hl⟩ := hc ▸ c.2 (F.idx j)
  obtain ⟨htP, -⟩ := hh.crossingHeight_spec hxI hxP hl
  set t := F.crossingHeight n h j Piece.rise x l with ht
  have hn : n ≠ 0 := fun h0 => by simp [h0, Piece.levels, Piece.first, Piece.last] at hl
  set Z' : Set X := insert F.z (range F.turnLeft ∪ range F.turnRight ∪ Z) with hZ'
  have hturn : ∀ i (y : ℝ), |y| = F.gap → F.dual i (y, -17 / 20) ∉ circleSet (F.family A n h) ∧
      F.dual i (y, -17 / 20) ∉ F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) t} := fun i y hy => by
    refine ⟨fun hm => hh.turn_notMem hn hy (Or.inr hm), ?_⟩
    rintro ⟨p, hp, e⟩
    obtain ⟨ht1, ht2⟩ := htP
    simp only [Piece.lo, Piece.hi] at ht1 ht2
    have hlo : -17 / 20 < p.2 := lt_of_lt_of_le (lt_min (by norm_num) ht1) hp.1
    have hhi : p.2 < 1 := lt_of_le_of_lt hp.2 (max_lt (by norm_num) (by linarith))
    have hp1 : |p.2| < 1 := _root_.abs_lt.2 ⟨by linarith, hhi⟩
    obtain rfl := F.dual_disjoint j i p (y, -17 / 20) hp1 (by norm_num) e
    exact hlo.ne' ((F.isBand_dual j).injective p (y, -17 / 20) hp1 (by norm_num) e).1
  have hgap : |F.gap| = F.gap := abs_of_pos F.gap_pos
  have hgap' : |-F.gap| = F.gap := by rw [abs_neg, hgap]
  have hZA' : Disjoint Z' (circleSet (F.family A n h)) := by
    simp only [hZ', disjoint_insert_left, disjoint_union_left]
    exact ⟨F.z_notMem_family hh.abs_lt,
      ⟨disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact (hturn i _ hgap).1),
        disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact (hturn i _ hgap').1)⟩, hZA⟩
  have hZj' : Disjoint Z' (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) t}) := by
    simp only [hZ', disjoint_insert_left, disjoint_union_left]
    refine ⟨?_, ⟨disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact (hturn i _ hgap).2),
      disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact (hturn i _ hgap').2)⟩, hZj⟩
    rintro ⟨p, hp, e⟩
    obtain ⟨ht1, ht2⟩ := htP
    simp only [Piece.lo, Piece.hi] at ht1 ht2
    exact F.z_notMem_dual j p (_root_.abs_lt.2
      ⟨lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) hp.1,
        lt_of_le_of_lt hp.2 (max_lt (by norm_num) (by linarith))⟩) e
  filter_upwards [hh.eventually_exists_spiralFactors hj hψ c hc hmono
    (((((finite_range F.turnLeft).union (finite_range F.turnRight)).union hZ)).insert F.z)
    hZA' hZj'] with η hη hs hd hA hA' hadm g θ g' hg hθ hg'
  obtain ⟨Ψ, hF, hT, hdisj, hoff, hx, hy, hv⟩ := hη hs
  have hout : ∀ p ∈ Z', ∀ q, p ∉ Ψ q '' closedBall 0 1 := fun p hp q =>
    disjoint_right.1 (hoff q) hp
  have hx' := hg.trans (congrArg _ (funext fun q => (hx q).symm))
  have hy' := hθ.trans (congrArg SymmetricProductSpace.mk (funext fun q => (hy q).symm))
  have hv' := hg'.trans (congrArg _ (funext fun q => (hv q).symm))
  obtain ⟨e, u, hu, hue, hindex, hzero, -⟩ := NegativeDefinite.exists_permuted_oddCount
    (M := hs.triple hd hA hA') (i := 0) (j := 1) (l := 2) (Ψ := Ψ) c.1.1 1 1 hF hT hdisj
    (x := g) (y := θ) (v := g') hx' hy' hv' (fun _ q => hout _ (mem_insert _ _) q) (by decide)
    (by decide) (by decide) hadm
  exact ⟨e, hindex, hzero _ (hout _ (mem_insert _ _)),
    fun i => ⟨hzero _ (hout _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))),
      hzero _ (hout _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩))))⟩,
    fun p hp => hzero _ (hout _ (Or.inr (Or.inr hp))),
    hasOneTriangleAt_factors c.1.1 1 1 hF hT hdisj hx' hy' hv' hu hue hzero
      (fun _ q => hout _ (mem_insert _ _) q) (by decide) (by decide) (by decide) hadm⟩

end FloerTheory.TwistedInfinity

end
