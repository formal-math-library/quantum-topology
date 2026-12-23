/-
The index of the classes of discs of a pair of families with a table of lenses.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LensTable
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star

/-!
# The index in a table of lenses

Let every region of a pair of families be one of two lenses in a band or hold a marked point, and
let the other crossings see no lens.  A domain with the value `n` at all marked points is then `n`
plus values on the lenses, and the values on the two lenses of a band add up to the change of the
choice of crossing there.  So with one basepoint the index of a class from `x` to `y` of
multiplicity `n` is `B y - B x + 2 n`, `B` counting the lower crossings of a tuple.

## Main definitions

* `FloerAnalysis.Isotopy.LensTable.lowerCount`: the lower crossings of a tuple.

## Main results

* `FloerAnalysis.Isotopy.LensTable.measures_eq_lowerCount`: the three measures.
* `FloerAnalysis.Isotopy.LensTable.maslovIndex_eq_lowerCount`: the index.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable

open _root_.FloerAnalysis _root_.FloerAnalysis.Isotopy _root_.FloerAnalysis.Isotopy.LensTable
open FurtherProofs.RationalSurgery

section Table

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S}
  {W : Set S} {ι C : Type*} [Fintype ι] {T : RegionTable a b W (ι × Bool) C} {e : ι × Bool → C}

open scoped Classical in
/-- The number of times a tuple passes through the lower crossings of the bands. -/
def lowerCount (T : RegionTable a b W (ι × Bool) C) (e : ι × Bool → C)
    (x : SymmetricProductSpace S d) : ℕ :=
  ∑ i, (SymmetricProductSpace.points x).count (T.crossing (e (i, false)) : S)

open scoped Classical in
/-- A tuple takes one crossing in every band and consists of crossings. -/
def IsBandChoice (T : RegionTable a b W (ι × Bool) C) (e : ι × Bool → C)
    (x : SymmetricProductSpace S d) : Prop :=
  (∀ p ∈ SymmetricProductSpace.points x, ∃ c, (T.crossing c : S) = p) ∧
    ∀ i, (SymmetricProductSpace.points x).count (T.crossing (e (i, true)) : S) +
      (SymmetricProductSpace.points x).count (T.crossing (e (i, false)) : S) = 1

/-- Corners only see the values off the curves, and constants do not change them. -/
theorem hasCorners_of_add_const {f g : S → ℤ} {n : ℤ} {x y : SymmetricProductSpace S d}
    (h : DomainBoundary.HasCorners (curveUnion a) (curveUnion b) f x y)
    (hfg : EqOn f (fun p => g p + n) (offCurves a b)) :
    DomainBoundary.HasCorners (curveUnion a) (curveUnion b) g x y := by
  intro p hp
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := h p hp
  refine ⟨Ψ, hΨ, hax, hsum ▸ ?_⟩
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hq := fun j => hfg (quadrantPoint_mem_offCurves hc j)
  simp only [CornerChart.alternatingSum, hq]
  ring

variable (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)

include he hne hinj

/-- The mean of a spread function at a tuple of one crossing in every band. -/
theorem pointMeasure_spread (v : ι × Bool → ℤ) {x : SymmetricProductSpace S d}
    (hx : IsBandChoice T e x) :
    pointMeasure a b (T.spread v) x = ∑ i, (pairValue v i : ℚ) / 4 := by
  classical
  set P := SymmetricProductSpace.points x
  have hm : ∀ c : ι × Bool,
      pointMeasureAt a b (T.spread v) (T.crossing (e c) : S) = (pairValue v c.1 : ℚ) / 4 :=
    fun c => by rw [T.pointMeasureAt_eq, (quarterValue_sums he v c).2]
  rw [pointMeasure, Finset.sum_multiset_map_count]
  set s := (Finset.univ : Finset (ι × Bool)).image fun c => (T.crossing (e c) : S) with hs
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := s)) fun p hp hps => by
    obtain ⟨c, rfl⟩ := hx.1 p (Multiset.mem_toFinset.1 hp)
    have hc : c ∉ range e := fun ⟨c', hc'⟩ => hps (Finset.mem_inter.2 ⟨hp,
      Finset.mem_image.2 ⟨c', Finset.mem_univ _, by rw [hc']⟩⟩)
    have h0 : ∀ j, T.quarterValue v c j = 0 := fun j => by
      simp [RegionTable.quarterValue, hne c hc j]
    simp [T.pointMeasureAt_eq, h0]]
  rw [Finset.sum_subset (Finset.inter_subset_right (s₁ := P.toFinset) (s₂ := s))
    fun p hp hpP => by
      rw [Multiset.count_eq_zero.2 fun h => hpP (Finset.mem_inter.2
        ⟨Multiset.mem_toFinset.2 h, hp⟩), zero_smul],
    hs, Finset.sum_image fun c _ c' _ h => hinj (T.crossing.injective (Subtype.ext h)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, hm, hm, ← add_smul, hx.2, one_smul]

/-- **The three measures** of a function that is zero at the marked points, constant on the
regions and has the corners of two tuples of one crossing in every band. -/
theorem measures_eq_lowerCount [RiemannSurface S] {f : S → ℤ}
    (hf : ∀ z ∉ curveUnion a ∪ curveUnion b,
      ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ z, f y = f z)
    (hW : ∀ w ∈ W, f w = 0) {x y : SymmetricProductSpace S d} (hx : IsBandChoice T e x)
    (hy : IsBandChoice T e y)
    (hcor : DomainBoundary.HasCorners (curveUnion a) (curveUnion b) f x y) :
    eulerMeasure a b f + pointMeasure a b f x + pointMeasure a b f y =
      (lowerCount T e y : ℚ) - lowerCount T e x := by
  classical
  set v := fun k => regionValue f (T.region k)
  have heq : EqOn f (T.spread v) (offCurves a b) := T.eqOn_spread hf hW
  have hcv := hasCorners_of_add_const hcor (n := 0) (g := T.spread v) fun p hp => by
    simpa using heq hp
  have hpair : ∀ i, pairValue v i =
      ((SymmetricProductSpace.points y).count (T.crossing (e (i, false)) : S) : ℤ) -
        (SymmetricProductSpace.points x).count (T.crossing (e (i, false)) : S) := fun i => by
    have h := DomainBoundary.HasCorners.alternatingSum_eq hcv (T.spread_constant v)
      (T.crossing (e (i, true))).2 one_ne_zero (T.straightening _) (T.axes _)
    rw [T.alternatingSum_eq, (quarterValue_sums he v (i, true)).1] at h
    have h₁ := hx.2 i
    have h₂ := hy.2 i
    simp only [if_true, one_mul] at h
    omega
  rw [eulerMeasure_congr heq, pointMeasure_congr heq, pointMeasure_congr heq,
    pointMeasure_spread hinj he hne v hx, pointMeasure_spread hinj he hne v hy, T.eulerMeasure_eq,
    Fintype.sum_prod_type]
  simp only [corners_eq he hne hinj, Fintype.sum_bool, lowerCount, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Int.cast : ℤ → ℚ) (hpair i)
  simp only [pairValue] at h ⊢
  push_cast at h ⊢
  linarith

end Table

variable {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}

/-- **The index in a table of lenses**: with one basepoint and the value `n` at all marked points
it is the change of the number of lower crossings plus `2 n`. -/
theorem maslovIndex_eq_lowerCount (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1) {x y : D.Generator}
    (hx : IsBandChoice T e x.1) (hy : IsBandChoice T e y.1)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ n : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hW : ∀ p ∈ W, f p = n) :
    μ = (lowerCount T e y.1 : ℤ) - lowerCount T e x.1 + 2 * n := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hca := fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  have hcb := fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed
  set g := fun p => f p - n with hg
  have hgf : EqOn f (fun p => g p + n) (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    fun p _ => by simp [g]
  have hgc : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ w ∈ connectedComponentIn
          (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, g w = g z :=
    fun z hz w hw => by simp only [g, hf.eq_of_mem_connectedComponentIn hca hcb hz hw]
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R,
      g s = regionValue g R := fun R hR s hs => RegionTable.apply_eq_regionValue hgc hR hs
  have hcor := hasCorners_of_add_const
    (hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) hgf
  have key := measures_eq_lowerCount hinj he hne hgc (fun p hp => by simp [g, hW p hp]) hx hy hcor
  have e := D.maslovIndex_eq_measures x y hμ hf
  rw [eulerMeasure_congr hgf, pointMeasure_congr hgf, pointMeasure_congr hgf,
    FloerAnalysis.eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const g n fun p => D.isCrossing_of_mem_points x,
    pointMeasure_add_const g n fun p => D.isCrossing_of_mem_points y,
    D.isOfType.eulerCharacteristic_eq_of_punctured] at e
  have hd : (D.d : ℚ) + 1 = D.genus + D.k := by exact_mod_cast D.d_add_one
  have h1 : (D.k : ℚ) = 1 := by exact_mod_cast hk
  rw [← Int.cast_inj (α := ℚ)]
  push_cast at e ⊢
  linear_combination e + key + 2 * (n : ℚ) * hd + 2 * (n : ℚ) * h1

end FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable
