/-
The double cover of the link of zeros of two functions, and an open cover of the doubled space.
-/
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.InstantonFloer.HopfSingular.Roots
import Canon.Lemmas.Topology.CirclePower

/-!
# The double cover of the link of zeros of two functions

Let `z₀` and `z₁` be two continuous complex functions without common zeros on a space `Y`, and `K`
the set of the zeros of both.  The points of `K` with the square roots of the direction of the
function that does not vanish there form a double cover of `K`, connected over a circle round which
this direction turns once.

* `InstantonFloer.HopfSingular.Coordinates`: the two functions.
* `Coordinates.cover`, `Coordinates.isDoubleCover_cover`: the double cover of the set `K` of their
  zeros.
* `Coordinates.baseSet i w`: the open part of the doubled space over which the function `z (!i)` has
  no zero and its direction has a square root on the side of `w`.
-/

open Set Topology

noncomputable section

namespace InstantonFloer.HopfSingular

/-- Two continuous complex functions without common zeros, with the set `K` of their zeros. -/
structure Coordinates {Y : Type} [TopologicalSpace Y] (K : Set Y) where
  /-- The two functions. -/
  z : Bool → Y → ℂ
  /-- The functions are continuous. -/
  continuous_z : ∀ i, Continuous (z i)
  /-- Where one of them vanishes the other does not. -/
  ne_zero : ∀ i y, z i y = 0 → z (!i) y ≠ 0
  /-- The set consists of the zeros of both. -/
  mem_iff : ∀ y, y ∈ K ↔ ∃ i, z i y = 0

namespace Coordinates

variable {Y : Type} [TopologicalSpace Y] {K : Set Y} (Z : Coordinates K)

include Z in
/-- The set of the zeros is closed. -/
theorem isClosed : IsClosed K := by
  have h : K = ⋃ i, {y | Z.z i y = 0} := by
    ext y
    simp [Z.mem_iff]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (Z.continuous_z i) continuous_const

/-- On the set of the zeros, the direction of the function that does not vanish. -/
def dir (y : Y) : Circle :=
  phase (Z.z false y + Z.z true y)

/-- Where the function `i` vanishes the direction is that of the other function. -/
theorem dir_of_eq_zero {i : Bool} {y : Y} (h : Z.z i y = 0) : Z.dir y = phase (Z.z (!i) y) := by
  cases i
  · rw [dir, h, zero_add]
    rfl
  · rw [dir, h, add_zero]
    rfl

/-- The direction is continuous on the set of the zeros. -/
theorem continuous_dir : Continuous fun k : K => Z.dir k := by
  refine continuousOn_phase.comp_continuous (((Z.continuous_z false).comp
    continuous_subtype_val).add ((Z.continuous_z true).comp continuous_subtype_val)) fun k => ?_
  obtain ⟨i, hi⟩ := (Z.mem_iff k).1 k.2
  have h := Z.ne_zero i _ hi
  cases i
  · simpa [hi] using h
  · simpa [hi] using h

/-- The points of the double cover: the zeros with the square roots of the direction. -/
abbrev CoverSpace : Type :=
  {e : K × Circle // Z.dir e.1 = e.2 ^ 2}

/-- The double cover of the set of the zeros. -/
def cover (e : Z.CoverSpace) : K :=
  e.1.1

/-- The squaring map of the circle is a covering. -/
theorem _root_.InstantonFloer.HopfSingular.isCoveringMap_sq :
    IsCoveringMap fun v : Circle => v ^ 2 := by
  have h := Circle.isCoveringMap_zpow_natCast two_pos
  simpa only [Nat.cast_ofNat, zpow_ofNat] using h

/-- **The square roots of the direction form a double cover.** -/
theorem isDoubleCover_cover : IsDoubleCover Z.cover where
  isCoveringMap := isCoveringMap_sq.pullback_fst Z.continuous_dir
  card_fiber k := by
    have hk : Z.dir k = half (Z.dir k) ^ 2 := (half_sq _).symm
    have hk' : Z.dir k = (-half (Z.dir k)) ^ 2 := by rw [neg_sq, half_sq]
    have h : Z.cover ⁻¹' {k} = {⟨(k, half (Z.dir k)), hk⟩, ⟨(k, -half (Z.dir k)), hk'⟩} := by
      ext ⟨⟨k', v⟩, hv⟩
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · intro hkk
        obtain rfl : k' = k := hkk
        exact (eq_or_eq_neg_of_sq_eq (hv.symm.trans hk)).imp (fun h => ⟨rfl, h⟩) fun h => ⟨rfl, h⟩
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl
    rw [h, Nat.card_coe_set_eq, ncard_pair fun h => ?_]
    exact Circle.neg_ne_self _ (congrArg (fun e : Z.CoverSpace => e.1.2) h).symm

/-- The double cover is continuous. -/
theorem continuous_cover : Continuous Z.cover :=
  Z.isDoubleCover_cover.isCoveringMap.continuous

/-- The double cover is onto. -/
theorem surjective_cover : Function.Surjective Z.cover := fun k =>
  ⟨⟨(k, half (Z.dir k)), (half_sq _).symm⟩, rfl⟩

/-- The space with the zeros doubled. -/
abbrev Double : Type :=
  NonHausdorffDouble K Z.cover

/-- The projection of the doubled space is continuous. -/
theorem continuous_proj : Continuous (NonHausdorffDouble.proj : Z.Double → Y) :=
  NonHausdorffDouble.continuous_proj Z.continuous_cover Z.surjective_cover

/-- The open part of the space where `z (!i)` has no zero and its direction is not opposite to the
square of `w`. -/
def openSet (i : Bool) (w : Circle) : Set Y :=
  {y | Z.z (!i) y ≠ 0 ∧ phase (Z.z (!i) y) ≠ -w ^ 2}

/-- The direction of `z (!i)` is continuous where it has no zero. -/
theorem continuousOn_phase_z (i : Bool) :
    ContinuousOn (fun y => phase (Z.z i y)) {y | Z.z i y ≠ 0} :=
  continuousOn_phase.comp (Z.continuous_z i).continuousOn fun _ h => h

/-- The part of the space is open. -/
theorem isOpen_openSet (i : Bool) (w : Circle) : IsOpen (Z.openSet i w) :=
  (Z.continuousOn_phase_z (!i)).isOpen_inter_preimage
    (isOpen_ne_fun (Z.continuous_z (!i)) continuous_const) isOpen_ne

/-- The square root of the direction of `z (!i)` on the side of `w`. -/
def sheet (i : Bool) (w : Circle) (y : Y) : Circle :=
  root w (phase (Z.z (!i) y))

/-- The square root is continuous. -/
theorem continuousOn_sheet (i : Bool) (w : Circle) :
    ContinuousOn (Z.sheet i w) (Z.openSet i w) :=
  (continuousOn_root w).comp ((Z.continuousOn_phase_z (!i)).mono fun _ h => h.1) fun _ h => h.2

/-- The square of the square root. -/
theorem sheet_sq {i : Bool} {w : Circle} {y : Y} (h : y ∈ Z.openSet i w) :
    Z.sheet i w y ^ 2 = phase (Z.z (!i) y) :=
  root_sq h.2

/-- A zero in the open part is a zero of `z i`. -/
theorem eq_zero_of_mem {i : Bool} {w : Circle} {y : Y} (hy : y ∈ K) (h : y ∈ Z.openSet i w) :
    Z.z i y = 0 := by
  obtain ⟨j, hj⟩ := (Z.mem_iff y).1 hy
  cases i <;> cases j
  · exact hj
  · exact absurd hj h.1
  · exact absurd hj h.1
  · exact hj

/-- The open part of the doubled space over which `z (!i)` has no zero and its direction is not
opposite to the square of `w`; of the double cover it contains the square roots on the side of
`w`. -/
def baseSet (i : Bool) (w : Circle) : Set Z.Double :=
  {q | Sum.elim (· ∈ Z.openSet i w)
    (· ∈ {e : Z.CoverSpace | (e.1.1 : Y) ∈ Z.openSet i w ∧ e.1.2 = Z.sheet i w e.1.1}) q.toSum}

/-- A point of the part of the doubled space lies over the part of the space. -/
theorem proj_mem_of_mem_baseSet {i : Bool} {w : Circle} {q : Z.Double} (h : q ∈ Z.baseSet i w) :
    q.proj ∈ Z.openSet i w := by
  rcases q with ⟨y | e, hq⟩
  · exact h
  · exact h.1

/-- Off the double cover a point lies in the part of the doubled space exactly when it lies over the
part of the space. -/
theorem mem_baseSet_of_notMem {i : Bool} {w : Circle} {q : Z.Double} (hq : q.proj ∉ K)
    (h : q.proj ∈ Z.openSet i w) : q ∈ Z.baseSet i w := by
  rcases q with ⟨y | e, _⟩
  · exact h
  · exact absurd e.1.1.2 hq

/-- The part of the doubled space is open. -/
theorem isOpen_baseSet (i : Bool) (w : Circle) : IsOpen (Z.baseSet i w) := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, Z.isOpen_openSet i w, ?_, ?_, rfl⟩
  · have hc : Continuous fun e : Z.CoverSpace => (e.1.1 : Y) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have ho : IsOpen {e : Z.CoverSpace | (e.1.1 : Y) ∈ Z.openSet i w} :=
      (Z.isOpen_openSet i w).preimage hc
    have hs : ContinuousOn (fun e : Z.CoverSpace => e.1.2 * (Z.sheet i w e.1.1)⁻¹)
        {e : Z.CoverSpace | (e.1.1 : Y) ∈ Z.openSet i w} :=
      (continuous_snd.comp continuous_subtype_val).continuousOn.mul
        ((Z.continuousOn_sheet i w).comp hc.continuousOn fun _ h => h).inv
    convert hs.isOpen_inter_preimage ho (isOpen_ne (x := (-1 : Circle))) using 1
    ext e
    refine and_congr_right fun he => ?_
    have he' : (e.1.1 : Y) ∈ Z.openSet i w := he
    have h2 : e.1.2 ^ 2 = Z.sheet i w e.1.1 ^ 2 := by
      rw [Z.sheet_sq he', ← e.2, Z.dir_of_eq_zero (Z.eq_zero_of_mem e.1.1.2 he')]
    change _ ↔ e.1.2 * (Z.sheet i w e.1.1)⁻¹ ≠ -1
    rw [Ne, mul_inv_eq_iff_eq_mul, neg_one_mul]
    refine ⟨fun h h' => ?_, fun h => (eq_or_eq_neg_of_sq_eq h2).resolve_right h⟩
    exact Circle.neg_ne_self _ (h'.symm.trans h)
  · ext k
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he.1
    · intro hk
      have hk' : (k : Y) ∈ Z.openSet i w := hk
      refine ⟨⟨(k, Z.sheet i w k), ?_⟩, ⟨hk', rfl⟩, rfl⟩
      rw [Z.sheet_sq hk', Z.dir_of_eq_zero (Z.eq_zero_of_mem k.2 hk')]

/-- A point of the doubled space over which `z (!i)` has no zero lies in one of the parts for the
function `z i`. -/
theorem exists_mem_baseSet_of_ne {i : Bool} {q : Z.Double} (h : Z.z (!i) q.proj ≠ 0) :
    ∃ w, q ∈ Z.baseSet i w := by
  rcases q with ⟨y | e, hq⟩
  · refine ⟨half (phase (Z.z (!i) y)), h, ?_⟩
    rw [half_sq]
    exact fun h => Circle.neg_ne_self _ h.symm
  · have hi : Z.z i e.1.1 = 0 := by
      obtain ⟨j, hj⟩ := (Z.mem_iff e.1.1).1 e.1.1.2
      cases i <;> cases j
      exacts [hj, absurd hj h, absurd hj h, hj]
    have h2 : phase (Z.z (!i) e.1.1) = e.1.2 ^ 2 := by rw [← Z.dir_of_eq_zero hi, e.2]
    refine ⟨e.1.2, ⟨h, fun h => Circle.neg_ne_self _ (h2.symm.trans h).symm⟩, ?_⟩
    rw [sheet, h2, root_self]

/-- The parts cover the doubled space. -/
theorem exists_mem_baseSet (q : Z.Double) : ∃ i w, q ∈ Z.baseSet i w := by
  by_cases h : Z.z true q.proj = 0
  · exact ⟨true, Z.exists_mem_baseSet_of_ne (Z.ne_zero true _ h)⟩
  · exact ⟨false, Z.exists_mem_baseSet_of_ne h⟩

end Coordinates

end InstantonFloer.HopfSingular
