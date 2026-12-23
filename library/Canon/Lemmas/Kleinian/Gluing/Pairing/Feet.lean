/-
The map at infinity given by corresponding complexes of cones on two bent surfaces.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFeet
import Canon.Lemmas.Hyperbolic.Reflection.TileFilled
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The map of two bent surfaces with one complex

The planes of a set `A` of a right-angled family cut out a bent surface in the chamber, and a
point under their caps has a foot on it.  If the bent surfaces of two families carry one complex of
linear cones with the same incidences, the coordinates give a map of the feet; keeping the
components along the planes, scaled so that the image is null, extends it to the points at
infinity.  It is inverse to the map in the other direction, and continuous.

## Main definitions and results

* `Kleinian.Gluing.Pairing.IsComplex`, `Kleinian.Gluing.Pairing.IsMatched`: the hypotheses.
* `Kleinian.Gluing.Pairing.IsMatched.liftMap_mem`, `Kleinian.Gluing.Pairing.IsMatched.liftMap_inv`:
  the map of null vectors and its inverse.
* `Kleinian.Gluing.Pairing.IsComplex.exists_eventually_support_capWeight`: local finiteness and
  continuity of the feet.
* `Kleinian.Gluing.Pairing.IsMatched.continuousOn_liftMap`: continuity.
* `Kleinian.Gluing.Pairing.IsMatched.continuousOn_pairMap`: continuity on the sphere.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*}

/-- The coordinates on a complex: nonnegative weights supported on one of its cells. -/
def coords (S : Set (Finset V)) : Set (V →₀ ℝ) :=
  {c | (∀ x, 0 ≤ c x) ∧ ∃ s ∈ S, c.support ⊆ s}

/-- The vector with given weights on the vertices. -/
def point (pos : V → Fin 4 → ℝ) : (V →₀ ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Finsupp.linearCombination ℝ pos

/-- The part of the sphere of a chamber: the points under the caps and the corners of `A` on the
positive sides of the other planes. -/
def chamberDomain (P : RightAngledWalls ι) (A : Set ι) : Set (OnePoint ℂ) :=
  (P.caps A ∪ P.corners A) ∩ {x | ∀ i ∉ A, 0 ≤ (P.wall i).idealValue x}

/-- The future null vectors over the domain of a chamber. -/
def capLifts (P : RightAngledWalls ι) (A : Set ι) : Set (Fin 4 → ℝ) :=
  {X | (lorentz X X = 0 ∧ 0 < X 0) ∧ nullPoint X ∈ chamberDomain P A}

/-- The bent surface: timelike vectors of the closed chamber on a plane of `A`, and corners. -/
def feetDomain (P : RightAngledWalls ι) (A : Set ι) : Set (Fin 4 → ℝ) :=
  {v | 0 < v 0 ∧ (∀ i, 0 ≤ lorentz (P.wall i).normalVector v) ∧
    ((lorentz v v < 0 ∧ ∃ i ∈ A, lorentz (P.wall i).normalVector v = 0) ∨
      (lorentz v v = 0 ∧ nullPoint v ∈ P.corners A))}

/-- A complex of cones on the bent surface. -/
structure IsComplex (P : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos : V → Fin 4 → ℝ) : Prop where
  /-- The weights are unique. -/
  injOn : InjOn (point pos) (coords S)
  /-- Every point of the bent surface has weights. -/
  cover : feetDomain P A ⊆ point pos '' coords S
  /-- Only finitely many cells come near a point of the bent surface. -/
  locallyFinite : ∀ v ∈ feetDomain P A, ∃ U ∈ 𝓝 v,
    {s ∈ S | (U ∩ point pos '' coords {s}).Nonempty}.Finite
  /-- Only finitely many planes of `A` come near a corner. -/
  finite_near_corner : ∀ v ∈ feetDomain P A, lorentz v v = 0 → ∃ U ∈ 𝓝 v,
    {i | i ∈ A ∧ ∃ w ∈ U ∩ capLifts P A, lorentz (P.wall i).normalVector w < 0}.Finite

/-- The correspondence of two complexes carries one bent surface into the other. -/
structure Transfers (P P' : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos pos' : V → Fin 4 → ℝ) : Prop where
  /-- Points of the bent surface go to points of the other. -/
  mem : ∀ c ∈ coords S, point pos c ∈ feetDomain P A → point pos' c ∈ feetDomain P' A
  /-- Corners go to corners. -/
  null : ∀ c ∈ coords S, point pos c ∈ feetDomain P A → lorentz (point pos c) (point pos c) = 0 →
    lorentz (point pos' c) (point pos' c) = 0
  /-- Points of a plane go to points of its plane. -/
  zero : ∀ c ∈ coords S, point pos c ∈ feetDomain P A → ∀ i,
    lorentz (P.wall i).normalVector (point pos c) = 0 →
      lorentz (P'.wall i).normalVector (point pos' c) = 0

/-- Two complexes of the same shape on two bent surfaces. -/
structure IsMatched (P P' : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos pos' : V → Fin 4 → ℝ) : Prop where
  /-- The first complex. -/
  left : IsComplex P A S pos
  /-- The second complex. -/
  right : IsComplex P' A S pos'
  /-- From the first surface to the second. -/
  transfers : Transfers P P' A S pos pos'
  /-- And back. -/
  transfers' : Transfers P' P A S pos' pos

/-- The map of the feet. -/
def feetMap (S : Set (Finset V)) (pos pos' : V → Fin 4 → ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  point pos' (Function.invFunOn (point pos) (coords S) v)

/-- The map of null vectors under the caps. -/
def liftMap (P P' : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos pos' : V → Fin 4 → ℝ) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  feetMap S pos pos' (P.capFoot A X) +
    √(lorentz (feetMap S pos pos' (P.capFoot A X)) (feetMap S pos pos' (P.capFoot A X)) /
        lorentz (P.capFoot A X) (P.capFoot A X)) •
      ∑ᶠ i, P.capWeight A X i • (P'.wall i).normalVector

/-- The map of the points at infinity. -/
def pairMap (P P' : RightAngledWalls ι) (A : Set ι) (S : Set (Finset V))
    (pos pos' : V → Fin 4 → ℝ) (x : OnePoint ℂ) : OnePoint ℂ :=
  nullPoint (liftMap P P' A S pos pos' (unitLift x))

variable {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
  {pos pos' : V → Fin 4 → ℝ}

/-- The sign of a plane at a null vector is that of its value at the point. -/
theorem lorentz_normalVector_neg_iff {X : Fin 4 → ℝ} (hX : lorentz X X = 0) (h0 : 0 < X 0)
    (i : ι) : lorentz (P.wall i).normalVector X < 0 ↔
      nullPoint X ∈ (P.wall i).cap := by
  obtain ⟨c, hc, hXc⟩ := exists_smul_nullLift hX h0
  show _ ↔ (P.wall i).idealValue (nullPoint X) < 0
  rw [Wall.idealValue_eq_lorentz]
  conv_lhs => rw [hXc, map_smul, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

/-- A null vector over the domain is nonnegative on the planes outside `A`. -/
theorem nonneg_of_mem_capLifts {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) {i : ι} (hi : i ∉ A) :
    0 ≤ lorentz (P.wall i).normalVector X := by
  obtain ⟨⟨hn, h0⟩, -, hK⟩ := hX
  refine not_lt.1 fun h => not_le.2 ?_ (hK i hi)
  exact (lorentz_normalVector_neg_iff hn h0 i).1 h

/-- The foot of a null vector over the domain is on the bent surface. -/
theorem capFoot_mem_feetDomain {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) :
    P.capFoot A X ∈ feetDomain P A := by
  obtain ⟨hn, h0⟩ := hX.1
  refine ⟨RightAngledWalls.capFoot_zero_pos hn h0,
    fun i => RightAngledWalls.lorentz_normalVector_capFoot_nonneg hn h0 i
      ((em (i ∈ A)).imp_right (nonneg_of_mem_capLifts hX)), ?_⟩
  by_cases h : ∀ i, P.capWeight A X i = 0
  · rw [RightAngledWalls.capFoot_eq_self h]
    refine .inr ⟨hn, hX.2.1.resolve_left fun hcap => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hcap
    have hneg := (lorentz_normalVector_neg_iff hn h0 i).2 hxi
    rw [← RightAngledWalls.capWeight_of_neg hi hneg, h i] at hneg
    exact lt_irrefl _ hneg
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact .inl ⟨RightAngledWalls.lorentz_capFoot_self_neg hn h0 hi, i,
      (RightAngledWalls.capWeight_ne_zero hi).1, RightAngledWalls.lorentz_capFoot_eq_zero hn h0 hi⟩

/-- The components depend continuously on the vector. -/
theorem continuous_capWeight (i : ι) : Continuous fun w => P.capWeight A w i := by
  by_cases hi : i ∈ A
  · simp only [RightAngledWalls.capWeight, indicator_of_mem hi]
    exact (LinearMap.continuous_of_finiteDimensional _).min continuous_const
  · simp only [RightAngledWalls.capWeight, indicator_of_notMem hi]
    exact continuous_const

/-- Near a null vector over the domain only finitely many planes have components, and the
foot is continuous. -/
theorem IsComplex.exists_eventually_support_capWeight (h : IsComplex P A S pos)
    (hP : P.IsLocallyFinite) {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) :
    ∃ T : Finset ι, (∀ᶠ w in 𝓝[capLifts P A] X, w ∈ capLifts P A ∧
        Function.support (P.capWeight A w) ⊆ T) ∧
      ContinuousWithinAt (P.capFoot A) (capLifts P A) X := by
  classical
  obtain ⟨hn, h0⟩ := hX.1
  obtain ⟨U, hU, hfin⟩ : ∃ U ∈ 𝓝 X,
      {i | i ∈ A ∧ ∃ w ∈ U ∩ capLifts P A, lorentz (P.wall i).normalVector w < 0}.Finite := by
    by_cases h0' : ∀ i, P.capWeight A X i = 0
    · have hXm := capFoot_mem_feetDomain hX
      rw [RightAngledWalls.capFoot_eq_self h0'] at hXm
      exact h.finite_near_corner X hXm hn
    · push Not at h0'
      obtain ⟨n, hne⟩ := h0'
      obtain ⟨hnA, hneg⟩ := RightAngledWalls.capWeight_ne_zero hne
      set g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun w =>
        w - lorentz (P.wall n).normalVector w • (P.wall n).normalVector with hg
      have hgc : Continuous g := continuous_id.sub
        ((LinearMap.continuous_of_finiteDimensional (lorentz (P.wall n).normalVector)).smul
          continuous_const)
      have hgg : lorentz (g X) (g X) = -lorentz (P.wall n).normalVector X ^ 2 ∧
          lorentz (g X) X = -lorentz (P.wall n).normalVector X ^ 2 := by
        have h1 := Wall.lorentz_normalVector_self (P.wall n)
        have h2 := lorentz_comm X (P.wall n).normalVector
        simp only [hg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hn, h1, h2]
        constructor <;> ring
      have hsq : 0 < lorentz (P.wall n).normalVector X ^ 2 := sq_pos_of_ne_zero hneg.ne
      have hgX : lorentz (g X) (g X) < 0 := by linarith [hgg.1]
      have hg0 : 0 < g X 0 := zero_lt_of_lorentz_neg hgX.le hn.le h0.le (by linarith [hgg.2])
      obtain ⟨W, hW, hWfin⟩ := RightAngledWalls.exists_finite_nonpos (P := P) hP hgX hg0
      refine ⟨g ⁻¹' W ∩ {w | lorentz (P.wall n).normalVector w < 0}, inter_mem
        (hgc.continuousAt.preimage_mem_nhds hW)
        ((isOpen_lt (LinearMap.continuous_of_finiteDimensional _) continuous_const).mem_nhds hneg),
        (hWfin.insert n).subset ?_⟩
      rintro i ⟨-, w, ⟨⟨hwW, hwn⟩, hwL⟩, hwi⟩
      rcases eq_or_ne i n with rfl | hin
      · exact mem_insert _ _
      refine mem_insert_of_mem _ ⟨g w, hwW, ?_⟩
      have : (P.wall i).inner (P.wall n) = 0 :=
        P.inner_eq_zero_of_neg hin hwL.1.1 hwL.1.2 hwi hwn
      rw [Wall.inner_eq_lorentz] at this
      simp only [hg, map_sub, map_smul, this, smul_zero, sub_zero]
      exact hwi.le
  set T := hfin.toFinset
  have hev : ∀ᶠ w in 𝓝[capLifts P A] X, w ∈ capLifts P A ∧
      Function.support (P.capWeight A w) ⊆ T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with w hw hwU
    refine ⟨hw, fun i hi => (Finite.mem_toFinset _).2 ?_⟩
    exact ⟨(RightAngledWalls.capWeight_ne_zero hi).1, w, ⟨hwU, hw⟩,
      (RightAngledWalls.capWeight_ne_zero hi).2⟩
  have hXT : Function.support (P.capWeight A X) ⊆ T := (hev.self_of_nhdsWithin hX).2
  have hc := continuous_capWeight (P := P) (A := A)
  refine ⟨T, hev, ?_⟩
  refine ContinuousWithinAt.congr_of_eventuallyEq
    (f := fun w => w - ∑ i ∈ T, P.capWeight A w i • (P.wall i).normalVector)
    (by fun_prop) ?_ (RightAngledWalls.capFoot_eq_sum hXT)
  filter_upwards [hev] with w hw using RightAngledWalls.capFoot_eq_sum hw.2

/-- Two planes through a timelike vector of the chamber are orthogonal. -/
theorem inner_eq_zero_of_feet {v : Fin 4 → ℝ} (hv : lorentz v v < 0) (h0 : 0 < v 0) {i j : ι}
    (hij : i ≠ j) (hi : lorentz (P.wall i).normalVector v = 0)
    (hj : lorentz (P.wall j).normalVector v = 0) : (P.wall i).inner (P.wall j) = 0 := by
  refine (P.inner_eq_zero_or_le i j hij).resolve_right fun hle => ?_
  set s := √(-lorentz v v) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := s⁻¹ • v) (by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hs_def, Real.sq_sqrt (by linarith)]
    ring) (by simpa using mul_pos (inv_pos.2 hs) h0)
  have h := P.value_add_pos hle p
  simp [Wall.value_eq_lorentz, hp, hi, hj] at h

/-- The cone of one cell is closed, and linear maps of the weights are linear on it. -/
theorem exists_linearMap_cell (h : IsComplex P A S pos) {s : Finset V} (hs : s ∈ S)
    (pos' : V → Fin 4 → ℝ) :
    IsClosed (point pos '' coords {s}) ∧ ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      EqOn L (feetMap S pos pos') (point pos '' coords {s}) := by
  classical
  let e : (s → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Fintype.linearCombination ℝ fun x : s => pos x
  let ext : (s → ℝ) → (V →₀ ℝ) := fun k =>
    Finsupp.onFinset s (fun x => if hx : x ∈ s then k ⟨x, hx⟩ else 0) fun x hx => by
      by_contra hxs; simp [hxs] at hx
  have hext_apply : ∀ k (x : V), ext k x = if hx : x ∈ s then k ⟨x, hx⟩ else 0 := fun k x => rfl
  have hext_supp : ∀ k, (ext k).support ⊆ s := fun k => Finsupp.support_onFinset_subset
  clear_value ext
  have he : ∀ c : V →₀ ℝ, c.support ⊆ s → ∀ q : V → Fin 4 → ℝ,
      point q c = Fintype.linearCombination ℝ (fun x : s => q x) fun x => c x := fun c hc q => by
    rw [point, Finsupp.linearCombination_apply, Fintype.linearCombination_apply,
      Finsupp.sum_of_support_subset c hc (fun x a => a • q x) (fun x _ => zero_smul ℝ (q x))]
    exact (Finset.sum_coe_sort s fun x => c x • q x).symm
  have hext_e : ∀ k, point pos (ext k) = e k := fun k => by
    rw [he _ (hext_supp k)]
    simp [e, hext_apply]
  have hmem : ∀ k : s → ℝ, (∀ x, 0 ≤ k x) → ext k ∈ coords S := fun k hk =>
    ⟨fun x => by rw [hext_apply]; split <;> simp [hk], s, hs, hext_supp k⟩
  have hker : LinearMap.ker e = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun k hk => ?_
    have hsplit : k = (fun x => max (k x) 0) - fun x => max (-k x) 0 := funext fun x => by
      simp [max_zero_sub_max_neg_zero_eq_self]
    have hee : e (fun x => max (k x) 0) = e (fun x => max (-k x) 0) := by
      rw [← sub_eq_zero, ← map_sub, ← hsplit, hk]
    have := h.injOn (hmem (fun x => max (k x) 0) fun x => le_max_right _ _)
      (hmem (fun x => max (-k x) 0) fun x => le_max_right _ _)
      ((hext_e _).trans (hee.trans (hext_e _).symm))
    funext x
    have hx := DFunLike.congr_fun this x.1
    simp only [hext_apply, x.2, dite_true] at hx
    rw [congrFun hsplit x]
    simp [hx]
  refine ⟨?_, ?_⟩
  · have himg : point pos '' coords {s} = e '' {k | ∀ x, 0 ≤ k x} := by
      ext v
      constructor
      · rintro ⟨c, ⟨hc, _, rfl, hcs⟩, rfl⟩
        exact ⟨fun x => c x, fun x => hc x, (he c hcs pos).symm⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨ext k, ⟨(hmem k hk).1, s, rfl, hext_supp k⟩, hext_e k⟩
    rw [himg]
    refine (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap _ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  · obtain ⟨l, hl⟩ := e.exists_leftInverse_of_injective hker
    refine ⟨(Fintype.linearCombination ℝ fun x : s => pos' x).comp l, ?_⟩
    rintro _ ⟨c, ⟨hc, t, ht, hcs⟩, rfl⟩
    rw [mem_singleton_iff] at ht
    rw [ht] at hcs
    rw [feetMap, h.injOn.leftInvOn_invFunOn (show c ∈ coords S from ⟨hc, s, hs, hcs⟩),
      LinearMap.comp_apply, he c hcs pos']
    congr 1
    rw [he c hcs pos]
    exact LinearMap.congr_fun hl _

namespace IsMatched

variable (h : IsMatched P P' A S pos pos')
include h

/-- The matching read backwards. -/
protected theorem symm : IsMatched P' P A S pos' pos := ⟨h.right, h.left, h.transfers', h.transfers⟩

/-- The map of the feet in weights. -/
theorem exists_coords {v : Fin 4 → ℝ} (hv : v ∈ feetDomain P A) :
    ∃ c ∈ coords S, point pos c = v ∧ feetMap S pos pos' v = point pos' c := by
  obtain ⟨c, hc, rfl⟩ := h.left.cover hv
  exact ⟨c, hc, rfl, by rw [feetMap, h.left.injOn.leftInvOn_invFunOn hc]⟩

/-- The feet go to feet, corners to corners, planes to planes. -/
theorem feetMap_mem {v : Fin 4 → ℝ} (hv : v ∈ feetDomain P A) :
    feetMap S pos pos' v ∈ feetDomain P' A ∧
      (lorentz (feetMap S pos pos' v) (feetMap S pos pos' v) = 0 ↔ lorentz v v = 0) ∧
      ∀ i, lorentz (P'.wall i).normalVector (feetMap S pos pos' v) = 0 ↔
        lorentz (P.wall i).normalVector v = 0 := by
  obtain ⟨c, hc, rfl, e⟩ := h.exists_coords hv
  rw [e]
  have hm := h.transfers.mem c hc hv
  exact ⟨hm, ⟨h.transfers'.null c hc hm, h.transfers.null c hc hv⟩,
    fun i => ⟨h.transfers'.zero c hc hm i, h.transfers.zero c hc hv i⟩⟩

/-- The map of the feet is inverted by the reverse one. -/
theorem feetMap_feetMap {v : Fin 4 → ℝ} (hv : v ∈ feetDomain P A) :
    feetMap S pos' pos (feetMap S pos pos' v) = v := by
  obtain ⟨c, hc, rfl, e⟩ := h.exists_coords hv
  rw [e, feetMap, h.right.injOn.leftInvOn_invFunOn hc]

/-- The map of the feet is positively homogeneous. -/
theorem feetMap_smul {v : Fin 4 → ℝ} (hv : v ∈ feetDomain P A) {r : ℝ} (hr : 0 < r) :
    feetMap S pos pos' (r • v) = r • feetMap S pos pos' v := by
  obtain ⟨c, hc, rfl, e⟩ := h.exists_coords hv
  have hrc : r • c ∈ coords S := by
    obtain ⟨h1, s, hs, h2⟩ := hc
    exact ⟨fun x => by simpa using mul_nonneg hr.le (h1 x), s, hs,
      Finsupp.support_smul.trans h2⟩
  rw [e, ← map_smul, feetMap, h.left.injOn.leftInvOn_invFunOn hrc, map_smul]

/-- The map of the feet is continuous. -/
theorem continuousOn_feetMap : ContinuousOn (feetMap S pos pos') (feetDomain P A) := by
  intro v hv
  obtain ⟨U, hU, hfin⟩ := h.left.locallyFinite v hv
  have hsub : U ∩ feetDomain P A ⊆
      ⋃ s ∈ {s ∈ S | (U ∩ point pos '' coords {s}).Nonempty}, point pos '' coords {s} := by
    rintro w ⟨hwU, hw⟩
    obtain ⟨c, ⟨hc, s, hs, hcs⟩, rfl⟩ := h.left.cover hw
    have hcell : point pos c ∈ point pos '' coords {s} := ⟨c, ⟨hc, s, rfl, hcs⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨s, ⟨hs, _, hwU, hcell⟩, hcell⟩
  refine (ContinuousWithinAt.mono ?_ hsub).mono_of_mem_nhdsWithin
    (inter_comm U _ ▸ inter_mem_nhdsWithin _ hU)
  rw [ContinuousWithinAt, nhdsWithin_biUnion hfin]
  simp only [tendsto_iSup]
  intro s hs
  obtain ⟨hcl, L, hL⟩ := exists_linearMap_cell h.left hs.1 pos'
  by_cases hvs : v ∈ point pos '' coords {s}
  · exact ((LinearMap.continuous_of_finiteDimensional L).continuousWithinAt.congr
      (fun w hw => (hL hw).symm) (hL hvs).symm)
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hcl.closure_eq])]
    exact tendsto_bot

/-- Components of the image and their sum of squares. -/
theorem liftMap_spec {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) :
    liftMap P P' A S pos pos' X ∈ capLifts P' A ∧
      P'.capWeight A (liftMap P P' A S pos pos' X) =
        (fun i => √(lorentz (feetMap S pos pos' (P.capFoot A X))
          (feetMap S pos pos' (P.capFoot A X)) /
            lorentz (P.capFoot A X) (P.capFoot A X)) * P.capWeight A X i) ∧
      P'.capFoot A (liftMap P P' A S pos pos' X) = feetMap S pos pos' (P.capFoot A X) := by
  classical
  obtain ⟨hn, h0⟩ := hX.1
  set Y := P.capFoot A X
  set Y' := feetMap S pos pos' Y
  set s := √(lorentz Y' Y' / lorentz Y Y) with hs
  set Z := liftMap P P' A S pos pos' X
  have hY := capFoot_mem_feetDomain hX
  obtain ⟨hY', hnull, hzero⟩ := h.feetMap_mem hY
  set T := (RightAngledWalls.finite_support_capWeight (P := P) A hn h0).toFinset
  have hT : Function.support (P.capWeight A X) ⊆ T := (Finite.coe_toFinset _).symm.subset
  have hmemT : ∀ i ∈ T, P.capWeight A X i ≠ 0 := fun i hi => (Finite.mem_toFinset _).1 hi
  have hY'T : ∀ i ∈ T, lorentz (P'.wall i).normalVector Y' = 0 := fun i hi =>
    (hzero i).2 (RightAngledWalls.lorentz_capFoot_eq_zero hn h0 (hmemT i hi))
  have hneg : T.Nonempty → lorentz Y Y < 0 := fun ⟨i, hi⟩ =>
    RightAngledWalls.lorentz_capFoot_self_neg hn h0 (hmemT i hi)
  have hY'le : lorentz Y' Y' ≤ 0 := hY'.2.2.elim (fun h => h.1.le) fun h => h.1.le
  have hY'neg : T.Nonempty → lorentz Y' Y' < 0 := fun hne =>
    lt_of_le_of_ne hY'le fun he => (hneg hne).ne (hnull.1 he)
  have horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (P'.wall i).inner (P'.wall j) = 0 := fun i hi j hj hij =>
    inner_eq_zero_of_feet (hY'neg ⟨i, hi⟩) hY'.1 hij (hY'T i hi) (hY'T j hj)
  have hZ : Z = Y' + ∑ i ∈ T, (s * P.capWeight A X i) • (P'.wall i).normalVector := by
    show Y' + s • _ = _
    rw [finsum_eq_sum_of_support_subset _ (subset_trans (fun i hi => fun e => hi (by simp [e])) hT),
      Finset.smul_sum]
    simp [smul_smul]
  have hnull' : lorentz Z Z = 0 := by
    have hself : lorentz Z Z = lorentz Y' Y' + s ^ 2 * ∑ i ∈ T, P.capWeight A X i ^ 2 := by
      set W := ∑ i ∈ T, (s * P.capWeight A X i) • (P'.wall i).normalVector with hW
      have hWi : ∀ i ∈ T, lorentz (P'.wall i).normalVector W = s * P.capWeight A X i := by
        intro i hi
        rw [hW, map_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
        · simp [Wall.lorentz_normalVector_self]
        · simp [← Wall.inner_eq_lorentz, horth i hi j hj hji.symm]
      have hWY : lorentz W Y' = 0 := by
        rw [hW, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i hi => by simp [hY'T i hi]
      have hWW : lorentz W W = s ^ 2 * ∑ i ∈ T, P.capWeight A X i ^ 2 := by
        calc lorentz W W
            = lorentz W (∑ i ∈ T, (s * P.capWeight A X i) • (P'.wall i).normalVector) :=
              congrArg (lorentz W) hW
          _ = _ := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [map_smul, lorentz_comm W, hWi i hi, smul_eq_mul]
            ring
      rw [hZ]
      simp only [map_add, LinearMap.add_apply, hWY, hWW, lorentz_comm Y' W]
      ring
    rw [hself]
    rcases T.eq_empty_or_nonempty with hT0 | hne
    · have hall : ∀ i, P.capWeight A X i = 0 := fun i => by_contra fun hi => by
        simpa [hT0] using hT hi
      have hY0 : lorentz (P.capFoot A X) (P.capFoot A X) = 0 := by
        rw [RightAngledWalls.capFoot_eq_self hall]
        exact hn
      rw [hnull.2 hY0, hT0]
      simp
    · have hlt := hneg hne
      have hsq := (RightAngledWalls.lorentz_capFoot_self hn h0 hT).1
      rw [hs, Real.sq_sqrt (div_nonneg_of_nonpos hY'le hlt.le), ← neg_neg (∑ i ∈ T, _), ← hsq,
        mul_neg, div_mul_cancel₀ _ hlt.ne, add_neg_cancel]
  have hw : ∀ i ∈ T, s * P.capWeight A X i ≤ 0 := fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (RightAngledWalls.capWeight_nonpos i)
  have hZ0 : 0 < Z 0 := by
    rcases T.eq_empty_or_nonempty with hT0 | hne
    · rw [hZ, hT0]
      simpa using hY'.1
    · have hlor : lorentz Z Y' = lorentz Y' Y' := by
        rw [hZ, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, add_eq_left]
        exact Finset.sum_eq_zero fun i hi => by simp [hY'T i hi]
      exact zero_lt_of_lorentz_neg hnull'.le hY'le hY'.1.le (hlor ▸ hY'neg hne)
  obtain ⟨hwt, hfoot⟩ := RightAngledWalls.capWeight_eq_of_eq (P := P') (A := A) (T := T)
    (d := fun i => s * P.capWeight A X i)
    (fun i hi => (RightAngledWalls.capWeight_ne_zero (hmemT i hi)).1) hw
    (fun i hi => by
      have : P.capWeight A X i = 0 := by_contra fun hne => hi (hT hne)
      rw [this, mul_zero])
    horth hY'T (fun i _ => hY'.2.1 i) hZ hnull' hZ0
  refine ⟨⟨⟨hnull', hZ0⟩, ?_, fun i hi => not_lt.1 fun hneg' => ?_⟩, hwt, hfoot⟩
  · rcases T.eq_empty_or_nonempty with hT0 | ⟨i, hi⟩
    · rw [hZ, hT0, Finset.sum_empty, add_zero]
      have hall : ∀ i, P.capWeight A X i = 0 := fun i => by_contra fun hi => by
        simpa [hT0] using hT hi
      have hn' : lorentz Y' Y' = 0 := hnull.2 (by
        show lorentz (P.capFoot A X) (P.capFoot A X) = 0
        rw [RightAngledWalls.capFoot_eq_self hall]
        exact hn)
      exact .inr (hY'.2.2.resolve_left fun hh => hh.1.ne hn').2
    · refine .inl (mem_iUnion₂.2 ⟨i, (RightAngledWalls.capWeight_ne_zero (hmemT i hi)).1,
        (lorentz_normalVector_neg_iff hnull' hZ0 i).1 ?_⟩)
      have hsne : P'.capWeight A Z i ≠ 0 := by
        rw [hwt]
        exact mul_ne_zero (Real.sqrt_ne_zero'.2
          (div_pos_of_neg_of_neg (hY'neg ⟨i, hi⟩) (hneg ⟨i, hi⟩))) (hmemT i hi)
      exact (RightAngledWalls.capWeight_ne_zero hsne).2
  · have hi' : lorentz (P'.wall i).normalVector Z < 0 :=
      (lorentz_normalVector_neg_iff hnull' hZ0 i).2 hneg'
    rw [hZ, map_add, map_sum] at hi'
    have hsum : ∀ j ∈ T, 0 ≤ lorentz (P'.wall i).normalVector
        ((s * P.capWeight A X j) • (P'.wall j).normalVector) := fun j hj => by
      rw [map_smul, smul_eq_mul, ← Wall.inner_eq_lorentz]
      have hne : i ≠ j := fun e => hi (e ▸ (RightAngledWalls.capWeight_ne_zero (hmemT j hj)).1)
      refine mul_nonneg_of_nonpos_of_nonpos (hw j hj) ?_
      rcases P'.inner_eq_zero_or_le i j hne with h | h <;> linarith
    linarith [Finset.sum_nonneg hsum, hY'.2.1 i]

/-- **The inverse.** -/
theorem liftMap_inv {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) :
    liftMap P' P A S pos' pos (liftMap P P' A S pos pos' X) = X := by
  obtain ⟨-, hwt, hfoot⟩ := h.liftMap_spec hX
  obtain ⟨hn, h0⟩ := hX.1
  set Y := P.capFoot A X with hY
  set Y' := feetMap S pos pos' Y
  have hYm := capFoot_mem_feetDomain hX
  obtain ⟨hY', hnull, -⟩ := h.feetMap_mem hYm
  rw [liftMap, hfoot, h.feetMap_feetMap hYm, hwt, smul_finsum]
  conv_rhs => rw [← sub_add_cancel X (∑ᶠ i, P.capWeight A X i • (P.wall i).normalVector),
    ← RightAngledWalls.capFoot, ← hY]
  congr 1
  refine finsum_congr fun i => ?_
  rw [smul_smul]
  congr 1
  rcases eq_or_ne (P.capWeight A X i) 0 with hi | hi
  · simp [hi]
  have hlt := RightAngledWalls.lorentz_capFoot_self_neg hn h0 hi
  have hlt' : lorentz Y' Y' < 0 :=
    lt_of_le_of_ne (hY'.2.2.elim (fun h => h.1.le) fun h => h.1.le) fun he => hlt.ne (hnull.1 he)
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg_of_nonpos hlt.le hlt'.le),
    div_mul_div_cancel₀ hlt'.ne, div_self hlt.ne, Real.sqrt_one, one_mul]

/-- The map of null vectors is continuous. -/
theorem continuousOn_liftMap (hP : P.IsLocallyFinite) :
    ContinuousOn (liftMap P P' A S pos pos') (capLifts P A) := by
  classical
  intro X hX
  obtain ⟨hn, h0⟩ := hX.1
  obtain ⟨T, hev, hfootc⟩ := h.left.exists_eventually_support_capWeight hP hX
  have hXT : Function.support (P.capWeight A X) ⊆ T := (hev.self_of_nhdsWithin hX).2
  have hc := continuous_capWeight (P := P) (A := A)
  have hYc : ContinuousWithinAt (fun w => feetMap S pos pos' (P.capFoot A w)) (capLifts P A) X :=
    ((h.continuousOn_feetMap _ (capFoot_mem_feetDomain hX)).comp hfootc
      fun w hw => capFoot_mem_feetDomain hw)
  set σ : (Fin 4 → ℝ) → ℝ := fun w => √(lorentz (feetMap S pos pos' (P.capFoot A w))
    (feetMap S pos pos' (P.capFoot A w)) / lorentz (P.capFoot A w) (P.capFoot A w)) with hσ
  have hlor : Continuous fun v : Fin 4 → ℝ => lorentz v v := by
    simp only [lorentz_apply]; fun_prop
  have hterm : ∀ i ∈ T, ContinuousWithinAt
      (fun w => σ w * P.capWeight A w i) (capLifts P A) X := by
    intro i _
    rcases eq_or_ne (lorentz (P.capFoot A X) (P.capFoot A X)) 0 with hz | hz
    swap
    · exact (((hlor.continuousAt.comp_continuousWithinAt hYc).div
        (hlor.continuousAt.comp_continuousWithinAt hfootc) hz).sqrt).mul
          (hc i).continuousWithinAt
    have hwX : P.capWeight A X i = 0 := by_contra fun hne =>
      (RightAngledWalls.lorentz_capFoot_self_neg hn h0 hne).ne hz
    have hz' : lorentz (feetMap S pos pos' (P.capFoot A X))
        (feetMap S pos pos' (P.capFoot A X)) = 0 :=
      (h.feetMap_mem (capFoot_mem_feetDomain hX)).2.1.2 hz
    rw [ContinuousWithinAt, hwX, mul_zero]
    refine squeeze_zero_norm' (a := fun w => √(-lorentz (feetMap S pos pos' (P.capFoot A w))
      (feetMap S pos pos' (P.capFoot A w)))) ?_ ?_
    · filter_upwards [hev] with w hw
      obtain ⟨hmem, hwt, hfoot⟩ := h.liftMap_spec hw.1
      have hsum := (RightAngledWalls.lorentz_capFoot_self (P := P') (A := A) hmem.1.1 hmem.1.2
        (T := T) (fun j hj => hw.2 fun e => hj (by rw [hwt]; simp [e]))).1
      rw [hfoot] at hsum
      rw [Real.norm_eq_abs, hsum, neg_neg]
      refine Real.abs_le_sqrt ?_
      rcases (em (i ∈ T)) with hiT | hiT
      · refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun j _ => sq_nonneg _) hiT)
        rw [hwt]
      · rw [show P.capWeight A w i = 0 from by_contra fun hne => hiT (hw.2 hne), mul_zero]
        simp [Finset.sum_nonneg fun j _ => sq_nonneg _]
    · have := ((hlor.continuousAt.comp_continuousWithinAt hYc).neg.sqrt).tendsto
      simpa [hz'] using this
  refine ContinuousWithinAt.congr_of_eventuallyEq
    (f := fun w => feetMap S pos pos' (P.capFoot A w) +
      ∑ i ∈ T, (σ w * P.capWeight A w i) • (P'.wall i).normalVector)
    (hYc.add (tendsto_finsetSum _ fun i hi => (hterm i hi).smul tendsto_const_nhds)) ?_ ?_
  · filter_upwards [hev] with w hw
    rw [liftMap, finsum_eq_sum_of_support_subset _
      (subset_trans (fun i hi => fun e => hi (by simp [e])) hw.2), Finset.smul_sum]
    simp [hσ, smul_smul]
  · rw [liftMap, finsum_eq_sum_of_support_subset _
      (subset_trans (fun i hi => fun e => hi (by simp [e])) hXT), Finset.smul_sum]
    simp [hσ, smul_smul]

omit h in
/-- The normalised vector of a point of the domain. -/
theorem unitLift_mem_capLifts {x : OnePoint ℂ} (hx : x ∈ chamberDomain P A) :
    unitLift x ∈ capLifts P A := by
  obtain ⟨c, hc, e⟩ := unitLift_eq_smul x
  refine ⟨⟨by rw [e]; simp [lorentz_nullLift_self],
    by rw [e]; exact mul_pos hc (nullLift_zero_pos x)⟩, ?_⟩
  rwa [nullPoint_unitLift]

/-- The map of null vectors is positively homogeneous. -/
theorem liftMap_smul {X : Fin 4 → ℝ} (hX : X ∈ capLifts P A) {r : ℝ} (hr : 0 < r) :
    liftMap P P' A S pos pos' (r • X) = r • liftMap P P' A S pos pos' X := by
  have hw : ∀ i, P.capWeight A (r • X) i = r * P.capWeight A X i := fun i => by
    by_cases hi : i ∈ A
    · simp only [RightAngledWalls.capWeight, indicator_of_mem hi, map_smul, smul_eq_mul]
      rw [mul_min_of_nonneg _ _ hr.le, mul_zero]
    · simp [RightAngledWalls.capWeight, indicator_of_notMem hi]
  have hf : P.capFoot A (r • X) = r • P.capFoot A X := by
    simp only [RightAngledWalls.capFoot, hw, mul_smul, smul_sub, smul_finsum]
  have hd : ∀ a b : ℝ, r * (r * a) / (r * (r * b)) = a / b := fun a b => by
    rw [mul_div_mul_left _ _ hr.ne', mul_div_mul_left _ _ hr.ne']
  simp only [liftMap, hf, hw, h.feetMap_smul (capFoot_mem_feetDomain hX) hr, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hd, mul_smul, ← smul_finsum, smul_add]
  rw [smul_comm]

/-- **The map of the domain.** -/
theorem mapsTo_pairMap :
    MapsTo (pairMap P P' A S pos pos') (chamberDomain P A) (chamberDomain P' A) := fun _ hx =>
  (h.liftMap_spec (unitLift_mem_capLifts hx)).1.2

/-- **The inverse map.** -/
theorem pairMap_pairMap {x : OnePoint ℂ} (hx : x ∈ chamberDomain P A) :
    pairMap P' P A S pos' pos (pairMap P P' A S pos pos' x) = x := by
  have hX := unitLift_mem_capLifts hx
  obtain ⟨hmem, -, -⟩ := h.liftMap_spec hX
  set Z := liftMap P P' A S pos pos' (unitLift x) with hZ
  obtain ⟨c, hc, e⟩ := exists_smul_nullLift hmem.1.1 hmem.1.2
  obtain ⟨d, hd, e'⟩ := unitLift_eq_smul (nullPoint Z)
  have hu : unitLift (nullPoint Z) = (d / c) • Z := by
    conv_rhs => rw [e]
    rw [smul_smul, div_mul_cancel₀ _ hc.ne', e']
  show nullPoint (liftMap P' P A S pos' pos (unitLift (nullPoint Z))) = x
  rw [hu, h.symm.liftMap_smul hmem (div_pos hd hc), hZ, h.liftMap_inv hX,
    nullPoint_smul (div_pos hd hc).ne', nullPoint_unitLift]

/-- **The map of the points at infinity is continuous.** -/
theorem continuousOn_pairMap (hP : P.IsLocallyFinite) :
    ContinuousOn (pairMap P P' A S pos pos') (chamberDomain P A) := by
  refine continuousOn_nullPoint.comp
    ((h.continuousOn_liftMap hP).comp continuous_unitLift.continuousOn
      fun x hx => unitLift_mem_capLifts hx) fun x hx => ?_
  exact (h.liftMap_spec (unitLift_mem_capLifts hx)).1.1

end IsMatched

end Kleinian.Gluing.Pairing
