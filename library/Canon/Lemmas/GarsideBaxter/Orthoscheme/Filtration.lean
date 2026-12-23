import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weighted flags of a finite vector space

A weighted flag is a decreasing real filtration of a vector space, given by the value of each
vector. Two weighted flags have a common adapted basis, in which each is a vector of values; the
Euclidean distance of these vectors does not depend on the basis and makes the weighted flags a
metric space satisfying the inequality of Bruhat and Tits. This is the linear model in which the
orthoscheme cone of the noncrossing partitions sits.

The proof is the retraction of the building centred at a chamber: for an ordered basis `e`, the
`i`-th pivot of a weighted flag is its largest value on `e i + span (e j, j < i)`. Pivots do not
increase distances, and they are the values themselves on flags adapted to `e`.

* `GarsideBaxter.Orthoscheme.WeightedFlag`: weighted flags.
* `GarsideBaxter.Orthoscheme.WeightedFlag.level`: their levels.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_common_adapted`: common adapted bases.
* `GarsideBaxter.Orthoscheme.WeightedFlag.dist_eq_of_adapted`: the distance in an apartment.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme

/-- A decreasing real filtration of a vector space, given by the value of each vector; the zero
vector has the value `⊤`. -/
@[ext]
structure WeightedFlag (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The value of a vector. -/
  toFun : V → WithTop ℝ
  /-- The zero vector has the value `⊤`. -/
  map_zero' : toFun 0 = ⊤
  /-- The other vectors have real values. -/
  map_ne_top' : ∀ x, x ≠ 0 → toFun x ≠ ⊤
  /-- The value of a sum is at least the smaller value. -/
  min_le_map_add' : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x + y)
  /-- Non-zero scalars keep the values. -/
  map_smul' : ∀ c : K, c ≠ 0 → ∀ x, toFun (c • x) = toFun x

namespace WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

instance : CoeFun (WeightedFlag K V) fun _ => V → WithTop ℝ := ⟨toFun⟩

section Adapted

variable {ι : Type*} (v : WeightedFlag K V)

/-- The flag `v` is adapted to the basis `b` with values `a`: the value of a vector is the least
value at a basis vector that occurs in it. -/
def Adapted (b : Basis ι K V) (a : ι → ℝ) : Prop :=
  ∀ x, v x = (b.repr x).support.inf fun i => ((a i : ℝ) : WithTop ℝ)

/-- The value of a basis vector of an adapted basis. -/
theorem Adapted.apply_basis {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ}
    (h : v.Adapted b a) (i : ι) : v (b i) = a i := by
  simp [h (b i), b.repr_self]

/-- An adapted basis bounds the value of a vector by the value at each vector occurring in it. -/
theorem Adapted.apply_le {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ}
    (h : v.Adapted b a) {x : V} {i : ι} (hi : b.repr x i ≠ 0) : v x ≤ a i := by
  rw [h]
  exact Finset.inf_le (Finsupp.mem_support_iff.2 hi)

/-- Renumbering an adapted basis. -/
theorem Adapted.reindex {ι' : Type*} {v : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ}
    (h : v.Adapted b a) (e : ι ≃ ι') : v.Adapted (b.reindex e) (a ∘ e.symm) := by
  intro x
  rw [h]
  refine le_antisymm ?_ ?_ <;> refine Finset.le_inf fun j hj => ?_
  · refine Finset.inf_le_of_le (b := e.symm j) ?_ le_rfl
    rw [Finsupp.mem_support_iff] at hj ⊢
    rwa [b.repr_reindex, Finsupp.mapDomain_equiv_apply] at hj
  · refine Finset.inf_le_of_le (b := e j) ?_ (by simp)
    rw [Finsupp.mem_support_iff] at hj ⊢
    rwa [b.repr_reindex, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]

/-- Two flags adapted to one basis with the same values are equal. -/
theorem Adapted.eq {v w : WeightedFlag K V} {b : Basis ι K V} {a : ι → ℝ}
    (hv : v.Adapted b a) (hw : w.Adapted b a) : v = w :=
  WeightedFlag.ext (funext fun x => (hv x).trans (hw x).symm)

/-- The flag with given values on a given basis. -/
noncomputable def ofBasis (b : Basis ι K V) (a : ι → ℝ) : WeightedFlag K V where
  toFun x := (b.repr x).support.inf fun i => ((a i : ℝ) : WithTop ℝ)
  map_zero' := by simp
  map_ne_top' x hx := by
    have hne : (b.repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 hx)
    obtain ⟨i, hi⟩ := hne
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (Finset.inf_le hi)
  min_le_map_add' x y := by
    classical
    refine Finset.le_inf fun i hi => ?_
    rw [map_add] at hi
    rcases Finset.mem_union.1 (Finsupp.support_add hi) with h | h
    · exact min_le_of_left_le (Finset.inf_le h)
    · exact min_le_of_right_le (Finset.inf_le h)
  map_smul' c hc x := by rw [map_smul, Finsupp.support_smul_eq hc]

/-- `ofBasis b a` is adapted to `b` with values `a`. -/
theorem adapted_ofBasis (b : Basis ι K V) (a : ι → ℝ) : (ofBasis b a).Adapted b a :=
  fun _ => rfl

end Adapted

variable {N : ℕ}

/-- The span of the vectors of the ordered basis `e` before the place `i`. -/
def before (e : Basis (Fin N) K V) (i : Fin N) : Submodule K V :=
  Submodule.span K (e '' Set.Iio i)

/-- The real numbers `r` are the pivots of `v` for the ordered basis `e`, witnessed by the
triangular basis `f` adapted to `v` with values `r`. -/
structure IsPivot (v : WeightedFlag K V) (e f : Basis (Fin N) K V) (r : Fin N → ℝ) : Prop where
  /-- The witness is triangular for the ordered basis. -/
  triangular : ∀ i, f i - e i ∈ before e i
  /-- The witness is adapted with the pivots as values. -/
  adapted : v.Adapted f r
  /-- No vector congruent to a basis vector modulo the earlier ones has a higher value. -/
  le_pivot : ∀ i, ∀ y ∈ before e i, v (e i + y) ≤ r i

section Pivot

variable (v : WeightedFlag K V) (e : Basis (Fin N) K V)

private theorem repr_before {i j : Fin N} {y : V} (hy : y ∈ before e i) (hj : i ≤ j) :
    e.repr y j = 0 := by
  by_contra h
  exact (Basis.repr_support_subset_of_mem_span e _ hy (Finsupp.mem_support_iff.2 h)).not_ge hj

private theorem mem_before {i j : Fin N} {f : Fin N → V} (hf : ∀ k, f k - e k ∈ before e k)
    (hj : j < i) : f j ∈ before e i := by
  have h := add_mem (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hj.le)) (hf j))
    (Submodule.subset_span (Set.mem_image_of_mem e (Set.mem_Iio.2 hj)) :
      e j ∈ before e i)
  rwa [sub_add_cancel] at h

/-- A family of vectors that is triangular with respect to `e`, with each vector of greatest
value in its class, takes on a combination the least of the values occurring. -/
private theorem apply_sum_eq {f : Fin N → V} {r : Fin N → ℝ}
    (hf : ∀ k, f k - e k ∈ before e k) (hr : ∀ k, v (f k) = r k)
    (hmax : ∀ k, ∀ y ∈ before e k, v (e k + y) ≤ r k) (s : Finset (Fin N)) (c : Fin N → K)
    (hc : ∀ k ∈ s, c k ≠ 0) :
    v (∑ k ∈ s, c k • f k) = s.inf fun k => (r k : WithTop ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp [v.map_zero']
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have hca := hc a (mem_insert_self a s)
    have hy : ∑ k ∈ s, c k • f k ∈ before e a :=
      Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (mem_before e hf (hlt k hk))
    have ih' := ih fun k hk => hc k (mem_insert_of_mem hk)
    have htop : v (c a • f a + ∑ k ∈ s, c k • f k) ≤ r a := by
      rw [← v.map_smul' _ (inv_ne_zero hca), smul_add, inv_smul_smul₀ hca]
      have := hmax a _ (add_mem (hf a) (Submodule.smul_mem _ (c a)⁻¹ hy))
      rwa [← add_assoc, add_sub_cancel] at this
    have hlow : min (r a : WithTop ℝ) (v (∑ k ∈ s, c k • f k)) ≤
        v (c a • f a + ∑ k ∈ s, c k • f k) := by
      have := v.min_le_map_add' (c a • f a) (∑ k ∈ s, c k • f k)
      rwa [v.map_smul' _ hca, hr a] at this
    rw [sum_insert ha, inf_insert, ← ih']
    refine le_antisymm (le_inf htop ?_) hlow
    -- the other terms are recovered by subtracting the top one
    have := v.min_le_map_add' (c a • f a + ∑ k ∈ s, c k • f k) (-(c a) • f a)
    rw [v.map_smul' _ (neg_ne_zero.2 hca), hr a, neg_smul, add_comm (c a • f a),
      add_neg_cancel_right, add_comm] at this
    exact (min_eq_left htop).symm.trans_le this

/-- A vector is a nonzero multiple of `e i` plus a vector before `i`, `i` the last place at which
it has a coordinate. -/
theorem exists_top {x : V} (hx : x ≠ 0) :
    ∃ i : Fin N, e.repr x i ≠ 0 ∧ ∃ y ∈ before e i, (e.repr x i)⁻¹ • x = e i + y := by
  classical
  have hne : (e.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 hx)
  set i := (e.repr x).support.max' hne
  have hi : e.repr x i ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne)
  have hlast : ∀ j, i < j → e.repr x j = 0 := fun j hj => by
    by_contra h
    exact ((Finset.le_max' _ j (Finsupp.mem_support_iff.2 h)).trans_lt hj).false
  refine ⟨i, hi, (e.repr x i)⁻¹ • x - e i, ?_, (add_sub_cancel _ _).symm⟩
  rw [before, Basis.mem_span_image]
  intro j hj
  rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, map_smul, e.repr_self,
    Finsupp.sub_apply, Finsupp.smul_apply] at hj
  rcases lt_trichotomy j i with h | h | h
  · exact h
  · subst h
    simp [hi] at hj
  · simp [hlast j h, h.ne] at hj

/-- Every flag has pivots for every ordered basis. -/
theorem exists_pivot [Finite V] : ∃ f r, v.IsPivot e f r := by
  have hex : ∀ i, ∃ y ∈ before e i, ∀ z ∈ before e i, v (e i + z) ≤ v (e i + y) := fun i =>
    Set.exists_max_image _ (fun z => v (e i + z)) (Set.toFinite _) ⟨0, zero_mem _⟩
  choose y hy hmax using hex
  have hne : ∀ i, e i + y i ≠ 0 := fun i h => by
    have := congrArg (fun x => e.repr x i) h
    simp [repr_before e (hy i) le_rfl] at this
  let r : Fin N → ℝ := fun i => (v (e i + y i)).untop (v.map_ne_top' _ (hne i))
  have hr : ∀ i, v (e i + y i) = r i := fun i => (WithTop.coe_untop _ _).symm
  have htri : ∀ i, e i + y i - e i ∈ before e i := fun i => by simpa using hy i
  have hsum := apply_sum_eq v e htri hr fun i z hz => (hmax i z hz).trans_eq (hr i)
  have hli : LinearIndependent K fun i => e i + y i := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    classical
    by_contra hgi
    have hs := hsum (univ.filter fun j => g j ≠ 0) g fun k hk => (mem_filter.1 hk).2
    rw [sum_filter_of_ne (fun j _ h => left_ne_zero_of_smul h), hg, v.map_zero'] at hs
    exact WithTop.coe_ne_top (top_le_iff.1 (hs.le.trans
      (Finset.inf_le (mem_filter.2 ⟨mem_univ i, hgi⟩))))
  have hcard : Fintype.card (Fin N) = finrank K V := (finrank_eq_card_basis e).symm
  let f := basisOfLinearIndependentOfCardEqFinrank' _ hli hcard
  have hf : ∀ i, f i = e i + y i := fun i => by simp [f]
  refine ⟨f, r, fun i => hf i ▸ htri i, fun x => ?_, fun i z hz => (hmax i z hz).trans_eq (hr i)⟩
  conv_lhs => rw [← f.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [hf]
  exact hsum _ _ fun k hk => Finsupp.mem_support_iff.1 hk

variable {v e} {f : Basis (Fin N) K V} {r : Fin N → ℝ}

/-- Pivots of a flag adapted to the ordered basis are its values. -/
theorem IsPivot.eq_of_adapted (h : v.IsPivot e f r) {a : Fin N → ℝ} (ha : v.Adapted e a) :
    r = a := by
  funext i
  refine le_antisymm (WithTop.coe_le_coe.1 ?_) (WithTop.coe_le_coe.1 ?_)
  · rw [← h.adapted.apply_basis i]
    refine ha.apply_le ?_
    have : e.repr (f i) i = e.repr (f i - e i) i + 1 := by simp
    rw [this, repr_before e (h.triangular i) le_rfl]
    simp
  · simpa [ha.apply_basis] using h.le_pivot i 0 (zero_mem _)

/-- A flag adapted to `e` with antitone values is adapted, with the same values, to each basis
triangular with respect to `e`. -/
theorem IsPivot.adapted_of_antitone {w : WeightedFlag K V} (h : v.IsPivot e f r)
    {a : Fin N → ℝ} (ha : w.Adapted e a) (hanti : Antitone a) : w.Adapted f a := by
  have hf : ∀ k, w (f k) = a k := fun k => by
    refine le_antisymm (ha.apply_le (i := k) ?_) ?_
    · have : e.repr (f k) k = e.repr (f k - e k) k + 1 := by simp
      rw [this, repr_before e (h.triangular k) le_rfl]
      simp
    · rw [ha]
      refine Finset.le_inf fun j hj => WithTop.coe_le_coe.2 (hanti ?_)
      by_contra hjk
      have : e.repr (f k) j = e.repr (f k - e k) j := by simp [(not_le.1 hjk).ne]
      exact Finsupp.mem_support_iff.1 hj
        (this.trans (repr_before e (h.triangular k) (not_le.1 hjk).le))
  intro x
  conv_lhs => rw [← f.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine apply_sum_eq w e h.triangular hf (fun k y hy => ha.apply_le (i := k) ?_) _ _
    fun k hk => Finsupp.mem_support_iff.1 hk
  simp [repr_before e hy le_rfl]

end Pivot

section Level

variable (v : WeightedFlag K V)

/-- The level of a flag at `s`: the vectors of value at least `s`. -/
def level (s : ℝ) : Submodule K V where
  carrier := {x | (s : WithTop ℝ) ≤ v x}
  zero_mem' := by simp [v.map_zero']
  add_mem' hx hy := (le_min hx hy).trans (v.min_le_map_add' _ _)
  smul_mem' c x hx := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp [v.map_zero']
    · simpa [v.map_smul' c hc] using hx

/-- Membership in a level. -/
@[simp]
theorem mem_level {s : ℝ} {x : V} : x ∈ v.level s ↔ (s : WithTop ℝ) ≤ v x :=
  Iff.rfl

end Level

section Count

variable {v w : WeightedFlag K V} {ι : Type*} [Fintype ι]

/-- In a basis adapted to two flags at most as many pairs of values lie above two thresholds as
there are pairs of pivots above them. -/
theorem card_le_card_pivot {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {e f g : Basis (Fin N) K V} {p q : Fin N → ℝ} (hp : v.IsPivot e f p)
    (hq : w.IsPivot e g q) (s t : ℝ) :
    #{i | s ≤ a i ∧ t ≤ c i} ≤ #{i | s ≤ p i ∧ t ≤ q i} := by
  classical
  set S := {i | s ≤ a i ∧ t ≤ c i}
  set I : Finset (Fin N) := {i | s ≤ p i ∧ t ≤ q i}
  let L : Submodule K V := Submodule.span K (b '' S)
  have hdim : finrank K L = #{i | s ≤ a i ∧ t ≤ c i} := by
    have h := finrank_span_eq_card (R := K)
      (b.linearIndependent.comp (Subtype.val : S → ι) Subtype.val_injective)
    rw [Set.range_comp, Subtype.range_coe] at h
    rw [h, Fintype.card_subtype]
    rfl
  -- the coordinates at the pivot places of `I` separate `L`
  let φ : L →ₗ[K] (I → K) :=
    LinearMap.pi fun i => (e.coord i.1).comp L.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    by_contra hne
    have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hi, y, hy, hxy⟩ := exists_top e hx0
    have hmem := Basis.repr_support_subset_of_mem_span b S hx
    have hs : (s : WithTop ℝ) ≤ v x := by
      rw [hv]
      exact Finset.le_inf fun j hj => WithTop.coe_le_coe.2 (hmem hj).1
    have ht : (t : WithTop ℝ) ≤ w x := by
      rw [hw]
      exact Finset.le_inf fun j hj => WithTop.coe_le_coe.2 (hmem hj).2
    rw [← v.map_smul' _ (inv_ne_zero hi), hxy] at hs
    rw [← w.map_smul' _ (inv_ne_zero hi), hxy] at ht
    have hiI : i ∈ I := mem_filter.2 ⟨mem_univ _, WithTop.coe_le_coe.1
      (hs.trans (hp.le_pivot i y hy)), WithTop.coe_le_coe.1 (ht.trans (hq.le_pivot i y hy))⟩
    exact hi (by simpa [φ] using congrFun h0 ⟨i, hiI⟩)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [hdim, Module.finrank_pi, Fintype.card_coe] at this

/-- The dimension of a level of a flag is the number of adapted values above it. -/
theorem Adapted.finrank_level {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a) (s : ℝ) :
    finrank K (v.level s) = #{i | s ≤ a i} := by
  classical
  have heq : v.level s = Submodule.span K (b '' {i | s ≤ a i}) := by
    refine le_antisymm (fun x hx => b.mem_span_image.2 fun i hi => WithTop.coe_le_coe.1
      (le_trans hx (h.apply_le (Finsupp.mem_support_iff.1 hi)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    simpa [h.apply_basis] using hi
  have hfr := finrank_span_eq_card (R := K)
    (b.linearIndependent.comp (Subtype.val : {i // s ≤ a i} → ι) Subtype.val_injective)
  rw [Set.range_comp, Subtype.range_coe_subtype] at hfr
  rw [heq, hfr, Fintype.card_subtype]

/-- Adapted bases of one flag have as many values above each threshold. -/
theorem Adapted.card_eq {κ : Type*} [Fintype κ] {b : Basis ι K V} {a : ι → ℝ}
    {b' : Basis κ K V} {a' : κ → ℝ} (h : v.Adapted b a) (h' : v.Adapted b' a') (s : ℝ) :
    #{i | s ≤ a i} = #{i | s ≤ a' i} := by
  rw [← h.finrank_level, ← h'.finrank_level]

end Count

/-! ### The layer-cake formula -/

/-- A number is the sum of the gaps below it in a list of thresholds that contains it. -/
private theorem eq_sum_gaps {M : ℕ} (t : ℕ → ℝ) (ht : Monotone t) {x : ℝ}
    (hx : ∃ k ≤ M, t k = x) :
    x = t 0 + ∑ r ∈ range M, (t (r + 1) - t r) * (if t (r + 1) ≤ x then 1 else 0) := by
  obtain ⟨k, hk, rfl⟩ := hx
  have : ∀ r ∈ range M, (t (r + 1) - t r) * (if t (r + 1) ≤ t k then 1 else 0) =
      if r < k then t (r + 1) - t r else 0 := fun r _ => by
    by_cases hr : r < k
    · rw [if_pos hr, if_pos (ht hr), mul_one]
    · rw [if_neg hr]
      split_ifs with h
      · have := ht (Nat.le_of_not_lt hr)
        have := ht (Nat.le_succ r)
        rw [mul_one]
        linarith
      · rw [mul_zero]
  rw [sum_congr rfl this, ← sum_filter,
    show (range M).filter (· < k) = range k by ext; simp; omega, sum_range_sub]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A sum of products expands over the pairs of thresholds. -/
private theorem sum_mul_eq_gaps {M : ℕ} (t : ℕ → ℝ) (ht : Monotone t) {μ : Type*} [Fintype μ]
    (f g : μ → ℝ) (hf : ∀ i, ∃ k ≤ M, t k = f i) (hg : ∀ i, ∃ k ≤ M, t k = g i) :
    ∑ i, f i * g i = t 0 * t 0 * Fintype.card μ +
      t 0 * ∑ r ∈ range M, (t (r + 1) - t r) * #{i | t (r + 1) ≤ f i} +
      t 0 * ∑ r ∈ range M, (t (r + 1) - t r) * #{i | t (r + 1) ≤ g i} +
      ∑ r ∈ range M, ∑ r' ∈ range M, (t (r + 1) - t r) * (t (r' + 1) - t r') *
        #{i | t (r + 1) ≤ f i ∧ t (r' + 1) ≤ g i} := by
  have h1 : ∀ i, f i * g i = t 0 * t 0 +
      t 0 * ∑ r ∈ range M, (t (r + 1) - t r) * (if t (r + 1) ≤ f i then 1 else 0) +
      t 0 * ∑ r ∈ range M, (t (r + 1) - t r) * (if t (r + 1) ≤ g i then 1 else 0) +
      ∑ r ∈ range M, ∑ r' ∈ range M, (t (r + 1) - t r) * (t (r' + 1) - t r') *
        (if t (r + 1) ≤ f i ∧ t (r' + 1) ≤ g i then 1 else 0) := fun i => by
    have hmul : ∀ r r', (t (r + 1) - t r) * (if t (r + 1) ≤ f i then 1 else 0) *
        ((t (r' + 1) - t r') * (if t (r' + 1) ≤ g i then 1 else 0)) =
        (t (r + 1) - t r) * (t (r' + 1) - t r') *
          (if t (r + 1) ≤ f i ∧ t (r' + 1) ≤ g i then 1 else 0) := fun r r' => by
      split_ifs <;> simp_all
    conv_lhs => rw [eq_sum_gaps t ht (hf i), eq_sum_gaps t ht (hg i)]
    simp only [← hmul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [sum_congr rfl fun i _ => h1 i]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_comm (γ := μ), Finset.sum_comm (γ := μ)]
  simp_rw [Finset.sum_comm (γ := μ), ← Finset.mul_sum, sum_boole]
  ring

/-- Families with as many values above each threshold and more pairs above each pair of
thresholds have the larger scalar product, hence the smaller distance. -/
private theorem sum_sq_sub_le {a c : ι → ℝ} {p q : κ → ℝ}
    (hcard : Fintype.card κ = Fintype.card ι) (hap : ∀ s, #{i | s ≤ a i} = #{i | s ≤ p i})
    (hcq : ∀ s, #{i | s ≤ c i} = #{i | s ≤ q i})
    (hle : ∀ s t, #{i | s ≤ a i ∧ t ≤ c i} ≤ #{i | s ≤ p i ∧ t ≤ q i}) :
    ∑ i, (p i - q i) ^ 2 ≤ ∑ i, (a i - c i) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (hcard.trans Fintype.card_eq_zero)
    simp
  -- thresholds through all the values, in increasing order
  let T : Finset ℝ := (univ.image a ∪ univ.image c) ∪ (univ.image p ∪ univ.image q)
  have hT : T.Nonempty := ⟨a (Classical.arbitrary ι), by simp [T]⟩
  let o := T.orderIsoOfFin rfl
  let t : ℕ → ℝ := fun k => o ⟨min k (T.card - 1), by have := hT.card_pos; omega⟩
  have ht : Monotone t := fun k l h =>
    o.monotone (show min k _ ≤ min l _ by omega)
  have hmem : ∀ x ∈ T, ∃ k ≤ T.card, t k = x := fun x hx => by
    refine ⟨(o.symm ⟨x, hx⟩ : ℕ), (o.symm ⟨x, hx⟩).2.le, ?_⟩
    have : (⟨min (o.symm ⟨x, hx⟩ : ℕ) (T.card - 1), by have := hT.card_pos; omega⟩ :
        Fin T.card) = o.symm ⟨x, hx⟩ := Fin.ext (by
      have := (o.symm ⟨x, hx⟩).2; change min _ _ = _; omega)
    simp only [t, this, OrderIso.apply_symm_apply]
  let d : ℕ → ℝ := fun r => t (r + 1) - t r
  have hd : ∀ r, 0 ≤ d r := fun r => sub_nonneg.2 (ht (Nat.le_succ r))
  have ha : ∀ i, a i ∈ T := by simp [T]
  have hc : ∀ i, c i ∈ T := by simp [T]
  have hp : ∀ i, p i ∈ T := by simp [T]
  have hq : ∀ i, q i ∈ T := by simp [T]
  have hap' : ∀ r r', #{i | r ≤ p i ∧ r' ≤ p i} = #{i | r ≤ a i ∧ r' ≤ a i} := fun r r' => by
    simp only [← max_le_iff, hap]
  have hcq' : ∀ r r', #{i | r ≤ q i ∧ r' ≤ q i} = #{i | r ≤ c i ∧ r' ≤ c i} := fun r r' => by
    simp only [← max_le_iff, hcq]
  have ee : ∑ i, p i * p i = ∑ i, a i * a i := by
    rw [sum_mul_eq_gaps t ht p p (fun i => hmem _ (hp i)) fun i => hmem _ (hp i),
      sum_mul_eq_gaps t ht a a (fun i => hmem _ (ha i)) fun i => hmem _ (ha i)]
    simp only [hap', hap, hcard]
  have ff : ∑ i, q i * q i = ∑ i, c i * c i := by
    rw [sum_mul_eq_gaps t ht q q (fun i => hmem _ (hq i)) fun i => hmem _ (hq i),
      sum_mul_eq_gaps t ht c c (fun i => hmem _ (hc i)) fun i => hmem _ (hc i)]
    simp only [hcq', hcq, hcard]
  have ac : ∑ i, a i * c i ≤ ∑ i, p i * q i := by
    rw [sum_mul_eq_gaps t ht p q (fun i => hmem _ (hp i)) fun i => hmem _ (hq i),
      sum_mul_eq_gaps t ht a c (fun i => hmem _ (ha i)) fun i => hmem _ (hc i), hcard]
    simp only [← hap, ← hcq]
    gcongr with r hr r' hr'
    · exact mul_nonneg (hd r) (hd r')
    · exact hle _ _
  simp only [sub_mul, mul_sub, sq, sum_sub_distrib, ee, ff]
  simp only [mul_comm (q _), mul_comm (c _)] at *
  linarith

/-! ### The distance -/

variable {v w : WeightedFlag K V}

/-- Pivots do not increase the distance between two flags in an apartment. -/
theorem sum_sq_pivot_le {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {e f g : Basis (Fin N) K V} {p q : Fin N → ℝ} (hp : v.IsPivot e f p)
    (hq : w.IsPivot e g q) : ∑ i, (p i - q i) ^ 2 ≤ ∑ i, (a i - c i) ^ 2 :=
  sum_sq_sub_le ((finrank_eq_card_basis e).symm.trans (finrank_eq_card_basis b))
    (hv.card_eq hp.adapted) (hw.card_eq hq.adapted) (card_le_card_pivot hv hw hp hq)

variable [Finite V]

/-- A common adapted basis gives the least distance of values: one half of the invariance. -/
private theorem sum_sq_le_of_adapted {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {κ : Type*} [Fintype κ] {b' : Basis κ K V} {a' c' : κ → ℝ}
    (hv' : v.Adapted b' a') (hw' : w.Adapted b' c') :
    ∑ i, (a' i - c' i) ^ 2 ≤ ∑ i, (a i - c i) ^ 2 := by
  let e := Fintype.equivFin κ
  obtain ⟨f, p, hp⟩ := v.exists_pivot (b'.reindex e)
  obtain ⟨g, q, hq⟩ := w.exists_pivot (b'.reindex e)
  have := sum_sq_pivot_le hv hw hp hq
  rw [hp.eq_of_adapted (hv'.reindex e), hq.eq_of_adapted (hw'.reindex e)] at this
  exact le_of_eq_of_le (Equiv.sum_comp e.symm fun i => (a' i - c' i) ^ 2).symm this

/-- The Euclidean distance of two flags in a common apartment does not depend on it. -/
theorem sum_sq_eq_of_adapted {κ : Type*} [Fintype κ] {b : Basis ι K V} {a c : ι → ℝ}
    (hv : v.Adapted b a) (hw : w.Adapted b c) {b' : Basis κ K V} {a' c' : κ → ℝ}
    (hv' : v.Adapted b' a') (hw' : w.Adapted b' c') :
    ∑ i, (a i - c i) ^ 2 = ∑ i, (a' i - c' i) ^ 2 :=
  le_antisymm (sum_sq_le_of_adapted hv' hw' hv hw) (sum_sq_le_of_adapted hv hw hv' hw')

omit [Finite V] in
/-- A basis adapted to a flag, ordered by decreasing value. -/
theorem Adapted.exists_antitone {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a) :
    ∃ σ : ι ≃ Fin (Fintype.card ι),
      v.Adapted (b.reindex σ) (a ∘ σ.symm) ∧ Antitone (a ∘ σ.symm) := by
  let e := Fintype.equivFin ι
  let π := Tuple.sort fun i => -(a (e.symm i))
  refine ⟨e.trans π.symm, h.reindex _, fun i j hij => ?_⟩
  have := Tuple.monotone_sort (fun i => -(a (e.symm i))) hij
  simpa using this

/-- Two weighted flags have a common adapted basis. -/
theorem exists_common_adapted (v w : WeightedFlag K V) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (a c : Fin (finrank K V) → ℝ),
      v.Adapted b a ∧ w.Adapted b c := by
  obtain ⟨f, r, hf⟩ := v.exists_pivot (Module.finBasis K V)
  obtain ⟨σ, hσ, hanti⟩ := hf.adapted.exists_antitone
  obtain ⟨g, q, hg⟩ := w.exists_pivot (f.reindex σ)
  let e := (finCongr (Fintype.card_fin (finrank K V)))
  exact ⟨g.reindex e, _, _, (hg.adapted_of_antitone hσ hanti).reindex e, hg.adapted.reindex e⟩

noncomputable instance : Dist (WeightedFlag K V) where
  dist v w := √(∑ i, ((exists_common_adapted v w).choose_spec.choose i -
    (exists_common_adapted v w).choose_spec.choose_spec.choose i) ^ 2)

/-- The distance of two flags is the Euclidean distance of their values in any common adapted
basis. -/
theorem dist_eq_of_adapted {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) : dist v w = √(∑ i, (a i - c i) ^ 2) := by
  have h := (exists_common_adapted v w).choose_spec.choose_spec.choose_spec
  exact congrArg Real.sqrt (sum_sq_eq_of_adapted h.1 h.2 hv hw)

/-- Pivots do not increase the distance. -/
theorem dist_pivot_le {e f g : Basis (Fin N) K V} {p q : Fin N → ℝ} (hp : v.IsPivot e f p)
    (hq : w.IsPivot e g q) : √(∑ i, (p i - q i) ^ 2) ≤ dist v w := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rw [dist_eq_of_adapted hv hw]
  exact Real.sqrt_le_sqrt (sum_sq_pivot_le hv hw hp hq)

noncomputable instance : MetricSpace (WeightedFlag K V) where
  dist_self v := by
    obtain ⟨b, a, c, hv, -⟩ := exists_common_adapted v v
    simp [dist_eq_of_adapted hv hv]
  dist_comm v w := by
    obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
    rw [dist_eq_of_adapted hv hw, dist_eq_of_adapted hw hv]
    exact congrArg Real.sqrt (sum_congr rfl fun i _ => by ring)
  dist_triangle v u w := by
    obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
    obtain ⟨f₁, p₁, h₁⟩ := v.exists_pivot b
    obtain ⟨f₂, p₂, h₂⟩ := u.exists_pivot b
    obtain ⟨f₃, p₃, h₃⟩ := w.exists_pivot b
    have e₁ := h₁.eq_of_adapted hv
    have e₃ := h₃.eq_of_adapted hw
    subst e₁ e₃
    refine le_trans ?_ (add_le_add (dist_pivot_le h₁ h₂) (dist_pivot_le h₂ h₃))
    rw [dist_eq_of_adapted hv hw]
    have := dist_triangle (WithLp.toLp 2 p₁ : EuclideanSpace ℝ (Fin (finrank K V)))
      (WithLp.toLp 2 p₂) (WithLp.toLp 2 p₃)
    simpa [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using this
  eq_of_dist_eq_zero {v w} h := by
    obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
    rw [dist_eq_of_adapted hv hw, Real.sqrt_eq_zero (sum_nonneg fun i _ => sq_nonneg _),
      sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h
    have hac : a = c := funext fun i => by simpa [sub_eq_zero] using h i (mem_univ i)
    exact hv.eq (hac ▸ hw)

/-- In a common apartment the straight segment between two flags satisfies the inequality of
Bruhat and Tits against every flag. -/
theorem dist_sq_segment_le {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z : WeightedFlag K V) :
    dist z (ofBasis b fun i => (1 - t) * a i + t * c i) ^ 2 ≤
      (1 - t) * dist z v ^ 2 + t * dist z w ^ 2 - t * (1 - t) * dist v w ^ 2 := by
  obtain ⟨σ, hm, hanti⟩ :=
    (adapted_ofBasis b fun i => (1 - t) * a i + t * c i).exists_antitone
  obtain ⟨f, p, hp⟩ := v.exists_pivot (b.reindex σ)
  obtain ⟨g, q, hq⟩ := w.exists_pivot (b.reindex σ)
  obtain ⟨h, s, hs⟩ := z.exists_pivot (b.reindex σ)
  have ep := hp.eq_of_adapted (hv.reindex σ)
  have eq' := hq.eq_of_adapted (hw.reindex σ)
  have nonneg : ∀ x y : Fin (Fintype.card ι) → ℝ, 0 ≤ ∑ i, (x i - y i) ^ 2 :=
    fun x y => sum_nonneg fun i _ => sq_nonneg _
  have hzv : ∑ i, (s i - p i) ^ 2 ≤ dist z v ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (dist_pivot_le hs hp) 2
    rwa [Real.sq_sqrt (nonneg s p)] at this
  have hzw : ∑ i, (s i - q i) ^ 2 ≤ dist z w ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (dist_pivot_le hs hq) 2
    rwa [Real.sq_sqrt (nonneg s q)] at this
  have hvw : dist v w ^ 2 = ∑ i, (p i - q i) ^ 2 := by
    rw [dist_eq_of_adapted (hv.reindex σ) (hw.reindex σ), ← ep, ← eq', Real.sq_sqrt (nonneg p q)]
  rw [dist_eq_of_adapted hs.adapted (hs.adapted_of_antitone hm hanti), Real.sq_sqrt (nonneg s _),
    hvw]
  have hmi : ∀ i, ((fun i => (1 - t) * a i + t * c i) ∘ σ.symm) i = (1 - t) * p i + t * q i :=
    fun i => by simp [ep, eq']
  simp only [hmi]
  have key : ∑ i, (s i - ((1 - t) * p i + t * q i)) ^ 2 = (1 - t) * ∑ i, (s i - p i) ^ 2 +
      t * ∑ i, (s i - q i) ^ 2 - t * (1 - t) * ∑ i, (p i - q i) ^ 2 := by
    simp only [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left hzv (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hzw h0]

end WeightedFlag

end GarsideBaxter.Orthoscheme
