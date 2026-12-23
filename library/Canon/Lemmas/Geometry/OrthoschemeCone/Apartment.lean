/-
Euclidean apartments in orthoscheme cones.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Proper
import Canon.Lemmas.Geometry.Metric.PiecewiseLipschitz
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Apartments of an orthoscheme cone

A copy `β` of the Boolean lattice on the places `Fin N` in the interval from `a` to `b` gives an
apartment: the point of coordinates `x` has its weights on the images of the sets `{m | s < x m}`,
so its coordinates in the cone are those of `x` in decreasing order.  Such a point is determined
by the images of these sets, whatever the apartment.

## Main definitions

* `Geometry.OrthoschemeCone.IsApartment r a b β`: `β` is such a copy.
* `Geometry.OrthoschemeCone.IsApartment.point`: the apartment map.
* `Geometry.OrthoschemeCone.height c p`: the sum of the weights times the values of `c`.

## Main results

* `Geometry.OrthoschemeCone.IsApartment.dist_point_point_le`: the apartment map is `1`-Lipschitz.
* `Geometry.OrthoschemeCone.IsApartment.exists_point_eq`: the apartment holds every point with
  support in it.
* `Geometry.OrthoschemeCone.IsApartment.level_eq_of_point_eq` and
  `Geometry.OrthoschemeCone.IsApartment.point_eq_of_level_eq`: a point and the images of its
  level sets determine each other.
* `Geometry.OrthoschemeCone.IsApartment.height_point`: the height is linear in an apartment.
-/

open Set Function

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- A copy of the Boolean lattice on `Fin N` in the interval from `a` to `b`, graded by `r`. -/
structure IsApartment (r : P → ℕ) (a b : P) (β : Finset (Fin N) → P) : Prop where
  le_iff : ∀ B B', β B ≤ β B' ↔ B ⊆ B'
  rank : ∀ B, r (β B) = B.card
  map_empty : β ∅ = a
  map_univ : β Finset.univ = b

/-- The first `k` places in the order `σ`. -/
def initialPlaces (σ : Equiv.Perm (Fin N)) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun m => (σ.symm m : ℕ) < k

theorem initialPlaces_mono (σ : Equiv.Perm (Fin N)) : Monotone (initialPlaces σ) :=
  fun k l hkl m hm => by
    simp only [initialPlaces, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    omega

theorem initialPlaces_zero (σ : Equiv.Perm (Fin N)) : initialPlaces σ 0 = ∅ := by
  simp [initialPlaces]

theorem initialPlaces_self (σ : Equiv.Perm (Fin N)) : initialPlaces σ N = Finset.univ := by
  simp [initialPlaces]

theorem card_initialPlaces (σ : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    (initialPlaces σ k).card = k := by
  have : initialPlaces σ k = (Finset.univ.filter fun i : Fin N => (i : ℕ) < k).map
      σ.toEmbedding := by
    ext m
    simp [initialPlaces, Finset.mem_map_equiv]
  rw [this, Finset.card_map, Fin.card_filter_val_lt]
  omega

/-- A set of places closed downwards in the order `σ` is an initial one. -/
theorem eq_initialPlaces {σ : Equiv.Perm (Fin N)} {B : Finset (Fin N)}
    (h : ∀ i j, i ≤ j → σ j ∈ B → σ i ∈ B) : B = initialPlaces σ B.card := by
  ext m
  obtain ⟨i, rfl⟩ := σ.surjective m
  simp only [initialPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  constructor
  · intro hi
    have : (Finset.Iic i).map σ.toEmbedding ⊆ B := fun m hm => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hm
      exact h l i (Finset.mem_Iic.1 hl) hi
    have := Finset.card_le_card this
    rw [Finset.card_map, Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hiB
    have : B ⊆ (Finset.Iio i).map σ.toEmbedding := fun m hm => by
      obtain ⟨l, rfl⟩ := σ.surjective m
      refine Finset.mem_map.2 ⟨l, Finset.mem_Iio.2 ?_, rfl⟩
      by_contra hl
      exact hiB (h i l (not_lt.1 hl) hm)
    have := Finset.card_le_card this
    rw [Finset.card_map, Fin.card_Iio] at this
    omega

/-- An order of the places in which the coordinates decrease. -/
noncomputable def decreasingOrder (x : EuclideanSpace ℝ (Fin N)) : Equiv.Perm (Fin N) :=
  Tuple.sort fun m => -x m

theorem antitone_decreasingOrder (x : EuclideanSpace ℝ (Fin N)) :
    Antitone fun i => x (decreasingOrder x i) := fun _ _ hij =>
  neg_le_neg_iff.1 (Tuple.monotone_sort (fun m => -x m) hij)

theorem eq_of_antitone {x : EuclideanSpace ℝ (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone fun i => x (σ i)) (i : Fin N) : x (decreasingOrder x i) = x (σ i) := by
  have := congrFun (Tuple.unique_monotone (f := fun m => -x m) (σ := decreasingOrder x) (τ := σ)
    (fun i j hij => neg_le_neg (antitone_decreasingOrder x hij))
    fun i j hij => neg_le_neg (hσ hij)) i
  simpa using this

/-- The places where the coordinate exceeds `s`. -/
noncomputable def superlevel (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun m => s < x m

theorem superlevel_eq_initialPlaces {x : EuclideanSpace ℝ (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone fun i => x (σ i)) (s : ℝ) :
    superlevel x s = initialPlaces σ (superlevel x s).card :=
  eq_initialPlaces fun i j hij hj => by
    simp only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (hσ hij)

/-- The `k`-th coordinate in decreasing order, `0` from `N` on. -/
noncomputable def sortedCoord (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℝ :=
  if h : k < N then x (decreasingOrder x ⟨k, h⟩) else 0

theorem sum_sortedCoord_sub (x : EuclideanSpace ℝ (Fin N)) {k : ℕ} (hk : k ≤ N) :
    ∑ j : Fin N, (if k ≤ j then sortedCoord x j - sortedCoord x (j + 1) else 0) =
      sortedCoord x k := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if k ≤ j then sortedCoord x j - sortedCoord x (j + 1) else 0) N,
    ← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_eq_zero fun j hj => if_neg (not_le.2
      (Finset.mem_range.1 hj)), zero_add, Finset.sum_congr rfl fun j hj => if_pos
      (Finset.mem_Ico.1 hj).1, ← neg_inj, ← Finset.sum_neg_distrib]
  simp only [neg_sub]
  rw [Finset.sum_Ico_sub _ hk, show sortedCoord x N = 0 from dif_neg (lt_irrefl N), zero_sub]

variable {β : Finset (Fin N) → P} (hβ : IsApartment r a b β)
include hβ

theorem IsApartment.injective : Injective β := fun B B' h =>
  Finset.Subset.antisymm ((hβ.le_iff B B').1 h.le) ((hβ.le_iff B' B).1 h.ge)

theorem IsApartment.isChain (σ : Equiv.Perm (Fin N)) :
    IsChain (· ≤ ·) (range fun k => β (initialPlaces σ k)) := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ -
  exact (le_total k l).imp (fun h => (hβ.le_iff _ _).2 (initialPlaces_mono σ h))
    fun h => (hβ.le_iff _ _).2 (initialPlaces_mono σ h)

open Classical in
/-- The point of coordinates `x` in the apartment `β`. -/
noncomputable def IsApartment.point (x : EuclideanSpace ℝ (Fin N)) :
    OrthoschemeCone N r a b where
  weight z := ∑ j : Fin N, if β (initialPlaces (decreasingOrder x) (j + 1)) = z then
    sortedCoord x j - sortedCoord x (j + 1) else 0
  mem z hz := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hj
    rw [← hβ.map_empty, ← hβ.map_univ]
    refine ⟨lt_of_le_of_ne ((hβ.le_iff _ _).2 (Finset.empty_subset _)) fun h => ?_,
      (hβ.le_iff _ _).2 (Finset.subset_univ _)⟩
    have := congrArg Finset.card (hβ.injective h)
    simp [card_initialPlaces _ (Nat.succ_le_of_lt j.2)] at this
  chain := (hβ.isChain (decreasingOrder x)).mono fun z hz => by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨(j : ℕ) + 1, (ite_ne_right_iff.1 hj).1⟩
  nonneg z hz := Finset.sum_nonneg fun j _ => by
    split_ifs with h
    · have hjN : (j : ℕ) + 1 < N := by
        by_contra hc
        rw [show (j : ℕ) + 1 = N by omega, initialPlaces_self, hβ.map_univ] at h
        exact hz h.symm
      simp only [sortedCoord, j.2, hjN, dite_true, sub_nonneg]
      exact antitone_decreasingOrder x (Fin.le_def.2 (Nat.le_succ _))
    · rfl

open Classical in
/-- The weights of a point of an apartment are on the images of its superlevel sets. -/
theorem IsApartment.eq_top_or_exists_superlevel {x : EuclideanSpace ℝ (Fin N)} {z : P}
    (hz : (hβ.point x).weight z ≠ 0) : z = b ∨ ∃ s, β (superlevel x s) = z := by
  simp only [IsApartment.point] at hz
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨rfl, hgap⟩ := ite_ne_right_iff.1 hj
  rcases lt_or_ge ((j : ℕ) + 1) N with hjN | hjN
  · refine .inr ⟨sortedCoord x (j + 1), congrArg β ?_⟩
    have hσ := antitone_decreasingOrder x
    have hlt : sortedCoord x (j + 1) < sortedCoord x j := by
      refine lt_of_le_of_ne ?_ fun h => hgap (sub_eq_zero.2 h.symm)
      simp only [sortedCoord, j.2, hjN, dite_true]
      exact hσ (Fin.le_def.2 (Nat.le_succ _))
    simp only [sortedCoord, j.2, hjN, dite_true] at hlt ⊢
    ext m
    obtain ⟨i, rfl⟩ := (decreasingOrder x).surjective m
    simp only [superlevel, initialPlaces, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply]
    constructor
    · intro h
      by_contra hc
      exact absurd (hσ (show (⟨(j : ℕ) + 1, hjN⟩ : Fin N) ≤ i from Fin.le_def.2 (not_lt.1 hc)))
        (not_le.2 h)
    · intro h
      exact hlt.trans_le (hσ (show i ≤ j from Fin.le_def.2 (Nat.le_of_lt_succ h)))
  · left
    rw [show (j : ℕ) + 1 = N by omega, initialPlaces_self, hβ.map_univ]

/-- The superlevel sets and the top form a chain in each order that fits the coordinates. -/
theorem IsApartment.support_point_subset {x : EuclideanSpace ℝ (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone fun i => x (σ i)) :
    support (hβ.point x).weight ⊆ range fun k => β (initialPlaces σ k) := fun z hz => by
  rcases hβ.eq_top_or_exists_superlevel hz with rfl | ⟨s, rfl⟩
  · exact ⟨N, by simp [initialPlaces_self, hβ.map_univ]⟩
  · exact ⟨_, congrArg β (superlevel_eq_initialPlaces hσ s).symm⟩

variable [Fintype P]

open Classical in
/-- The coordinates of a point of an apartment are those of the vector in decreasing order. -/
theorem IsApartment.vec_point_apply (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vec (hβ.point x) i = x (decreasingOrder x i) := by
  have hra : r a = 0 := by rw [← hβ.map_empty, hβ.rank, Finset.card_empty]
  have h1 : vec (hβ.point x) i = ∑ j : Fin N,
      if (i : ℕ) ≤ j then sortedCoord x j - sortedCoord x (j + 1) else 0 := by
    simp only [vec, tail, hra, zero_le, if_true, IsApartment.point, Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (β (initialPlaces (decreasingOrder x) ((j : ℕ) + 1)))]
    · simp [hβ.rank, card_initialPlaces _ (Nat.succ_le_of_lt j.2)]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [h1, sum_sortedCoord_sub x i.2.le, sortedCoord, dif_pos i.2]

/-- The apartment map is `1`-Lipschitz. -/
theorem IsApartment.dist_point_point_le (x y : EuclideanSpace ℝ (Fin N)) :
    dist (hβ.point x) (hβ.point y) ≤ ‖x - y‖ := by
  let X : ℝ → EuclideanSpace ℝ (Fin N) := fun t => x + t • (y - x)
  have := Metric.dist_le_of_finite_closed_cover (γ := fun t => hβ.point (X t)) (v := ‖x - y‖)
    (Finset.univ : Finset (Equiv.Perm (Fin N))) (fun σ => {t | Antitone fun i => X t (σ i)})
    (fun σ _ => by
      simp only [Antitone, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop))
    (fun σ _ u hu t ht hut => ?_) (zero_le_one' ℝ)
    fun t _ => ⟨decreasingOrder (X t), Finset.mem_univ _, antitone_decreasingOrder _⟩
  · simpa [X] using this
  · have hj : Joined (hβ.point (X u)) (hβ.point (X t)) :=
      (hβ.isChain σ).mono (union_subset (hβ.support_point_subset hu) (hβ.support_point_subset ht))
    have hperm : ‖vec (hβ.point (X u)) - vec (hβ.point (X t))‖ = ‖X u - X t‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Equiv.sum_comp σ
        (fun i => ‖(X u - X t) i‖ ^ 2)]
      simp [hβ.vec_point_apply, eq_of_antitone hu, eq_of_antitone ht]
    rw [dist_eq_of_joined hj, hperm, show X u - X t = (t - u) • (x - y) by simp only [X]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hut), mul_comm]

omit hβ in
/-- The coordinates of a point decrease. -/
theorem antitone_vec (p : OrthoschemeCone N r a b)
    (hb : r b = N) (hra : r a = 0) : Antitone fun i => vec p i := fun i j hij => by
  simp only [vec, hra, zero_le, if_true, tail]
  refine Finset.sum_le_sum fun z _ => ?_
  have hij' : (i : ℕ) ≤ j := hij
  split_ifs with h h'
  · rfl
  · omega
  · by_cases hz : p.weight z = 0
    · rw [hz]
    · exact p.nonneg z fun e => h (by rw [e, hb]; exact j.2)
  · rfl

/-- An apartment holds every point whose support lies in it. -/
theorem IsApartment.exists_point_eq (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    {p q : OrthoschemeCone N r a b} (hj : Joined p q)
    (hC : support p.weight ∪ support q.weight ⊆ range β) :
    ∃ x y, hβ.point x = p ∧ hβ.point y = q ∧ ‖x - y‖ = dist p q := by
  classical
  set 𝒞 : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun B => β B ∈ support p.weight ∪ support q.weight
  let k : Fin N → ℕ := fun m => (𝒞.filter (m ∈ ·)).card
  let σ : Equiv.Perm (Fin N) := Tuple.sort fun m => OrderDual.toDual (k m)
  have hσ : ∀ i j, i ≤ j → k (σ j) ≤ k (σ i) := fun i j hij =>
    Tuple.monotone_sort (fun m => OrderDual.toDual (k m)) hij
  have hpre : support p.weight ∪ support q.weight ⊆ range fun n => β (initialPlaces σ n) := by
    intro z hz
    obtain ⟨B, rfl⟩ := hC hz
    refine ⟨B.card, congrArg β (eq_initialPlaces fun i j hij hj' => ?_).symm⟩
    by_contra hi
    refine not_lt.2 (hσ i j hij) ?_
    have hB : B ∈ 𝒞 := by simpa [𝒞] using hz
    refine Finset.card_lt_card ⟨fun B' hB' => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hB' ⊢
      refine ⟨hB'.1, ?_⟩
      have hmem : β B' ∈ support p.weight ∪ support q.weight := by simpa [𝒞] using hB'.1
      have hcmp : B ⊆ B' ∨ B' ⊆ B := by
        rw [← hβ.le_iff, ← hβ.le_iff]
        rcases eq_or_ne (β B) (β B') with e | e
        · exact .inl e.le
        · exact hj hz hmem e
      rcases hcmp with h | h
      · exact h hj'
      · exact absurd (h hB'.2) hi
    · exact hi (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hB, hj'⟩))).2
  have hra : r a = 0 := by rw [← hβ.map_empty, hβ.rank, Finset.card_empty]
  have hrb : r b = N := by rw [← hβ.map_univ, hβ.rank, Finset.card_univ, Fintype.card_fin]
  have key : ∀ o : OrthoschemeCone N r a b,
      support o.weight ⊆ support p.weight ∪ support q.weight →
        hβ.point (WithLp.toLp 2 fun m => vec o (σ.symm m)) = o := fun o ho => by
    set x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun m => vec o (σ.symm m)
    have hx : Antitone fun i => x (σ i) := by simpa [x] using antitone_vec o hrb hra
    refine eq_of_dist_eq_zero hr hN ?_
    rw [dist_eq_of_joined ((hβ.isChain σ).mono
      (union_subset (hβ.support_point_subset hx) (ho.trans hpre))), norm_eq_zero, sub_eq_zero]
    ext i
    rw [hβ.vec_point_apply, eq_of_antitone hx]
    simp [x]
  refine ⟨_, _, key p subset_union_left, key q subset_union_right, ?_⟩
  rw [dist_eq_of_joined hj, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Equiv.sum_comp σ.symm
    (fun i => ‖(vec p - vec q) i‖ ^ 2)]
  simp

omit [Fintype P] in
/-- The number of coordinates above `s` is the rank of the image of the superlevel set. -/
theorem IsApartment.card_superlevel (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    (Finset.univ.filter fun i => s < x (decreasingOrder x i)).card =
      r (β (superlevel x s)) := by
  rw [hβ.rank, superlevel, ← Finset.card_map (decreasingOrder x).toEmbedding]
  congr 1
  ext m
  simp [Finset.mem_map_equiv]

open Classical in
omit [Fintype P] in
/-- The image of a superlevel set is the bottom, the top, or carries weight. -/
theorem IsApartment.superlevel_mem_support (x : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    β (superlevel x s) = a ∨ β (superlevel x s) = b ∨
      (hβ.point x).weight (β (superlevel x s)) ≠ 0 := by
  set σ := decreasingOrder x
  have hσ := antitone_decreasingOrder x
  set n := (superlevel x s).card
  have hn : superlevel x s = initialPlaces σ n := superlevel_eq_initialPlaces hσ s
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · left
    rw [hn, h0, initialPlaces_zero, hβ.map_empty]
  rcases lt_or_ge n N with hnN | hnN
  swap
  · refine .inr (.inl ?_)
    rw [show superlevel x s = Finset.univ from (Finset.card_eq_iff_eq_univ _).1
      (le_antisymm (Finset.card_le_univ _) (by simpa using hnN)), hβ.map_univ]
  refine .inr (.inr ?_)
  have e : (hβ.point x).weight (β (superlevel x s)) = sortedCoord x (n - 1) - sortedCoord x n := by
    refine (Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin N) (fun j _ hj => if_neg fun h => hj ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · have := congrArg r h
      rw [hβ.rank, hβ.rank, card_initialPlaces _ (Nat.succ_le_of_lt j.2)] at this
      exact Fin.ext (show (j : ℕ) = n - 1 by omega)
    · show (if β (initialPlaces σ (n - 1 + 1)) = _ then _ else _) = _
      rw [Nat.sub_add_cancel hpos, ← hn, if_pos rfl]
  have hin : σ ⟨n - 1, by omega⟩ ∈ superlevel x s := by
    rw [hn]
    simp [initialPlaces]
    omega
  have hout : σ ⟨n, hnN⟩ ∉ superlevel x s := by
    rw [hn]
    simp [initialPlaces]
  simp only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hin hout
  rw [e, sub_ne_zero]
  simp only [sortedCoord, show n - 1 < N by omega, hnN, dite_true]
  exact (hout.trans_lt hin).ne'

variable {β' : Finset (Fin N) → P} (hβ' : IsApartment r a b β')
include hβ'

/-- A point determines the images of its superlevel sets, whatever the apartment. -/
theorem IsApartment.level_eq_of_point_eq (hr : StrictMono r) {x y : EuclideanSpace ℝ (Fin N)}
    (h : hβ.point x = hβ'.point y) (s : ℝ) : β (superlevel x s) = β' (superlevel y s) := by
  have hrank : r (β (superlevel x s)) = r (β' (superlevel y s)) := by
    rw [← hβ.card_superlevel, ← hβ'.card_superlevel]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [← hβ.vec_point_apply, ← hβ'.vec_point_apply, h]
  have hx := hβ.superlevel_mem_support x s
  have hy := hβ'.superlevel_mem_support y s
  rw [← h] at hy
  set z := β (superlevel x s)
  set z' := β' (superlevel y s)
  have key : ∀ u v : P, r u = r v → a ≤ u → u ≤ b → a ≤ v → v ≤ b →
      (u = a ∨ u = b) → u = v := fun u v e hau hub hav hvb hu => by
    rcases hu with rfl | rfl
    · exact eq_of_le_of_not_lt hav fun hlt => (hr hlt).ne e
    · exact (eq_of_le_of_not_lt hvb fun hlt => (hr hlt).ne e.symm).symm
  have hbd : ∀ {γ : Finset (Fin N) → P}, IsApartment r a b γ → ∀ B, a ≤ γ B ∧ γ B ≤ b :=
    fun {γ} hγ B => ⟨hγ.map_empty ▸ (hγ.le_iff _ _).2 (Finset.empty_subset _),
      hγ.map_univ ▸ (hγ.le_iff _ _).2 (Finset.subset_univ _)⟩
  obtain ⟨hz₁, hz₂⟩ := hbd hβ (superlevel x s)
  obtain ⟨hz₁', hz₂'⟩ := hbd hβ' (superlevel y s)
  rcases hx with hx | hx | hx
  · exact key z z' hrank hz₁ hz₂ hz₁' hz₂' (.inl hx)
  · exact key z z' hrank hz₁ hz₂ hz₁' hz₂' (.inr hx)
  rcases hy with hy | hy | hy
  · exact (key z' z hrank.symm hz₁' hz₂' hz₁ hz₂ (.inl hy)).symm
  · exact (key z' z hrank.symm hz₁' hz₂' hz₁ hz₂ (.inr hy)).symm
  by_contra hne
  rcases (hβ.point x).chain hx hy hne with hle | hle
  · exact (hr (lt_of_le_of_ne hle hne)).ne hrank
  · exact (hr (lt_of_le_of_ne hle (Ne.symm hne))).ne hrank.symm

/-- Points with the same images of superlevel sets are equal, whatever the apartments. -/
theorem IsApartment.point_eq_of_level_eq (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    {x y : EuclideanSpace ℝ (Fin N)} (h : ∀ s, β (superlevel x s) = β' (superlevel y s)) :
    hβ.point x = hβ'.point y := by
  have hcount : ∀ s, (Finset.univ.filter fun i => s < x (decreasingOrder x i)).card =
      (Finset.univ.filter fun i => s < y (decreasingOrder y i)).card := fun s => by
    rw [hβ.card_superlevel, hβ'.card_superlevel, h s]
  have key : ∀ {f g : Fin N → ℝ}, Antitone f → Antitone g →
      (∀ s, (Finset.univ.filter fun i => s < f i).card =
        (Finset.univ.filter fun i => s < g i).card) → ∀ i, g i ≤ f i :=
    fun {f g} hf hg hfg i => by
      by_contra hlt
      have h₁ : Finset.Iic i ⊆ Finset.univ.filter fun l => f i < g l := fun l hl =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 hlt).trans_le (hg (Finset.mem_Iic.1 hl))⟩
      have h₂ : (Finset.univ.filter fun l => f i < f l) ⊆ Finset.Iio i := fun l hl =>
        Finset.mem_Iio.2 <| lt_of_not_ge fun hil =>
          not_le.2 (Finset.mem_filter.1 hl).2 (hf hil)
      have e₁ := Finset.card_le_card h₁
      have e₂ := Finset.card_le_card h₂
      rw [Fin.card_Iic] at e₁
      rw [Fin.card_Iio, hfg] at e₂
      omega
  refine eq_of_dist_eq_zero hr hN ?_
  have hj : Joined (hβ.point x) (hβ'.point y) :=
    (hβ.isChain (decreasingOrder x)).mono <| union_subset
      (hβ.support_point_subset (antitone_decreasingOrder x)) fun z hz => by
      rcases hβ'.eq_top_or_exists_superlevel hz with rfl | ⟨s, rfl⟩
      · exact ⟨N, by simp [initialPlaces_self, hβ.map_univ]⟩
      · exact ⟨_, ((h s).symm.trans
          (congrArg β (superlevel_eq_initialPlaces (antitone_decreasingOrder x) s))).symm⟩
  rw [dist_eq_of_joined hj, norm_eq_zero, sub_eq_zero]
  ext i
  rw [hβ.vec_point_apply, hβ'.vec_point_apply]
  exact le_antisymm
    (key (antitone_decreasingOrder y) (antitone_decreasingOrder x) (fun s => (hcount s).symm) i)
    (key (antitone_decreasingOrder x) (antitone_decreasingOrder y) hcount i)

omit hβ hβ'

/-- The sum of the weights of a point times the values of `c`. -/
noncomputable def height (c : P → ℝ) (p : OrthoschemeCone N r a b) : ℝ :=
  ∑ z, p.weight z * c z

open Classical in
/-- In an apartment where `c` counts the places in `A` the height is the sum of the coordinates
in `A`. -/
theorem IsApartment.height_point (hβ : IsApartment r a b β) {c : P → ℝ} {A : Finset (Fin N)}
    (hc : ∀ B, c (β B) = (A ∩ B).card) (x : EuclideanSpace ℝ (Fin N)) :
    height c (hβ.point x) = ∑ m ∈ A, x m := by
  set σ := decreasingOrder x
  have h1 : ∀ j : ℕ, ((A ∩ initialPlaces σ (j + 1)).card : ℝ) =
      ∑ m ∈ A, if (σ.symm m : ℕ) ≤ j then 1 else 0 := fun j => by
    rw [Finset.sum_boole, initialPlaces, Finset.inter_filter, Finset.inter_univ]
    simp only [Nat.lt_succ_iff]
  calc height c (hβ.point x)
      = ∑ j : Fin N, (sortedCoord x j - sortedCoord x (j + 1)) *
          c (β (initialPlaces σ (j + 1))) := by
        simp only [height, IsApartment.point, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        simp [σ]
    _ = ∑ m ∈ A, x m := by
        simp only [hc, h1, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sum_sortedCoord_sub x (σ.symm m).2.le, sortedCoord, dif_pos (σ.symm m).2]
        simp [σ]

end Geometry.OrthoschemeCone
