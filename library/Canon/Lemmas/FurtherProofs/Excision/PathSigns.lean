/-
Signs of loops are determined by the open sets in which they are trivial.
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Signs of paths

Let signs of the paths in an open subset of a topological space multiply along each path.  If the
signs of all loops in small open sets are `1`, then the signs of loops are determined by the open
sets in which the signs of all loops are `1`.

## Main definitions

* `FarTopology.Excision.IsMultiplicative`: signs of paths which multiply.

## Main results

* `FarTopology.Excision.IsMultiplicative.exists_eq_mul`: signs of paths as changes of a function.
* `FarTopology.Excision.IsMultiplicative.eq_of_forall`: **signs of loops** which are trivial in the
  same open sets are equal.
-/

open Set Filter Topology
open scoped unitInterval

namespace FarTopology.Excision

/-- **Closed walks in a graph.**  If the signs `a` and `b` of the edges are changes of a function of
the vertices over the same sets of vertices, then they have the same products along closed walks. -/
private theorem prod_range_eq_of_forall {V : Type*} {r : V → V → Prop} {a b : V → V → ℤˣ}
    (hr : ∀ i j, r i j → r j i) (ha : ∀ i j, r i j → a i j = a j i) (ha' : ∀ i, a i i = 1)
    (hb : ∀ i j, r i j → b i j = b j i) (hb' : ∀ i, b i i = 1)
    (h : ∀ J : Set V, (∃ e : V → ℤˣ, ∀ i ∈ J, ∀ j ∈ J, r i j → a i j = e i * e j) ↔
      ∃ e : V → ℤˣ, ∀ i ∈ J, ∀ j ∈ J, r i j → b i j = e i * e j) (k : ℕ) {x : ℕ → V}
    (hx : ∀ i < k, r (x i) (x (i + 1))) (hk : r (x k) (x 0)) :
    a (x k) (x 0) * ∏ i ∈ Finset.range k, a (x i) (x (i + 1)) =
      b (x k) (x 0) * ∏ i ∈ Finset.range k, b (x i) (x (i + 1)) := by
  induction k using Nat.strong_induction_on generalizing x with | _ k ih => ?_
  by_cases hc : ∃ i j, i + 2 ≤ j ∧ j ≤ k ∧ (i = 0 → j < k) ∧ r (x i) (x j)
  · -- a chord divides the walk
    obtain ⟨i, j, hij, hjk, hik, hrij⟩ := hc
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    let z (p : ℕ) : V := if p ≤ i then x p else x (p + l - 1)
    have hz {p : ℕ} : z (i + 1 + p) = x (i + l + p) := by
      rw [show z _ = _ from if_neg (by omega)]
      congr 1
      omega
    have hz' {p : ℕ} (hp : p ≤ i) : z p = x p := if_pos hp
    have key (c : V → V → ℤˣ) (hc : ∀ i j, r i j → c i j = c j i) :
        c (x (i + l + m)) (x 0) * ∏ p ∈ Finset.range (i + l + m), c (x p) (x (p + 1)) =
          (c (x (i + l)) (x (i + 0)) * ∏ p ∈ Finset.range l, c (x (i + p)) (x (i + (p + 1)))) *
            (c (z (i + 1 + m)) (z 0) * ∏ p ∈ Finset.range (i + 1 + m), c (z p) (z (p + 1))) := by
      have h1 : ∏ p ∈ Finset.range i, c (z p) (z (p + 1)) =
          ∏ p ∈ Finset.range i, c (x p) (x (p + 1)) :=
        Finset.prod_congr rfl fun p hp => by
          rw [hz' (Finset.mem_range.1 hp).le, hz' (Finset.mem_range.1 hp)]
      have h2 (p) : c (z (i + 1 + p)) (z (i + 1 + p + 1)) =
          c (x (i + l + p)) (x (i + l + p + 1)) := by
        rw [add_assoc (i + 1), hz, hz]
        rfl
      have h3 : c (x (i + l)) (x i) * c (x i) (x (i + l)) = 1 := by
        rw [hc _ _ hrij, Int.units_mul_self]
      have h4 : z (i + 1) = x (i + l) := hz (p := 0)
      rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add _ (i + 1),
        Finset.prod_range_succ _ i, h1, hz' le_rfl, hz' (Nat.zero_le _), hz, h4]
      simp only [h2, add_zero, ← add_assoc]
      rw [← one_mul (c (x (i + l + m)) (x 0) * _), ← h3]
      ac_rfl
    rw [key a ha, key b hb, ih l (by omega) (x := fun p => x (i + p)) (fun p hp => hx _ (by omega))
      (hr _ _ hrij), ih (i + 1 + m) (by omega) (x := z) (fun p hp => ?_) ?_]
    · rw [hz, hz' (Nat.zero_le _)]
      exact hk
    · rcases lt_trichotomy p i with h1 | rfl | h1
      · rw [hz' h1.le, hz' h1]
        exact hx _ (by omega)
      · rw [hz' le_rfl, ← add_zero (p + 1), hz]
        exact hrij
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt h1
        rw [add_right_comm, hz, add_assoc (i + 1), hz]
        exact hx _ (by omega)
  · push Not at hc
    have key (c : V → V → ℤˣ) (hc₁ : ∀ i j, r i j → c i j = c j i) (hc₂ : ∀ i, c i i = 1) :
        (∃ e : V → ℤˣ, ∀ i ∈ x '' Iic k, ∀ j ∈ x '' Iic k, r i j → c i j = e i * e j) ↔
          c (x k) (x 0) * ∏ p ∈ Finset.range k, c (x p) (x (p + 1)) = 1 := by
      let P (i : ℕ) : ℤˣ := ∏ p ∈ Finset.range i, c (x p) (x (p + 1))
      have hP (i) : P (i + 1) = P i * c (x i) (x (i + 1)) := Finset.prod_range_succ _ _
      refine ⟨fun ⟨e, he⟩ => ?_, fun h1 => ?_⟩
      · have h2 : ∀ i ≤ k, P i = e (x 0) * e (x i) := fun i hi => by
          induction i with
          | zero => simp [P]
          | succ i ih =>
            rw [hP, ih (by omega), he _ ⟨i, by simp; omega, rfl⟩ _ ⟨i + 1, hi, rfl⟩
              (hx i (by omega)), ← mul_assoc, mul_assoc (e (x 0)), Int.units_mul_self, mul_one]
        have h3 := h2 k le_rfl
        refine (congrArg _ h3).trans ?_
        rw [he _ ⟨k, le_refl k, rfl⟩ _ ⟨0, Nat.zero_le k, rfl⟩ hk, mul_mul_mul_comm,
          mul_comm (e (x k)), Int.units_mul_self]
      · have h2 {i j} (hij : i ≤ j) (hj : j ≤ k) (hr : r (x i) (x j)) :
            c (x i) (x j) = P i * P j := by
          obtain rfl | hij := hij.eq_or_lt
          · rw [hc₂, Int.units_mul_self]
          obtain rfl | hij := hij.nat_succ_le.eq_or_lt
          · rw [hP, ← mul_assoc, Int.units_mul_self, one_mul]
          · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = k := by
              by_contra h2
              exact hc i j hij hj (fun h => by omega) hr
            rw [hc₁ _ _ hr, show P 0 = 1 from rfl, one_mul]
            exact (Int.units_inv_eq_self _).symm.trans (inv_eq_of_mul_eq_one_right h1)
        have h3 {i j} (hi : i ≤ k) (hj : j ≤ k) (hij : r (x i) (x j)) :
            c (x i) (x j) = P i * P j := by
          rcases le_total i j with h | h
          · exact h2 h hj hij
          · rw [hc₁ _ _ hij, mul_comm, h2 h hi (hr _ _ hij)]
        choose! n hn hxn using fun v (hv : v ∈ x '' Iic k) => hv
        refine ⟨fun v => P (n v), fun v hv w hw hvw => ?_⟩
        have h4 := h3 (hn v hv) (hn w hw)
        rw [hxn v hv, hxn w hw] at h4
        exact h4 hvw
    have h1 := ((key a ha ha').symm.trans (h _)).trans (key b hb hb')
    rcases Int.units_eq_one_or (a (x k) (x 0) * ∏ p ∈ Finset.range k, a (x p) (x (p + 1)))
      with h2 | h2
    · rw [h2, h1.1 h2]
    · refine h2.trans ((Int.units_eq_one_or _).resolve_left fun h3 => ?_).symm
      simp [h1.2 h3] at h2

variable {X : Type*} [TopologicalSpace X] {R N : Set X} {F G : ∀ ⦃x y : X⦄, Path x y → ℤˣ}

/-- The signs `F` of paths multiply along each path in `R`. -/
def IsMultiplicative (F : ∀ ⦃x y : X⦄, Path x y → ℤˣ) (R : Set X) : Prop :=
  ∀ ⦃x y : X⦄ (γ : Path x y), range γ ⊆ R → ∀ a b c,
    F (γ.subpath a b) * F (γ.subpath b c) = F (γ.subpath a c)

private theorem apply_congr (F : ∀ ⦃x y : X⦄, Path x y → ℤˣ) {x y x' y' : X} {γ : Path x y}
    {γ' : Path x' y'} (h : ∀ t, γ t = γ' t) : F γ = F γ' := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  exact congrArg (@F x y) (Path.ext (funext h))

namespace IsMultiplicative

variable (hF : IsMultiplicative F R) {x y z : X} {γ : Path x y}
include hF

private theorem subpath_self (hγ : range γ ⊆ R) (a) : F (γ.subpath a a) = 1 :=
  mul_eq_left.1 (hF γ hγ a a a)

omit hF in
variable (F γ) in
private theorem subpath_zero_one : F (γ.subpath 0 1) = F γ :=
  apply_congr F fun t => by rw [γ.subpath_zero_one]; rfl

private theorem symm (hγ : range γ ⊆ R) : F γ.symm = F γ := by
  have h1 := hF γ hγ 0 1 0
  rw [subpath_self hF hγ, subpath_zero_one F γ,
    apply_congr F (γ := γ.subpath 1 0) (γ' := γ.symm) (by simp [← γ.symm_subpath 0 1])] at h1
  exact (inv_eq_of_mul_eq_one_right h1).symm.trans (Int.units_inv_eq_self _)

private theorem trans (hγ : range γ ⊆ R) {δ : Path y z} (hδ : range δ ⊆ R) :
    F (γ.trans δ) = F γ * F δ := by
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 := hF (γ.trans δ) (by rw [Path.trans_range]; exact union_subset hγ hδ) 0 h 1
  have h2 (t : I) : (γ.trans δ).subpath 0 h t = γ t := by
    have h3 : (Icc.convexComb 0 h t : ℝ) = t / 2 := by
      rw [Icc.coe_convexComb]
      show (1 - t : ℝ) * 0 + t * (1 / 2) = _
      ring
    show (γ.trans δ) (Icc.convexComb 0 h t) = _
    rw [← Path.extend_extends', h3, Path.extend_trans_of_le_half _ _ (by linarith [t.2.2]),
      mul_div_cancel₀ _ two_ne_zero, Path.extend_extends']
  have h3 (t : I) : (γ.trans δ).subpath h 1 t = δ t := by
    have h3 : (Icc.convexComb h 1 t : ℝ) = (t + 1) / 2 := by
      rw [Icc.coe_convexComb]
      show (1 - t : ℝ) * (1 / 2) + t * 1 = _
      ring
    show (γ.trans δ) (Icc.convexComb h 1 t) = _
    rw [← Path.extend_extends', h3, Path.extend_trans_of_half_le _ _ (by linarith [t.2.1]),
      mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, Path.extend_extends']
  rwa [apply_congr F h2, apply_congr F h3, subpath_zero_one F, eq_comm] at h1

/-- **Signs of paths as changes of a function**, if those of loops are `1`. -/
theorem exists_eq_mul (hN : N ⊆ R) (h : ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → F γ = 1) :
    ∃ e : X → ℤˣ, ∀ ⦃x y⦄ (γ : Path x y), range γ ⊆ N → F γ = e x * e y := by
  classical
  let r (x : X) : X := Classical.epsilon (h := ⟨x⟩) fun z => JoinedIn N x z
  let f (x z : X) : ℤˣ := if h : JoinedIn N x z then F h.somePath else 1
  have hf {x z : X} (γ : Path x z) (hγ : range γ ⊆ N) : F γ = f x z := by
    have h1 : JoinedIn N x z := ⟨γ, range_subset_iff.1 hγ⟩
    have h2 : range h1.somePath ⊆ N := range_subset_iff.2 h1.somePath_mem
    have h3 := h (γ.trans h1.somePath.symm) (by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset hγ h2)
    rw [hF.trans (hγ.trans hN) (by rw [Path.symm_range]; exact h2.trans hN),
      hF.symm (h2.trans hN)] at h3
    rw [← inv_eq_of_mul_eq_one_left h3, Int.units_inv_eq_self]
    simp [f, h1]
  refine ⟨fun x => f x (r x), fun x y γ hγ => ?_⟩
  have h1 : JoinedIn N x y := ⟨γ, range_subset_iff.1 hγ⟩
  have h2 : r x = r y := congrArg (fun s : Set X => Classical.epsilon (h := ⟨x⟩) (· ∈ s))
    (Set.ext fun z => ⟨h1.symm.trans, h1.trans⟩)
  have hy : y ∈ N := h1.target_mem
  have h3 : JoinedIn N y (r y) :=
    Classical.epsilon_spec (p := fun z => JoinedIn N y z) ⟨y, .refl hy⟩
  have h4 : range h3.somePath ⊆ N := range_subset_iff.2 h3.somePath_mem
  have h5 := hf (γ.trans h3.somePath) (by rw [Path.trans_range]; exact union_subset hγ h4)
  rw [hF.trans (hγ.trans hN) (h4.trans hN), hf _ h4, ← h2] at h5
  show F γ = f x (r x) * f y (r y)
  rw [← h5, h2, mul_assoc, Int.units_mul_self, mul_one]

/-- Signs which are changes of a function near each point. -/
private theorem eq_mul_of_forall {e : X → ℤˣ} (hN : N ⊆ R) (h : ∀ x ∈ N, ∃ O ∈ 𝓝 x,
    ∀ ⦃x y⦄ (γ : Path x y), range γ ⊆ O → F γ = e x * e y) (hγ : range γ ⊆ N) :
    F γ = e x * e y := by
  have h1 : IsLocallyConstant fun t => F (γ.subpath 0 t) * e (γ t) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => ?_
    obtain ⟨O, hO, h2⟩ := h (γ t) (hγ (mem_range_self t))
    filter_upwards [(tendsto_const_nhds.uIcc tendsto_id).eventually
      (eventually_smallSets_subset.2 (γ.continuous.continuousAt hO))] with t' h3
    have h4 := h2 (γ.subpath t t') (by rw [γ.range_subpath]; exact image_subset_iff.2 h3)
    rw [← hF γ (hγ.trans hN) 0 t t', h4, mul_assoc, mul_assoc, Int.units_mul_self, mul_one]
  have h2 := h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : I)) (mem_univ 1)
  rw [hF.subpath_self (hγ.trans hN), subpath_zero_one F, γ.source, γ.target, one_mul] at h2
  rw [h2, mul_assoc, Int.units_mul_self, mul_one]

end IsMultiplicative

/-- **Neighbourhoods along a path** whose unions are small if they meet. -/
private theorem exists_cover [T2Space X] [LocallyPathConnectedSpace X] {x y : X} (γ : Path x y)
    {P : Set X → Prop} (hP : ∀ ⦃A B⦄, A ⊆ B → P B → P A) (h : ∀ t, ∃ O ∈ 𝓝 (γ t), P O) :
    ∃ (t : ℕ → I) (U : ℕ → Set X) (n : ℕ), t 0 = 0 ∧ t n = 1 ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i) ∧ range (γ.subpath (t i) (t (i + 1))) ⊆ U i) ∧
        ∀ i j, (U i ∩ U j).Nonempty → P (U i ∪ U j) := by
  let c (p : {p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧
      ((p.1 ∩ p.2).Nonempty → P (p.1 ∪ p.2))}) : Set (I × I) := (γ ⁻¹' p.1.1) ×ˢ (γ ⁻¹' p.1.2)
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (c := c)
      (fun p => (p.2.1.preimage γ.continuous).prod (p.2.2.1.preimage γ.continuous)) fun q _ => by
      rw [mem_iUnion]
      by_cases hq : γ q.1 = γ q.2
      · obtain ⟨O, hO, hPO⟩ := h q.1
        obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1 hO
        exact ⟨⟨(V, V), hVo, hVo, fun _ => hP (union_subset hV hV) hPO⟩, hqV,
          mem_preimage.2 (hq ▸ hqV)⟩
      · obtain ⟨A, B, hA, hB, hqA, hqB, hd⟩ := t2_separation hq
        exact ⟨⟨(A, B), hA, hB, fun h => (h.ne_empty hd.inter_eq).elim⟩, hqA, hqB⟩
  choose p hp using ht
  let O (i : ℕ) : Set X := ⋂ j ∈ Finset.range (n + 1), (p i j).1.1 ∩ (p j i).1.2
  let U (i : ℕ) : Set X := pathComponentIn (O (min i n)) (γ (t (min i n)))
  have hO (i) : IsOpen (O i) := isOpen_biInter_finset fun j _ => (p i j).2.1.inter (p j i).2.2.1
  have hI (i) : γ '' Icc (t i) (t (i + 1)) ⊆ O i := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_iInter₂.2 fun j _ => ⟨(hp i j (mk_mem_prod hs (left_mem_Icc.2 (htm j.le_succ)))).1,
      (hp j i (mk_mem_prod (left_mem_Icc.2 (htm j.le_succ)) hs)).2⟩
  have ht' (i) : γ (t i) ∈ γ '' Icc (t i) (t (i + 1)) :=
    mem_image_of_mem γ (left_mem_Icc.2 (htm i.le_succ))
  refine ⟨t, U, n, ht0, hn n le_rfl, fun i => ⟨(hO _).pathComponentIn _,
    isPathConnected_pathComponentIn (hI _ (ht' _)), ?_⟩, fun i j hij => ?_⟩
  · have h1 : Icc (t i) (t (i + 1)) = Icc (t (min i n)) (t (min i n + 1)) := by
      rcases le_total i n with hi | hi
      · rw [min_eq_left hi]
      · rw [min_eq_right hi, hn i hi, hn (i + 1) (by omega), hn n le_rfl, hn (n + 1) (by omega)]
    rw [γ.range_subpath_of_le _ _ (htm i.le_succ), h1]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨γ.subpath _ s, fun u => hI _ (image_mono (Icc_subset_Icc_right hs.2) ?_)⟩
    rw [← γ.range_subpath_of_le _ _ hs.1]
    exact mem_range_self u
  · have h1 {i j} : O (min i n) ⊆ (p (min i n) (min j n)).1.1 ∩ (p (min j n) (min i n)).1.2 :=
      biInter_subset_of_mem (by simp)
    have h2 {i} : U i ⊆ O (min i n) := pathComponentIn_subset
    have h3 : U i ⊆ (p (min i n) (min j n)).1.1 := fun z hz => (h1 (h2 hz)).1
    have h4 : U j ⊆ (p (min i n) (min j n)).1.2 := fun z hz => (h1 (h2 hz)).2
    exact hP (union_subset_union h3 h4) ((p _ _).2.2.2 (hij.mono (inter_subset_inter h3 h4)))

/-- Signs of paths as labels of a graph. -/
private theorem IsMultiplicative.exists_labels (hF : IsMultiplicative F R) {U : ℕ → Set X}
    (hU : ∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) (hUR : ∀ i, U i ⊆ R) {p : ℕ → X}
    (hp : ∀ i, p i ∈ U i) (hFU : ∀ i j, (U i ∩ U j).Nonempty →
      ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ U i ∪ U j → F γ = 1) :
    ∃ a : ℕ → ℕ → ℤˣ, (∀ i j, (U i ∩ U j).Nonempty → a i j = a j i) ∧ (∀ i, a i i = 1) ∧
      (∀ i j, (U i ∩ U j).Nonempty → ∀ q : Path (p i) (p j), range q ⊆ U i ∪ U j → F q = a i j) ∧
        ∀ J : Set ℕ, (∃ e : ℕ → ℤˣ, ∀ i ∈ J, ∀ j ∈ J, (U i ∩ U j).Nonempty → a i j = e i * e j) ↔
          ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ ⋃ i ∈ J, U i → F γ = 1 := by
  have hUU (i j) : U i ∪ U j ⊆ R := union_subset (hUR i) (hUR j)
  have h1 (i j) : ∃ e : ℤˣ, (U i ∩ U j).Nonempty → ∀ q : Path (p i) (p j), range q ⊆ U i ∪ U j →
      F q = e := by
    by_cases hij : (U i ∩ U j).Nonempty
    · obtain ⟨e, he⟩ := hF.exists_eq_mul (hUU i j) (hFU i j hij)
      exact ⟨_, fun _ q hq => he q hq⟩
    · exact ⟨1, fun h => (hij h).elim⟩
  choose a ha using h1
  have hq (i j) (hij : (U i ∩ U j).Nonempty) : ∃ q : Path (p i) (p j), range q ⊆ U i ∪ U j := by
    have h2 := ((hU i).2.union (hU j).2 hij).joinedIn _ (.inl (hp i)) _ (.inr (hp j))
    exact ⟨h2.somePath, range_subset_iff.2 h2.somePath_mem⟩
  have hn (i) : (U i ∩ U i).Nonempty := ⟨_, hp i, hp i⟩
  have ha' (i) : a i i = 1 := by
    rw [← ha i i (hn i) (.refl _) (by simp [hp i])]
    exact hFU i i (hn i) (.refl _) (by simp [hp i])
  refine ⟨a, fun i j hij => ?_, ha', ha, fun J => ⟨fun ⟨e, he⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨q, hq⟩ := hq i j hij
    rw [← ha i j hij q hq, ← ha j i (inter_comm _ _ ▸ hij) q.symm
      (by rwa [Path.symm_range, union_comm]), hF.symm (hq.trans (hUU i j))]
  · choose f hf using fun i => hF.exists_eq_mul (hUR i) fun x γ hγ =>
      hFU i i (hn i) γ (hγ.trans subset_union_left)
    let g (i : ℕ) (m : X) : ℤˣ := e i * (f i (p i) * f i m)
    have hg {i j} (hi : i ∈ J) (hj : j ∈ J) {m} (hmi : m ∈ U i) (hmj : m ∈ U j) :
        g i m = g j m := by
      have h2 := (hU i).2.joinedIn _ (hp i) _ hmi
      have h3 := (hU j).2.joinedIn _ (hp j) _ hmj
      have h4 : range h2.somePath ⊆ U i := range_subset_iff.2 h2.somePath_mem
      have h5 : range h3.somePath ⊆ U j := range_subset_iff.2 h3.somePath_mem
      have h6 := ha i j ⟨m, hmi, hmj⟩ (h2.somePath.trans h3.somePath.symm) (by
        rw [Path.trans_range, Path.symm_range]
        exact union_subset_union h4 h5)
      rw [hF.trans (h4.trans (hUR i)) (by rw [Path.symm_range]; exact h5.trans (hUR j)),
        hF.symm (h5.trans (hUR j)), hf i _ h4, hf j _ h5, he i hi j hj ⟨m, hmi, hmj⟩] at h6
      have h7 : ∀ a b c d : ℤˣ, a * b = c * d → c * a = d * b := by decide
      exact h7 _ _ _ _ h6
    choose! k hk hmk using fun m (hm : m ∈ ⋃ i ∈ J, U i) => mem_iUnion₂.1 hm
    intro x γ hγ
    refine (hF.eq_mul_of_forall (e := fun m => g (k m) m) (iUnion₂_subset fun i _ => hUR i)
      (fun m hm => ⟨U (k m), (hU _).1.mem_nhds (hmk m hm), fun y z δ hδ => ?_⟩) hγ).trans
        (Int.units_mul_self _)
    have hy : y ∈ U (k m) := by simpa using hδ (mem_range_self 0)
    have hz : z ∈ U (k m) := by simpa using hδ (mem_range_self 1)
    have h2 {y} (hy : y ∈ U (k m)) : g (k y) y = g (k m) y := by
      have h3 : y ∈ ⋃ i ∈ J, U i := mem_biUnion (hk m hm) hy
      exact hg (hk y h3) (hk m hm) (hmk y h3) hy
    have h3 : ∀ a b c d : ℤˣ, c * d = a * (b * c) * (a * (b * d)) := by decide
    rw [h2 hy, h2 hz, hf _ _ hδ]
    exact h3 _ _ _ _
  · obtain ⟨e, he⟩ := hF.exists_eq_mul (iUnion₂_subset fun i _ => hUR i) h
    refine ⟨fun i => e (p i), fun i hi j hj hij => ?_⟩
    obtain ⟨q, hq⟩ := hq i j hij
    rw [← ha i j hij q hq, he q (hq.trans (union_subset (subset_biUnion_of_mem hi)
      (subset_biUnion_of_mem hj)))]

/-- **Signs of loops are determined by where they are trivial.** -/
theorem IsMultiplicative.eq_of_forall [T2Space X] [LocallyPathConnectedSpace X]
    (hF : IsMultiplicative F R) (hG : IsMultiplicative G R) (hR : IsOpen R)
    (hF' : ∀ x ∈ R, ∃ O ∈ 𝓝 x, ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ O → F γ = 1)
    (h : ∀ N ⊆ R, IsOpen N → ((∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → F γ = 1) ↔
      ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → G γ = 1)) {x : X} {γ : Path x x} (hγ : range γ ⊆ R) :
    F γ = G γ := by
  obtain ⟨t, U, n, ht0, htn, hU, hFU⟩ := exists_cover γ
    (P := fun N => N ⊆ R ∧ ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → F γ = 1)
    (fun A B h hB => ⟨h.trans hB.1, fun x γ hγ => hB.2 γ (hγ.trans h)⟩) fun t => by
      obtain ⟨O, hO, h1⟩ := hF' (γ t) (hγ (mem_range_self t))
      exact ⟨O ∩ R, inter_mem hO (hR.mem_nhds (hγ (mem_range_self t))), inter_subset_right,
        fun x γ hγ => h1 γ (hγ.trans inter_subset_left)⟩
  have hp (i) : γ (t i) ∈ U i := (hU i).2.2 (by
    rw [γ.range_subpath]
    exact mem_image_of_mem γ left_mem_uIcc)
  have hp' (i) : γ (t (i + 1)) ∈ U i := (hU i).2.2 (by
    rw [γ.range_subpath]
    exact mem_image_of_mem γ right_mem_uIcc)
  have hUR (i) : U i ⊆ R := subset_union_left.trans (hFU i i ⟨_, hp i, hp i⟩).1
  obtain ⟨a, ha, ha', haF, haJ⟩ := hF.exists_labels (fun i => ⟨(hU i).1, (hU i).2.1⟩) hUR hp
    fun i j hij => (hFU i j hij).2
  obtain ⟨b, hb, hb', hbG, hbJ⟩ := hG.exists_labels (fun i => ⟨(hU i).1, (hU i).2.1⟩) hUR hp
    fun i j hij => (h _ (hFU i j hij).1 ((hU i).1.union (hU j).1)).1 (hFU i j hij).2
  have h1 := prod_range_eq_of_forall (r := fun i j => (U i ∩ U j).Nonempty)
    (fun i j hij => inter_comm _ _ ▸ hij) ha ha' hb hb' (fun J => (haJ J).trans ((h _
      (iUnion₂_subset fun i _ => hUR i) (isOpen_biUnion fun i _ => (hU i).1)).trans (hbJ J).symm)) n
    (x := id) (fun i _ => ⟨_, hp' i, hp (i + 1)⟩) ⟨γ (t n), hp n, by
      have h2 := hp 0
      rwa [ht0, γ.source, ← γ.target, ← htn] at h2⟩
  have key {H : ∀ ⦃x y : X⦄, Path x y → ℤˣ} (hH : IsMultiplicative H R) {c : ℕ → ℕ → ℤˣ}
      (hc : ∀ i j, (U i ∩ U j).Nonempty → ∀ q : Path (γ (t i)) (γ (t j)), range q ⊆ U i ∪ U j →
        H q = c i j) : H γ = c n 0 * ∏ i ∈ Finset.range n, c i (i + 1) := by
    have h2 (m) : H (γ.subpath (t 0) (t m)) = ∏ i ∈ Finset.range m, c i (i + 1) := by
      induction m with
      | zero => exact hH.subpath_self hγ _
      | succ m ih =>
        rw [← hH γ hγ _ (t m) _, ih, Finset.prod_range_succ, hc m (m + 1) ⟨_, hp' m, hp (m + 1)⟩
          (γ.subpath _ _) ((hU m).2.2.trans subset_union_left)]
    have h3 : γ (t 0) = γ (t n) := by rw [ht0, htn, γ.source, γ.target]
    have h4 := hc n 0 ⟨_, hp n, h3 ▸ hp 0⟩ ((γ.subpath (t n) (t n)).cast rfl h3) (by
      rw [Path.cast_coe, γ.subpath_self]
      simpa using .inl (hp n))
    have h5 : H ((γ.subpath (t n) (t n)).cast rfl h3) = H (γ.subpath (t n) (t n)) :=
      apply_congr H fun _ => rfl
    rw [← h4, h5, hH.subpath_self hγ, one_mul, ← h2, ht0, htn, IsMultiplicative.subpath_zero_one H]
  rw [key hF haF, key hG hbG]
  exact h1

end FarTopology.Excision
