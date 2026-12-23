/-
The boundary of the total complex of a Burnside functor squares to zero.
-/
import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Published3.Burnside.TotalBoundary
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-!
# The boundary of the total complex

The linearisation of correspondences is a functor to free abelian groups, and the boundary of the
total complex of a functor from the cube to the Burnside category squares to zero when the signs are
a sign assignment.

* `Published3.BurnsideFunctor.linearization_comp`: the linearisation of a composite.
* `Published3.Ioo_update_update`: a square of the cube has two vertices between its ends.
* `Published3.BurnsideFunctor.boundary_boundary`: the boundary squares to zero.
-/

universe u

open CategoryTheory Burnside

namespace Published3

namespace BurnsideFunctor

variable {X Y Z : FiniteSet.{u}}

/-- The linearisation of a correspondence sends an element `x` to the sum of the targets of the
elements with source `x`. -/
theorem linearization_single (A : Correspondence X Y) [Fintype A.carrier] [DecidableEq X.carrier]
    (x : X.carrier) :
    linearization A (Finsupp.single x 1) =
      ∑ a : A.carrier, if A.source a = x then Finsupp.single (A.target a) 1 else 0 := by
  rw [linearization, Finsupp.linearCombination_single, one_smul,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_ite, Finset.sum_const_zero,
    add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp

/-- Isomorphic correspondences have the same linearisation. -/
theorem linearization_congr {A B : Correspondence X Y} (f : A ⟶ B) :
    linearization A = linearization B := by
  classical
  have := A.finite
  have := B.finite
  have := Fintype.ofFinite A.carrier
  have := Fintype.ofFinite B.carrier
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [linearization_single, linearization_single]
  refine Fintype.sum_equiv f.toEquiv _ _ fun a => ?_
  rw [f.source_comm, f.target_comm]

/-- The linearisation of a composite is the composite of the linearisations. -/
theorem linearization_comp (B : Correspondence Y Z) (A : Correspondence X Y) :
    linearization (B.comp A) = linearization B ∘ₗ linearization A := by
  classical
  have := A.finite
  have := B.finite
  have := Fintype.ofFinite A.carrier
  have := Fintype.ofFinite B.carrier
  have := (B.comp A).finite
  have := Fintype.ofFinite (B.comp A).carrier
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [linearization_single, linearization_single, map_sum]
  have h : ∀ a : A.carrier,
      linearization B (if A.source a = x then Finsupp.single (A.target a) 1 else 0) =
        ∑ b : B.carrier, if A.target a = B.source b then
          (if A.source a = x then Finsupp.single (B.target b) (1 : ℤ) else 0) else 0 := by
    intro a
    by_cases ha : A.source a = x
    · rw [if_pos ha, linearization_single]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos ha]
      exact if_congr eq_comm rfl rfl
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Finset.sum_filter (fun p : B.carrier × A.carrier =>
    A.target p.2 = B.source p.1) _)
  exact (Finset.sum_subtype (p := fun p : B.carrier × A.carrier => A.target p.2 = B.source p.1)
    (Finset.univ.filter fun p : B.carrier × A.carrier => A.target p.2 = B.source p.1)
    (fun p => by simp)
    fun p => if A.source p.2 = x then Finsupp.single (B.target p.1) (1 : ℤ) else 0).symm

end BurnsideFunctor

/-- The ends of a square of the cube differ in two coordinates. -/
theorem exists_eq_update_update {n : ℕ} {u w : Fin n → Bool} (h : w ≤ u)
    (hw : (Cube.mk u).weight = (Cube.mk w).weight + 2) :
    ∃ i j : Fin n, i ≠ j ∧ w i = false ∧ w j = false ∧
      u = Function.update (Function.update w i true) j true := by
  have hcard : (Finset.univ.filter fun i => w i = false ∧ u i = true).card = 2 := by
    have h1 : (Finset.univ.filter fun i => u i = true) =
        (Finset.univ.filter fun i => w i = true) ∪
          Finset.univ.filter fun i => w i = false ∧ u i = true := by
      ext i
      have := h i
      revert this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases w i <;> cases u i <;> simp
    have h2 : Disjoint (Finset.univ.filter fun i => w i = true)
        (Finset.univ.filter fun i => w i = false ∧ u i = true) := by
      rw [Finset.disjoint_filter]
      intro i _ hi hi'
      rw [hi] at hi'
      exact absurd hi'.1 (by simp)
    change (Finset.univ.filter fun i => u i = true).card =
      (Finset.univ.filter fun i => w i = true).card + 2 at hw
    rw [h1, Finset.card_union_of_disjoint h2] at hw
    omega
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.1 hcard
  have hmem : ∀ l, (w l = false ∧ u l = true) ↔ l = i ∨ l = j := fun l => by
    have := Finset.ext_iff.1 hS l
    simpa using this
  have hi := (hmem i).2 (Or.inl rfl)
  have hj := (hmem j).2 (Or.inr rfl)
  refine ⟨i, j, hij, hi.1, hj.1, funext fun l => ?_⟩
  by_cases h2 : l = j
  · rw [h2, hj.2, Function.update_self]
  · rw [Function.update_of_ne h2]
    by_cases h1 : l = i
    · rw [h1, hi.2, Function.update_self]
    · rw [Function.update_of_ne h1]
      have h3 := h l
      have h4 : ¬(w l = false ∧ u l = true) := fun h5 => ((hmem l).1 h5).elim h1 h2
      revert h3 h4
      cases w l <;> cases u l <;> simp

/-- Changing a coordinate from `0` to `1` gives a strictly larger vertex. -/
theorem lt_update_true {n : ℕ} {w : Fin n → Bool} {i : Fin n} (hi : w i = false) :
    w < Function.update w i true := by
  refine lt_of_le_of_ne (fun l => ?_) fun he => ?_
  · by_cases h : l = i
    · rw [h, hi]
      exact Bool.false_le _
    · rw [Function.update_of_ne h]
  · have := congrFun he i
    rw [Function.update_self, hi] at this
    exact absurd this (by simp)

/-- Changing a coordinate from `0` to `1` raises the weight of a vertex by one. -/
theorem weight_update_true {n : ℕ} {w : Fin n → Bool} {i : Fin n} (hi : w i = false) :
    (Cube.mk (Function.update w i true)).weight = (Cube.mk w).weight + 1 := by
  change (Finset.univ.filter fun l => Function.update w i true l = true).card =
    (Finset.univ.filter fun l => w l = true).card + 1
  have h : (Finset.univ.filter fun l => Function.update w i true l = true) =
      insert i (Finset.univ.filter fun l => w l = true) := by
    ext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  rw [h, Finset.card_insert_of_notMem (by simp [hi])]

/-- Between the ends of a square of the cube there are exactly the two vertices in which one of the
two coordinates is changed. -/
theorem Ioo_update_update {n : ℕ} {w : Fin n → Bool} {i j : Fin n} (hij : i ≠ j)
    (hi : w i = false) (hj : w j = false) :
    Set.Ioo w (Function.update (Function.update w i true) j true) =
      {Function.update w i true, Function.update w j true} := by
  ext v
  simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : ∀ l, l ≠ i → l ≠ j → v l = w l := fun l h3 h4 => by
      refine le_antisymm ((h2.le l).trans_eq ?_) (h1.le l)
      rw [Function.update_of_ne h4, Function.update_of_ne h3]
    rcases hvi : v i with _ | _ <;> rcases hvj : v j with _ | _
    · refine absurd (funext fun l => ?_) h1.ne
      by_cases h3 : l = i
      · rw [h3, hvi, hi]
      · by_cases h4 : l = j
        · rw [h4, hvj, hj]
        · exact (hv l h3 h4).symm
    · refine Or.inr (funext fun l => ?_)
      by_cases h4 : l = j
      · rw [h4, hvj, Function.update_self]
      · rw [Function.update_of_ne h4]
        by_cases h3 : l = i
        · rw [h3, hvi, hi]
        · exact hv l h3 h4
    · refine Or.inl (funext fun l => ?_)
      by_cases h3 : l = i
      · rw [h3, hvi, Function.update_self]
      · rw [Function.update_of_ne h3]
        by_cases h4 : l = j
        · rw [h4, hvj, hj]
        · exact hv l h3 h4
    · refine absurd (funext fun l => ?_) h2.ne
      by_cases h4 : l = j
      · rw [h4, hvj, Function.update_self]
      · rw [Function.update_of_ne h4]
        by_cases h3 : l = i
        · rw [h3, hvi, Function.update_self]
        · rw [Function.update_of_ne h3]
          exact hv l h3 h4
  · rintro (rfl | rfl)
    · exact ⟨lt_update_true hi, lt_update_true (by rw [Function.update_of_ne hij.symm, hj])⟩
    · refine ⟨lt_update_true hj, ?_⟩
      rw [Function.update_comm hij]
      exact lt_update_true (by rw [Function.update_of_ne hij, hi])

/-- A strictly larger vertex of the cube has strictly larger weight. -/
theorem weight_lt_weight {n : ℕ} {v w : Fin n → Bool} (h : w < v) :
    (Cube.mk w).weight < (Cube.mk v).weight :=
  Cube.weight_lt_of_hom (v := ⟨v⟩) (w := ⟨w⟩) ⟨⟨h.le⟩⟩ fun he _ =>
    h.ne (congrArg Cube.vertex he).symm

/-- For a sign assignment the two ways through a square of the cube have opposite signs. -/
theorem IsCubeSignAssignment.sum_eq_zero {n : ℕ}
    {s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2} (hs : IsCubeSignAssignment s)
    {u w : Fin n → Bool} (h : w ≤ u) (hw : (Cube.mk u).weight = (Cube.mk w).weight + 2) :
    ∑ᶠ v ∈ Set.Ioo w u, (-1 : ℤ) ^ (s v w).val * (-1 : ℤ) ^ (s u v).val = 0 := by
  have hlt : w < u := lt_of_le_of_ne h fun he => by
    rw [he] at hw
    omega
  have h1 := hs u w hlt hw
  obtain ⟨i, j, hij, hi, hj, hu⟩ := exists_eq_update_update h hw
  have hne : Function.update w i true ≠ Function.update w j true := fun he => by
    have := congrFun he i
    rw [Function.update_self, Function.update_of_ne hij, hi] at this
    exact absurd this (by simp)
  have hI : Set.Ioo w u = {Function.update w i true, Function.update w j true} := by
    rw [hu, Ioo_update_update hij hi hj]
  rw [hI, finsum_mem_pair hne] at h1 ⊢
  revert h1
  generalize s u (Function.update w i true) = a
  generalize s (Function.update w i true) w = b
  generalize s u (Function.update w j true) = c
  generalize s (Function.update w j true) w = d
  revert a b c d
  decide

namespace BurnsideFunctor

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
  (s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2) (k m : ℕ)

open scoped Classical in
/-- The value of the boundary of a chain at a vertex. -/
theorem boundary_apply (c : Chain F k (m + 1)) (v : {v : Cube n // v.weight + k = m}) :
    boundary F s k m c v = ∑ u : Fin n → Bool,
      if h : v.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 1 then
        (-1 : ℤ) ^ (s u v.1.vertex).val •
          linearization (F.map (⟨⟨⟨h.1⟩⟩⟩ : (⟨⟨u⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨v.1⟩))
            (c ⟨⟨u⟩, h.2⟩)
      else 0 := by
  unfold boundary
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : v.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 1
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    rfl

/-- The linearisations of a functor along two composable morphisms compose. -/
theorem linearization_map_map {u v w : LocallyDiscrete (Cube n)} (f : u ⟶ v) (g : v ⟶ w)
    (h : u ⟶ w) (x : (F.obj u).carrier →₀ ℤ) :
    linearization (F.map g) (linearization (F.map f) x) = linearization (F.map h) x := by
  have hh : h = f ≫ g := by
    obtain ⟨⟨⟨_⟩⟩⟩ := h
    obtain ⟨⟨⟨_⟩⟩⟩ := f ≫ g
    rfl
  subst hh
  rw [← linearization_congr (F.mapComp f g)]
  exact (LinearMap.congr_fun (linearization_comp (F.map g) (F.map f)) x).symm

variable {s}

/-- **The boundary of the total complex squares to zero**, for a sign assignment. -/
theorem boundary_boundary (hs : IsCubeSignAssignment s) (c : Chain F k (m + 2)) :
    boundary F s k m (boundary F s k (m + 1) c) = 0 := by
  classical
  funext w
  let G : (Fin n → Bool) → ((F.obj ⟨w.1⟩).carrier →₀ ℤ) := fun u =>
    if h : w.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 2 then
      linearization (F.map (⟨⟨⟨h.1⟩⟩⟩ : (⟨⟨u⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨w.1⟩))
        (c ⟨⟨u⟩, h.2⟩)
    else 0
  let e : (Fin n → Bool) → (Fin n → Bool) → ℤ := fun u v =>
    if (w.1.vertex ≤ v ∧ (Cube.mk v).weight + k = m + 1) ∧
        (v ≤ u ∧ (Cube.mk u).weight + k = m + 2) then
      (-1 : ℤ) ^ (s v w.1.vertex).val * (-1 : ℤ) ^ (s u v).val
    else 0
  have h1 : boundary F s k m (boundary F s k (m + 1) c) w =
      ∑ v : Fin n → Bool, ∑ u : Fin n → Bool, e u v • G u := by
    rw [boundary_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : w.1.vertex ≤ v ∧ (Cube.mk v).weight + k = m + 1
    · rw [dif_pos hv, boundary_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : v ≤ u ∧ (Cube.mk u).weight + k = m + 2
      · have hu' : w.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 2 := ⟨hv.1.trans hu.1, hu.2⟩
        simp only [e, G]
        rw [dif_pos hu, if_pos ⟨hv, hu⟩, dif_pos hu', map_zsmul, smul_smul]
        congr 1
        exact linearization_map_map F _ _ _ _
      · simp only [e]
        rw [dif_neg hu, if_neg fun h => hu h.2, map_zero, smul_zero, zero_smul]
    · rw [dif_neg hv]
      refine (Finset.sum_eq_zero fun u _ => ?_).symm
      simp only [e]
      rw [if_neg fun h => hv h.1, zero_smul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_smul]
  by_cases hu : w.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 2
  · have hw := w.2
    have h2 : (Cube.mk u).weight = (Cube.mk w.1.vertex).weight + 2 := by
      have := hu.2
      change (Cube.mk u).weight = w.1.weight + 2
      omega
    have h3 : ∑ v : Fin n → Bool, e u v = 0 := by
      rw [← hs.sum_eq_zero hu.1 h2, finsum_mem_def, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ Set.Ioo w.1.vertex u
      · have h4 := weight_lt_weight hv.1
        have h5 := weight_lt_weight hv.2
        have h6 : (Cube.mk w.1.vertex).weight + k = m := hw
        rw [Set.indicator_of_mem hv]
        exact if_pos ⟨⟨hv.1.le, by omega⟩, hv.2.le, hu.2⟩
      · rw [Set.indicator_of_notMem hv]
        refine if_neg fun h => hv ⟨lt_of_le_of_ne h.1.1 fun he => ?_,
          lt_of_le_of_ne h.2.1 fun he => ?_⟩
        · have h4 := h.1.2
          rw [← he] at h4
          change w.1.weight + k = m + 1 at h4
          omega
        · have h4 := h.1.2
          rw [he] at h4
          omega
    rw [h3, zero_smul]
  · have h2 : G u = 0 := dif_neg hu
    rw [h2, smul_zero]

/-- The vertex `0` of the cube of dimension one has the degree `k`. -/
theorem weight_zero_add (k : ℕ) : (⟨fun _ => false⟩ : Cube 1).weight + k = k :=
  Nat.zero_add k

/-- The vertex `1` of the cube of dimension one has the degree `k + 1`. -/
theorem weight_one_add (k : ℕ) : (⟨fun _ => true⟩ : Cube 1).weight + k = k + 1 :=
  Nat.add_comm 1 k

/-- For the functor on the cube of dimension one given by a correspondence, the boundary is the
linearisation of the correspondence up to the sign of the edge. -/
theorem boundary_arrow {X Y : FiniteSet.{u}} (A : X ⟶ Y)
    (s : (Fin 1 → Bool) → (Fin 1 → Bool) → ZMod 2) (k : ℕ)
    (c : Chain (cubeArrowFunctor A) k (k + 1)) :
    boundary (cubeArrowFunctor A) s k k c ⟨⟨fun _ => false⟩, weight_zero_add k⟩ =
      (-1 : ℤ) ^ (s (fun _ => true) fun _ => false).val •
        linearization A (c ⟨⟨fun _ => true⟩, weight_one_add k⟩) := by
  classical
  rw [boundary_apply, Fintype.sum_eq_single (fun _ => true)]
  · rw [dif_pos ⟨fun _ => Bool.false_le _, weight_one_add k⟩, cubeArrowFunctor_map]
    rfl
  · intro u hu
    refine dif_neg fun h => hu (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_contra hi
    have hu0 : u = fun _ => false := funext fun l => by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      simpa using hi
    rw [hu0, weight_zero_add] at h
    omega

end BurnsideFunctor

end Published3
