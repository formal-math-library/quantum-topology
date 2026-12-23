import Canon.Lemmas.HomotopyGroup.BoxLoop

/-!
# Cutting a box loop along a coordinate hyperplane

A generalized loop may be reparametrised in one coordinate, and a loop that takes the base point
as its value on a coordinate hyperplane `{x i = a}` is homotopic to the concatenation, along the
`i`-th coordinate, of its two halves.  For the loop of an admissible pair `(A, g)` whose map `g`
has norm at least one on `A ∩ {z i = a}` the two halves are the loops of the pairs
`(A ∩ {z i ≤ a}, g)` and `(A ∩ {a ≤ z i}, g)`, so the class of the loop in the homotopy group is
the product of their classes.

## Main definitions and results

* `GenLoop.reparam f i τ`: the loop `x ↦ f (x with x i replaced by τ (x i))`.
* `GenLoop.homotopic_reparam`: a path of reparametrisations gives homotopic loops.
* `BoxLoop.IsAdmissible.inter_le`, `BoxLoop.IsAdmissible.inter_ge`: the two halves of an
  admissible pair.
* `BoxLoop.homotopyClass_loop_eq_mul`: the class of the loop is the product of the classes of its
  halves.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace GenLoop

variable {N : Type*} [DecidableEq N] {T : Type*} [TopologicalSpace T] {y : T}

/-- The reparametrisation of a generalized loop `f` in the `i`-th coordinate by a continuous
function `τ`: the loop `x ↦ f (x with x i replaced by τ (x i))`, where the value of `τ` is cut off
at `0` and `1`.  It is a loop when `f` takes the base point as its value on the two hyperplanes
where the `i`-th coordinate is `τ 0` or `τ 1`. -/
noncomputable def reparam (f : Ω^ N T y) (i : N) (τ : ℝ → ℝ) (hτ : Continuous τ)
    (h0 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one (τ 0))) = y)
    (h1 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one (τ 1))) = y) : Ω^ N T y :=
  ⟨⟨fun x => f (Function.update x i (projIcc 0 1 zero_le_one (τ (x i)))),
      f.1.continuous.comp (continuous_id.update i (continuous_projIcc.comp
        (hτ.comp (continuous_subtype_val.comp (continuous_apply i)))))⟩, by
    rintro x ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rcases hj with hj | hj
      · have e : τ (x j) = τ 0 := by rw [hj]; rfl
        exact (congrArg (fun s => f (Function.update x j (projIcc 0 1 zero_le_one s))) e).trans
          (h0 x)
      · have e : τ (x j) = τ 1 := by rw [hj]; rfl
        exact (congrArg (fun s => f (Function.update x j (projIcc 0 1 zero_le_one s))) e).trans
          (h1 x)
    · exact f.2 _ ⟨j, by rwa [Function.update_of_ne hji]⟩⟩

/-- The reparametrised loop `reparam f i τ` takes a point `x` of the cube to the value of `f` at `x`
with its `i`-th coordinate replaced by `τ (x i)`, cut off at `0` and `1`. -/
@[simp]
theorem reparam_apply (f : Ω^ N T y) (i : N) (τ : ℝ → ℝ) (hτ : Continuous τ)
    (h0 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one (τ 0))) = y)
    (h1 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one (τ 1))) = y) (x : N → I) :
    reparam f i τ hτ h0 h1 x = f (Function.update x i (projIcc 0 1 zero_le_one (τ (x i)))) :=
  rfl

/-- A jointly continuous family of reparametrisations `φ t`, `0 ≤ t ≤ 1`, of the `i`-th coordinate
gives homotopic loops, if `f` takes the base point as its value on the hyperplanes where the
`i`-th coordinate is `φ t 0` or `φ t 1`. -/
theorem homotopic_reparam (f : Ω^ N T y) (i : N) (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : N → I,
      f (Function.update x i (projIcc 0 1 zero_le_one (φ t 0))) = y)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : N → I,
      f (Function.update x i (projIcc 0 1 zero_le_one (φ t 1))) = y) :
    Homotopic
      (reparam f i (φ 0) (hφ.comp (continuous_const.prodMk continuous_id))
        (h0 0 (left_mem_Icc.2 zero_le_one)) (h1 0 (left_mem_Icc.2 zero_le_one)))
      (reparam f i (φ 1) (hφ.comp (continuous_const.prodMk continuous_id))
        (h0 1 (right_mem_Icc.2 zero_le_one)) (h1 1 (right_mem_Icc.2 zero_le_one))) := by
  refine ⟨{
    toFun := fun p => f (Function.update p.2 i (projIcc 0 1 zero_le_one (φ p.1 (p.2 i))))
    continuous_toFun := f.1.continuous.comp (continuous_snd.update i (continuous_projIcc.comp
      (hφ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))))
    map_zero_left := fun x => rfl
    map_one_left := fun x => rfl
    prop' := fun t x hx => ?_ }⟩
  have hx' := (reparam f i (φ 0) (hφ.comp (continuous_const.prodMk continuous_id))
    (h0 0 (left_mem_Icc.2 zero_le_one)) (h1 0 (left_mem_Icc.2 zero_le_one))).2 x hx
  refine Eq.trans ?_ hx'.symm
  exact (reparam f i (φ t) (hφ.comp (continuous_const.prodMk continuous_id))
    (h0 t t.2) (h1 t t.2)).2 x hx

/-- The reparametrisation by the identity is the loop itself. -/
theorem reparam_id (f : Ω^ N T y) (i : N)
    (h0 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one ((fun s : ℝ => s) 0))) = y)
    (h1 : ∀ x : N → I, f (Function.update x i (projIcc 0 1 zero_le_one ((fun s : ℝ => s) 1))) = y) :
    reparam f i (fun s => s) continuous_id h0 h1 = f := by
  refine GenLoop.ext _ _ fun x => ?_
  rw [reparam_apply, projIcc_of_mem zero_le_one (x i).2]
  exact congrArg f (Function.update_eq_self i x)

end GenLoop

namespace BoxLoop

variable {k : ℕ} {A : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → Fin k → ℝ}

/-- The half `A ∩ {z i ≤ a}` of an admissible pair `(A, g)` such that `g` has norm at least one
on `A ∩ {z i = a}`. -/
theorem IsAdmissible.inter_le (h : IsAdmissible A g) (i : Fin k) (a : ℝ)
    (hfar : ∀ z ∈ A, z i = a → 1 ≤ ‖g z‖) : IsAdmissible (A ∩ {z | z i ≤ a}) g where
  isClosed := h.isClosed.inter (isClosed_le (continuous_apply i) continuous_const)
  subset := inter_subset_left.trans h.subset
  continuous := h.continuous
  one_le_norm z hz := by
    rcases frontier_inter_subset A {z | z i ≤ a} hz with h1 | h2
    · exact h.one_le_norm z h1.1
    · exact hfar z (h.isClosed.closure_subset h2.1)
        (frontier_le_subset_eq (continuous_apply i) continuous_const h2.2)

/-- The half `A ∩ {a ≤ z i}` of an admissible pair `(A, g)` such that `g` has norm at least one
on `A ∩ {z i = a}`. -/
theorem IsAdmissible.inter_ge (h : IsAdmissible A g) (i : Fin k) (a : ℝ)
    (hfar : ∀ z ∈ A, z i = a → 1 ≤ ‖g z‖) : IsAdmissible (A ∩ {z | a ≤ z i}) g where
  isClosed := h.isClosed.inter (isClosed_le continuous_const (continuous_apply i))
  subset := inter_subset_left.trans h.subset
  continuous := h.continuous
  one_le_norm z hz := by
    rcases frontier_inter_subset A {z | a ≤ z i} hz with h1 | h2
    · exact h.one_le_norm z h1.1
    · exact hfar z (h.isClosed.closure_subset h2.1)
        (frontier_le_subset_eq continuous_const (continuous_apply i) h2.2).symm

variable {T : Type*} [TopologicalSpace T] {y : T}

/-- The real coordinates of a point of the cube with one coordinate replaced. -/
theorem coe_update (x : Fin k → I) (i : Fin k) (s : I) :
    (fun j => ((Function.update x i s) j : ℝ)) = Function.update (fun j => (x j : ℝ)) i s := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- The map of the lower half agrees with the map of the pair below the hyperplane. -/
theorem map_inter_le_of_le (ℓ : Ω^ (Fin k) T y) (i : Fin k) (a : ℝ) {z : Fin k → ℝ}
    (hz : z i ≤ a) : map ℓ (A ∩ {z | z i ≤ a}) g z = map ℓ A g z := by
  by_cases hA : z ∈ A
  · rw [map_of_mem ℓ hA, map_of_mem ℓ (show z ∈ A ∩ {z | z i ≤ a} from ⟨hA, hz⟩)]
  · rw [map_of_notMem ℓ hA, map_of_notMem ℓ fun h => hA h.1]

/-- The map of the upper half agrees with the map of the pair above the hyperplane. -/
theorem map_inter_ge_of_le (ℓ : Ω^ (Fin k) T y) (i : Fin k) (a : ℝ) {z : Fin k → ℝ}
    (hz : a ≤ z i) : map ℓ (A ∩ {z | a ≤ z i}) g z = map ℓ A g z := by
  by_cases hA : z ∈ A
  · rw [map_of_mem ℓ hA, map_of_mem ℓ (show z ∈ A ∩ {z | a ≤ z i} from ⟨hA, hz⟩)]
  · rw [map_of_notMem ℓ hA, map_of_notMem ℓ fun h => hA h.1]

/-- The map of the lower half takes the base point as its value above the hyperplane. -/
theorem map_inter_le_of_ge (ℓ : Ω^ (Fin k) T y) (i : Fin k) (a : ℝ)
    (hfar : ∀ z ∈ A, z i = a → 1 ≤ ‖g z‖) {z : Fin k → ℝ} (hz : a ≤ z i) :
    map ℓ (A ∩ {z | z i ≤ a}) g z = y := by
  by_cases hA : z ∈ A ∩ {z | z i ≤ a}
  · exact map_of_one_le_norm ℓ _ (hfar z hA.1 (le_antisymm hA.2 hz))
  · exact map_of_notMem ℓ hA

/-- The map of the upper half takes the base point as its value below the hyperplane. -/
theorem map_inter_ge_of_ge (ℓ : Ω^ (Fin k) T y) (i : Fin k) (a : ℝ)
    (hfar : ∀ z ∈ A, z i = a → 1 ≤ ‖g z‖) {z : Fin k → ℝ} (hz : z i ≤ a) :
    map ℓ (A ∩ {z | a ≤ z i}) g z = y := by
  by_cases hA : z ∈ A ∩ {z | a ≤ z i}
  · exact map_of_one_le_norm ℓ _ (hfar z hA.1 (le_antisymm hz hA.2))
  · exact map_of_notMem ℓ hA

/-- The value of a box loop at a point of the cube with one coordinate replaced. -/
theorem loop_update (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g) (x : Fin k → I) (i : Fin k)
    (s : I) : loop ℓ h (Function.update x i s) =
      map ℓ A g (Function.update (fun j => (x j : ℝ)) i s) := by
  rw [loop_apply, coe_update]

/-- **Additivity.** If the map `g` of an admissible pair `(A, g)` has norm at least one on
`A ∩ {z i = a}`, for a coordinate `i` and a number `0 < a < 1`, then the class of the loop of
`(A, g)` in the homotopy group is the product of the classes of the loops of the two halves
`(A ∩ {a ≤ z i}, g)` and `(A ∩ {z i ≤ a}, g)`. -/
theorem homotopyClass_loop_eq_mul [Nonempty (Fin k)] (ℓ : Ω^ (Fin k) T y) (h : IsAdmissible A g)
    (i : Fin k) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hfar : ∀ z ∈ A, z i = a → 1 ≤ ‖g z‖) :
    GenLoop.homotopyClass (loop ℓ h) =
      GenLoop.homotopyClass (loop ℓ (h.inter_ge i a hfar)) *
        GenLoop.homotopyClass (loop ℓ (h.inter_le i a hfar)) := by
  have hproj : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), ((projIcc 0 1 zero_le_one s : I) : ℝ) = s :=
    fun hs => by rw [projIcc_of_mem zero_le_one hs]
  have hI : ∀ x : Fin k → I, ((x i : ℝ)) ∈ Icc (0 : ℝ) 1 := fun x => (x i).2
  have hbd : ∀ (f : Ω^ (Fin k) T y) (x : Fin k → I) (s : ℝ), s = 0 ∨ s = 1 →
      f (Function.update x i (projIcc 0 1 zero_le_one s)) = y := by
    intro f x s hs
    refine f.2 _ ⟨i, ?_⟩
    rw [Function.update_self]
    rcases hs with rfl | rfl
    · exact Or.inl (projIcc_of_le_left zero_le_one le_rfl)
    · exact Or.inr (projIcc_of_right_le zero_le_one le_rfl)
  -- the two halves, stretched to the whole cube
  have hp1 : ∀ x : Fin k → I, loop ℓ (h.inter_le i a hfar)
      (Function.update x i (projIcc 0 1 zero_le_one ((fun s : ℝ => a * s) 1))) = y := by
    intro x
    rw [loop_update]
    refine map_inter_le_of_ge ℓ i a hfar ?_
    rw [Function.update_self, hproj (by constructor <;> simp <;> linarith)]
    simp
  have hq0 : ∀ x : Fin k → I, loop ℓ (h.inter_ge i a hfar)
      (Function.update x i (projIcc 0 1 zero_le_one ((fun s : ℝ => a + s * (1 - a)) 0))) = y := by
    intro x
    rw [loop_update]
    refine map_inter_ge_of_ge ℓ i a hfar ?_
    rw [Function.update_self, hproj (by constructor <;> simp <;> linarith)]
    simp
  let p : Ω^ (Fin k) T y := GenLoop.reparam (loop ℓ (h.inter_le i a hfar)) i (fun s => a * s)
    (continuous_const.mul continuous_id) (fun x => hbd _ x _ (Or.inl (by simp))) hp1
  let q : Ω^ (Fin k) T y := GenLoop.reparam (loop ℓ (h.inter_ge i a hfar)) i
    (fun s => a + s * (1 - a)) (continuous_const.add (continuous_id.mul continuous_const)) hq0
    (fun x => hbd _ x _ (Or.inr (by simp)))
  -- the lower half is homotopic to its stretched form
  have hp : GenLoop.Homotopic p (loop ℓ (h.inter_le i a hfar)) := by
    have key := GenLoop.homotopic_reparam (loop ℓ (h.inter_le i a hfar)) i
      (fun t s => ((1 - t) * a + t) * s) (by fun_prop)
      (fun t _ x => hbd _ x _ (Or.inl (by simp)))
      (fun t ht x => by
        rw [loop_update]
        refine map_inter_le_of_ge ℓ i a hfar ?_
        have hs : ((1 - t) * a + t) * 1 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [ht.1, ht.2]
        rw [Function.update_self, hproj hs]
        nlinarith [ht.1, ht.2])
    refine key.congr (fun x => by simp [p]) fun x => ?_
    simp only [GenLoop.reparam_apply, sub_self, zero_mul, zero_add, one_mul]
    rw [projIcc_of_mem zero_le_one (x i).2]
    exact congrArg _ (Function.update_eq_self i x)
  -- the upper half is homotopic to its stretched form
  have hq : GenLoop.Homotopic q (loop ℓ (h.inter_ge i a hfar)) := by
    have key := GenLoop.homotopic_reparam (loop ℓ (h.inter_ge i a hfar)) i
      (fun t s => (1 - t) * (a + s * (1 - a)) + t * s) (by fun_prop)
      (fun t ht x => by
        rw [loop_update]
        refine map_inter_ge_of_ge ℓ i a hfar ?_
        have hs : (1 - t) * (a + 0 * (1 - a)) + t * 0 ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [ht.1, ht.2]
        rw [Function.update_self, hproj hs]
        nlinarith [ht.1, ht.2])
      (fun t _ x => hbd _ x _ (Or.inr (by ring)))
    refine key.congr (fun x => by simp [q]) fun x => ?_
    simp only [GenLoop.reparam_apply, sub_self, zero_mul, zero_add, one_mul]
    rw [projIcc_of_mem zero_le_one (x i).2]
    exact congrArg _ (Function.update_eq_self i x)
  -- the loop is homotopic to the concatenation of the stretched halves
  have hpq : GenLoop.Homotopic (loop ℓ h) (GenLoop.transAt i p q) := by
    have key := GenLoop.homotopic_reparam (loop ℓ h) i
      (fun t s => (1 - t) * s + t * (min (2 * a * s) a + max 0 ((2 * s - 1) * (1 - a))))
      (by fun_prop)
      (fun t _ x => hbd _ x _ (Or.inl (by
        have h1 : min (2 * a * 0) a = 0 := by rw [mul_zero]; exact min_eq_left ha.le
        have h2 : max 0 ((2 * 0 - 1) * (1 - a)) = 0 := max_eq_left (by nlinarith)
        rw [h1, h2]
        ring)))
      (fun t _ x => hbd _ x _ (Or.inr (by
        have h1 : min (2 * a * 1) a = a := min_eq_right (by linarith)
        have h2 : max 0 ((2 * 1 - 1) * (1 - a)) = 1 - a := by
          rw [show (2 * 1 - 1) * (1 - a) = 1 - a by ring]
          exact max_eq_right (by linarith)
        rw [h1, h2]
        ring)))
    refine key.congr (fun x => ?_) fun x => ?_
    · simp only [GenLoop.reparam_apply, sub_zero, one_mul, zero_mul, add_zero]
      rw [projIcc_of_mem zero_le_one (x i).2]
      exact congrArg _ (Function.update_eq_self i x)
    · simp only [GenLoop.reparam_apply, sub_self, zero_mul, zero_add, one_mul, GenLoop.transAt,
        GenLoop.coe_copy, p, q]
      have hx := hI x
      split_ifs with hle
      · have h2 : (2 * (x i : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
        rw [Function.update_self, Function.update_idem, hproj h2]
        have h1 : min (2 * a * (x i : ℝ)) a = a * (2 * (x i : ℝ)) := by
          rw [min_eq_left (by nlinarith)]
          ring
        have h3 : max 0 ((2 * (x i : ℝ) - 1) * (1 - a)) = 0 := max_eq_left (by nlinarith)
        have hs : a * (2 * (x i : ℝ)) ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hx.1]
        rw [h1, h3, add_zero, loop_update, loop_update]
        refine (map_inter_le_of_le ℓ i a ?_).symm
        rw [Function.update_self, hproj hs]
        nlinarith
      · have hlt : 1 / 2 < (x i : ℝ) := not_le.1 hle
        have h2 : (2 * (x i : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        rw [Function.update_self, Function.update_idem, hproj h2]
        have h1 : min (2 * a * (x i : ℝ)) a = a := min_eq_right (by nlinarith)
        have h3 : max 0 ((2 * (x i : ℝ) - 1) * (1 - a)) = (2 * (x i : ℝ) - 1) * (1 - a) :=
          max_eq_right (by nlinarith)
        have hs : a + (2 * (x i : ℝ) - 1) * (1 - a) ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hx.2]
        rw [h1, h3, loop_update, loop_update]
        refine (map_inter_ge_of_le ℓ i a ?_).symm
        rw [Function.update_self, hproj hs]
        nlinarith
  rw [hpq.homotopyClass_eq, GenLoop.homotopyClass_transAt, hp.homotopyClass_eq,
    hq.homotopyClass_eq]

end BoxLoop
