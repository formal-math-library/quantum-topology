/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ConnectionFrames

/-!
# Connections that are trivial off one handle or one outgoing circle

The connections of a surface in a torus with one coordinate of a handle, or of an outgoing circle,
on each side are trivial off this handle or circle.

## Main definitions

* `KTheory.ConjugationTwisting.handleConnection`, `KTheory.ConjugationTwisting.circleConnection`:
  the connections.

## Main results

* `KTheory.ConjugationTwisting.torusConnection_single_inl`,
  `KTheory.ConjugationTwisting.torusConnection_single_inr`: those in a torus.
-/

/-- A product with at most one factor that is not one. -/
theorem List.prod_ofFn_eq_of_forall_ne {M : Type*} [Monoid M] {n : ℕ} {f : Fin n → M} (i : Fin n)
    (h : ∀ j ≠ i, f j = 1) : (List.ofFn f).prod = f i := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single i f fun j hj _ => h j hj,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one]

namespace KTheory.ConjugationTwisting

variable {G : Type*} [Group G] (g m : ℕ) {g' m' : ℕ}

/-- The connection with transports `x`, `y` along the loops of the handle `i`, trivial elsewhere. -/
def handleConnection (i : Fin g') (x y : G) : SurfaceConnection G g' 0 m :=
  (Sum.elim (Sum.elim (Pi.mulSingle i x) (Pi.mulSingle i y)) fun _ => 1, fun _ => 1)

/-- The connection with transport `x` to the outgoing circle `k` and holonomy `z` there, trivial
elsewhere except at the first outgoing circle. -/
def circleConnection (k : Fin m') (x z : G) : SurfaceConnection G g 0 m' :=
  (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Pi.mulSingle k x)), Pi.mulSingle k z)

variable {g m}

/-- The first outgoing holonomy for a handle. -/
theorem headHolonomy_handleConnection (i : Fin g) (x y : G) :
    (handleConnection m i x y).headHolonomy = (x * y * x⁻¹ * y⁻¹)⁻¹ := by
  have h1 : (List.ofFn fun j : Fin g => (Pi.mulSingle i x : Fin g → G) j *
      (Pi.mulSingle i y : Fin g → G) j * ((Pi.mulSingle i x : Fin g → G) j)⁻¹ *
        ((Pi.mulSingle i y : Fin g → G) j)⁻¹).prod = x * y * x⁻¹ * y⁻¹ := by
    refine (List.prod_ofFn_eq_of_forall_ne i fun j hj => ?_).trans ?_
    · simp only [Pi.mulSingle_eq_of_ne hj, inv_one, mul_one]
    · simp only [Pi.mulSingle_eq_same]
  have h2 : (List.ofFn fun _ : Fin m => (1 * 1 * 1⁻¹ : G)).prod = 1 := by simp
  exact (congrArg₂ (fun x y : G => (x * ([] : List G).prod)⁻¹ * y⁻¹) h1 h2).trans (by simp)

/-- The first outgoing holonomy for a circle with trivial transport. -/
theorem headHolonomy_circleConnection (k : Fin m) (z : G) :
    (circleConnection g k 1 z).headHolonomy = z⁻¹ := by
  have h1 : (List.ofFn fun j : Fin m => (Pi.mulSingle k 1 : Fin m → G) j *
      (Pi.mulSingle k z : Fin m → G) j * ((Pi.mulSingle k 1 : Fin m → G) j)⁻¹).prod = z := by
    refine (List.prod_ofFn_eq_of_forall_ne k fun j hj => ?_).trans ?_
    · simp only [Pi.mulSingle_eq_of_ne hj, inv_one, mul_one]
    · simp only [Pi.mulSingle_eq_same, inv_one, mul_one, one_mul]
  have h2 : (List.ofFn fun _ : Fin g => (1 * 1 * 1⁻¹ * 1⁻¹ : G)).prod = 1 := by simp
  exact (congrArg₂ (fun x y : G => (x * ([] : List G).prod)⁻¹ * y⁻¹) h2 h1).trans (by simp)

/-- A gauge transformation at an outgoing circle changes the transport to it. -/
theorem mulSingle_smul_circleConnection (k : Fin m) {x z : G} (h : Commute x z) :
    (Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) • circleConnection g k 1 z =
      circleConnection g k x z := by
  have hu : (Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) 0 = 1 :=
    Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero k).symm _
  have hk : ∀ j : Fin m, (Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) j.succ =
      ((Pi.mulSingle k x : Fin m → G) j)⁻¹ := fun j => by
    rcases eq_or_ne j k with rfl | hj
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne fun h => hj (Fin.succ_injective _ h),
        inv_one]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · change (Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) 0 * _ *
      ((Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) (slotEnd j))⁻¹ = _
    rw [hu, one_mul]
    obtain (j | j) | j | j := j
    · exact (one_mul _).trans ((congrArg _ hu).trans inv_one)
    · exact (one_mul _).trans ((congrArg _ hu).trans inv_one)
    · exact j.elim0
    · change (Pi.mulSingle k 1 : Fin m → G) j * _ = _
      rw [Pi.mulSingle_one, Pi.one_apply, one_mul]
      exact (congrArg _ (hk j)).trans (inv_inv _)
  · change (Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) j.succ * (Pi.mulSingle k z : Fin m → G) j *
      ((Pi.mulSingle k.succ x⁻¹ : Fin (m + 1) → G) j.succ)⁻¹ = (Pi.mulSingle k z : Fin m → G) j
    rw [hk, inv_inv]
    rcases eq_or_ne j k with rfl | hj
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, mul_assoc, ← h.eq, inv_mul_cancel_left]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, inv_one, one_mul, one_mul]

variable {ι : Type*} [DecidableEq ι] {a : (ι → ℝ) → G}

/-- The elements of a torus with one coordinate that is not zero. -/
theorem apply_single_pair (ha : a 0 = 1) (e : Fin g ⊕ Fin m) (q : ι) (t : ℝ) (e' : Fin g ⊕ Fin m) :
    a (fun q' => (Pi.single (e, q) t : (Fin g ⊕ Fin m) × ι → ℝ) (e', q')) =
      (Pi.mulSingle e (a (Pi.single q t)) : Fin g ⊕ Fin m → G) e' := by
  rcases eq_or_ne e' e with rfl | h
  · rw [Pi.mulSingle_eq_same]
    refine congrArg a (funext fun q' => ?_)
    rcases eq_or_ne q' q with rfl | hq
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne fun h => hq (Prod.ext_iff.1 h).2]
  · rw [Pi.mulSingle_eq_of_ne h, ← ha]
    refine congrArg a (funext fun q' => ?_)
    rw [Pi.single_eq_of_ne fun h' => h (Prod.ext_iff.1 h').1]
    rfl

/-- The connections in a torus with one coordinate of a handle on each side. -/
theorem torusConnection_single_inl (ha : a 0 = 1) (i : Fin g) (q q' : ι) (s t : ℝ) :
    torusConnection a (Pi.single (.inl i, q) s) (Pi.single (.inl i, q') t) =
      handleConnection m i (a (Pi.single q s)) (a (Pi.single q' t)) := by
  have h := fun q t => (funext (apply_single_pair ha (.inl i) q t)).trans
    (Sum.elim_mulSingle_one (β := Fin m) i (a (Pi.single q t))).symm
  refine Prod.ext (funext fun j => ?_) (funext fun k => congrFun (h q' t) (.inr k))
  obtain (j | j) | j | k := j
  · exact congrFun (h q s) (.inl j)
  · exact congrFun (h q' t) (.inl j)
  · exact j.elim0
  · exact congrFun (h q s) (.inr k)

/-- The connections in a torus with one coordinate of an outgoing circle on each side. -/
theorem torusConnection_single_inr (ha : a 0 = 1) (k : Fin m) (q q' : ι) (s t : ℝ) :
    torusConnection a (Pi.single (.inr k, q) s) (Pi.single (.inr k, q') t) =
      circleConnection g k (a (Pi.single q s)) (a (Pi.single q' t)) := by
  have h := fun q t => (funext (apply_single_pair ha (.inr k) q t)).trans
    (Sum.elim_one_mulSingle (α := Fin g) k (a (Pi.single q t))).symm
  refine Prod.ext (funext fun j => ?_) (funext fun k => congrFun (h q' t) (.inr k))
  obtain (j | j) | j | k := j
  · exact congrFun (h q s) (.inl j)
  · exact congrFun (h q' t) (.inl j)
  · exact j.elim0
  · exact congrFun (h q s) (.inr k)

end KTheory.ConjugationTwisting
