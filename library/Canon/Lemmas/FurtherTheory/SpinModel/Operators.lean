/-
The operators of cups, caps and one-boxes in a spin model.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Pi

/-!
# The operators of a spin model

The spins of the shaded regions of a row of strings, read from the left, form a sequence; entries
beyond the row are carried along.  A slice of a tangle acts on the functions of such sequences.  An
extremum in an unshaded region creates or ends a shaded region, one in a shaded region joins two
shaded regions or cuts one, and a one-box multiplies by a function of the spin on its right.
This file has the operators and their relations.

## Main definitions

* `FurtherTheory.SpinModel.endOp`, `FurtherTheory.SpinModel.joinOp`: the minima.
* `FurtherTheory.SpinModel.startOp`, `FurtherTheory.SpinModel.cutOp`: the maxima.
* `FurtherTheory.SpinModel.boxOp`: the one-boxes.
-/

noncomputable section

namespace FurtherTheory.SpinModel

variable {K : Type*} [CommRing K] {I : Type*}

/-- The sequence without the entry `j`. -/
def drop (j : ℕ) (r : ℕ → I) : ℕ → I :=
  fun n => if n < j then r n else r (n + 1)

/-- The sequence with the entry `j` repeated. -/
def double (j : ℕ) (r : ℕ → I) : ℕ → I :=
  fun n => if n ≤ j then r n else r (n - 1)

/-- The sequence with the entry `c` inserted at the place `j`. -/
def put (j : ℕ) (c : I) (r : ℕ → I) : ℕ → I :=
  fun n => if n < j then r n else if n = j then c else r (n - 1)

theorem drop_put (j : ℕ) (c : I) (r : ℕ → I) : drop j (put j c r) = r := funext fun n => by
  simp only [drop, put]
  split_ifs <;> first | rfl | omega

theorem drop_double (j : ℕ) (r : ℕ → I) : drop j (double j r) = r := funext fun n => by
  simp only [drop, double]
  split_ifs <;> first | rfl | omega

theorem drop_succ_double (j : ℕ) (r : ℕ → I) : drop (j + 1) (double j r) = r := funext fun n => by
  simp only [drop, double]
  split_ifs <;> first | rfl | omega

/-- A minimum in an unshaded region, where the shaded region `j` ends. -/
def endOp (t : K) (j : ℕ) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K :=
  t • LinearMap.funLeft K K (drop j)

/-- A maximum in a shaded region `j`, which is cut into two regions with one spin. -/
def cutOp (t : K) (j : ℕ) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K :=
  t • LinearMap.funLeft K K (double j)

/-- A maximum in an unshaded region, where a shaded region `j` starts with any spin. -/
def startOp [Fintype I] (t : K) (j : ℕ) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K :=
  t • ∑ c : I, LinearMap.funLeft K K (put j c)

/-- Multiplication by a function of the spin of the region `j`: a box on the string on its left. -/
def boxOp (x : I → K) (j : ℕ) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K :=
  LinearMap.mulLeft K fun r => x (r j)

/-- A minimum in a shaded region, where the regions `j` and `j + 1` are joined and must have the
same spin. -/
def joinOp [DecidableEq I] (t : K) (j : ℕ) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K :=
  t • (LinearMap.mulLeft K fun r => if r j = r (j + 1) then 1 else 0) ∘ₗ
    LinearMap.funLeft K K (drop j)

theorem endOp_apply (t : K) (j : ℕ) (f : (ℕ → I) → K) (r : ℕ → I) :
    endOp t j f r = t * f (drop j r) :=
  rfl

theorem cutOp_apply (t : K) (j : ℕ) (f : (ℕ → I) → K) (r : ℕ → I) :
    cutOp t j f r = t * f (double j r) :=
  rfl

theorem startOp_apply [Fintype I] (t : K) (j : ℕ) (f : (ℕ → I) → K) (r : ℕ → I) :
    startOp t j f r = t * ∑ c : I, f (put j c r) := by
  simp [startOp, LinearMap.sum_apply, LinearMap.funLeft_apply]

theorem boxOp_apply (x : I → K) (j : ℕ) (f : (ℕ → I) → K) (r : ℕ → I) :
    boxOp x j f r = x (r j) * f r :=
  rfl

theorem joinOp_apply [DecidableEq I] (t : K) (j : ℕ) (f : (ℕ → I) → K) (r : ℕ → I) :
    joinOp t j f r = t * ((if r j = r (j + 1) then 1 else 0) * f (drop j r)) :=
  rfl

/-! ### Operators on the later entries -/

/-- The first `m` entries of `r` followed by the sequence `u`. -/
def glue (m : ℕ) (r u : ℕ → I) : ℕ → I :=
  fun n => if n < m then r n else u (n - m)

/-- The sequence from the entry `m` on. -/
def tail (m : ℕ) (r : ℕ → I) : ℕ → I :=
  fun n => r (m + n)

theorem tail_glue (m : ℕ) (r u : ℕ → I) : tail m (glue m r u) = u :=
  funext fun n => (if_neg (by omega)).trans (congrArg u (by omega))

theorem glue_glue (m : ℕ) (r u v : ℕ → I) : glue m (glue m r u) v = glue m r v := by
  funext n
  simp only [glue]
  split_ifs <;> rfl

/-- The operator `T` applied to the entries from `m` on. -/
def tailOp (m : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K where
  toFun f r := T (fun u => f (glue m r u)) (tail m r)
  map_add' f _ := funext fun r => congrFun (map_add T (fun u => f (glue m r u)) _) (tail m r)
  map_smul' c f := funext fun r => congrFun (map_smul T c fun u => f (glue m r u)) (tail m r)

theorem tailOp_apply (m : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) (f : (ℕ → I) → K) (r : ℕ → I) :
    tailOp m T f r = T (fun u => f (glue m r u)) (tail m r) :=
  rfl

theorem tailOp_zero (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) : tailOp 0 T = T := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : tail 0 r = r := funext fun n => congrArg r (Nat.zero_add n)
  rw [tailOp_apply, h]
  rfl

theorem tailOp_id (m : ℕ) : tailOp m (LinearMap.id : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) =
    LinearMap.id := by
  refine LinearMap.ext fun f => funext fun r => congrArg f (funext fun n => ?_)
  simp only [glue, tail]
  split_ifs <;> first | rfl | exact congrArg r (by omega)

theorem tailOp_comp (m : ℕ) (T T' : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) :
    tailOp m (T ∘ₗ T') = tailOp m T ∘ₗ tailOp m T' := by
  refine LinearMap.ext fun f => funext fun r => ?_
  simp only [LinearMap.comp_apply, tailOp_apply, glue_glue, tail_glue]

theorem tailOp_endOp (t : K) (m j : ℕ) : tailOp m (endOp (I := I) t j) = endOp t (m + j) := by
  refine LinearMap.ext fun f => funext fun r => congrArg (t * f ·) (funext fun n => ?_)
  simp only [glue, tail, drop]
  split_ifs <;> first | rfl | omega | exact congrArg r (by omega)

theorem tailOp_cutOp (t : K) (m j : ℕ) : tailOp m (cutOp (I := I) t j) = cutOp t (m + j) := by
  refine LinearMap.ext fun f => funext fun r => congrArg (t * f ·) (funext fun n => ?_)
  simp only [glue, tail, double]
  split_ifs <;> first | rfl | omega | exact congrArg r (by omega)

theorem tailOp_boxOp (x : I → K) (m j : ℕ) : tailOp m (boxOp x j) = boxOp x (m + j) := by
  refine LinearMap.ext fun f => funext fun r => congrArg (x (r (m + j)) * f ·) (funext fun n => ?_)
  simp only [glue, tail]
  split_ifs <;> first | rfl | exact congrArg r (by omega)

theorem tailOp_startOp [Fintype I] (t : K) (m j : ℕ) :
    tailOp m (startOp (I := I) t j) = startOp t (m + j) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  rw [tailOp_apply, startOp_apply, startOp_apply]
  refine congrArg (t * ·) (Finset.sum_congr rfl fun c _ => congrArg f (funext fun n => ?_))
  simp only [glue, tail, put]
  split_ifs <;> first | rfl | omega | exact congrArg r (by omega)

theorem tailOp_joinOp [DecidableEq I] (t : K) (m j : ℕ) :
    tailOp m (joinOp (I := I) t j) = joinOp t (m + j) := by
  refine LinearMap.ext fun f => funext fun r => ?_
  rw [tailOp_apply, joinOp_apply, joinOp_apply]
  refine congrArg (fun u => t * ((if r (m + j) = r (m + j + 1) then 1 else 0) * f u))
    (funext fun n => ?_)
  simp only [glue, tail, drop]
  split_ifs <;> first | rfl | omega | exact congrArg r (by omega)

/-- The operator does not change the first entry: it commutes with the multiplication by functions
of this entry. -/
def IsDiagonal (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) : Prop :=
  ∀ (x : I → K) (f : (ℕ → I) → K) (r : ℕ → I), T (fun u => x (u 0) * f u) r = x (r 0) * T f r

/-- An operator on the later entries does not change the first one. -/
theorem isDiagonal_tailOp {m : ℕ} (hm : 0 < m) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) :
    IsDiagonal (tailOp m T) := fun x f r => by
  have h : ∀ u, glue m r u 0 = r 0 := fun u => if_pos hm
  simp only [tailOp_apply, h]
  exact congrFun (map_smul T (x (r 0)) fun u => f (glue m r u)) (tail m r)

theorem isDiagonal_boxOp (x : I → K) (j : ℕ) : IsDiagonal (boxOp x j) := fun y f r => by
  rw [boxOp_apply, boxOp_apply, mul_left_comm]

theorem isDiagonal_cutOp (t : K) (j : ℕ) : IsDiagonal (cutOp (I := I) t j) := fun x f r => by
  rw [cutOp_apply, cutOp_apply, mul_left_comm]
  rfl

theorem isDiagonal_joinOp [DecidableEq I] (t : K) (j : ℕ) : IsDiagonal (joinOp (I := I) t j) :=
  fun x f r => by
    rw [joinOp_apply, joinOp_apply]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · by_cases h : r 0 = r (0 + 1)
      · have : drop 0 r 0 = r 0 := h.symm
        rw [this]
        ring
      · simp [h]
    · have : drop j r 0 = r 0 := if_pos hj
      rw [this]
      ring

/-- The end of a region commutes with what happens on its right. -/
theorem endOp_comp_tailOp (t : K) (j : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) :
    endOp t j ∘ₗ tailOp j T = tailOp (j + 1) T ∘ₗ endOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : tail j (drop j r) = tail (j + 1) r := by
    funext n
    simp only [tail, drop]
    split_ifs <;> first | omega | exact congrArg r (by omega)
  have h₂ : ∀ u, drop j (glue (j + 1) r u) = glue j (drop j r) u := fun u => by
    funext n
    simp only [glue, drop]
    split_ifs <;> first | rfl | omega | exact congrArg u (by omega)
  simp only [LinearMap.comp_apply, tailOp_apply, endOp_apply, h₁, h₂]
  exact (congrFun (map_smul T t fun u => f (glue j (drop j r) u)) (tail (j + 1) r)).symm

/-- The start of a region commutes with what happens on its right. -/
theorem startOp_comp_tailOp [Fintype I] (t : K) (j : ℕ) (T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K) :
    startOp t j ∘ₗ tailOp (j + 1) T = tailOp j T ∘ₗ startOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : ∀ c, tail (j + 1) (put j c r) = tail j r := fun c => by
    funext n
    simp only [tail, put]
    split_ifs <;> first | omega | exact congrArg r (by omega)
  have h₂ : ∀ c u, put j c (glue j r u) = glue (j + 1) (put j c r) u := fun c u => by
    funext n
    simp only [glue, put]
    split_ifs <;> first | rfl | omega | exact congrArg u (by omega)
  simp only [LinearMap.comp_apply, tailOp_apply, startOp_apply, h₁, h₂]
  have h : (fun u => t * ∑ c, f (glue (j + 1) (put j c r) u)) =
      t • ∑ c, fun u => f (glue (j + 1) (put j c r) u) := by
    funext u
    simp
  rw [h, map_smul, map_sum]
  simp

/-- An operator that keeps the first entry only sees the functions at sequences with this entry. -/
theorem IsDiagonal.congr {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K} (hT : IsDiagonal T)
    {f g : (ℕ → I) → K} {r : ℕ → I} (h : ∀ u : ℕ → I, u 0 = r 0 → f u = g u) :
    T f r = T g r := by
  classical
  have hf : ∀ f : (ℕ → I) → K, T f r = T (fun u => (if u 0 = r 0 then 1 else 0) * f u) r :=
    fun f => by
      rw [hT (fun c => if c = r 0 then 1 else 0) f r, if_pos rfl, one_mul]
  rw [hf f, hf g]
  refine congrArg (T · r) (funext fun u => ?_)
  split_ifs with hu
  · rw [h u hu]
  · rw [zero_mul, zero_mul]

/-- The union of two regions commutes with what happens on their right. -/
theorem joinOp_comp_tailOp [DecidableEq I] (t : K) (j : ℕ)
    {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K} (hT : IsDiagonal T) :
    joinOp t j ∘ₗ tailOp j T = tailOp (j + 1) T ∘ₗ joinOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : tail j (drop j r) = tail (j + 1) r := by
    funext n
    simp only [tail, drop]
    split_ifs <;> first | omega | exact congrArg r (by omega)
  have h₂ : ∀ u, drop j (glue (j + 1) r u) = glue j (drop j r) u := fun u => by
    funext n
    simp only [glue, drop]
    split_ifs <;> first | rfl | omega | exact congrArg u (by omega)
  have h₃ : ∀ u, glue (j + 1) r u j = r j := fun u => if_pos (Nat.lt_succ_self j)
  have h₄ : ∀ u, glue (j + 1) r u (j + 1) = u 0 := fun u =>
    (if_neg (lt_irrefl _)).trans (congrArg u (Nat.sub_self _))
  simp only [LinearMap.comp_apply, tailOp_apply, joinOp_apply, h₁, h₂, h₃, h₄]
  have h := hT (fun c => t * if r j = c then 1 else 0) (fun u => f (glue j (drop j r) u))
    (tail (j + 1) r)
  simp only [mul_assoc] at h
  exact h.symm

/-- The cut of a region commutes with what happens on its right. -/
theorem cutOp_comp_tailOp (t : K) (j : ℕ) {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K}
    (hT : IsDiagonal T) : cutOp t j ∘ₗ tailOp (j + 1) T = tailOp j T ∘ₗ cutOp t j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h₁ : tail (j + 1) (double j r) = tail j r := by
    funext n
    simp only [tail, double]
    split_ifs <;> first | omega | exact congrArg r (by omega)
  simp only [LinearMap.comp_apply, tailOp_apply, cutOp_apply, h₁]
  refine Eq.trans ?_ (congrFun (map_smul T t fun u => f (double j (glue j r u))) (tail j r)).symm
  refine congrArg (t * ·) (hT.congr fun u hu => congrArg f (funext fun n => ?_))
  have hu' : r j = u 0 := hu.symm
  simp only [glue, double]
  split_ifs <;> first | rfl | omega | exact congrArg u (by omega) | skip
  obtain rfl : n = j := by omega
  rw [hu']
  exact congrArg u (by omega)

/-- A box on the left of a region commutes with what happens on the right. -/
theorem boxOp_comp_tailOp (x : I → K) (j : ℕ) {T : ((ℕ → I) → K) →ₗ[K] (ℕ → I) → K}
    (hT : IsDiagonal T) : boxOp x j ∘ₗ tailOp j T = tailOp j T ∘ₗ boxOp x j := by
  refine LinearMap.ext fun f => funext fun r => ?_
  have h : ∀ u, glue j r u j = u 0 := fun u =>
    (if_neg (lt_irrefl _)).trans (congrArg u (Nat.sub_self _))
  simp only [LinearMap.comp_apply, tailOp_apply, boxOp_apply, h]
  exact (hT x (fun u => f (glue j r u)) (tail j r)).symm

end FurtherTheory.SpinModel

end
