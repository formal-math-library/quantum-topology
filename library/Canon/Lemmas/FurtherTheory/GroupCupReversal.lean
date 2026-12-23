/-
The commutativity of the cup product of group cochains up to sign and coboundaries.
-/
import Canon.Lemmas.FurtherTheory.GroupCup
import Canon.Lemmas.GroupCohomology.TrivialCup.Reversal

/-!
# The commutativity of the cup product of group cochains

An inhomogeneous simplex `(x₁, …, xₙ)` of a group has the vertices `1, x₁, x₁x₂, …`.  A cochain with
coefficients in a representation has a value on every list of these vertices, moved to the first
vertex of the list.  The reversal of the vertices, with the sign `(-1) ^ (n (n + 1) / 2)`, changes a
cocycle by a coboundary, and it takes a cup product to the cup product of the reversals in the other
order, up to `(-1) ^ (p q)`.

## Main statements

* `FurtherTheory.GroupCupReversal.d_reverseHomotopy`: a cocycle and its reversal differ by a
  coboundary.
* `FurtherTheory.GroupCupReversal.reverse_groupCup`: the reversal of a cup product.
* `FurtherTheory.GroupCupReversal.exists_d_eq_groupCup_sub_comm`: the cup product is commutative up
  to the sign `(-1) ^ (p q)` and coboundaries.
-/

namespace FurtherTheory.GroupCupReversal

open CategoryTheory MonoidalCategory
open SingularSimplex (skip rev fold revSign)
open groupCohomology.TrivialCup hiding reverse
open scoped TensorProduct

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] (A B : Rep.{u} k Γ) {l m n p q : ℕ}

/-- The value of an `m`-cochain on the simplex whose vertices are selected from those of `x` by `φ`,
moved to its first vertex. -/
def onVertices (f : (Fin m → Γ) → A) (x : Fin n → Γ) (φ : ℕ → ℕ) : A :=
  A.ρ (vertexAt x (φ 0)) (f (select m φ x))

/-- The vertex at the start is the unit. -/
theorem vertexAt_zero (x : Fin n → Γ) : vertexAt x 0 = 1 := by
  simp [vertexAt]

/-- All vertices in order give the value on the simplex. -/
theorem onVertices_id (f : (Fin n → Γ) → A) (x : Fin n → Γ) : onVertices A f x id = f x := by
  rw [onVertices, select_id, id, vertexAt_zero, map_one]
  rfl

/-- Selections that agree on the vertices give the same value. -/
theorem onVertices_congr (f : (Fin m → Γ) → A) (x : Fin n → Γ) {φ χ : ℕ → ℕ}
    (h : ∀ i ≤ m, φ i = χ i) : onVertices A f x φ = onVertices A f x χ := by
  rw [onVertices, onVertices, select_congr x h, h 0 (Nat.zero_le m)]

/-- Selecting from a selection. -/
theorem ρ_onVertices_select (f : (Fin l → Γ) → A) (x : Fin n → Γ) {φ : ℕ → ℕ} (χ : ℕ → ℕ)
    (h : ∀ i ≤ l, φ i ≤ m) :
    A.ρ (vertexAt x (χ 0)) (onVertices A f (select m χ x) φ) = onVertices A f x (χ ∘ φ) := by
  rw [onVertices, onVertices, select_select χ x h, vertexAt_select χ x (h 0 (Nat.zero_le l)),
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  rfl

/-- The differential is the alternating sum over the omitted vertices. -/
theorem d_apply_onVertices (f : (Fin n → Γ) → A) (x : Fin (n + 1) → Γ) :
    inhomogeneousCochains.d A n f x =
      ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i • onVertices A f x (skip i) := by
  have hz (i : ℕ) (a : A) : (-1 : ℤ) ^ i • a = (-1 : k) ^ i • a := by
    rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl
  rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i • onVertices A f x (skip i)) (n + 2),
    Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply]
  have h0 : onVertices A f x (skip (0 : Fin (n + 2))) = A.ρ (x 0) (f fun i => x i.succ) := by
    have h1 : vertexAt x (skip (0 : Fin (n + 2)) 0) = x 0 := by
      rw [show skip (0 : Fin (n + 2)) 0 = 0 + 1 from rfl, vertexAt_succ x (Nat.succ_pos n),
        vertexAt_zero, one_mul]
      rfl
    rw [onVertices, h1, ← face_eq_select]
    rfl
  have hs (j : Fin (n + 1)) : onVertices A f x (skip j.succ) = f (Fin.contractNth j (· * ·) x) := by
    have h1 : vertexAt x (skip j.succ 0) = 1 := by
      rw [show skip j.succ 0 = 0 by simp [skip], vertexAt_zero]
    rw [onVertices, h1, ← face_eq_select, map_one]
    rfl
  rw [h0, Fin.val_zero, pow_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, hz, Fin.val_succ]

/-- The reversal of an inhomogeneous cochain. -/
def reverse (f : (Fin n → Γ) → A) (x : Fin n → Γ) : A :=
  revSign n • onVertices A f x (rev n)

/-- The homotopy from the reversal to the identity. -/
def reverseHomotopy (f : (Fin (n + 1) → Γ) → A) (x : Fin n → Γ) : A :=
  ∑ i ∈ Finset.range (n + 1), ((-1) ^ i * revSign (n - i)) • onVertices A f x (fold n i)

/-- A cocycle and its reversal differ by the coboundary of the homotopy. -/
theorem d_reverseHomotopy {f : (Fin (n + 1) → Γ) → A}
    (hf : inhomogeneousCochains.d A (n + 1) f = 0) (x : Fin (n + 1) → Γ) :
    inhomogeneousCochains.d A n (reverseHomotopy A f) x = reverse A f x - f x := by
  have key := SingularSimplex.sum_fold_skip n (onVertices A f x)
    fun φ χ h => onVertices_congr A f x h
  rw [onVertices_id] at key
  have h2 : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 3),
      ((-1) ^ (i + j) * revSign (n + 1 - i)) •
        onVertices A f x (fold (n + 1) i ∘ skip j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : inhomogeneousCochains.d A (n + 1) f (select (n + 1 + 1) (fold (n + 1) i) x) = 0 :=
      congrFun hf _
    rw [d_apply_onVertices] at h0
    have h1 := congrArg (fun a : A => ((-1) ^ i * revSign (n + 1 - i)) •
      A.ρ (vertexAt x (fold (n + 1) i 0)) a) h0
    simp only [map_sum, map_zsmul, map_zero, smul_zero, Finset.smul_sum, smul_smul] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h1
    have hj' := Finset.mem_range.1 hj
    rw [ρ_onVertices_select A f x _ (fun r hr => by simp only [skip]; split_ifs <;> omega), pow_add]
    congr 1
    ring
  rw [h2, add_zero] at key
  rw [reverse, ← key, d_apply_onVertices, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [onVertices, reverseHomotopy, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [map_zsmul, ρ_onVertices_select A f x _ (fun r hr => by simp only [fold]; split_ifs <;> omega),
    smul_smul, pow_add]
  congr 1
  ring

/-- The product of the entries of a selection. -/
theorem prod_select (φ : ℕ → ℕ) (x : Fin n → Γ) :
    (List.ofFn (select m φ x)).prod = (vertexAt x (φ 0))⁻¹ * vertexAt x (φ m) := by
  rw [← vertexAt_select φ x le_rfl, vertexAt, Fin.partialProd, List.take_of_length_le (by simp)]

/-- The reversal of a cup product is the cup product of the reversals in the other order, up to the
sign `(-1) ^ (p * q)`. -/
theorem reverse_groupCup (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (x : Fin (p + q) → Γ) :
    reverse (A ⊗ B) (groupCup A B u v) x =
      (-1 : k) ^ (p * q) • TensorProduct.comm k B A (groupCup B A (reverse B v) (reverse A u)
        fun i => x (i.cast (add_comm q p))) := by
  have hl : onVertices (A ⊗ B) (groupCup A B u v) x (rev (p + q)) =
      (-1 : k) ^ (p * q) • onVertices A u x (rev (p + q)) ⊗ₜ[k]
        onVertices B v x fun i => rev (p + q) (p + i) := by
    have h1 : vertexAt x (rev (p + q) 0) * (List.ofFn (select p (rev (p + q)) x)).prod =
        vertexAt x (rev (p + q) p) := by
      rw [prod_select, mul_inv_cancel_left]
    rw [onVertices, groupCup, map_smul]
    congr 1
    refine (TensorProduct.map_tmul _ _ _ _).trans ?_
    congr 1
    rw [← Module.End.mul_apply, ← map_mul]
    exact congrArg (fun g => B.ρ g _) h1
  have hr : groupCup B A (reverse B v) (reverse A u) (fun i => x (i.cast (add_comm q p))) =
      (-1 : k) ^ (q * p) • (revSign q • onVertices B v x fun i => rev (p + q) (p + i)) ⊗ₜ[k]
        (revSign p • onVertices A u x (rev (p + q))) := by
    have hq : (fun i : Fin q => x ((Fin.castAdd p i).cast (add_comm q p))) = select q id x := by
      funext i
      rw [select, id, id, vertexAt_succ x (show (i : ℕ) < p + q by omega), inv_mul_cancel_left]
      rfl
    have hp : (fun i : Fin p => x ((Fin.natAdd q i).cast (add_comm q p))) =
        select p (fun i => q + i) x := by
      funext i
      rw [select, ← add_assoc, vertexAt_succ x (show q + (i : ℕ) < p + q by omega),
        inv_mul_cancel_left]
      rfl
    rw [groupCup, hq, hp]
    congr 2
    · have h := ρ_onVertices_select B v x (m := q) (φ := rev q) id fun i _ => Nat.sub_le q i
      rw [id, vertexAt_zero, map_one] at h
      rw [reverse]
      congr 1
      refine h.trans (onVertices_congr B v x fun i hi => ?_)
      simp only [Function.comp_apply, id, rev]
      omega
    · have h := ρ_onVertices_select A u x (m := p) (φ := rev p) (fun i => q + i)
        fun i _ => Nat.sub_le p i
      rw [prod_select, id, id, vertexAt_zero, inv_one, one_mul, reverse, map_zsmul]
      congr 1
      refine h.trans (onVertices_congr A u x fun i hi => ?_)
      simp only [Function.comp_apply, rev]
      omega
  have hs : (revSign (p + q) : ℤ) = (-1) ^ (p * q) * revSign p * revSign q :=
    SingularSimplex.revSign_add p q
  rw [reverse, hl, hr, hs, map_smul, TensorProduct.comm_tmul]
  simp only [← Int.cast_smul_eq_zsmul k, TensorProduct.smul_tmul_smul, smul_smul]
  congr 1
  push_cast
  ring

variable {A B}

/-- The reversal of a cocycle is a cocycle. -/
theorem d_reverse {u : (Fin p → Γ) → A} (hu : inhomogeneousCochains.d A p u = 0) :
    inhomogeneousCochains.d A p (reverse A u) = 0 := by
  cases p with
  | zero =>
    have h : reverse A u = u := by
      funext x
      rw [reverse, SingularSimplex.revSign_zero, one_smul, ← onVertices_id A u x]
      exact onVertices_congr A u x fun i hi => by simp [rev]; omega
    rw [h, hu]
  | succ p =>
    have h : reverse A u = u + inhomogeneousCochains.d A p (reverseHomotopy A u) := by
      funext x
      rw [Pi.add_apply, d_reverseHomotopy A hu, add_sub_cancel]
    rw [h]
    have h2 := ConcreteCategory.congr_hom
      (groupCohomology.inhomogeneousCochains.d_comp_d (A := A) p) (reverseHomotopy A u)
    refine (map_add _ _ _).trans ?_
    rw [hu]
    simpa using h2

/-- The product of a coboundary with a cocycle is a coboundary. -/
theorem exists_d_eq_groupCup_d_left (a : (Fin p → Γ) → A) {v : (Fin q → Γ) → B}
    (hv : inhomogeneousCochains.d B q v = 0) (h : p + 1 + q = n + 1) :
    ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (A ⊗ B) n c x =
      groupCup A B (inhomogeneousCochains.d A p a) v fun i => x (i.cast h) := by
  obtain rfl : n = p + q := by omega
  refine ⟨(-1 : k) ^ q • groupCup A B a v, fun x => ?_⟩
  rw [groupCup_d_left A B a v hv, map_smul]
  rfl

/-- The product of a cocycle with a coboundary is a coboundary. -/
theorem exists_d_eq_groupCup_d_right {u : (Fin p → Γ) → A} (b : (Fin q → Γ) → B)
    (hu : inhomogeneousCochains.d A p u = 0) (h : p + (q + 1) = n + 1) :
    ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (A ⊗ B) n c x =
      groupCup A B u (inhomogeneousCochains.d B q b) fun i => x (i.cast h) := by
  obtain rfl : n = p + q := by omega
  exact ⟨groupCup A B u b, fun x => congrFun (groupCup_d_right A B u b hu).symm x⟩

/-- The exchange of the two factors commutes with the differential. -/
theorem d_comm (c : (Fin n → Γ) → B ⊗[k] A) (x : Fin (n + 1) → Γ) :
    inhomogeneousCochains.d (A ⊗ B) n (fun y => TensorProduct.comm k B A (c y)) x =
      TensorProduct.comm k B A (inhomogeneousCochains.d (B ⊗ A) n c x) := by
  have h (g : Γ) (t : B ⊗[k] A) : TensorProduct.comm k B A ((B ⊗ A).ρ g t) =
      (A ⊗ B).ρ g (TensorProduct.comm k B A t) :=
    (TensorProduct.map_comm (A.ρ g) (B.ρ g) t).symm
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum, h]
  simp only [map_smul]

/-- The reversal of a cochain of degree zero is the cochain. -/
theorem reverse_zero (u : (Fin 0 → Γ) → A) : reverse A u = u := by
  funext x
  rw [reverse, SingularSimplex.revSign_zero, one_smul, ← onVertices_id A u x]
  exact onVertices_congr A u x fun i hi => by simp [rev]; omega

/-- **Graded commutativity**: for cocycles `u`, `v` of degrees `p`, `q` the products `u ∪ v` and
`(-1) ^ (p * q) v ∪ u`, with the factors exchanged, differ by a coboundary. -/
theorem exists_d_eq_groupCup_sub_comm {u : (Fin p → Γ) → A} {v : (Fin q → Γ) → B}
    (hu : inhomogeneousCochains.d A p u = 0) (hv : inhomogeneousCochains.d B q v = 0)
    (h : p + q = n + 1) :
    ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (A ⊗ B) n c x =
      groupCup A B u v (fun i => x (i.cast h)) -
        (-1 : k) ^ (p * q) • TensorProduct.comm k B A
          (groupCup B A v u fun i => x (i.cast ((add_comm q p).trans h))) := by
  have h' : q + p = n + 1 := (add_comm q p).trans h
  obtain ⟨c₁, hc₁⟩ : ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (A ⊗ B) n c x =
      (-1 : k) ^ (p * q) • TensorProduct.comm k B A
          (groupCup B A (reverse B v) (reverse A u) fun i => x (i.cast h')) -
        groupCup A B u v fun i => x (i.cast h) := by
    have key (m : ℕ) (hm : p + q = m) :
        inhomogeneousCochains.d (A ⊗ B) m (fun x => groupCup A B u v fun i => x (i.cast hm)) = 0 ∧
          ∀ x : Fin m → Γ, reverse (A ⊗ B) (fun x => groupCup A B u v fun i => x (i.cast hm)) x =
            (-1 : k) ^ (p * q) • TensorProduct.comm k B A (groupCup B A (reverse B v) (reverse A u)
              fun i => x (i.cast ((add_comm q p).trans hm))) := by
      subst hm
      exact ⟨d_groupCup_eq_zero A B u v hu hv, fun x => reverse_groupCup A B u v x⟩
    exact ⟨_, fun x => (d_reverseHomotopy (A ⊗ B) (key _ h).1 x).trans (by rw [(key _ h).2])⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (B ⊗ A) n c x =
      groupCup B A (reverse B v) (reverse A u) (fun i => x (i.cast h')) -
        groupCup B A v (reverse A u) fun i => x (i.cast h') := by
    cases q with
    | zero => exact ⟨0, fun x => by rw [reverse_zero, map_zero, sub_self]; rfl⟩
    | succ q =>
      obtain ⟨c, hc⟩ := exists_d_eq_groupCup_d_left (reverseHomotopy B v) (d_reverse hu) h'
      refine ⟨c, fun x => (hc x).trans ?_⟩
      simp only [groupCup, d_reverseHomotopy B hv, TensorProduct.sub_tmul, smul_sub]
  obtain ⟨c₃, hc₃⟩ : ∃ c, ∀ x : Fin (n + 1) → Γ, inhomogeneousCochains.d (B ⊗ A) n c x =
      groupCup B A v (reverse A u) (fun i => x (i.cast h')) -
        groupCup B A v u fun i => x (i.cast h') := by
    cases p with
    | zero => exact ⟨0, fun x => by rw [reverse_zero, map_zero, sub_self]; rfl⟩
    | succ p =>
      obtain ⟨c, hc⟩ := exists_d_eq_groupCup_d_right (reverseHomotopy A u) hv h'
      refine ⟨c, fun x => (hc x).trans ?_⟩
      simp only [groupCup, d_reverseHomotopy A hu, map_sub, TensorProduct.tmul_sub, smul_sub]
  refine ⟨(-1 : k) ^ (p * q) • (fun y => TensorProduct.comm k B A ((c₂ + c₃) y)) - c₁, fun x => ?_⟩
  have e : inhomogeneousCochains.d (A ⊗ B) n
      ((-1 : k) ^ (p * q) • (fun y => TensorProduct.comm k B A ((c₂ + c₃) y)) - c₁) x =
      (-1 : k) ^ (p * q) • TensorProduct.comm k B A (inhomogeneousCochains.d (B ⊗ A) n c₂ x +
        inhomogeneousCochains.d (B ⊗ A) n c₃ x) - inhomogeneousCochains.d (A ⊗ B) n c₁ x := by
    have e₁ := d_comm (A := A) (B := B) (c₂ + c₃) x
    rw [map_add] at e₁
    rw [map_sub, map_smul]
    exact congrArg (fun t => (-1 : k) ^ (p * q) • t - inhomogeneousCochains.d (A ⊗ B) n c₁ x) e₁
  rw [e, hc₁, hc₂, hc₃, sub_add_sub_cancel, map_sub, smul_sub]
  abel

end FurtherTheory.GroupCupReversal
