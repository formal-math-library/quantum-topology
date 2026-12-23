/-
Two-cocycles of a surface group that vanish on the fundamental chain are coboundaries.
-/
import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Mathlib.GroupTheory.Perm.Basic

/-!
# Two-cocycles of a surface group

A two-cocycle with trivial coefficients gives a lift of every group element to a permutation of
the product of the group and the coefficients; the lifts multiply up to translations.  For a
surface group the lift of the relator is the translation by the value of the cocycle on the
fundamental chain, so the lifts can be corrected to a homomorphism when this value is `0`.

## Main results

* `Goldman.exists_primitive_of_handleSum_eq_zero`: the primitive.
-/

open scoped commutatorElement

namespace Goldman

variable {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] {g : ℕ}

/-- The translation of the coefficients by `s` after the lift of `x` along the two-cocycle `f`. -/
def cocycleLift (f : Γ → Γ → M) (s : M) (x : Γ) : Equiv.Perm (M × Γ) where
  toFun p := (s + p.1 + f x p.2, x * p.2)
  invFun p := (p.1 - s - f x (x⁻¹ * p.2), x⁻¹ * p.2)
  left_inv p := by
    simp only [inv_mul_cancel_left]
    exact Prod.ext (by abel_nf) rfl
  right_inv p := by
    simp only [mul_inv_cancel_left]
    exact Prod.ext (by abel_nf) rfl

variable {f : Γ → Γ → M} (hf : ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y)
  (h1 : f 1 1 = 0)

include hf h1 in
/-- A normalised cocycle vanishes when the first argument is `1`. -/
theorem cocycle_one_left (y : Γ) : f 1 y = 0 := by
  have h := hf 1 1 y
  rw [one_mul, one_mul, h1] at h
  exact add_left_cancel h

include hf h1 in
/-- A normalised cocycle vanishes when the second argument is `1`. -/
theorem cocycle_one_right (x : Γ) : f x 1 = 0 := by
  have h := hf x 1 1
  rw [one_mul, mul_one, h1, zero_add] at h
  exact add_eq_left.1 h.symm

include hf in
/-- The product of two lifts. -/
theorem cocycleLift_mul (s t : M) (x y : Γ) :
    cocycleLift f s x * cocycleLift f t y = cocycleLift f (s + t + f x y) (x * y) := by
  refine Equiv.ext fun p => Prod.ext ?_ (mul_assoc x y p.2).symm
  show s + (t + p.1 + f y p.2) + f x (y * p.2) = s + t + f x y + p.1 + f (x * y) p.2
  have h := hf x y p.2
  calc s + (t + p.1 + f y p.2) + f x (y * p.2) = s + t + p.1 + (f y p.2 + f x (y * p.2)) := by abel
    _ = _ := by rw [h]; abel

include hf h1 in
/-- The lift of `1` is the identity. -/
theorem cocycleLift_one : cocycleLift f 0 (1 : Γ) = 1 := by
  refine Equiv.ext fun p => Prod.ext ?_ (one_mul p.2)
  show (0 : M) + p.1 + f 1 p.2 = p.1
  rw [cocycle_one_left hf h1, zero_add, add_zero]

include hf h1 in
/-- The inverse of a lift. -/
theorem cocycleLift_inv (s : M) (x : Γ) :
    (cocycleLift f s x)⁻¹ = cocycleLift f (-s - f x x⁻¹) x⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [cocycleLift_mul hf, mul_inv_cancel, ← cocycleLift_one hf h1]
  congr 1
  abel

include hf h1 in
/-- The product of the commutators of the lifts is the translation by the value on the chain of
the relator, up to the part already passed. -/
theorem commutatorPrefix_cocycleLift (a b : Fin g → Γ) :
    commutatorPrefix (fun i => cocycleLift f 0 (a i)) (fun i => cocycleLift f 0 (b i)) g =
      cocycleLift f (handleSum a b f) (commutatorPrefix a b g) := by
  suffices h : ∀ k ≤ g, commutatorPrefix (fun i => cocycleLift f 0 (a i))
      (fun i => cocycleLift f 0 (b i)) k = cocycleLift f
        (∑ i ∈ Finset.univ.filter (fun i : Fin g => (i : ℕ) < k),
          (f (commutatorPrefix a b i) (a i) + f (commutatorPrefix a b i * a i) (b i) +
            f (commutatorPrefix a b i * a i * b i) (a i)⁻¹ +
            f (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)⁻¹ -
            f (a i) (a i)⁻¹ - f (b i) (b i)⁻¹)) (commutatorPrefix a b k) by
    rw [h g le_rfl, handleSum]
    congr 1
    rw [Finset.filter_true_of_mem fun i _ => i.isLt]
  intro k
  induction k with
  | zero => intro _; simp [cocycleLift_one hf h1]
  | succ k ih =>
    intro hk
    obtain ⟨i, rfl⟩ : ∃ i : Fin g, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    have hfilter : Finset.univ.filter (fun j : Fin g => (j : ℕ) < i + 1) =
        insert i (Finset.univ.filter fun j : Fin g => (j : ℕ) < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [commutatorPrefix_succ, commutatorPrefix_succ, ih (Nat.le_of_succ_le hk), hfilter,
      Finset.sum_insert (by simp), commutatorElement_def, commutatorElement_def,
      cocycleLift_inv hf h1, cocycleLift_inv hf h1]
    simp only [← mul_assoc]
    rw [cocycleLift_mul hf, cocycleLift_mul hf, cocycleLift_mul hf, cocycleLift_mul hf]
    congr 1
    abel

/-- **A two-cocycle of a surface group that vanishes on the fundamental chain is a
coboundary.** -/
theorem exists_primitive_of_handleSum_eq_zero {f : SurfaceGroup g → SurfaceGroup g → M}
    (hf : ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) (h1 : f 1 1 = 0)
    (h0 : handleSum (surfaceA g) (surfaceB g) f = 0) :
    ∃ h : SurfaceGroup g → M, h 1 = 0 ∧ ∀ x y, f x y = h x + h y - h (x * y) := by
  let L : Fin g ⊕ Fin g → Equiv.Perm (M × SurfaceGroup g) := fun i =>
    cocycleLift f 0 (PresentedGroup.of i)
  have hrel : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift L r = 1 := by
    rintro r rfl
    have h := commutatorPrefix_cocycleLift hf h1 (surfaceA g) (surfaceB g)
    rw [h0, commutatorPrefix_surface, cocycleLift_one hf h1, commutatorPrefix_self] at h
    rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn, ← h]
    simp [L, surfaceA, surfaceB, Function.comp_def, map_commutatorElement]
  let Φ : SurfaceGroup g →* Equiv.Perm (M × SurfaceGroup g) := PresentedGroup.toGroup hrel
  have hΦ : ∀ x, ∃ s, Φ x = cocycleLift f s x := fun x =>
    Subgroup.closure_induction (p := fun x _ => ∃ s, Φ x = cocycleLift f s x)
      (by
        rintro _ ⟨i, rfl⟩
        exact ⟨0, by simp [Φ, L]⟩)
      ⟨0, by rw [map_one, cocycleLift_one hf h1]⟩
      (by
        rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t + f x y, by rw [map_mul, hs, ht, cocycleLift_mul hf]⟩)
      (by
        rintro x - ⟨s, hs⟩
        exact ⟨-s - f x x⁻¹, by rw [map_inv, hs, cocycleLift_inv hf h1]⟩)
      (show x ∈ Subgroup.closure (Set.range PresentedGroup.of) from
        (PresentedGroup.closure_range_of _).symm ▸ Subgroup.mem_top x)
  choose σ hσ using hΦ
  have hval : ∀ (s : M) x, (cocycleLift f s x (0, 1)).1 = s := fun s x => by
    show s + 0 + f x 1 = s
    rw [cocycle_one_right hf h1, add_zero, add_zero]
  have hσmul : ∀ x y, σ (x * y) = σ x + σ y + f x y := fun x y => by
    rw [← hval (σ (x * y)) (x * y), ← hσ, map_mul, hσ, hσ, cocycleLift_mul hf, hval]
  refine ⟨fun x => -σ x, ?_, fun x y => by simp only [hσmul]; abel⟩
  have h := hσmul 1 1
  rw [one_mul, h1, add_zero] at h
  simpa using h

end Goldman
