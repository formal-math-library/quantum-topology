/-
Crossed maps on free groups and their translates.
-/
import Canon.Lemmas.GroupTheory.Crossing.Displacement
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Crossed maps on free groups

A crossed map over a homomorphism of a free group has any values on the free generators. It is
decided on generators, and may be translated from the right or pushed forward.

## Main definitions

* `CrossingMap.rmul`: right multiplication of formal sums of elements.

## Main results

* `CrossingMap.exists_crossed`, `CrossingMap.IsCrossed.eq_of_eqOn`.
* `CrossingMap.disp_rmul`, `CrossingMap.disp_map`: the displacements of the translated crossed
  maps.
-/

namespace CrossingMap

variable {F G : Type*} [Group F] [Group G]

/-- Crossed maps which agree on generators are equal. -/
theorem IsCrossed.eq_of_eqOn {π : F →* G} {d d' : F → G →₀ ℤ} (hd : IsCrossed π d)
    (hd' : IsCrossed π d') {s : Set F} (hs : Subgroup.closure s = ⊤) (h : ∀ x ∈ s, d x = d' x) :
    d = d' := funext fun x => by
  induction (hs ▸ Subgroup.mem_top x : x ∈ Subgroup.closure s) using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => rw [hd.map_one, hd'.map_one]
  | mul y z _ _ hy hz => rw [hd, hd', hy, hz]
  | inv y _ hy => rw [hd.map_inv, hd'.map_inv, hy]

/-- Sums of crossed maps are crossed. -/
theorem IsCrossed.add {π : F →* G} {d d' : F → G →₀ ℤ} (hd : IsCrossed π d)
    (hd' : IsCrossed π d') : IsCrossed π (d + d') := fun x y => by
  simp only [Pi.add_apply, hd x y, hd' x y, shift_add]
  abel

/-- A crossed map over a homomorphism composed with another. -/
theorem IsCrossed.comp {M : Type*} [Group M] {q : M →* G} {ξ : M → G →₀ ℤ} (hξ : IsCrossed q ξ)
    (p : F →* M) : IsCrossed (q.comp p) (ξ ∘ p) := fun x y => by
  simp [hξ (p x) (p y)]

/-- A crossed map with given values on free generators. -/
theorem exists_crossed {ι : Type*} (π : FreeGroup ι →* G) (v : ι → G →₀ ℤ) :
    ∃ d, IsCrossed π d ∧ ∀ i, d (FreeGroup.of i) = v i := by
  let e : ι → Equiv.Perm (G →₀ ℤ) := fun i =>
    { toFun := fun m => v i + shift (π (FreeGroup.of i)) m
      invFun := fun m => shift (π (FreeGroup.of i))⁻¹ (m + -v i)
      left_inv := fun m => by simp [shift_shift]
      right_inv := fun m => by simp [shift_shift] }
  let E := FreeGroup.lift e
  have hE : ∀ x m, E x m = E x 0 + shift (π x) m := fun x => by
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      intro m
      simp [E, e, shift]
    | inv_of i _ =>
      intro m
      rw [map_inv, map_inv]
      simp only [E, FreeGroup.lift_apply_of, Equiv.Perm.inv_def, e, Equiv.coe_fn_symm_mk, zero_add]
      rw [shift_add, add_comm]
    | mul x y hx hy =>
      intro m
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy m, hx, hx (E y 0), map_mul,
        ← shift_shift, shift_add, add_assoc]
  refine ⟨fun x => E x 0, fun x y => ?_, fun i => ?_⟩
  · show E (x * y) 0 = _
    rw [map_mul, Equiv.Perm.mul_apply, hE]
  · simp [E, e, shift]

/-- Right multiplication of the formal sums of elements. -/
noncomputable def rmul (h : G) (v : G →₀ ℤ) : G →₀ ℤ := v.mapDomain (· * h)

/-- Right and left multiplications commute. -/
theorem shift_rmul (k h : G) (v : G →₀ ℤ) : shift k (rmul h v) = rmul h (shift k v) := by
  simp only [shift, rmul, ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  exact (mul_assoc k y h).symm

/-- Right multiples of crossed maps are crossed. -/
theorem IsCrossed.rmul {π : F →* G} {d : F → G →₀ ℤ} (hd : IsCrossed π d) (h : G) :
    IsCrossed π (CrossingMap.rmul h ∘ d) := fun x y => by
  simp only [Function.comp_apply, hd x y, shift_rmul]
  exact Finsupp.mapDomain_add

/-- Right multiplication moves the cosets of the inverses. -/
theorem cosets_rmul (c h : G) (v : G →₀ ℤ) :
    cosets c (rmul h v) = (cosets c v).mapDomain (h⁻¹ • ·) := by
  simp only [cosets, rmul, ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  simp [mul_inv_rev]

/-- The displacement of a right multiple. -/
theorem disp_rmul (π : F →* G) (b : F) (θ : F ≃* F) (α h : G) (d : F → G →₀ ℤ) :
    disp π b θ α (rmul h ∘ d) = (disp π b θ α d).mapDomain (h⁻¹ • ·) := by
  simp only [disp, pull, Function.comp_apply, shift_rmul, cosets_rmul, Finsupp.mapDomain_add]
  congr 1
  exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (h⁻¹ • ·)) _).symm

variable {K : Type*} [Group K] (q : G →* K)

/-- Crossed maps push forward. -/
theorem IsCrossed.map {π : F →* G} {d : F → G →₀ ℤ} (hd : IsCrossed π d) :
    IsCrossed (q.comp π) fun x => (d x).mapDomain q := fun x y => by
  simp only [hd x y, Finsupp.mapDomain_add, shift, ← Finsupp.mapDomain_comp, MonoidHom.comp_apply]
  congr 1
  apply congrArg (fun f => Finsupp.mapDomain f (d y))
  funext z
  exact map_mul q (π x) z

/-- The map of the cosets of a power under a homomorphism. -/
noncomputable def cosetMap (c : G) : G ⧸ Subgroup.zpowers c → K ⧸ Subgroup.zpowers (q c) :=
  Quotient.map' q fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by simp only at hn ⊢; rw [← map_zpow, hn]; simp⟩

/-- The value on a coset. -/
@[simp] theorem cosetMap_mk (c x : G) :
    cosetMap q c (x : G ⧸ Subgroup.zpowers c) = (q x : K ⧸ Subgroup.zpowers (q c)) := rfl

/-- The displacement of a crossed map pushed forward. -/
theorem disp_map (π : F →* G) (b : F) (θ : F ≃* F) (α : G) (d : F → G →₀ ℤ) :
    disp (q.comp π) b θ (q α) (fun x => (d x).mapDomain q) =
      (disp π b θ α d).mapDomain (cosetMap q (π b)) := by
  have e : ∀ v : G →₀ ℤ,
      cosets (q (π b)) (v.mapDomain q) = (cosets (π b) v).mapDomain (cosetMap q (π b)) := fun v => by
    simp only [cosets, ← Finsupp.mapDomain_comp]
    congr 1
    funext y
    simp [map_inv]
  have e' : shift (q α)⁻¹ ((d (θ b)).mapDomain q) = (shift α⁻¹ (d (θ b))).mapDomain q := by
    simp only [shift, ← Finsupp.mapDomain_comp]
    congr 1
    funext y
    simp
  show cosets (q (π b)) (shift (q α)⁻¹ ((d (θ b)).mapDomain q)) +
      -cosets (q (π b)) ((d b).mapDomain q) = _
  rw [e', e, e, disp, pull, Finsupp.mapDomain_add]
  congr 1
  exact (map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (cosetMap q (π b))) _).symm

end CrossingMap
