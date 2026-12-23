/-
The displacement of a loop by automorphisms that are inner on a quotient.
-/
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The displacement of a loop

Let `π : F →* G` and let `d : F → (G →₀ ℤ)` be a crossed map over `π`. An automorphism `θ` of
`F` over conjugation by `α` turns `d` into the crossed map `x ↦ α⁻¹ • d (θ x)`, and displaces an
element `b` by the sum of cosets of `π b` read off from the difference of the two values at `b`.
The displacement is additive along products, it vanishes if `θ` carries `b` to a conjugate of
itself, and it forgets crossed maps which factor through a quotient on which `θ` is inner.

## Main definitions

* `CrossingMap.IsCrossed`, `CrossingMap.Covers`, `CrossingMap.pull`, `CrossingMap.disp`.

## Main results

* `CrossingMap.disp_mul`, `CrossingMap.disp_conj`: the displacement of products and conjugates.
* `CrossingMap.disp_eq_zero`: the displacement of a map which keeps the class of `b`.
* `CrossingMap.disp_comp_of_inner`: it depends only on the values off the middle quotient.
-/

namespace CrossingMap

variable {F G : Type*} [Group F] [Group G]

/-- Left multiplication of the formal sums of elements. -/
noncomputable def shift (h : G) (v : G →₀ ℤ) : G →₀ ℤ := v.mapDomain (h * ·)

/-- Left multiplications compose. -/
theorem shift_shift (h k : G) (v : G →₀ ℤ) : shift h (shift k v) = shift (h * k) v := by
  rw [shift, shift, shift, ← Finsupp.mapDomain_comp]
  congr 1
  funext y
  exact (mul_assoc h k y).symm

/-- Multiplication by one does nothing. -/
@[simp] theorem shift_one (v : G →₀ ℤ) : shift (1 : G) v = v := by
  simp only [shift, one_mul]
  exact Finsupp.mapDomain_id

/-- Left multiplication is additive. -/
theorem shift_add (h : G) (v w : G →₀ ℤ) : shift h (v + w) = shift h v + shift h w :=
  Finsupp.mapDomain_add

/-- Left multiplication commutes with negation. -/
theorem shift_neg (h : G) (v : G →₀ ℤ) : shift h (-v) = -shift h v :=
  map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ) (h * ·)) v

/-- The cosets of the inverses. -/
noncomputable def cosets (c : G) (v : G →₀ ℤ) : G ⧸ Subgroup.zpowers c →₀ ℤ :=
  v.mapDomain fun h => ((h⁻¹ : G) : G ⧸ Subgroup.zpowers c)

/-- Taking cosets is additive. -/
theorem cosets_add (c : G) (v w : G →₀ ℤ) : cosets c (v + w) = cosets c v + cosets c w :=
  Finsupp.mapDomain_add

/-- Taking cosets commutes with negation. -/
theorem cosets_neg (c : G) (v : G →₀ ℤ) : cosets c (-v) = -cosets c v :=
  map_neg (Finsupp.mapDomain.addMonoidHom (M := ℤ)
    fun h : G => ((h⁻¹ : G) : G ⧸ Subgroup.zpowers c)) v

/-- Taking cosets forgets multiplication by powers of the element. -/
theorem cosets_shift (c : G) {h : G} (hh : h ∈ Subgroup.zpowers c) (v : G →₀ ℤ) :
    cosets c (shift h v) = cosets c v := by
  rw [cosets, shift, ← Finsupp.mapDomain_comp, cosets]
  congr 1
  funext y
  show (((h * y)⁻¹ : G) : G ⧸ Subgroup.zpowers c) = ((y⁻¹ : G) : G ⧸ Subgroup.zpowers c)
  rw [QuotientGroup.eq]
  simpa using hh

/-- A crossed map over a homomorphism. -/
def IsCrossed (π : F →* G) (d : F → G →₀ ℤ) : Prop :=
  ∀ x y, d (x * y) = d x + shift (π x) (d y)

namespace IsCrossed

variable {π : F →* G} {d : F → G →₀ ℤ} (hd : IsCrossed π d)
include hd

/-- A crossed map vanishes at one. -/
theorem map_one : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, _root_.map_one, shift_one] at h
  simpa using h

/-- The value at an inverse. -/
theorem map_inv (x : F) : d x⁻¹ = -shift (π x)⁻¹ (d x) := by
  have h := hd x⁻¹ x
  rw [inv_mul_cancel, hd.map_one, _root_.map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The value at a conjugate. -/
theorem map_conj (c x : F) :
    d (c * x * c⁻¹) = d c + shift (π c) (d x) + -shift (π (c * x * c⁻¹)) (d c) := by
  rw [hd, hd, hd.map_inv, shift_neg, shift_shift]
  simp only [_root_.map_mul, _root_.map_inv]

end IsCrossed

/-- The map lies over the conjugation by an element. -/
def Covers (π : F →* G) (θ : F ≃* F) (α : G) : Prop := ∀ x, π (θ x) = α * π x * α⁻¹

/-- Products lie over products. -/
theorem Covers.trans {π : F →* G} {θ θ' : F ≃* F} {α α' : G} (h : Covers π θ α)
    (h' : Covers π θ' α') : Covers π (θ'.trans θ) (α * α') := fun x => by
  show π (θ (θ' x)) = _
  rw [h, h']
  group

/-- Inverses lie over inverses. -/
theorem Covers.symm {π : F →* G} {θ : F ≃* F} {α : G} (h : Covers π θ α) :
    Covers π θ.symm α⁻¹ := fun x => by
  have e := h (θ.symm x)
  rw [MulEquiv.apply_symm_apply] at e
  rw [e]
  group

/-- The crossed map carried back along a map over a conjugation. -/
noncomputable def pull (θ : F ≃* F) (α : G) (d : F → G →₀ ℤ) : F → G →₀ ℤ :=
  fun x => shift α⁻¹ (d (θ x))

/-- A map over a conjugation carries crossed maps to crossed maps. -/
theorem IsCrossed.pull {π : F →* G} {d : F → G →₀ ℤ} (hd : IsCrossed π d) {θ : F ≃* F} {α : G}
    (h : Covers π θ α) : IsCrossed π (CrossingMap.pull θ α d) := fun x y => by
  simp only [CrossingMap.pull, _root_.map_mul, hd (θ x), shift_add, shift_shift, h x]
  congr 2
  group

/-- The displacement of `b`. -/
noncomputable def disp (π : F →* G) (b : F) (θ : F ≃* F) (α : G) (d : F → G →₀ ℤ) :
    G ⧸ Subgroup.zpowers (π b) →₀ ℤ :=
  cosets (π b) (pull θ α d b) + -cosets (π b) (d b)

variable {π : F →* G} {b : F}

/-- **Displacements of products.** -/
theorem disp_mul (θ θ' : F ≃* F) (α α' : G) (d : F → G →₀ ℤ) :
    disp π b (θ'.trans θ) (α * α') d = disp π b θ α d + disp π b θ' α' (pull θ α d) := by
  have e : pull (θ'.trans θ) (α * α') d b = pull θ' α' (pull θ α d) b := by
    simp [pull, shift_shift, mul_inv_rev]
  simp only [disp, e]
  abel

/-- The identity displaces nothing. -/
theorem disp_refl (d : F → G →₀ ℤ) : disp π b (MulEquiv.refl F) 1 d = 0 := by
  simp [disp, pull]

/-- The displacement of an inverse. -/
theorem disp_symm (θ : F ≃* F) (α : G) (d : F → G →₀ ℤ) :
    disp π b θ.symm α⁻¹ (pull θ α d) = -disp π b θ α d := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← disp_mul, MulEquiv.symm_trans_self, mul_inv_cancel, disp_refl]

/-- **The displacement of a conjugate.** If the conjugating map displaces no crossed map then the
conjugate displaces as the map in the middle does the carried back crossed map. -/
theorem disp_conj {φ θ : F ≃* F} {ζ α : G} {d : F → G →₀ ℤ}
    (hd : disp π b φ ζ d = 0) (hd' : disp π b φ ζ (pull φ.symm ζ⁻¹ (pull θ α (pull φ ζ d))) = 0) :
    disp π b ((φ.symm.trans θ).trans φ) (ζ * (α * ζ⁻¹)) d = disp π b θ α (pull φ ζ d) := by
  rw [disp_mul, hd, zero_add, disp_mul]
  have h := disp_symm (π := π) (b := b) φ ζ (pull φ.symm ζ⁻¹ (pull θ α (pull φ ζ d)))
  have e : pull φ ζ (pull φ.symm ζ⁻¹ (pull θ α (pull φ ζ d))) = pull θ α (pull φ ζ d) :=
    funext fun x => by simp [pull, shift_shift]
  rw [hd', neg_zero, e] at h
  rw [h, add_zero]

/-- **A map keeping the class of `b` displaces nothing**, if the crossed map vanishes at `b` or
only powers of its image commute with it. -/
theorem disp_eq_zero {d : F → G →₀ ℤ} (hd : IsCrossed π d) {θ : F ≃* F} {α : G}
    (hθ : Covers π θ α) {c : F} (hc : θ b = c * b * c⁻¹)
    (h : d b = 0 ∨ ∀ z, Commute z (π b) → z ∈ Subgroup.zpowers (π b)) :
    disp π b θ α d = 0 := by
  have hcov : π c * π b * (π c)⁻¹ = α * π b * α⁻¹ := by rw [← hθ b, hc]; simp
  have hz : Commute (α⁻¹ * π c) (π b) := by
    rw [commute_iff_eq]
    calc α⁻¹ * π c * π b = α⁻¹ * (π c * π b * (π c)⁻¹) * π c := by group
      _ = α⁻¹ * (α * π b * α⁻¹) * π c := by rw [hcov]
      _ = π b * (α⁻¹ * π c) := by group
  have h1 : pull θ α d b =
      shift α⁻¹ (d c) + shift (α⁻¹ * π c) (d b) + -shift (π b) (shift α⁻¹ (d c)) := by
    rw [pull, hc, hd.map_conj, shift_add, shift_add, shift_neg, shift_shift, shift_shift,
      shift_shift, _root_.map_mul, _root_.map_mul, _root_.map_inv, hcov]
    congr 3
    group
  rw [disp, h1, cosets_add, cosets_add, cosets_neg, cosets_shift _ (Subgroup.mem_zpowers _)]
  rcases h with h | h
  · have h0 : shift (α⁻¹ * π c) (0 : G →₀ ℤ) = 0 := Finsupp.mapDomain_zero
    rw [h, h0]
    abel
  · rw [cosets_shift _ (h _ hz)]
    abel

/-- A crossed map through a middle quotient on which the map is inner is not seen. -/
theorem disp_comp_of_inner {M : Type*} [Group M] {p : F →* M} {q : M →* G} {ξ : M → G →₀ ℤ}
    (hξ : IsCrossed q ξ) {θ : F ≃* F} {w : M} (hθ : ∀ x, p (θ x) = w * p x * w⁻¹)
    : disp (q.comp p) b θ (q w) (ξ ∘ p) = 0 := by
  have h1 : pull θ (q w) (ξ ∘ p) b =
      shift (q w)⁻¹ (ξ w) + ξ (p b) + -shift (q (p b)) (shift (q w)⁻¹ (ξ w)) := by
    rw [pull, Function.comp_apply, hθ, hξ.map_conj, shift_add, shift_add, shift_neg, shift_shift,
      shift_shift, shift_shift, inv_mul_cancel, shift_one]
    congr 3
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
    group
  rw [disp, h1, cosets_add, cosets_add, cosets_neg, Function.comp_apply, MonoidHom.comp_apply,
    cosets_shift _ (Subgroup.mem_zpowers _)]
  abel

/-- The displacement is additive in the crossed map. -/
theorem disp_add (θ : F ≃* F) (α : G) (d d' : F → G →₀ ℤ) :
    disp π b θ α (d + d') = disp π b θ α d + disp π b θ α d' := by
  simp only [disp, pull, Pi.add_apply, shift_add, cosets_add]
  abel

end CrossingMap
