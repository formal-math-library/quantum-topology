import Mathlib.GroupTheory.GroupAction.ConjAct
import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus

/-!
# The coset filtration of a group ring

Let `P` be a normal subgroup of a group `G`.  For `g : G` and `d : ℕ` we consider the set
`cosetFil k P g d` of the elements `g * y` of `k[G]` with `y` in the `d`-th power of the
augmentation ideal of `k[P]`.  It depends only on the coset `g P`, it is multiplicative
(`mul_mem_cosetFil`), and it contains `g - g⁻¹` in degree one as soon as `g * g ∈ P`
(`single_sub_single_inv_mem_cosetFil`).

A function `v` on `P` is transported to the coset `g P` by `cosetExt P g v`, which vanishes off
that coset; its linear extension kills `cosetFil ℤ P g d` as soon as the linear extension of `v`
kills the `d`-th power of the augmentation ideal of `ℤ[P]` (`linExt_cosetExt_eq_zero`).
-/

open MonoidAlgebra

namespace GroupAlgebra

variable (k : Type*) [CommRing k] {G : Type*} [Group G] (P : Subgroup G)

/-- The algebra map `k[P] → k[G]` induced by the inclusion of a subgroup. -/
noncomputable def subgroupIncl : MonoidAlgebra k ↥P →ₐ[k] MonoidAlgebra k G :=
  mapDomainAlgHom k k P.subtype

/-- `subgroupIncl` on a basis element. -/
@[simp]
lemma subgroupIncl_single (p : ↥P) (a : k) :
    subgroupIncl k P (single p a) = single (p : G) a := by
  simp [subgroupIncl, mapDomainAlgHom_apply]

/-- The algebra automorphism of `k[P]` induced by conjugation with an element of the ambient
group, for a normal subgroup `P`, as an algebra map. -/
noncomputable def conjAlg [P.Normal] (g : G) : MonoidAlgebra k ↥P →ₐ[k] MonoidAlgebra k ↥P :=
  mapDomainAlgHom k k (MulAut.conjNormal g : MulAut ↥P).toMonoidHom

/-- `conjAlg` on a basis element. -/
@[simp]
lemma conjAlg_single [P.Normal] (g : G) (p : ↥P) (a : k) :
    conjAlg k P g (single p a) = single (MulAut.conjNormal g p) a := by
  simp [conjAlg, mapDomainAlgHom_apply]

/-- Conjugation preserves the powers of the augmentation ideal of `k[P]`. -/
lemma conjAlg_mem_augPow [P.Normal] (g : G) {d : ℕ} {y : MonoidAlgebra k ↥P}
    (hy : y ∈ augPow k ↥P d) : conjAlg k P g y ∈ augPow k ↥P d :=
  mapDomain_mem_augPow _ hy

/-- Moving a group element to the left of an element of `k[P]` conjugates the latter. -/
lemma subgroupIncl_mul_single [P.Normal] (y : MonoidAlgebra k ↥P) (g : G) :
    subgroupIncl k P y * single g (1 : k) =
      single g (1 : k) * subgroupIncl k P (conjAlg k P g⁻¹ y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz]
  | single p a =>
    simp only [subgroupIncl_single, conjAlg_single, single_mul_single, one_mul, mul_one]
    congr 1
    rw [MulAut.conjNormal_apply]
    group

/-- The elements `g * y` of `k[G]` with `y` in the `d`-th power of the augmentation ideal of
`k[P]`. -/
def cosetFil (g : G) (d : ℕ) : Set (MonoidAlgebra k G) :=
  {z | ∃ y ∈ augPow k ↥P d, z = single g (1 : k) * subgroupIncl k P y}

variable {k P}

/-- A group element lies in degree zero of the filtration of its own coset. -/
lemma single_mem_cosetFil (g : G) : single g (1 : k) ∈ cosetFil k P g 0 :=
  ⟨1, Submodule.mem_top, by rw [map_one, mul_one]⟩

/-- The coset filtration only depends on the coset. -/
lemma cosetFil_of_mem {g g' : G} {d : ℕ} {z : MonoidAlgebra k G} (hz : z ∈ cosetFil k P g d)
    (h : g'⁻¹ * g ∈ P) : z ∈ cosetFil k P g' d := by
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨single (⟨g'⁻¹ * g, h⟩ : ↥P) (1 : k) * y, mul_mem_augPow_left _ hy, ?_⟩
  rw [map_mul, subgroupIncl_single, ← mul_assoc, single_mul_single, mul_one, mul_inv_cancel_left]

/-- The coset filtration is multiplicative. -/
lemma mul_mem_cosetFil [P.Normal] {g₁ g₂ : G} {d₁ d₂ : ℕ} {z₁ z₂ : MonoidAlgebra k G}
    (h₁ : z₁ ∈ cosetFil k P g₁ d₁) (h₂ : z₂ ∈ cosetFil k P g₂ d₂) :
    z₁ * z₂ ∈ cosetFil k P (g₁ * g₂) (d₁ + d₂) := by
  obtain ⟨y₁, hy₁, rfl⟩ := h₁
  obtain ⟨y₂, hy₂, rfl⟩ := h₂
  refine ⟨conjAlg k P g₂⁻¹ y₁ * y₂, mul_mem_augPow_add (conjAlg_mem_augPow k P _ hy₁) hy₂, ?_⟩
  have hs : single (g₁ * g₂) (1 : k) = single g₁ (1 : k) * single g₂ (1 : k) := by
    rw [single_mul_single, mul_one]
  rw [map_mul, hs, mul_assoc, mul_assoc, ← mul_assoc (subgroupIncl k P y₁),
    subgroupIncl_mul_single, mul_assoc]

/-- If `g * g` lies in `P`, then `g - g⁻¹` lies in degree one of the filtration of the coset of
`g`. -/
lemma single_sub_single_inv_mem_cosetFil {g : G} (h : g * g ∈ P) :
    single g (1 : k) - single g⁻¹ (1 : k) ∈ cosetFil k P g 1 := by
  have h' : g⁻¹ * g⁻¹ ∈ P := by
    rw [← mul_inv_rev]
    exact P.inv_mem h
  refine cosetFil_of_mem (g := g⁻¹) ⟨single (⟨g * g, h⟩ : ↥P) (1 : k) - 1, ?_, ?_⟩ h'
  · rw [augPow_one]
    exact single_sub_one_mem _
  · rw [map_sub, map_one, subgroupIncl_single, mul_sub, mul_one, single_mul_single, mul_one,
      inv_mul_cancel_left]

section Eval

variable {G : Type*} [Group G] (P : Subgroup G) {A : Type*} [AddCommGroup A]

open Classical in
/-- The transport of a function `v` on the subgroup `P` to the coset `g P`: the function on `G`
with value `v (g⁻¹ * x)` at the points `x` of the coset and `0` elsewhere. -/
noncomputable def cosetExt (g : G) (v : ↥P → A) (x : G) : A :=
  if h : g⁻¹ * x ∈ P then v ⟨g⁻¹ * x, h⟩ else 0

/-- The transported function on the coset. -/
lemma cosetExt_mul (g : G) (v : ↥P → A) (p : ↥P) : cosetExt P g v (g * p) = v p := by
  have h : g⁻¹ * (g * p) = p := inv_mul_cancel_left g p
  simp [cosetExt, h]

/-- The transported function at the base point of the coset. -/
lemma cosetExt_self (g : G) (v : ↥P → A) : cosetExt P g v g = v 1 := by
  simpa using cosetExt_mul P g v 1

/-- The linear extension of the transported function on the translate `g * k[P]`. -/
lemma linExt_cosetExt (g : G) (v : ↥P → A) (y : MonoidAlgebra ℤ ↥P) :
    linExt (cosetExt P g v) (single g (1 : ℤ) * subgroupIncl ℤ P y) = linExt v y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, mul_add, map_add, map_add, hy, hz]
  | single p c =>
    rw [subgroupIncl_single, single_mul_single, one_mul, linExt_single, linExt_single,
      cosetExt_mul]

/-- If the linear extension of `v` kills the `m`-th power of the augmentation ideal of `ℤ[P]`,
then the linear extension of its transport to the coset `g P` kills the coset filtration in
degrees at least `m`. -/
theorem linExt_cosetExt_eq_zero {g : G} {v : ↥P → A} {m d : ℕ}
    (hv : ∀ y ∈ augPow ℤ ↥P m, linExt v y = 0) (hmd : m ≤ d) {z : MonoidAlgebra ℤ G}
    (hz : z ∈ cosetFil ℤ P g d) : linExt (cosetExt P g v) z = 0 := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [linExt_cosetExt]
  exact hv y (augPow_antitone ℤ ↥P hmd hy)

end Eval

end GroupAlgebra
