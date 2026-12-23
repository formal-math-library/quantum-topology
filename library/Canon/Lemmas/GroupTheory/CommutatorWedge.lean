/-
The class in the exterior square of the abelianisation of an element of the commutator subgroup
of a free group.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The wedge class of a commutator

Let `h` be a homomorphism of a free group `F` to a free abelian group `A`.  There is a map `w` of
`F` to the exterior algebra of `A` that is additive on `[F, F]`, vanishes on `[F, [F, F]]` and
sends `⁅a, b⁆` to `h a ∧ h b`.  It is the second component of the lift of `h` to the central
extension of `A` by `Λ²A` in which commutators are wedges.

## Main results

* `Subgroup.exists_prod_commutatorElement`: commutator subgroups consist of products of
  commutators.
* `FreeGroup.exists_commutatorWedge`: the map `w`.
-/

open scoped commutatorElement

/-- Every element of the commutator subgroup is a product of commutators. -/
theorem Subgroup.exists_prod_commutatorElement {G : Type*} [Group G] {c : G}
    (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    ∃ (n : ℕ) (y z : Fin n → G), (List.ofFn fun i => ⁅y i, z i⁆).prod = c := by
  have hmem : c ∈ _root_.commutator G := by
    rwa [← Subgroup.top_lowerCentralSeries_one]
  rw [commutator_eq_closure] at hmem
  suffices ∃ l : List (G × G), (l.map fun p => ⁅p.1, p.2⁆).prod = c by
    obtain ⟨l, rfl⟩ := this
    refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2, ?_⟩
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  clear hc
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨[(a, b)], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by simp⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨l.reverse.map Prod.swap, ?_⟩
    rw [List.prod_inv_reverse, List.map_map, List.map_map, ← List.map_reverse]
    exact congrArg List.prod (List.map_congr_left fun p _ => (commutatorElement_inv _ _).symm)

namespace FreeGroup

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The central extension of `A` by the exterior algebra with cocycle `β`. -/
@[ext]
private structure WedgeExtension (β : A →ₗ[ℤ] A →ₗ[ℤ] ExteriorAlgebra ℤ A) where
  /-- The image in `A`. -/
  base : A
  /-- The central component. -/
  centre : ExteriorAlgebra ℤ A

namespace WedgeExtension

variable {β : A →ₗ[ℤ] A →ₗ[ℤ] ExteriorAlgebra ℤ A}

private instance : Mul (WedgeExtension β) :=
  ⟨fun u v => ⟨u.base + v.base, u.centre + v.centre + β u.base v.base⟩⟩

private instance : One (WedgeExtension β) := ⟨⟨0, 0⟩⟩

private instance : Inv (WedgeExtension β) :=
  ⟨fun u => ⟨-u.base, -u.centre + β u.base u.base⟩⟩

private theorem mul_eq (u v : WedgeExtension β) :
    u * v = ⟨u.base + v.base, u.centre + v.centre + β u.base v.base⟩ := rfl

private theorem one_eq : (1 : WedgeExtension β) = ⟨0, 0⟩ := rfl

private theorem inv_eq (u : WedgeExtension β) :
    u⁻¹ = ⟨-u.base, -u.centre + β u.base u.base⟩ := rfl

private instance : Group (WedgeExtension β) where
  mul_assoc u v w := by
    simp only [mul_eq, map_add, LinearMap.add_apply]
    ext <;> simp only <;> abel
  one_mul u := by simp [mul_eq, one_eq]
  mul_one u := by simp [mul_eq, one_eq]
  inv_mul_cancel u := by simp [mul_eq, inv_eq, one_eq]

private theorem commutator_eq (u v : WedgeExtension β) :
    ⁅u, v⁆ = ⟨0, β u.base v.base - β v.base u.base⟩ := by
  simp only [commutatorElement_def, mul_eq, inv_eq, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply]
  ext <;> simp only <;> abel

end WedgeExtension

/-- A bilinear map whose antisymmetrisation is the wedge. -/
private theorem exists_sub_flip_eq_ι_mul {I : Type*} (b : Module.Basis I ℤ A) :
    ∃ β : A →ₗ[ℤ] A →ₗ[ℤ] ExteriorAlgebra ℤ A,
      ∀ x y, β x y - β y x = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let β : A →ₗ[ℤ] A →ₗ[ℤ] ExteriorAlgebra ℤ A := b.constr ℤ fun p => b.constr ℤ fun q =>
    if p < q then ExteriorAlgebra.ι ℤ (b p) * ExteriorAlgebra.ι ℤ (b q) else 0
  refine ⟨β, fun x y => ?_⟩
  have h : β - β.flip =
      (LinearMap.mul ℤ (ExteriorAlgebra ℤ A)).compl₁₂ (ExteriorAlgebra.ι ℤ) (ExteriorAlgebra.ι ℤ) :=
    LinearMap.ext_basis b b fun p q => by
      change β (b p) (b q) - β (b q) (b p) =
        ExteriorAlgebra.ι ℤ (b p) * ExteriorAlgebra.ι ℤ (b q)
      rcases lt_trichotomy p q with hpq | rfl | hpq
      · simp [β, hpq, hpq.not_gt]
      · simp [β]
      · simp [β, hpq, hpq.not_gt,
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℤ) (b p) (b q))]
  exact LinearMap.congr_fun₂ h x y

/-- **The wedge class.** Additive on the term `1` of the lower central series, zero on the term
`2`, and the wedge on commutators. -/
theorem exists_commutatorWedge {X : Type*} {I : Type*} (b : Module.Basis I ℤ A)
    (h : FreeGroup X →* Multiplicative A) :
    ∃ w : FreeGroup X → ExteriorAlgebra ℤ A,
      (∀ u ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 1, ∀ v, w (u * v) = w u + w v) ∧
      (∀ p q, w ⁅p, q⁆ =
        ExteriorAlgebra.ι ℤ (h p).toAdd * ExteriorAlgebra.ι ℤ (h q).toAdd) ∧
      ∀ c ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 2, w c = 0 := by
  obtain ⟨β, hβ⟩ := exists_sub_flip_eq_ι_mul b
  let Ψ : FreeGroup X →* WedgeExtension β := FreeGroup.lift fun x => ⟨(h (of x)).toAdd, 0⟩
  have hbase : ∀ a, (Ψ a).base = (h a).toAdd := by
    let P : WedgeExtension β →* Multiplicative A :=
      MonoidHom.mk' (fun u => Multiplicative.ofAdd u.base) fun _ _ => rfl
    exact fun a => congrArg Multiplicative.toAdd
      (DFunLike.congr_fun (FreeGroup.ext_hom (f := P.comp Ψ) (g := h) fun x => by simp [P, Ψ]) a)
  have hone : ∀ u ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 1, (Ψ u).base = 0 := by
    intro u hu
    rw [hbase]
    have hle : commutator (FreeGroup X) ≤ h.ker := Abelianization.commutator_subset_ker h
    exact congrArg Multiplicative.toAdd (hle (by rwa [← Subgroup.top_lowerCentralSeries_one]))
  refine ⟨fun a => (Ψ a).centre, fun u hu v => ?_, fun p q => ?_, fun c hc => ?_⟩
  · change (Ψ (u * v)).centre = (Ψ u).centre + (Ψ v).centre
    rw [_root_.map_mul, WedgeExtension.mul_eq]
    simp only [hone u hu, map_zero, LinearMap.zero_apply, add_zero]
  · simp only [map_commutatorElement, WedgeExtension.commutator_eq, hbase, hβ]
  · have hle : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 2 ≤ Ψ.ker := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro u hu v _
      rw [MonoidHom.mem_ker, map_commutatorElement, WedgeExtension.commutator_eq, hone u hu,
        WedgeExtension.one_eq, map_zero, LinearMap.zero_apply, map_zero, sub_zero]
    change (Ψ c).centre = 0
    rw [MonoidHom.mem_ker.1 (hle hc)]
    rfl

end FreeGroup
