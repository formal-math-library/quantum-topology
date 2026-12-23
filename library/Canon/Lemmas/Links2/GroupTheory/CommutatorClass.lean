import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Order.Extension.Linear

/-!
# The classes of commutators in a free group

For a free group `F` with abelianization `H` there is a homomorphism from the commutator subgroup
`[F, F]` to `Λ²H` that sends each commutator `⁅y, z⁆` to `[y] ∧ [z]`.

## Main results

* `Published2.JohnsonHom.exists_commutatorClass`: the homomorphism exists.
-/

open scoped commutatorElement

namespace Published2.JohnsonHom

/-- The central extension of the commutative group `H` by `L` given by a bilinear map `β`. -/
structure CentralExt {H L : Type*} [AddCommGroup H] [AddCommGroup L] (β : H →+ H →+ L) where
  /-- The image in `H`. -/
  base : H
  /-- The central coordinate. -/
  fibre : L

namespace CentralExt

variable {H L : Type*} [AddCommGroup H] [AddCommGroup L] {β : H →+ H →+ L}

attribute [ext] CentralExt

instance : Mul (CentralExt β) := ⟨fun x y => ⟨x.base + y.base, x.fibre + y.fibre + β x.base y.base⟩⟩
instance : One (CentralExt β) := ⟨⟨0, 0⟩⟩
instance : Inv (CentralExt β) := ⟨fun x => ⟨-x.base, -x.fibre + β x.base x.base⟩⟩

@[simp] theorem base_mul (x y : CentralExt β) : (x * y).base = x.base + y.base := rfl
@[simp] theorem fibre_mul (x y : CentralExt β) :
    (x * y).fibre = x.fibre + y.fibre + β x.base y.base := rfl
@[simp] theorem base_one : (1 : CentralExt β).base = 0 := rfl
@[simp] theorem fibre_one : (1 : CentralExt β).fibre = 0 := rfl
@[simp] theorem base_inv (x : CentralExt β) : x⁻¹.base = -x.base := rfl
@[simp] theorem fibre_inv (x : CentralExt β) : x⁻¹.fibre = -x.fibre + β x.base x.base := rfl

instance : Group (CentralExt β) where
  mul_assoc x y z := by
    ext <;> simp <;> abel
  one_mul x := by
    ext <;> simp
  mul_one x := by
    ext <;> simp
  inv_mul_cancel x := by
    ext <;> simp

/-- The image in `H`. -/
def baseHom : CentralExt β →* Multiplicative H where
  toFun x := .ofAdd x.base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fibre_commutator (x y : CentralExt β) :
    ⁅x, y⁆.fibre = β x.base y.base - β y.base x.base := by
  simp [commutatorElement_def]
  abel

end CentralExt

/-- The elements `a ∧ b` of the second exterior power, in the exterior algebra. -/
theorem coe_wedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (a b : M) :
    ((exteriorPower.ιMulti R 2 ![a, b] : ⋀[R]^2 M) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b := by
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The bilinear map `(a, b) ↦ a ∧ b`. -/
noncomputable def wedge (H : Type*) [AddCommGroup H] : H →+ H →+ ⋀[ℤ]^2 H :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => exteriorPower.ιMulti ℤ 2 ![a, b])
    fun b c => Subtype.ext (by simp [mul_add]))
    fun a b => AddMonoidHom.ext fun c => Subtype.ext (by simp [add_mul])

/-- The bilinear map on a free abelian group that is `a ∧ b` for generators `a < b` and zero for the
other pairs of generators. -/
noncomputable def halfWedge (α : Type*) :
    FreeAbelianGroup α →+ FreeAbelianGroup α →+ ⋀[ℤ]^2 (FreeAbelianGroup α) :=
  open Classical in
  FreeAbelianGroup.lift fun i => FreeAbelianGroup.lift fun j =>
    if WellOrderingRel i j then wedge _ (.of i) (.of j) else 0

theorem wedge_self {H : Type*} [AddCommGroup H] (a : H) : wedge H a a = 0 :=
  Subtype.ext (by simp [wedge])

theorem neg_wedge {H : Type*} [AddCommGroup H] (a b : H) : -wedge H a b = wedge H b a :=
  neg_eq_of_add_eq_zero_right <| Subtype.ext <| by
    simp [wedge, ExteriorAlgebra.ι_add_mul_swap]

theorem halfWedge_sub {α : Type*} (a b : FreeAbelianGroup α) :
    halfWedge α a b - halfWedge α b a = wedge _ a b := by
  have : halfWedge α - (halfWedge α).flip = wedge _ := by
    refine FreeAbelianGroup.lift_ext _ _ fun i => FreeAbelianGroup.lift_ext _ _ fun j => ?_
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.flip_apply, halfWedge,
      FreeAbelianGroup.lift_apply_of]
    rcases trichotomous_of WellOrderingRel i j with h | rfl | h
    · rw [if_pos h, if_neg (asymm h), sub_zero]
    · rw [sub_self, wedge_self]
    · rw [if_pos h, if_neg (asymm h), zero_sub, neg_wedge]
  exact DFunLike.congr_fun (DFunLike.congr_fun this a) b

/-- There is a homomorphism from the commutator subgroup of a free group `F` with abelianization `H`
to `Λ²H` that sends each commutator `⁅y, z⁆` to `[y] ∧ [z]`. -/
theorem exists_commutatorClass (α : Type*) :
    ∃ κ : commutator (FreeGroup α) →*
        Multiplicative (⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α)))),
      ∀ y z : FreeGroup α, κ ⟨⁅y, z⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ =
        .ofAdd (exteriorPower.ιMulti ℤ 2
          ![.ofMul (Abelianization.of y), .ofMul (Abelianization.of z)]) := by
  let f : FreeGroup α →* CentralExt (halfWedge α) := FreeGroup.lift fun i => ⟨.of i, 0⟩
  let g : FreeGroup α →* Multiplicative (FreeAbelianGroup α) :=
    MonoidHom.mk' (fun x => .ofAdd (.ofMul (Abelianization.of x))) fun x y =>
      congrArg (fun a : Abelianization (FreeGroup α) =>
        Multiplicative.ofAdd (Additive.ofMul a : FreeAbelianGroup α)) (map_mul Abelianization.of x y)
  have hf (x : FreeGroup α) : (f x).base = (g x).toAdd := by
    have : CentralExt.baseHom.comp f = g := FreeGroup.ext_hom _ _ fun i => by
      simp only [f, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rfl
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this x)
  have h0 (x : commutator (FreeGroup α)) : (f x).base = 0 := by
    rw [hf]
    have : Abelianization.of (x : FreeGroup α) = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of]
      exact x.2
    exact congrArg Additive.ofMul this
  refine ⟨MonoidHom.mk' (fun x => .ofAdd (f x).fibre) fun x y => ?_, fun y z => ?_⟩
  · rw [Subgroup.coe_mul, map_mul, CentralExt.fibre_mul, h0, map_zero, AddMonoidHom.zero_apply,
      add_zero]
    rfl
  · change Multiplicative.ofAdd (f ⁅y, z⁆).fibre = _
    rw [map_commutatorElement, CentralExt.fibre_commutator, halfWedge_sub, hf, hf]
    rfl

/-- Conjugation does not change the classes of the elements of the commutator subgroup. -/
theorem map_conj_eq {α : Type*} {κ : commutator (FreeGroup α) →*
      Multiplicative (⋀[ℤ]^2 (Additive (Abelianization (FreeGroup α))))}
    (hκ : ∀ y z : FreeGroup α, κ ⟨⁅y, z⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ =
      .ofAdd (exteriorPower.ιMulti ℤ 2
        ![.ofMul (Abelianization.of y), .ofMul (Abelianization.of z)]))
    (c : commutator (FreeGroup α)) (g : FreeGroup α) :
    κ ⟨g * c * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ c.2 g⟩ = κ c := by
  have h1 : (⟨g * c * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ c.2 g⟩ :
      commutator (FreeGroup α)) =
      ⟨⁅g, c⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ * c :=
    Subtype.ext (by simp [commutatorElement_def])
  have h2 : Abelianization.of (c : FreeGroup α) = 1 := by
    rw [← MonoidHom.mem_ker, Abelianization.ker_of]
    exact c.2
  have h3 : exteriorPower.ιMulti ℤ 2 ![.ofMul (Abelianization.of g), (0 : Additive
      (Abelianization (FreeGroup α)))] = 0 := AlternatingMap.map_coord_zero _ 1 rfl
  rw [h1, map_mul, hκ, h2]
  exact mul_eq_right.2 (congrArg Multiplicative.ofAdd h3)

end Published2.JohnsonHom
