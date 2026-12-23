import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Properties of Kottwitz's set and of the isocrystal attached to an element

`σ`-conjugacy on `G(L)` is an equivalence relation, `σ`-conjugate elements give isomorphic
isocrystals with `G`-structure, and the isocrystal of a `d`-dimensional representation has height
`d`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

variable (p k) in
/-- The fixed field `L₀` of the Frobenius of `L = K(p, k)`. -/
abbrev FixedField : Type := FractionRing.frobeniusFixedField p k

variable (p k) in
/-- `L = K(p, k)` as an algebra over the fixed field of its Frobenius. -/
abbrev fieldL : CommAlgCat.{0} (FixedField p k) := CommAlgCat.of (FixedField p k) K(p, k)

variable (p k) in
/-- The Frobenius of `L` as a morphism of algebras over its fixed field. -/
abbrev frobeniusL : fieldL p k ⟶ fieldL p k :=
  CommAlgCat.ofHom (FractionRing.frobeniusAlgEquiv p k).toAlgHom

variable {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}

/-- Two elements have the same class in `B(G)` exactly when one is `g b σ(g)⁻¹` for the other
element `b` and some `g`: `σ`-conjugacy is already an equivalence relation. -/
theorem kottwitzSet_mk_eq_iff {b d : G.obj (fieldL p k)} :
    (Quot.mk _ b : KottwitzSet p k G) = Quot.mk _ d ↔
      ∃ g : G.obj (fieldL p k), d = g * b * ((G.map (frobeniusL p k)).hom g)⁻¹ := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have hr := Quot.eqvGen_exact h
  clear h
  induction hr with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨1, by rw [map_one, inv_one, one_mul, mul_one]⟩
  | symm x y _ ih =>
    obtain ⟨g, rfl⟩ := ih
    exact ⟨g⁻¹, by rw [map_inv, inv_inv]; group⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨g₁, rfl⟩ := ih₁
    obtain ⟨g₂, rfl⟩ := ih₂
    exact ⟨g₂ * g₁, by rw [map_mul]; group⟩

/-- Twisting the `L`-linear action of `g` by `σ` gives the action of `σ(g)`:
`(σ ⊗ 1) ∘ ρ(g) = ρ(σ g) ∘ (σ ⊗ 1)`. -/
theorem frobeniusBaseChange_act (g : G.obj (fieldL p k))
    {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) (x : K(p, k) ⊗[(FixedField p k)] V) :
    FractionRing.frobeniusBaseChange p k V ((ρ.act (fieldL p k) g).1 x) =
      (ρ.act (fieldL p k) ((G.map (frobeniusL p k)).hom g)).1
          (FractionRing.frobeniusBaseChange p k V x) := by
  have key : ∀ y : K(p, k) ⊗[(FixedField p k)] V, FractionRing.frobeniusBaseChange p k V y =
      (CommAlgCat.Hom.hom (frobeniusL p k)).toLinearMap.rTensor V y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a v => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [key, key]
  exact (ρ.natural (frobeniusL p k) g x).symm

/-- Acting by `g` carries `Φ = ρ(b) σ` to `ρ(g b σ(g)⁻¹) σ`: `σ`-conjugate elements have
isomorphic isocrystals in every representation, by an isomorphism natural in the representation. -/
theorem frobeniusOfElement_conj (b g : G.obj (fieldL p k))
    {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) (x : K(p, k) ⊗[(FixedField p k)] V) :
    GIsocrystal.frobeniusOfElement (g * b * ((G.map (frobeniusL p k)).hom g)⁻¹) ρ
        ((ρ.act (fieldL p k) g).1 x) =
      (ρ.act (fieldL p k) g).1 (GIsocrystal.frobeniusOfElement b ρ x) := by
  simp only [GIsocrystal.frobeniusOfElement, LinearEquiv.trans_apply,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
  rw [show FractionRing.frobeniusBaseChange p k V ((ρ.act (fieldL p k) g).1 x) = _ from
    frobeniusBaseChange_act g ρ x]
  simp only [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]

/-- The isocrystals of two elements with the same class in `B(G)` are isomorphic, in every
representation. -/
theorem nonempty_isocrystalEquiv_of_mk_eq {b d : G.obj (fieldL p k)}
    (h : (Quot.mk _ b : KottwitzSet p k G) = Quot.mk _ d) {V : Type} [AddCommGroup V]
    [Module (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V) :
    Nonempty (IsocrystalOfElement b ρ ≃ᶠⁱ[p, k] IsocrystalOfElement d ρ) := by
  obtain ⟨g, rfl⟩ := kottwitzSet_mk_eq_iff.1 h
  exact ⟨⟨LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.act (fieldL p k) g),
    fun x => frobeniusOfElement_conj b g ρ x⟩⟩

/-- The isocrystal attached to an element and a representation on a `d`-dimensional space has
height `d`. -/
theorem height_isocrystalOfElement (b : G.obj (fieldL p k))
    {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) :
    WittVector.Isocrystal.height p k (IsocrystalOfElement b ρ) =
        Module.finrank (FixedField p k) V :=
  Module.finrank_baseChange

end FoundationalLemmas.Isocrystal
