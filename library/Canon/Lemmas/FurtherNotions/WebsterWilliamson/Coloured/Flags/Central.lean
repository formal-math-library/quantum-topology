import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Products
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Characters that are not trivial on a central torus

Let a multiplicative group lie in the centre of the group of a quotient stack and act trivially on
the space. If a character of the quotient stack is the identity on it, then the product with its
Chern class is injective on the classes of the Tate twists.

## Main definitions

* `WebsterWilliamson.QuotientStack.CentralTorus`

## Main results

* `WebsterWilliamson.QuotientStack.CentralTorus.injective_mul`
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts gerbe

/-- A multiplicative group in the centre of the group of a quotient stack that acts trivially on the
space. -/
structure CentralTorus {k : Type} [CommRing k] (S : QuotientStack k) where
  /-- The homomorphism to the group of the quotient stack. -/
  hom (A : Type) [CommRing A] [Algebra k A] : Aˣ →* S.Group A
  hom_map {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (u : Aˣ) : hom B (Units.map f.toRingHom.toMonoidHom u) = mapGroup f (hom A u)
  commute {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (u : Aˣ) : Commute g (hom A u)
  hom_smul {A : Type} [CommRing A] [Algebra k A] (u : Aˣ) (x : S.Points A) : hom A u • x = x

namespace CentralTorus

section Map

variable {k : Type} [CommRing k] {S : QuotientStack k} (d : CentralTorus S)

/-- The multiplication with a central torus. -/
def mul : Map S.gerbe S where
  onGroup A _ _ := (MonoidHom.id (S.Group A)).noncommCoprod (d.hom A) d.commute
  onPoints x := x
  onGroup_mapGroup {A _} _ _ _ _ f (g : S.Group A × Aˣ) :=
    (congrArg (mapGroup f g.1 * ·) (d.hom_map f g.2)).trans (map_mul (mapGroup f) g.1 _).symm
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ (g : S.Group A × Aˣ) (x : S.Points A) :=
    ((mul_smul g.1 _ x).trans (congrArg (g.1 • ·) (d.hom_smul g.2 x))).symm

theorem isSmooth_mul : d.mul.IsSmooth :=
  isSmooth_projection S

theorem isAffineBundle_mul_comp_splitting :
    (d.mul.comp (splitting (1 : Character S))).IsAffineBundle Empty :=
  Map.isAffineBundle_of_bijective (fun A _ _ ↦ by
    have : ⇑((d.mul.comp (splitting (1 : Character S))).onGroup A) = id :=
      funext fun g ↦ (congrArg (g * ·) (map_one (d.hom A))).trans (mul_one g)
    rw [this]
    exact Function.bijective_id) fun _ ↦ Function.bijective_id

theorem pullback_mul {χ : Character S} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (u : Aˣ),
    χ.value A (d.hom A u) = u) :
    χ.pullback d.mul = character S / χ⁻¹.pullback (projection S) := by
  refine Character.ext fun A _ _ (g : S.Group A × Aˣ) ↦ ?_
  change χ.value A (g.1 * d.hom A g.2) = g.2 / (χ.value A g.1)⁻¹
  rw [map_mul, h, div_inv_eq_mul, mul_comm]

end Map

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S : QuotientStack k} (d : CentralTorus S) (c : ChernClasses.{w} k F ℓ)
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ}

/-- The product with the Chern class of a character that is the identity on a central torus is
injective on the classes of the Tate twists. -/
theorem injective_mul (e : P ≅ constantSheaf F ℓ ∅ b) {χ : Character S}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (u : Aˣ), χ.value A (d.hom A u) = u) :
    Function.Injective (c.mul χ (P := P)) := by
  have hd : d.mul.IsSmooth := d.isSmooth_mul
  let e' : (inverseImage (isSmooth_projection S) ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b) ≅
      (inverseImage hd ℤ_[ℓ]).obj P :=
    constantIso F (isSmooth_projection S) ℓ b ≪≫ (constantIso F @hd ℓ b).symm ≪≫
      (inverseImage hd ℤ_[ℓ]).mapIso e.symm
  have h₁ : Function.Injective (c.mul (χ.pullback d.mul) (P := (inverseImage hd ℤ_[ℓ]).obj P)) :=
    c.injective_mul _ fun {_ _} hb {_} y hy ↦
      gerbe.eq_zero_of_comp_chern c χ⁻¹ e' hb rfl y (by rwa [← d.pullback_mul h])
  have hσ : (splitting (1 : Character S)).IsSmooth := (isPuncture_splitting 1).isSmooth
  have hs : (d.mul.comp (splitting (1 : Character S))).IsSmooth :=
    d.isAffineBundle_mul_comp_splitting.isSmooth
  have hi : Function.Injective (Classes.pull @hs P) :=
    (Classes.bijective_pull d.isAffineBundle_mul_comp_splitting P).1
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hσ @hd @hs rfl P
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have h₂ : Classes.pull @hd P x = 0 := h₁ (by
    rw [← c.pull_mul @hd (χ' := χ) fun _ _ _ _ ↦ rfl, hx, map_zero, map_zero])
  have h₃ := hα x
  rw [h₂, map_zero] at h₃
  exact hi (((Classes.bijective_comap α.hom).1 (h₃.symm.trans (map_zero _).symm)).trans
    (map_zero _).symm)

end CentralTorus

end WebsterWilliamson.QuotientStack
