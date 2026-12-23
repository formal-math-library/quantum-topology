import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.Finite

/-!
# The étale schemes over an affine scheme

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.EtaleSchemes B n`: the étale algebras over `B`, with a level, as
  schemes.
* `FurtherNotions.WebsterWilliamson.EtaleSchemes.isCofiltered_structuredArrow`: a functor from them is
  flat, if the maps to its values are the maps of functions.
-/

open CategoryTheory Opposite TensorProduct

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The étale algebras over a ring, with levels at most `n`, as a category of schemes. -/
abbrev EtaleSchemes (B : Type) [CommRing B] (n : ℕ) : Type 1 :=
  (ObjectProperty.FullSubcategory (C := CommAlgCat.{0} B) fun A ↦ Algebra.Etale B A)ᵒᵖ × Set.Iic n

namespace EtaleSchemes

variable {B : Type} [CommRing B] {n : ℕ}

/-- The algebra of functions. -/
abbrev ring (Z : EtaleSchemes B n) : CommAlgCat.{0} B := Z.1.unop.obj

instance (Z : EtaleSchemes B n) : Algebra.Etale B Z.ring := Z.1.unop.property

/-- The map of functions. -/
abbrev functions {Z Z' : EtaleSchemes B n} (g : Z ⟶ Z') : Z'.ring →ₐ[B] Z.ring := g.1.unop.hom.hom

/-- An étale algebra with a level. -/
abbrev of (A : Type) [CommRing A] [Algebra B A] [h : Algebra.Etale B A] (m : Set.Iic n) :
    EtaleSchemes B n :=
  (op ⟨.of B A, h⟩, m)

/-- The map with given functions. -/
abbrev homMk {Z Z' : EtaleSchemes B n} (f : Z'.ring →ₐ[B] Z.ring) (h : Z.2 ≤ Z'.2) : Z ⟶ Z' :=
  (Quiver.Hom.op (ObjectProperty.homMk (CommAlgCat.ofHom f)), homOfLE h)

theorem hom_ext {Z Z' : EtaleSchemes B n} {f g : Z ⟶ Z'} (h : functions f = functions g) : f = g :=
  Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext h)))
    (Subsingleton.elim _ _)

theorem etale_functions {Z Z' : EtaleSchemes B n} (g : Z ⟶ Z') :
    (functions g).toRingHom.Etale := by
  let : Algebra Z'.ring Z.ring := (functions g).toRingHom.toAlgebra
  have : IsScalarTower B Z'.ring Z.ring := .of_algebraMap_eq fun c ↦ ((functions g).commutes c).symm
  exact Algebra.Etale.of_restrictScalars B _ _

variable {D : Type*} [Category* D] (i : EtaleSchemes B n ⥤ D) {Y : D} {Q : Type} [CommRing Q]
  [Algebra B Q] (l : Set.Iic n) (r : ∀ {Z}, (Y ⟶ i.obj Z) → (Z.ring →ₐ[B] Q))

/-- The maps to étale schemes are cofiltered, if they are given by the maps of functions. -/
theorem isCofiltered_structuredArrow (hl : ∀ {Z}, (Y ⟶ i.obj Z) → l ≤ Z.2)
    (hr : ∀ {Z}, Function.Injective (r (Z := Z)))
    (hr' : ∀ {Z} (φ : Z.ring →ₐ[B] Q), l ≤ Z.2 → ∃ f, r (Z := Z) f = φ)
    (hc : ∀ {Z Z'} (f : Y ⟶ i.obj Z) (g : Z ⟶ Z'), r (f ≫ i.map g) = (r f).comp (functions g)) :
    IsCofiltered (StructuredArrow Y i) where
  nonempty :=
    ⟨StructuredArrow.mk (hr' (Z := of B ⟨n, Set.mem_Iic.2 le_rfl⟩) (Algebra.ofId B Q) l.2).choose⟩
  cone_objs X X' := by
    have : Algebra.Etale B (X.right.ring ⊗[B] X'.right.ring) := .comp B X.right.ring _
    let Z : EtaleSchemes B n := of (X.right.ring ⊗[B] X'.right.ring) (X.right.2 ⊓ X'.right.2)
    obtain ⟨f, hf⟩ := hr' (Z := Z) (Algebra.TensorProduct.productMap (r X.hom) (r X'.hom))
      (le_inf (hl X.hom) (hl X'.hom))
    let g : Z ⟶ X.right := homMk Algebra.TensorProduct.includeLeft inf_le_left
    let g' : Z ⟶ X'.right := homMk Algebra.TensorProduct.includeRight inf_le_right
    refine ⟨StructuredArrow.mk f, StructuredArrow.homMk g (hr ?_), StructuredArrow.homMk g' (hr ?_),
      trivial⟩
    · exact (hc f g).trans ((congrArg (·.comp (functions g)) hf).trans
        (Algebra.TensorProduct.productMap_left (r X.hom) (r X'.hom)))
    · exact (hc f g').trans ((congrArg (·.comp (functions g')) hf).trans
        (Algebra.TensorProduct.productMap_right (r X.hom) (r X'.hom)))
  cone_maps X X' a b := by
    let α := functions a.right
    let β := functions b.right
    have h : (r X.hom).comp α = (r X.hom).comp β := by
      refine (hc X.hom a.right).symm.trans (.trans ?_ (hc X.hom b.right))
      rw [StructuredArrow.w, StructuredArrow.w]
    let t := Algebra.FormallyUnramified.elem B X'.right.ring
    let μ := Algebra.TensorProduct.productMap α β
    have hμ (x : X'.right.ring ⊗[B] X'.right.ring) :
        r X.hom (μ x) = r X.hom (α (Algebra.TensorProduct.lmul' B x)) := by
      induction x with
      | zero => simp only [map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
      | tmul x y =>
        rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          map_mul, map_mul, map_mul]
        exact congrArg (_ * ·) congr($h y).symm
    let d := μ t
    have hd : IsUnit ((r X.hom).toRingHom d) := by
      have : r X.hom d = 1 := by
        rw [hμ, Algebra.FormallyUnramified.lmul_elem, map_one, map_one]
      exact this ▸ isUnit_one
    let A := Localization.Away d
    have : Algebra.Etale X.right.ring A := .of_isLocalizationAway d
    have : Algebra.Etale B A := .comp B X.right.ring _
    let Z : EtaleSchemes B n := of A X.right.2
    let ψ : A →ₐ[B] Q := ⟨IsLocalization.Away.lift d hd, fun c ↦
      (congrArg _ (IsScalarTower.algebraMap_apply B X.right.ring A c)).trans
        ((IsLocalization.Away.lift_eq d hd _).trans ((r X.hom).commutes c))⟩
    obtain ⟨f, hf⟩ := hr' (Z := Z) ψ (hl (Z := X.right) X.hom)
    let g : Z ⟶ X.right := homMk (IsScalarTower.toAlgHom B X.right.ring A) le_rfl
    have hg : f ≫ i.map g = X.hom := hr ((hc f g).trans (AlgHom.ext fun x ↦
      congr($hf (algebraMap X.right.ring A x)).trans (IsLocalization.Away.lift_eq d hd x)))
    refine ⟨StructuredArrow.mk f, StructuredArrow.homMk g hg, StructuredArrow.hom_ext _ _ (hom_ext
      (AlgHom.ext fun x ↦ ?_))⟩
    have hx := congrArg μ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := B) x)
    rw [map_mul, map_mul, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at hx
    have hu : IsUnit (algebraMap X.right.ring A d) := IsLocalization.Away.algebraMap_isUnit d
    refine (hu.mul_right_cancel ?_).symm
    exact (map_mul (algebraMap X.right.ring A) ..).symm.trans
      ((congrArg (algebraMap X.right.ring A) hx).trans (map_mul (algebraMap X.right.ring A) ..))

end EtaleSchemes

end FurtherNotions.WebsterWilliamson
