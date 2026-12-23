import Canon.Lemmas.LatticeConjectures.Modular.Parallel
import Canon.Lemmas.LatticeConjectures.Modular.Sheeted

/-!
# Mirror images in the category of a fusion theory

Taking adjoints turns a diagram upside down. It inverts the braiding, the half-braidings of
sheeted objects, the tensorator and the crossings, all of which are unitary.

## Main results

* `LatticeConjectures.Modular.adjointHom_half`
* `LatticeConjectures.Modular.adjointHom_tensorμ`
* `LatticeConjectures.Modular.adjointHom_tensor_map`
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The adjoint of an associator is its inverse. -/
theorem adjointHom_associator_hom (X Y Z : T.Obj) :
    adjointHom (α_ X Y Z).hom = (α_ X Y Z).inv :=
  isUnitaryIso_associator X Y Z

/-- The adjoint of an inverse associator is the associator. -/
theorem adjointHom_associator_inv (X Y Z : T.Obj) :
    adjointHom (α_ X Y Z).inv = (α_ X Y Z).hom :=
  (isUnitaryIso_associator X Y Z).symm

variable (B : T.Braiding)

/-- The adjoint of the braiding is its inverse. -/
theorem adjointHom_braiding_hom (X Y : T.Obj) :
    letI := B.braidedCategory
    adjointHom (β_ X Y).hom = (β_ X Y).inv :=
  B.isUnitaryIso_braidIso X Y

/-- The adjoint of the inverse braiding is the braiding. -/
theorem adjointHom_braiding_inv (X Y : T.Obj) :
    letI := B.braidedCategory
    adjointHom (β_ X Y).inv = (β_ X Y).hom :=
  (B.isUnitaryIso_braidIso X Y).symm

/-- The adjoint of a half-braiding is its inverse. -/
theorem adjointHom_half (p : T.Obj × T.Obj) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (half p a).hom = (half p a).inv := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [half, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_associator_hom, adjointHom_associator_inv, adjointHom_braiding_hom B,
    adjointHom_braiding_inv B]

/-- The adjoint of the tensorator of a unitary braiding is its inverse. -/
theorem adjointHom_tensorμ_of_unitary [BraidedCategory T.Obj]
    (hu : ∀ X Y : T.Obj, adjointHom (β_ X Y).hom = (β_ X Y).inv) (X₁ X₂ Y₁ Y₂ : T.Obj) :
    adjointHom (tensorμ X₁ X₂ Y₁ Y₂) = tensorδ X₁ X₂ Y₁ Y₂ := by
  simp [tensorμ, tensorδ, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_associator_hom, adjointHom_associator_inv, hu]

/-- The adjoint of the tensorator is its inverse. -/
theorem adjointHom_tensorμ (X₁ X₂ Y₁ Y₂ : T.Obj) :
    letI := B.braidedCategory
    adjointHom (tensorμ X₁ X₂ Y₁ Y₂) = tensorδ X₁ X₂ Y₁ Y₂ :=
  letI := B.braidedCategory
  adjointHom_tensorμ_of_unitary (adjointHom_braiding_hom B) X₁ X₂ Y₁ Y₂

/-- The adjoint of the inverse tensorator is the tensorator. -/
theorem adjointHom_tensorδ (X₁ X₂ Y₁ Y₂ : T.Obj) :
    letI := B.braidedCategory
    adjointHom (tensorδ X₁ X₂ Y₁ Y₂) = tensorμ X₁ X₂ Y₁ Y₂ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [← adjointHom_tensorμ B, adjointHom_adjointHom]

/-- The adjoint of a morphism of sheeted objects is taken sheet by sheet. -/
theorem adjointHom_tensor_map {p q : T.Obj × T.Obj} (f : p ⟶ q) :
    adjointHom ((tensor T.Obj).map f) =
      (tensor T.Obj).map
        ((adjointHom f.1, adjointHom f.2) : q ⟶ p) :=
  adjointHom_tensorHom f.1 f.2

/-- The adjoint of the tensorator of two sheeted objects is its inverse. -/
theorem adjointHom_μ (p q : T.Obj × T.Obj) :
    letI := B.braidedCategory
    adjointHom (μ (tensor T.Obj) p q) = δ (tensor T.Obj) p q :=
  adjointHom_tensorμ B p.1 p.2 q.1 q.2

/-- The adjoint of the inverse tensorator of two sheeted objects is the tensorator. -/
theorem adjointHom_δ (p q : T.Obj × T.Obj) :
    letI := B.braidedCategory
    adjointHom (δ (tensor T.Obj) p q) = μ (tensor T.Obj) p q :=
  adjointHom_tensorδ B p.1 p.2 q.1 q.2

/-- The adjoint of the unit of the sheets is its inverse. -/
theorem adjointHom_ε :
    letI := B.braidedCategory
    adjointHom (ε (tensor T.Obj)) = η (tensor T.Obj) :=
  adjointHom_leftUnitor_inv (𝟙_ T.Obj)

/-- The adjoint of the counit of the sheets is the unit. -/
theorem adjointHom_η :
    letI := B.braidedCategory
    adjointHom (η (tensor T.Obj)) = ε (tensor T.Obj) :=
  adjointHom_leftUnitor (𝟙_ T.Obj)

end LatticeConjectures.Modular
