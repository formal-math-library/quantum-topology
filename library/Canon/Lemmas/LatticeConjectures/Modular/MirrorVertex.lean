import Canon.Lemmas.LatticeConjectures.Modular.Mirror
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex

/-!
# The mirror image of an open vertex

Turned upside down, an open vertex receives its root side and its two legs: the corners are
created by cups, the legs are passed backwards and the word is annihilated at the left. This is
the family of a fusion vertex. In the category of a fusion theory it is the adjoint of the open
vertex of the adjoint word and caps, with the objects and the sheets unchanged.

## Main definitions and results

* `LatticeConjectures.Modular.mirrorVertex`, `LatticeConjectures.Modular.mirrorEdge`
* `LatticeConjectures.Modular.adjointHom_openVertex`,
  `LatticeConjectures.Modular.adjointHom_openEdge`
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

section Mirror

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q k L S R R' K₀ A K₁ B K₂ : C × C}

/-- A sheeted word is annihilated at the left of an object. -/
def annihilate (m : q ⟶ 𝟙_ (C × C)) (a : C) : (tensor C).obj q ⊗ a ⟶ a :=
  ((tensor C).map m ≫ η (tensor C)) ▷ a ≫ (λ_ a).hom

/-- A factor and the rest are read as one word beside an object. -/
def merge (p q : C × C) (a : C) :
    (tensor C).obj p ⊗ ((tensor C).obj q ⊗ a) ⟶ (tensor C).obj (p ⊗ q) ⊗ a :=
  (α_ _ _ a).inv ≫ μ (tensor C) p q ▷ a

/-- A first factor of a word is created. -/
def cupFirst (γ : 𝟙_ C ⟶ (tensor C).obj k) (q : C × C) (a : C) :
    (tensor C).obj q ⊗ a ⟶ (tensor C).obj (k ⊗ q) ⊗ a :=
  (λ_ _).inv ≫ γ ▷ _ ≫ merge k q a

/-- A last factor of a word is created behind an object and passes it backwards. -/
def cupLast (p : C × C) (γ : 𝟙_ C ⟶ (tensor C).obj k) (a : C) :
    (tensor C).obj p ⊗ a ⟶ (tensor C).obj (p ⊗ k) ⊗ a :=
  (tensor C).obj p ◁ ((ρ_ a).inv ≫ a ◁ γ ≫ (half k a).inv) ≫ merge p k a

/-- The rest of a word passes the first of two objects backwards. -/
def unpassFirst (p q : C × C) (a b : C) :
    ((tensor C).obj p ⊗ a) ⊗ ((tensor C).obj q ⊗ b) ⟶ (tensor C).obj (p ⊗ q) ⊗ (a ⊗ b) :=
  (α_ _ a _).hom ≫
    (tensor C).obj p ◁ ((α_ a _ b).inv ≫ (half q a).inv ▷ b ≫ (α_ _ a b).hom) ≫ merge p q (a ⊗ b)

/-- The part of a mirrored vertex before its root side. -/
def mirrorBody (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (A : C × C)
    (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁) (B : C × C) (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) (a b : C) :
    ((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b) ⟶
      (tensor C).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ (a ⊗ b) :=
  ((tensor C).obj A ⊗ a) ◁ (cupLast B γ₂ b ≫ cupFirst γ₁ _ b) ≫ unpassFirst A _ a b ≫
    cupFirst γ₀ _ (a ⊗ b)

/-- The mirrored vertex of a word `R K₀ A K₁ B K₂` with cups on the corners. -/
def mirrorVertex (m : R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⟶ 𝟙_ (C × C))
    (γ₀ : 𝟙_ C ⟶ (tensor C).obj K₀) (γ₁ : 𝟙_ C ⟶ (tensor C).obj K₁)
    (γ₂ : 𝟙_ C ⟶ (tensor C).obj K₂) (a b : C) :
    (tensor C).obj R ⊗ (((tensor C).obj A ⊗ a) ⊗ ((tensor C).obj B ⊗ b)) ⟶ a ⊗ b :=
  (tensor C).obj R ◁ mirrorBody γ₀ A γ₁ B γ₂ a b ≫ merge R _ (a ⊗ b) ≫ annihilate m (a ⊗ b)

/-- The mirrored edge of a word `L S R'` with cups on its two ends. -/
def mirrorEdge (m : L ⊗ (S ⊗ R') ⟶ 𝟙_ (C × C)) (γL : 𝟙_ C ⟶ (tensor C).obj L)
    (γR : 𝟙_ C ⟶ (tensor C).obj R') (a : C) : (tensor C).obj S ⊗ a ⟶ a :=
  cupLast S γR a ≫ cupFirst γL _ a ≫ annihilate m a

end Mirror

section Adjoint

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {p q k L S R R' K₀ A K₁ K B' K₂ : T.Obj × T.Obj}

/-- The adjoint of a morphism of sheeted objects, sheet by sheet. -/
noncomputable def pairAdjoint {p q : T.Obj × T.Obj} (f : p ⟶ q) : q ⟶ p :=
  (adjointHom f.1, adjointHom f.2)

/-- Taking the adjoint sheet by sheet twice gives the morphism back. -/
theorem pairAdjoint_pairAdjoint {p q : T.Obj × T.Obj} (f : p ⟶ q) :
    pairAdjoint (pairAdjoint f) = f :=
  Prod.ext (adjointHom_adjointHom f.1) (adjointHom_adjointHom f.2)

/-- The adjoint of a creation is the annihilation of the adjoint word. -/
theorem adjointHom_create (n : 𝟙_ (T.Obj × T.Obj) ⟶ q) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (create n a) = annihilate (pairAdjoint n) a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [create, annihilate, adjointHom_comp, adjointHom_whiskerRight, adjointHom_comp,
    adjointHom_ε B, adjointHom_leftUnitor_inv, adjointHom_tensor_map]
  rfl

/-- The adjoint of reading off a factor is reading the word together. -/
theorem adjointHom_split (p q : T.Obj × T.Obj) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (split p q a) = merge p q a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [split, merge, adjointHom_comp, adjointHom_whiskerRight, adjointHom_δ B,
    adjointHom_associator_hom]

/-- The adjoint of capping a first factor creates it. -/
theorem adjointHom_capFirst
    (κ : letI := B.braidedCategory; (tensor T.Obj).obj k ⟶ 𝟙_ T.Obj) (q : T.Obj × T.Obj)
    (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (capFirst κ q a) = cupFirst (adjointHom κ) q a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [capFirst, cupFirst, adjointHom_comp, adjointHom_comp, adjointHom_split B,
    adjointHom_whiskerRight, adjointHom_leftUnitor, Category.assoc]

/-- The adjoint of capping a last factor creates it. -/
theorem adjointHom_capLast (p : T.Obj × T.Obj)
    (κ : letI := B.braidedCategory; (tensor T.Obj).obj k ⟶ 𝟙_ T.Obj) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (capLast p κ a) = cupLast p (adjointHom κ) a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [capLast, cupLast, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_split B,
    adjointHom_comp, adjointHom_comp, adjointHom_half B, adjointHom_whiskerLeft,
    adjointHom_rightUnitor, Category.assoc]

/-- The adjoint of a passage is the passage backwards. -/
theorem adjointHom_passFirst (p q : T.Obj × T.Obj) (a b : T.Obj) :
    letI := B.braidedCategory
    adjointHom (passFirst p q a b) = unpassFirst p q a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [passFirst, unpassFirst, adjointHom_comp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_comp, adjointHom_comp, adjointHom_split B, adjointHom_whiskerRight,
    adjointHom_half B, adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_associator_inv]
  simp only [Category.assoc]

/-- The adjoint of an open vertex is the mirrored vertex of the adjoint word and caps. -/
theorem adjointHom_openVertex
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))
    (κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj)
    (κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj)
    (κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) (a b : T.Obj) :
    letI := B.braidedCategory
    adjointHom (openVertex n κ₀ κ₁ κ₂ a b) =
      mirrorVertex (pairAdjoint n) (adjointHom κ₀) (adjointHom κ₁) (adjointHom κ₂) a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [openVertex, mirrorVertex, adjointHom_comp, adjointHom_comp, adjointHom_create B,
    adjointHom_split B, adjointHom_whiskerLeft, vertexBody, mirrorBody, adjointHom_comp,
    adjointHom_comp, adjointHom_whiskerLeft, adjointHom_comp, adjointHom_passFirst B,
    adjointHom_capFirst B, adjointHom_capFirst B, adjointHom_capLast B]
  simp only [Category.assoc]

/-- The adjoint of an open edge is the mirrored edge of the adjoint word and caps. -/
theorem adjointHom_openEdge (n : 𝟙_ (T.Obj × T.Obj) ⟶ L ⊗ (S ⊗ R'))
    (κL : letI := B.braidedCategory; (tensor T.Obj).obj L ⟶ 𝟙_ T.Obj)
    (κR : letI := B.braidedCategory; (tensor T.Obj).obj R' ⟶ 𝟙_ T.Obj) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (openEdge n κL κR a) =
      mirrorEdge (pairAdjoint n) (adjointHom κL) (adjointHom κR) a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [openEdge, mirrorEdge, adjointHom_comp, adjointHom_comp, adjointHom_create B,
    adjointHom_capFirst B, adjointHom_capLast B, Category.assoc]

end Adjoint

end LatticeConjectures.Modular
