import Canon.Lemmas.InfinityCat.IdempotentTransformation
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.Operators.UnitTransformation
import Canon.Lemmas.InfinityCat.ReflectionHorn
import Canon.Lemmas.CategoryTheory.Monoidal.IdempotentObject

/-!
# Horns at equivalences for an idempotent object

For an idempotent object `e : 1 ⟶ E` of a symmetric monoidal infinity-category, tensoring with
`E` is a localization of the underlying infinity-category onto the local objects.  So an edge to
a local object that becomes invertible after tensoring with `E` is initial among the edges from
its source to local objects.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.4.

## Main results

* `InfinityCat.Operators.exists_fill_horn_underlying`: horns on such an edge have fillers.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open MapEdge (component)

namespace Operators

section Local

variable {A : Type*} [Category A] [MonoidalCategory A] {E : A} {e : 𝟙_ A ⟶ E}

/-- A map between local objects that becomes invertible after tensoring with `E` is invertible. -/
theorem isIso_of_isIso_whiskerLeft {X Y : A} (f : X ⟶ Y) [IsIso (e ▷ X)] [IsIso (e ▷ Y)]
    [IsIso (E ◁ f)] : IsIso f := by
  have : IsIso (𝟙_ A ◁ f ≫ e ▷ Y) := whisker_exchange e f ▸ inferInstance
  have : IsIso (𝟙_ A ◁ f) := IsIso.of_isIso_comp_right _ (e ▷ Y)
  have h : f = (λ_ X).inv ≫ 𝟙_ A ◁ f ≫ (λ_ Y).hom := by simp
  rw [h]
  infer_instance

end Local

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The class of an edge of the underlying infinity-category, in the monoidal homotopy
category. -/
noncomputable def classOf {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (c : Edge x y) :
    colourOf x ⟶ colourOf y :=
  (underlyingToColours C).map (HomotopyCategory.homMk c.toTruncated)

/-- The underlying morphism of the class. -/
theorem classOf_val {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (c : Edge x y) :
    (classOf c).1 = fibreClass C c :=
  rfl

/-- An edge with invertible class is invertible. -/
theorem isIso_homMk_of_isIso_classOf {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (c : Edge x y)
    [h : IsIso (classOf c)] : IsIso (HomotopyCategory.homMk c.toTruncated) := by
  have : IsIso ((underlyingToColours C).map (HomotopyCategory.homMk c.toTruncated)) := h
  exact isIso_of_reflects_iso _ (underlyingToColours C)

variable {E : Colours (isOperatorCategory_homotopyIndex C)}
  {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}

/-- A horn of the underlying infinity-category on an edge to a local object that becomes
invertible after tensoring with the idempotent object, with all vertices but the first local,
has a filler. -/
theorem exists_fill_horn_underlying (he : IsIdempotentObject e)
    {w y : (underlying C.proj : SSet.{u}) _⦋0⦌} (g : Edge w y)
    (hy : IsIso (e ▷ colourOf y)) (hg : IsIso (E ◁ classOf g)) (n : ℕ)
    (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ underlying C.proj)
    (hσ₀ : σ₀.app _ (hornInitialEdge n) = g.edge)
    (hP : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.1 ≠ stdSimplex.obj₀Equiv.symm 0 →
      IsIso (e ▷ colourOf (σ₀.app _ v))) :
    ∃ σ : Δ[n + 2] ⟶ (underlying C.proj : SSet.{u}), Λ[n + 2, 0].ι ≫ σ = σ₀ := by
  let U : SSet.{u} := underlying C.proj
  let Uq : SSet.QCat.{u} := ⟨U, inferInstance⟩
  let P : Set (U _⦋0⦌) := {x | IsIso (e ▷ colourOf x)}
  have : Quasicategory (fullSubcomplex U P : SSet.{u}) := quasicategory_fullSubcomplex P
  obtain ⟨L, η, h₀, h₁, hη⟩ := exists_unit_transformation (C := C) e
  let cη : ∀ x : U _⦋0⦌, Edge x (L.app _ x) := fun x => component η h₀ h₁ x
  let u : ∀ x : U _⦋0⦌, colourOf x ⟶ colourOf (L.app _ x) := fun x => classOf (cη x)
  have hu : ∀ x, ∃ (i₀ : colourOf x ≅ colourOf x) (i₁ : E ⊗ colourOf x ≅ colourOf (L.app _ x)),
      u x = i₀.hom ≫ (λ_ (colourOf x)).inv ≫ e ▷ colourOf x ≫ i₁.hom := fun x => by
    obtain ⟨i₀, i₁, h⟩ := hη x
    exact ⟨i₀, i₁, Subtype.ext h⟩
  have hL : ∀ x, L.app _ x ∈ P := fun x => by
    obtain ⟨-, i₁, -⟩ := hu x
    exact isIso_whiskerRight_of_retract (Retract.ofIso i₁.symm)
      (he.isIso_whiskerRight_tensor (colourOf x))
  have hunit : ∀ x ∈ P, IsIso (u x) := fun x (hx : IsIso (e ▷ colourOf x)) => by
    obtain ⟨i₀, i₁, h⟩ := hu x
    rw [h]
    infer_instance
  have hLE : ∀ x, IsIso (E ◁ u x) := fun x => by
    obtain ⟨i₀, i₁, h⟩ := hu x
    have := he.isIso_whiskerLeft_whiskerRight (colourOf x)
    rw [h, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
    infer_instance
  have hnat : ∀ {a b : U _⦋0⦌} (c : Edge a b),
      classOf c ≫ u b = u a ≫ classOf (c.map L) := fun {a b} c => by
    have h := congrArg (underlyingToColours C).map
      (HoCat.component_natural (C := Uq) (D := Uq) (f := 𝟙 Uq) (g := ⟨L⟩) η h₀ h₁ c)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  -- the reflection
  have hinv : ∀ x ∈ P, InfinityCat.IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))) := fun x hx => by
    have : IsIso (classOf (cη x)) := hunit x hx
    exact isInvertibleEdge_of_edge_eq (f := cη x) rfl ((isInvertibleEdge_iff_edge (cη x)).2
      ((isInvertibleEdge_iff_isIso_homMk _).2 (isIso_homMk_of_isIso_classOf (cη x))))
  have hLη : IsInvertibleTransformation (η ≫ L) := fun x => by
    have hnat' := hnat (cη x)
    have := hunit _ (hL x)
    have hLx : IsIso (classOf ((cη x).map L)) := by
      have heq : classOf ((cη x).map L) = u (L.app _ x) := by
        obtain ⟨i₀, i₁, h⟩ := hu x
        have : IsIso (e ▷ colourOf (L.app _ (L.app _ x))) := hL _
        rw [← cancel_epi i₁.hom]
        refine (he.bijective_comp_whiskerRight (colourOf x) _).1 ?_
        refine (cancel_epi i₀.hom).1 ?_
        have h' := hnat'
        rw [show classOf (cη x) = _ from h] at h'
        simp only [Category.assoc] at h' ⊢
        rw [show u x = _ from h] at h'
        simpa only [Category.assoc] using h'.symm
      exact heq ▸ this
    exact isInvertibleEdge_of_edge_eq (f := (cη x).map L) rfl ((isInvertibleEdge_iff_edge _).2
      ((isInvertibleEdge_iff_isIso_homMk _).2 (isIso_homMk_of_isIso_classOf ((cη x).map L))))
  obtain ⟨F, adj, hF, hunit', hcounit⟩ :=
    exists_adjunction_fullSubcomplex_of_idempotent (C := Uq) L η h₀ h₁ hL hinv hLη
  let y' : (fullSubcomplex U P : SSet.{u}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  -- the transpose of `g` is invertible
  have hgL : IsIso (HomotopyCategory.homMk (g.map L).toTruncated) := by
    have := hLE w
    have := hLE y
    have : IsIso (E ◁ classOf (g.map L)) := by
      have : IsIso (E ◁ u w ≫ E ◁ classOf (g.map L)) := by
        rw [← whiskerLeft_comp, ← hnat, whiskerLeft_comp]
        infer_instance
      exact IsIso.of_isIso_comp_left (E ◁ u w) _
    have : IsIso (e ▷ colourOf (L.app _ w)) := hL w
    have : IsIso (e ▷ colourOf (L.app _ y)) := hL y
    have := isIso_of_isIso_whiskerLeft (e := e) (classOf (g.map L))
    exact isIso_homMk_of_isIso_classOf (g.map L)
  subst hF
  refine exists_fill_horn_of_reflection (P := P) F.hom adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit
    adj.ι₀_counit adj.ι₁_counit adj.right_triangle (y := y') g ?_ n σ₀ hσ₀ hP
  have h₁ : IsIso (HomotopyCategory.homMk (g.map F.hom).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (g.map F.hom).edge) rfl
        (isInvertibleEdge_fullSubcomplex (g.map F.hom).edge
        (isInvertibleEdge_of_edge_eq (f := g.map (F.hom ≫ (fullSubcomplex U P).ι)) rfl
          ((isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_isIso_homMk _).2 hgL))))))
  have h₂ : IsIso (HomotopyCategory.homMk
      (component adj.counit adj.ι₀_counit adj.ι₁_counit y').toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
        (lift (const y') (𝟙 Δ[1]) ≫ adj.counit))) rfl (hcounit y')))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

end Operators

end InfinityCat
