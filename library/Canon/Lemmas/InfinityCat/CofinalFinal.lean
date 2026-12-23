import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.PresheafElements
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Sifted

/-!
# Functors with cofinal nerve are final

If the nerve of a functor `G : C ⥤ D` is a cofinal map of simplicial sets, then `G` is a final
functor: every category of structured arrows from an object of `D` to `G` is connected.  In
particular a category whose nerve is a sifted simplicial set is a sifted category.

The proof tests cofinality against the discrete right fibration of the presheaf that sends
`d` to the functions, with values in a fixed type, on the morphisms from a fixed object `d₀`
to `d`.  A function on the structured arrows from `d₀` to `G` that is constant along morphisms
is a lift of the nerve of `G` to this fibration; it extends to a section, and the value of the
section at `d₀` shows that the function is constant.

The categories have their objects in `Type (max u v)` and their morphisms in `Type v`, so that
the presheaf takes values in the universe of the objects.

## Main results

* `InfinityCat.final_of_isCofinal_nerveMap`: a functor whose nerve is cofinal is final.
* `InfinityCat.isSifted_of_isSifted_nerve`: a category whose nerve is sifted is sifted.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

/-- The presheaf on `D` of functions, with values in a type `α`, on the morphisms from a
fixed object `d₀`. -/
def homFunctions (d₀ : D) (α : Type (max u v)) : Dᵒᵖ ⥤ Type (max u v) where
  obj d := (d₀ ⟶ d.unop) → α
  map f := ↾fun x g ↦ x (g ≫ f.unop)
  map_id d := by
    ext x g
    exact congrArg x (Category.comp_id g)
  map_comp f f' := by
    ext x g
    exact congrArg x (Category.assoc g f'.unop f.unop).symm

/-- A function on the structured arrows from `d₀` to a functor `G` that is constant along
morphisms, as a functor over `G` to the elements of the presheaf of functions on the morphisms
from `d₀`. -/
def homFunctionsLift (G : C ⥤ D) (d₀ : D) {α : Type (max u v)} (φ : StructuredArrow d₀ G → α)
    (hφ : ∀ {j₁ j₂ : StructuredArrow d₀ G} (_ : j₁ ⟶ j₂), φ j₁ = φ j₂) :
    C ⥤ PresheafElements (homFunctions d₀ α) where
  obj c := ⟨G.obj c, fun g ↦ φ (StructuredArrow.mk g)⟩
  map {c c'} f := ⟨G.map f, by
    funext g
    exact (hφ (StructuredArrow.homMk f rfl : StructuredArrow.mk g ⟶
      StructuredArrow.mk (g ≫ G.map f))).symm⟩
  map_id c := PresheafElements.hom_ext (G.map_id c)
  map_comp f f' := PresheafElements.hom_ext (G.map_comp f f')

/-- If the nerve of `G`, followed by an isomorphism, is cofinal, then a function on the
structured arrows from `d₀` to `G` that is constant along morphisms comes from a section of
the elements of the presheaf of functions on the morphisms from `d₀`. -/
theorem exists_section_homFunctions (G : C ⥤ D) {T : SSet.{max u v}} (e : nerve D ≅ T)
    (hG : IsCofinal (nerveMap G ≫ e.hom)) (d₀ : D) {α : Type (max u v)}
    (φ : StructuredArrow d₀ G → α)
    (hφ : ∀ {j₁ j₂ : StructuredArrow d₀ G} (_ : j₁ ⟶ j₂), φ j₁ = φ j₂) :
    ∃ s : nerve D ⟶ nerve (PresheafElements (homFunctions d₀ α)),
      s ≫ nerveMap (PresheafElements.proj _) = 𝟙 _ ∧
        nerveMap G ≫ s = nerveMap (homFunctionsLift G d₀ φ hφ) := by
  have hq := (isDiscreteRightFibration_nerveMap_proj (homFunctions d₀ α)).comp_iso e
  obtain ⟨k, hk₁, hk₂⟩ :=
    hq.exists_section_of_isCofinal hG (nerveMap (homFunctionsLift G d₀ φ hφ)) rfl
  refine ⟨e.hom ≫ k, ?_, ?_⟩
  · calc (e.hom ≫ k) ≫ nerveMap (PresheafElements.proj _)
        = e.hom ≫ (k ≫ nerveMap (PresheafElements.proj _) ≫ e.hom) ≫ e.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = 𝟙 _ := by rw [hk₁, Category.id_comp, Iso.hom_inv_id]
  · rw [← Category.assoc]
    exact hk₂

/-- A functor between categories whose nerve, followed by an isomorphism, is a cofinal map of
simplicial sets is a final functor. -/
theorem final_of_isCofinal_nerveMap_comp_iso (G : C ⥤ D) {T : SSet.{max u v}}
    (e : nerve D ≅ T) (hG : IsCofinal (nerveMap G ≫ e.hom)) : G.Final := by
  refine ⟨fun d₀ ↦ ?_⟩
  have : Nonempty (StructuredArrow d₀ G) := by
    by_contra hne
    have : IsEmpty (StructuredArrow d₀ G) := not_nonempty_iff.mp hne
    obtain ⟨s, hs, -⟩ := exists_section_homFunctions G e hG d₀ (α := PEmpty)
      (fun j ↦ isEmptyElim j) (fun {j₁} _ ↦ isEmptyElim j₁)
    have hz : ((s.app (op ⦋0⦌) (ComposableArrows.mk₀ d₀)).obj 0).base = d₀ :=
      congrArg (fun t : ComposableArrows D 0 ↦ t.obj 0)
        (congrFun (congrArg (fun f : nerve D ⟶ nerve D ↦ (f.app (op ⦋0⦌) : _ → _)) hs)
          (ComposableArrows.mk₀ d₀))
    exact PEmpty.elim (((s.app (op ⦋0⦌) (ComposableArrows.mk₀ d₀)).obj 0).elt (eqToHom hz.symm))
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} φ hφ j j' ↦ ?_
  obtain ⟨s, hs₁, hs₂⟩ := exists_section_homFunctions G e hG d₀ φ hφ
  have key : ∀ (c : C) (g : d₀ ⟶ G.obj c), (s.app (op ⦋0⦌) (ComposableArrows.mk₀ d₀)).obj 0 =
      ⟨d₀, fun h ↦ φ (StructuredArrow.mk (h ≫ g))⟩ := by
    intro c g
    let e₁ : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ g
    let ψ : (homFunctions d₀ α).obj (op (e₁.obj (Fin.last 1))) :=
      fun h ↦ φ (StructuredArrow.mk h)
    have hse : s.app (op ⦋1⦌) e₁ = PresheafElements.liftLast _ e₁ ψ := by
      refine PresheafElements.chain_ext _ _ _ ?_ ?_
      · exact congrFun (congrArg (fun f : nerve D ⟶ nerve D ↦ (f.app (op ⦋1⦌) : _ → _)) hs₁) e₁
      · rw [PresheafElements.liftLast_obj_last]
        have h1 : vertexOf (X := nerve D) e₁ (Fin.last 1) =
            (nerveMap G).app (op ⦋0⦌) (ComposableArrows.mk₀ c) := ComposableArrows.ext₀ rfl
        have h2 : (s.app (op ⦋1⦌) e₁).obj (Fin.last 1) =
            (vertexOf (s.app (op ⦋1⦌) e₁) (Fin.last 1)).obj 0 := rfl
        rw [h2, vertexOf_app, h1]
        exact congrArg (fun t : ComposableArrows _ 0 ↦ t.obj 0)
          (congrFun (congrArg (fun f : nerve C ⟶ _ ↦ (f.app (op ⦋0⦌) : _ → _)) hs₂)
            (ComposableArrows.mk₀ c))
    have h0 : vertexOf (X := nerve D) e₁ 0 = ComposableArrows.mk₀ d₀ :=
      ComposableArrows.ext₀ rfl
    calc (s.app (op ⦋0⦌) (ComposableArrows.mk₀ d₀)).obj 0
        = (s.app (op ⦋0⦌) (vertexOf (X := nerve D) e₁ 0)).obj 0 := by rw [h0]
      _ = (vertexOf (s.app (op ⦋1⦌) e₁) 0).obj 0 := by rw [vertexOf_app]
      _ = (PresheafElements.liftLast _ e₁ ψ).obj 0 := by rw [hse]; rfl
      _ = ⟨d₀, fun h ↦ φ (StructuredArrow.mk (h ≫ g))⟩ := rfl
  have h := (key j.right j.hom).symm.trans (key j'.right j'.hom)
  have h' := congrFun (eq_of_heq (PresheafElements.mk.inj h).2) (𝟙 d₀)
  simp only [Category.id_comp] at h'
  exact h'

/-- A functor between categories whose nerve is a cofinal map of simplicial sets is a final
functor. -/
theorem final_of_isCofinal_nerveMap (G : C ⥤ D) (hG : IsCofinal (nerveMap G)) : G.Final :=
  final_of_isCofinal_nerveMap_comp_iso G (Iso.refl _)
    (by rwa [Iso.refl_hom, Category.comp_id])

/-- A category whose nerve is a sifted simplicial set is a sifted category. -/
theorem isSifted_of_isSifted_nerve (h : IsSifted (nerve C)) : CategoryTheory.IsSifted C := by
  have : Nonempty C := h.1.map nerveEquiv
  have : (Functor.diag C).Final :=
    final_of_isCofinal_nerveMap_comp_iso (Functor.diag C) (nerveProdIso C C) h.2
  exact {}

end InfinityCat
