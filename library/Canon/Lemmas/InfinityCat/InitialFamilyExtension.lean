import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.InitialExtension

/-!
# Families of coCartesian edges from a part with the initial object

Over the nerve of a category with an initial object, a family of coCartesian edges on the objects
with a property extends to all objects, over a given map to the base, if the initial object has the
property.

## Main results

* `InfinityCat.exists_coCartesian_family_of_isInitial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {J : Type u} [Category.{0} J] {j₀ : J} {X S : SSet.{u}} {p : X ⟶ S}

/-- A family of coCartesian edges on the objects with a property extends to all objects when the
initial object has the property. -/
theorem exists_coCartesian_family_of_isInitial [Quasicategory S] (hp : IsCoCartesianFibration p)
    (h₀ : IsInitial j₀) (P : ObjectProperty J) (hP : P j₀) (H : nerve P.FullSubcategory ⟶ X)
    (f : nerve J ⟶ S) (hf : H ≫ p = nerveMap P.ι ≫ f)
    (h : ∀ e, IsCoCartesianEdge p (H.app (op ⦋1⦌) e)) :
    ∃ G : nerve J ⟶ X, nerveMap P.ι ≫ G = H ∧ G ≫ p = f ∧
      ∀ e, IsCoCartesianEdge p (G.app (op ⦋1⦌) e) := by
  have := hp.1
  let A : (nerve J).Subcomplex :=
    { obj := fun Δ => {x | ∀ i, P ((x : ComposableArrows J Δ.unop.len).obj i)}
      map := fun _ _ hx _ => hx _ }
  let r : (A : SSet.{u}) ⟶ nerve P.FullSubcategory :=
    { app := fun Δ => ↾fun x => P.lift (x.1 : ComposableArrows J Δ.unop.len) x.2
      naturality := fun _ _ _ => rfl }
  let s : nerve P.FullSubcategory ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (nerveMap P.ι) (by
      rintro Δ _ ⟨x, rfl⟩
      exact fun i => ((x : ComposableArrows P.FullSubcategory Δ.unop.len).obj i).property)
  let θ : (Functor.const J).obj j₀ ⟶ 𝟭 J :=
    { app := h₀.to, naturality := fun _ _ _ => h₀.hom_ext _ _ }
  let c : (A : SSet.{u}) ⊗ Δ[1] ⟶ A := Subcomplex.lift (A.ι ▷ Δ[1] ≫ initialContraction h₀) (by
    rintro Δ _ ⟨⟨x, t⟩, rfl⟩ i
    have key : ∀ (j : Fin 2) (y : J), P y → P ((transformationFunctor θ).obj (j, y)) := by
      intro j y hy
      fin_cases j
      exacts [hP, hy]
    exact key _ _ (x.2 i))
  let o : P.FullSubcategory := ⟨j₀, hP⟩
  have hc₀ : ι₀ ≫ c = SSet.const (nerveEquiv.symm o) ≫ s :=
    (cancel_mono A.ι).1 ((ι₀_comp_assoc A.ι (initialContraction h₀)).trans (by
      rw [ι₀_initialContraction]
      rfl))
  have hc₁ : ι₁ ≫ c = 𝟙 _ := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_initialContraction h₀) m) x.1)
  have hav : (SSet.const (nerveEquiv.symm o) ≫ H) ≫ p = ι₀ ≫ initialContraction h₀ ≫ f := by
    rw [← Category.assoc ι₀, ι₀_initialContraction, Category.assoc, hf]
    rfl
  obtain ⟨G, hGA, hG₀, hGp, hGe⟩ := exists_coCartesian_homotopy_extension (p := p) A
    (c ≫ r ≫ H) (SSet.const (nerveEquiv.symm o) ≫ H) (initialContraction h₀ ≫ f) (by
      rw [← Category.assoc, hc₀]
      rfl) (by
      rw [Category.assoc, Category.assoc, hf]
      rfl) hav (fun k => (component_comp (c ≫ r) H k).symm ▸ h _) fun b _ => hp.2 _ _ (by
        rw [δ_one_component, ← hav, comp_app, comp_apply])
  have key : ∀ e, IsCoCartesianEdge p ((ι₁ ≫ G).app (op ⦋1⦌) e) := fun e =>
    isCoCartesianEdge_app_end hp.1 G e (by
      rw [hG₀]
      exact h _) hGe
  refine ⟨ι₁ ≫ G, ?_, ?_, key⟩
  · calc nerveMap P.ι ≫ ι₁ ≫ G = s ≫ ι₁ ≫ A.ι ▷ Δ[1] ≫ G := rfl
      _ = s ≫ (ι₁ ≫ c) ≫ r ≫ H := by rw [hGA, Category.assoc]
      _ = H := by
        rw [hc₁, Category.id_comp]
        rfl
  · rw [Category.assoc, hGp, ← Category.assoc, ι₁_initialContraction, Category.id_comp]

end InfinityCat
