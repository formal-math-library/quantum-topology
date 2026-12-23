import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.DiscreteDuals
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.Objects

/-!
# Morphisms of `Γ`-diagrams in nerves and between commutative monoids

In the ∞-category of functors between the nerves of two categories the edges are the natural
transformations.  A commutative monoid is a symmetric monoidal (∞,n)-category whose objects are its
elements; in a model of (∞,n)-categories the functors between the images of two commutative monoids
are the homomorphisms, up to isomorphism.

## Main results

* `FurtherNotions.nonempty_natTrans_equiv_edge`: edges between functors of categories.
* `FurtherNotions.exists_addMonoidHom_of_hom`: strict maps between commutative monoids.
* `FurtherNotions.exists_addMonoidHom_functor`: functors between them in a model.
-/

universe u v

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet InfinityCat HigherCat
  HigherCat.InftyNCat

namespace FurtherNotions

/-- In the functor category of two nerves the edges between two functors are the natural
transformations. -/
theorem nonempty_natTrans_equiv_edge {J D : Type v} [SmallCategory J] [SmallCategory D]
    (F G : J ⥤ D) : Nonempty ((F ⟶ G) ≃ Edge (X := SSet.Fun (nerve J) (nerve D))
      (diagramVertex (nerveMap F)) (diagramVertex (nerveMap G))) := by
  have ends (H : nerve J ⊗ Δ[1] ⟶ nerve D) : ((ihom (nerve J)).obj (nerve D)).δ 1
      (SSet.yonedaEquiv (curry H)) = diagramVertex (ι₀ ≫ H) ∧ ((ihom (nerve J)).obj (nerve D)).δ 0
        (SSet.yonedaEquiv (curry H)) = diagramVertex (ι₁ ≫ H) :=
    ⟨δ_rev_yonedaEquiv_curry H 0, δ_rev_yonedaEquiv_curry H 1⟩
  have h (e : Edge (X := SSet.Fun (nerve J) (nerve D)) (diagramVertex (nerveMap F))
      (diagramVertex (nerveMap G))) :
      ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = nerveMap F ∧
        ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = nerveMap G :=
    ⟨diagramVertex_injective (by
        rw [← (ends _).1, curry_uncurry, Equiv.apply_symm_apply, e.src_eq]),
      diagramVertex_injective (by
        rw [← (ends _).2, curry_uncurry, Equiv.apply_symm_apply, e.tgt_eq])⟩
  exact ⟨{
    toFun := fun α => Edge.mk (SSet.yonedaEquiv (curry (nerveHomotopy α)))
      ((ends _).1.trans (congrArg diagramVertex (ι₀_nerveHomotopy α)))
      ((ends _).2.trans (congrArg diagramVertex (ι₁_nerveHomotopy α)))
    invFun := fun e => homotopyTransformation _ (h e).1 (h e).2
    left_inv := fun α => nerveHomotopy_injective ((eq_nerveHomotopy _ _ _).symm.trans (by simp))
    right_inv := fun e => Edge.ext (by
      change SSet.yonedaEquiv (curry (nerveHomotopy _)) = e.edge
      rw [← eq_nerveHomotopy, curry_uncurry, Equiv.apply_symm_apply]) }⟩

variable {n : ℕ} {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The strict maps between the `Γ`-objects of two commutative monoids are those of the
homomorphisms. -/
theorem exists_addMonoidHom_of_hom (φ : gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n ⟶
    gammaSet.obj (AddCommMonCat.of N) ⋙ discreteObject n) :
    ∃ f : M →+ N,
      φ = Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom f)) (discreteObject n) := by
  let η {m : ℕ} (a : Fin m → M) : Fin m → N :=
    ((φ.app m).hom.app (op (zeroIndex n))).app (op ⦋0⦌) a
  have hη {m : ℕ} (k : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (a : Fin m → M) :
      ((φ.app m).hom.app k).app Δ a = η a := by
    have h₁ := congrArg (fun t => t.app Δ a) ((φ.app m).hom.naturality (toZero k.unop).op)
    have h₂ := congrArg (fun t => t a) (((φ.app m).hom.app (op (zeroIndex n))).naturality
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op)
    exact h₁.trans h₂
  have map {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k) (a : Fin m → M) :
      η (gammaPush g.hom.toFun a) = gammaPush g.hom.toFun (η a) :=
    congrArg (fun t => (t.hom.app (op (zeroIndex n))).app (op ⦋0⦌) a) (φ.naturality g)
  have proj {m : ℕ} (a : Fin m → M) (β : Fin m) : η a β = η (fun _ : Fin 1 => a β) 0 :=
    (congrFun (gammaConst_map_segalMorphism (n := 0) m β (η a) (op (zeroIndex 0)) (op ⦋0⦌))
      (0 : Fin 1)).symm.trans (congrFun ((map (SegalGamma.segalMorphism m β) a).symm.trans
        (congrArg η (gammaConst_map_segalMorphism (n := 0) m β a (op (zeroIndex 0)) (op ⦋0⦌)))) 0)
  let f : M →+ N :=
    { toFun := fun x => η (fun _ : Fin 1 => x) 0
      map_zero' := congrFun ((congrArg η (gammaConst_map_fromZero (n := 0) (M := M) Fin.elim0
          (op (zeroIndex 0)) (op ⦋0⦌))).symm.trans ((map SegalGamma.fromZero Fin.elim0).trans
            (gammaConst_map_fromZero (n := 0) (η (Fin.elim0 : Fin 0 → M)) (op (zeroIndex 0))
              (op ⦋0⦌)))) (0 : Fin 1)
      map_add' := fun x y => (congrFun ((congrArg η (gammaConst_map_fold (n := 0) ![x, y]
          (op (zeroIndex 0)) (op ⦋0⦌))).symm.trans ((map SegalGamma.fold ![x, y]).trans
            (gammaConst_map_fold (n := 0) _ (op (zeroIndex 0)) (op ⦋0⦌)))) (0 : Fin 1)).trans
              (congrArg₂ (· + ·) (proj ![x, y] 0) (proj ![x, y] 1)) }
  refine ⟨f, ?_⟩
  ext m k Δ a
  exact (hη _ _ _).trans (funext fun β => proj a β)

/-- The strict map of a homomorphism determines it. -/
theorem addMonoidHom_eq_of_whiskerRight {f g : M →+ N}
    (h : Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom f)) (discreteObject n) =
      Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom g)) (discreteObject n)) : f = g :=
  AddMonoidHom.ext fun x => congrFun (congrArg (fun t =>
    ((t.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) (fun _ : Fin 1 => x)) h) (0 : Fin 1)

variable {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- Up to isomorphism the functors between the images of two commutative monoids in a model are the
homomorphisms, and they act on objects as these do. -/
theorem exists_addMonoidHom_functor (hL : IsModel L) (M N : Type u) [AddCommMonoid M]
    [AddCommMonoid N] :
    ∃ h : Edge (X := SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
        (diagramVertex (imageDiagram L (gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n)))
        (diagramVertex (imageDiagram L (gammaSet.obj (AddCommMonCat.of N) ⋙ discreteObject n))) →
          (M →+ N),
      Function.Surjective h ∧
        (∀ F G, h F = h G ↔ Nonempty (Edge.CompStruct F (Edge.id _) G)) ∧
          ∀ F x, Nonempty (Edge.CompStruct
            (objectEdge L (B := gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n)
              fun _ : Fin 1 => x) (component F)
            (objectEdge L (B := gammaSet.obj (AddCommMonCat.of N) ⋙ discreteObject n)
              fun _ : Fin 1 => h F x)) := by
  have := quasicategory_of_isModel hL
  choose φ hφ hu using fun F => existsUnique_imageFunctor hL (n := n)
    (A := gammaSet.obj (AddCommMonCat.of M) ⋙ discreteObject n)
    (S := gammaSet.obj (AddCommMonCat.of N)) F
  choose h hh using fun F => exists_addMonoidHom_of_hom (φ F)
  refine ⟨h, fun f => ?_, fun F G => ?_, fun F x => ?_⟩
  · let ψ := Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom f)) (discreteObject n)
    exact ⟨imageFunctor L ψ, addMonoidHom_eq_of_whiskerRight ((hh _).symm.trans
      (hu _ ψ ⟨Edge.CompStruct.compId _⟩).symm)⟩
  · have hF := (nonempty_compStruct_id_iff _ _).1 (hφ F)
    have hG := (nonempty_compStruct_id_iff _ _).1 (hφ G)
    rw [nonempty_compStruct_id_iff]
    constructor
    · intro e
      rw [← hF, ← hG, hh F, hh G, e]
    · intro e
      refine addMonoidHom_eq_of_whiskerRight ((hh F).symm.trans (Eq.trans ?_ (hh G)))
      exact hu G _ ((nonempty_compStruct_id_iff _ _).2 (hF.trans e))
  · have e := objectEdgeComp L (Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom (h F)))
      (discreteObject n)) fun _ : Fin 1 => x
    have hF := hφ F
    rw [hh F] at hF
    obtain ⟨s⟩ := hF
    refine (compStruct_assoc ⟨e⟩ ⟨componentComp s⟩ _).1 ⟨(Edge.CompStruct.compId _).ofEq rfl ?_ rfl⟩
    exact ((congrArg Edge.edge (Edge.map_id _ (evalAt C _))).trans
      (congrArg (fun w => (Edge.id w).edge) (evalAt_app_diagramVertex _ _))).symm

end FurtherNotions
