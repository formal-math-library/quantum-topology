/-
Symmetric monoidal quasicategories are symmetric monoidal `(∞, 1)`-categories.
-/
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.Checks.InfinityCat.Proofs.FullyFaithfulSegal
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ZeroProducts
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidalHigherCategory
import Canon.Lemmas.Links3.Proofs.InfinityCat.Quasicategory
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal

/-!
# Symmetric monoidal quasicategories

A symmetric monoidal quasicategory of the proofs is a functor from finite pointed sets to
quasicategories whose Segal maps are equivalences of quasicategories.  The official symmetric
monoidal `(∞, m + 1)`-categories are diagrams of quasicategories whose classifying diagrams form a
symmetric monoidal complete `(m + 1)`-fold Segal space.  For `m = 0` the two are the same: functors
to a quasicategory are together an equivalence to its power exactly when their maps of classifying
diagrams are together a levelwise weak equivalence.

## Main results

* `Published3.Links.MonoidalQuasicategory.isEquivalence_piLift_iff`: the Segal conditions agree.
* `Published3.Links.MonoidalQuasicategory.equiv`: the two structures are the same for `m = 0`.
* `Published3.Links.MonoidalQuasicategory.underlying_equiv`: so are the underlying quasicategories.
-/

universe u

open CategoryTheory Limits Opposite Simplicial HigherCat InfinityCat SSet

namespace Published3.Links.MonoidalQuasicategory

section Segal

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

open Checks.FullyFaithfulSegal in
/-- A functor of quasicategories is an equivalence if its map of classifying diagrams is a levelwise
weak equivalence. -/
theorem isEquivalence_of_classifyingSegalSpace (F : C ⟶ D)
    (h : ∀ K, HigherCat.IsWeakEquivalence ((classifyingSegalSpace.map F).app K)) :
    InfinityCat.IsEquivalence F := by
  have kC := FurtherTheory.kanComplex_classifyingSegalSpace C
  have kD := FurtherTheory.kanComplex_classifyingSegalSpace D
  have hf := isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kC kD h
  refine isEquivalence_of_isFullyFaithful_of_essSurj
    ((isFullyFaithful_classifyingSegalSpace_map_iff F).1 hf.2) fun d => ?_
  obtain ⟨y, rfl⟩ := objectOf_surjective d
  obtain ⟨c, hc⟩ := (h (op (zeroIndex 1))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have := kD (op (zeroIndex 1))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  refine ⟨objectOf x, ?_⟩
  rw [← objectOf_objMap]
  exact ⟨e.map (value D), (isInvertibleEdge_of_kanComplex e).map (value D)⟩

/-- Functors to a quasicategory are together an equivalence to its power exactly when their maps of
classifying diagrams are together a levelwise weak equivalence. -/
theorem isEquivalence_piLift_iff {ι : Type} (g : ι → (C ⟶ D)) :
    InfinityCat.IsEquivalence (Pi.lift g) ↔ ∀ K, HigherCat.IsWeakEquivalence
      (Pi.lift fun i => (classifyingSegalSpace.map (g i)).app K) := by
  refine ⟨FurtherTheory.isWeakEquivalence_piLift_classifyingSegalSpace g, fun h =>
    isEquivalence_of_classifyingSegalSpace _ fun K => ?_⟩
  let ψ := Pi.lift fun i => (classifyingSegalSpace.map (Pi.π (fun _ : ι => D) i)).app K
  have : IsIso ψ := FurtherTheory.isIso_piComparison_classifyingSegalSpace (fun _ : ι => D) K
  refine HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso ψ) ?_
  convert h K using 1
  refine Pi.hom_ext _ _ fun i => ?_
  rw [Pi.lift_π, Category.assoc, Pi.lift_π, ← NatTrans.comp_app,
    ← CategoryTheory.Functor.map_comp, Pi.lift_π]

end Segal

noncomputable section

/-- A functor on finite pointed sets, as a diagram with no further simplicial directions. -/
abbrev diagram₀ (D : Canon.SegalGamma ⥤ SSet.{u}) :
    SegalGamma ⥤ (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  MonoidalHigherCategory.diagramEquiv (CategoryTheory.Prod.fst _ _ ⋙ D)

variable (D : Canon.SegalGamma ⥤ SSet.{u})

/-- The simplicial spaces that the diagram presents are the classifying diagrams of its values. -/
def classifyingIso (k : SegalGamma) :
    (diagram₀ D ⋙ classifyingSpaces 0).obj k ≅ classifyingSegalSpace.obj (D.obj ⟨k⟩) :=
  NatIso.ofComponents (fun K => Iso.refl _) fun {K L} f => by
    simp [classifyingSpaces, diagram₀, MonoidalHigherCategory.diagramEquiv]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The classifying diagrams of a functor to quasicategories form a symmetric monoidal complete
Segal space exactly when the Segal maps of the functor are equivalences of quasicategories. -/
theorem isSymmetricMonoidalComplete_iff (hD : ∀ X, Quasicategory (D.obj X)) :
    IsSymmetricMonoidalComplete (diagram₀ D ⋙ classifyingSpaces 0) ↔
      ∀ m, IsCategoricalEquivalence_o (Pi.lift fun β : Fin m ↦
        D.map (Canon.SegalGamma.proj m β)) := by
  have hc (k : SegalGamma) : IsCompleteNFoldSegal ((diagram₀ D ⋙ classifyingSpaces 0).obj k) :=
    (Checks.MoritaMapping.isCompleteNFoldSegal_classifyingDiagram (D.obj ⟨k⟩)).of_iso
      (classifyingIso D k).symm
  have e (m : ℕ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) (β : Fin m) :
      ((diagram₀ D ⋙ classifyingSpaces 0).map (SegalGamma.segalMorphism m β)).app K =
        (classifyingSegalSpace.map (D.map (Canon.SegalGamma.proj m β))).app K := by
    rw [← Bridge.toCanonGamma_map_segalMorphism]
    rfl
  refine ⟨fun h m => ?_, fun h => ⟨⟨fun k => (hc k).1, fun m K => ?_⟩, hc⟩⟩
  · have := hD ⟨m⟩
    have := hD ⟨1⟩
    refine (Quasicategory.isCategoricalEquivalence_iff _).2
      ((isEquivalence_piLift_iff _).2 fun K => ?_)
    have := h.1.2 m K
    simp only [e] at this
    exact this
  · have := hD ⟨m⟩
    have := hD ⟨1⟩
    simp only [e]
    exact (isEquivalence_piLift_iff _).1 ((Quasicategory.isCategoricalEquivalence_iff _).1 (h m)) _

/-- With no further simplicial directions an index is a finite pointed set. -/
theorem fst_comp_sectL :
    CategoryTheory.Prod.fst Canon.SegalGamma (Canon.MultiSimplex 0)ᵒᵖ ⋙
      Prod.sectL _ (op (zeroIndex 0)) = 𝟭 _ := by
  have h (x : (Canon.MultiSimplex 0)ᵒᵖ) : x = op (zeroIndex 0) :=
    Opposite.unop_injective (funext fun i => i.elim0)
  refine CategoryTheory.Functor.hext (fun p => Prod.ext rfl (h p.2).symm)
    fun ⟨a, x⟩ ⟨b, y⟩ f => ?_
  obtain rfl := h x
  obtain rfl := h y
  exact heq_of_eq (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => i.elim0)))

/-- The functors on finite pointed sets are the diagrams with no further simplicial directions. -/
def diagramEquiv₀ : (Canon.SegalGamma ⥤ SSet.{u}) ≃
    (SegalGamma ⥤ (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :=
  Equiv.trans
    { toFun := fun D => CategoryTheory.Prod.fst _ _ ⋙ D
      invFun := fun E => Prod.sectL _ (op (zeroIndex 0)) ⋙ E
      left_inv := fun _ => rfl
      right_inv := fun E => congrArg (· ⋙ E) fst_comp_sectL }
    MonoidalHigherCategory.diagramEquiv

/-- **Symmetric monoidal quasicategories** are the official symmetric monoidal
`(∞, 1)`-categories. -/
def equiv : Canon.SymmetricMonoidalQuasicategory.{u} ≃ Published3.MonoidalHigherCategory.{u} 0 where
  toFun C := ⟨diagramEquiv₀ C.diagram, fun k _ => C.isQuasicategory ⟨k⟩,
    (isSymmetricMonoidalComplete_iff _ C.isQuasicategory).2 C.segal⟩
  invFun C :=
    have h (X : Canon.SegalGamma) : Quasicategory ((diagramEquiv₀.symm C.diagram).obj X) :=
      C.quasicategory X.card _
    ⟨diagramEquiv₀.symm C.diagram, h, (isSymmetricMonoidalComplete_iff _ h).1 (by
      change IsSymmetricMonoidalComplete (diagramEquiv₀ (diagramEquiv₀.symm C.diagram) ⋙ _)
      rw [Equiv.apply_symm_apply]
      exact C.isSymmetricMonoidalComplete)⟩
  left_inv C := by
    rcases C with ⟨D, h, h'⟩
    simp
  right_inv C := by
    rcases C with ⟨D, h, h'⟩
    simp

/-- **Underlying quasicategories.** The two structures have the same underlying quasicategory. -/
theorem underlying_equiv (C : Canon.SymmetricMonoidalQuasicategory.{u}) :
    (equiv C).underlying = C.underlying :=
  rfl

end

end Published3.Links.MonoidalQuasicategory
