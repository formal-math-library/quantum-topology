import Canon.Lemmas.InfinityCat.CartesianProduct.Members
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SatakeTheory.Existence.Proofs.LevelParts

/-!
# The symmetric monoidal infinity-category of product diagrams

Let `D` be an infinity-category with finite products.  A product diagram on the parts of a pointed
finite set is determined by its values at the points, so product diagrams on the parts of
`{*, 1, …, n}` are families of `n` objects of `D`.  Hence the family of product diagrams is a
symmetric monoidal infinity-category.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions and results

* `InfinityCat.isSymmetricMonoidal_of_isEquivalence`: the criterion used.
* `InfinityCat.FinPart.products`: the family of product diagrams, with its projection
  `productsProj`.
* `InfinityCat.FinPart.isEquivalence_valueAt`: its fibres are powers of `D`.
* `InfinityCat.FinPart.isSymmetricMonoidal_productsProj`
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

section Values

/-- An equivalence with the simplicial set of families is an equivalence with the product. -/
theorem isEquivalence_pi_lift_of_piSSetLift {ι : Type} {A : SSet.{u}} {Z : ι → SSet.{u}}
    [∀ i, Quasicategory (Z i)] {f : ∀ i, A ⟶ Z i} (h : IsEquivalence (piSSetLift f)) :
    IsEquivalence (Pi.lift f) := by
  have : IsIso (Pi.lift fun i => piSSetProj (X := Z) i) :=
    isIso_pi_lift_of_bijective _ _ (fun d x y hxy => funext hxy) fun d z => ⟨z, fun i => rfl⟩
  have : Quasicategory (piSSet Z) := h.2.1
  have e : Pi.lift f = piSSetLift f ≫ Pi.lift fun i => piSSetProj (X := Z) i :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, piSSetLift_proj]
  rw [e]
  exact h.comp (isEquivalence_of_isIso_map _)

variable {D : SSet.{u}} [Quasicategory D]

/-- An equivalence with a product of one factor is an equivalence with the factor. -/
theorem isEquivalence_of_isEquivalence_lift {V : SSet.{u}} {f : Fin 1 → (V ⟶ D)}
    (h : IsEquivalence (Pi.lift f)) : IsEquivalence (f 0) := by
  have : IsIso (Pi.π (fun _ : Fin 1 => D) 0) := (productUniqueIso fun _ : Fin 1 => D).isIso_hom
  have := h.2.1
  exact Pi.lift_π f 0 ▸ h.comp (isEquivalence_of_isIso_map (Pi.π (fun _ : Fin 1 => D) 0))

/-- A coCartesian fibration over pointed finite sets is symmetric monoidal if its fibres are powers
of an infinity-category and the functors associated to the `ρ^i` correspond to the projections. -/
theorem isSymmetricMonoidal_of_isEquivalence {X : SSet.{u}} {p : X ⟶ NFin.{u}}
    (hp : IsCoCartesianFibration p) {v : ∀ n, Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ D)}
    (hv : ∀ n, IsEquivalence (Pi.lift (v n)))
    (h : ∀ n i F, IsAssociatedFunctor p (NFin.rho n i) F →
      AreNaturallyEquivalent (v n i) (F ≫ v 1 0)) : IsSymmetricMonoidal p where
  isCoCartesianFibration := hp
  segal n := by
    choose F hF using fun i => hp.exists_isAssociatedFunctor (NFin.rho n i)
    have e : Pi.lift F ≫ (Pi.lift fun i : Fin n => Pi.π _ i ≫ v 1 0) =
        Pi.lift fun i => F i ≫ v 1 0 :=
      Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π_assoc]
    exact ⟨F, hF, IsEquivalence.of_comp_right
      (isEquivalence_pi_map (fun _ => v 1 0) fun _ => isEquivalence_of_isEquivalence_lift (hv 1))
      (e ▸ (hv n).of_areNaturallyEquivalent
        (AreNaturallyEquivalent.pi_lift fun i => h n i (F i) (hF i)))⟩

end Values

namespace FinPart

open SatakeTheory SatakeTheory.SectionFamily OrderedElements FurtherTheorems.FunctorFamilies

variable {D : SSet.{u}} (m : FinPtd.{u})

variable (D) in
/-- The diagrams over a pointed finite set, as functors on its parts. -/
def toDiagrams : (fibre (diagramsProj D) (nerveEquiv.symm m) : SSet.{u}) ⟶
    (ihom (nerve (Fibre partsFunctor m))).obj D :=
  toFunctors (nerveMap forget) D (nerveEquiv.symm m) ≫
    (MonoidalClosed.pre (toFibre partsFunctor m)).app D

instance : IsIso (toDiagrams D m) := by
  have : IsIso (toFunctors (nerveMap forget) D (nerveEquiv.symm m)) := (functorsIso _ _ _).isIso_hom
  have : IsIso ((MonoidalClosed.pre (toFibre partsFunctor m)).app D) :=
    inferInstanceAs (IsIso ((MonoidalClosed.internalHom.map (toFibre partsFunctor m).op).app D))
  unfold toDiagrams
  infer_instance

variable {m}

/-- The functor of a vertex is its diagram. -/
theorem homOfVertex_toDiagrams (x : (fibre (diagramsProj D) (nerveEquiv.symm m) : SSet.{u}) _⦋0⦌)
    (h) : SSet.homOfVertex ((toDiagrams D m).app _ x) = diagramOf x.1 h := by
  refine (homOfVertex_pre_app_vertex (toFibre partsFunctor m)
    ((toFunctors (nerveMap forget) D (nerveEquiv.symm m)).app _ x)).trans ?_
  have h₁ : MonoidalClosed.uncurry (toFunctors (nerveMap forget) D (nerveEquiv.symm m)) =
      (β_ _ _).hom ≫ fibreEval _ _ _ ≫ fst _ _ := MonoidalClosed.uncurry_curry _
  rw [SSet.homOfVertex, SSet.yonedaEquiv_symm_zero, ← const_comp,
    MonoidalClosed.uncurry_natural_left, h₁]
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => rfl

/-- The values of the functors on the parts. -/
theorem toDiagrams_evalAt (b : Fibre partsFunctor m) :
    toDiagrams D m ≫ SSet.evalAt D (nerveEquiv.symm b) =
      value (fibre (diagramsProj D) (nerveEquiv.symm m)).ι
        (SSet.const (nerveEquiv.symm ((fibreIncl partsFunctor m).obj b)))
        ((fibre_ι_comp (diagramsProj D) _).trans
          ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (const_comp _ _).symm)) := by
  have h₁ : MonoidalClosed.uncurry (toFunctors (nerveMap forget) D (nerveEquiv.symm m)) =
      (β_ _ _).hom ≫ fibreEval _ _ _ ≫ fst _ _ := MonoidalClosed.uncurry_curry _
  have h₂ {A K : SSet.{u}} (g : A ⟶ (ihom K).obj D) (k : K _⦋0⦌) : g ≫ SSet.evalAt D k =
      CartesianMonoidalCategory.lift (SSet.const k) (𝟙 A) ≫ MonoidalClosed.uncurry g := by
    rw [SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp]
  refine (h₂ (toDiagrams D m) _).trans ?_
  rw [toDiagrams, MonoidalClosed.uncurry_pre_app, h₁]
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => rfl

variable (D) in
/-- The product diagrams on the parts of pointed finite sets. -/
abbrev products : (diagrams D).Subcomplex := fullSubcomplex _ (productDiagrams D)

variable (D) in
/-- The projection of the family of product diagrams. -/
abbrev productsProj : (products D : SSet.{u}) ⟶ nerve FinPtd.{u} :=
  (products D).ι ≫ diagramsProj D

/-- The family of diagrams is a coCartesian fibration. -/
theorem isCoCartesianFibration_diagramsProj [Quasicategory D] :
    IsCoCartesianFibration (diagramsProj D) :=
  FurtherNotions.SectionsAlong.isCoCartesianFibration_proj isCartesianFibration_forget.{u}
    (isCoCartesianFibration_snd D (nerve FinPart.{u}))

/-- The family of product diagrams is a coCartesian fibration. -/
theorem isCoCartesianFibration_productsProj [Quasicategory D] :
    IsCoCartesianFibration (productsProj D) :=
  isCoCartesianFibration_fullSubfamily isCoCartesianFibration_diagramsProj
    isPushforwardClosed_productDiagrams

/-- The value at a part of the diagrams over a pointed finite set. -/
def valueAt (b : Fibre partsFunctor m) :
    (fibre (productsProj D) (nerveEquiv.symm m) : SSet.{u}) ⟶ D :=
  value ((fibre (productsProj D) (nerveEquiv.symm m)).ι ≫ (products D).ι)
    (SSet.const (nerveEquiv.symm ((fibreIncl partsFunctor m).obj b)))
    ((Category.assoc _ _ _).trans ((fibre_ι_comp (productsProj D) _).trans
      ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (const_comp _ _).symm)))

/-- **Product diagrams are families of values at the points.** -/
theorem isEquivalence_valueAt [Quasicategory D]
    (hD : ∀ {ι : Type} [Finite ι] (a : ι → D _⦋0⦌), ∃ (x : D _⦋0⦌) (e : ∀ i, Edge x (a i)),
      IsProductCone (ComplementaryLemmas.edgeFan e)) (m : FinPtd.{u}) :
    IsEquivalence (Pi.lift fun i => valueAt (D := D) (point m i)) := by
  refine isEquivalence_pi_lift_of_piSSetLift ?_
  obtain ⟨θ, hθ, hθι⟩ := exists_isIso_fibre_fullSubfamily (diagramsProj D) (productDiagrams D)
    (nerveEquiv.symm m)
  have := isCoCartesianFibration_diagramsProj (D := D).1
  have := isCoCartesianFibration_productsProj (D := D).1
  have : Quasicategory (fibre (diagramsProj D) (nerveEquiv.symm m) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (productsProj D) (nerveEquiv.symm m) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hx (x : (fibre (diagramsProj D) (nerveEquiv.symm m) : SSet.{u}) _⦋0⦌) :
      (diagramsProj D).app _ x.1 = nerveEquiv.symm m :=
    (congrArg (fun f : (fibre (diagramsProj D) _ : SSet.{u}) ⟶ _ => f.app _ x)
      (fibre_ι_comp (diagramsProj D) _)).trans (const_app_vertex _ _)
  obtain ⟨G, hG, hGe⟩ := isEquivalenceBetween_preimage_of_isIso (toDiagrams D m)
    (S := {x | x.1 ∈ productDiagrams D})
    (T := {F | IsProductDiagram (point m) (SSet.homOfVertex F)}) fun x => by
      refine Iff.trans ⟨fun h => h m (hx x), fun h m' hm' => ?_⟩
        (iff_of_eq (congrArg (IsProductDiagram (point m)) (homOfVertex_toDiagrams x (hx x)).symm))
      obtain rfl : m = m' := nerveEquiv.symm.injective ((hx x).symm.trans hm')
      exact h
  have hK := isEquivalence_valuesAtCells.{0} (cell := point m) (X := D)
    (fun i j f => ((nonempty_hom_point_iff _ _).1 ⟨f⟩).symm) fun b a => hD a
  have e : piSSetLift (fun i => valueAt (D := D) (point m i)) =
      θ ≫ G ≫ (InfinityCat.productDiagrams (point m) D).ι ≫ valuesAtCells (point m) D := by
    refine piSSet_hom_ext fun i => ?_
    have h : (InfinityCat.productDiagrams (point m) D).ι ≫ valuesAtCells (point m) D ≫
      piSSetProj i = (InfinityCat.productDiagrams (point m) D).ι ≫
        SSet.evalAt D (nerveEquiv.symm (point m i)) := rfl
    rw [Category.assoc, Category.assoc, Category.assoc, h, reassoc_of% hG]
    refine Eq.trans ?_ (congrArg (fun f => θ ≫ (fullSubcomplex _ _).ι ≫ f)
      (toDiagrams_evalAt (point m i)).symm)
    exact (value_congr ((Category.assoc _ _ _).trans hθι).symm (SSet.comp_const _ _).symm _ _).trans
      (comp_value (θ ≫ (fullSubcomplex _ _).ι) _ _ _).symm
  rw [e]
  exact (isEquivalence_of_isIso_map θ).comp (hGe.comp hK)

/-- The functors associated to maps of pointed finite sets preserve the values at inverse images of
parts. -/
theorem areNaturallyEquivalent_valueAt [Quasicategory D] {m n : FinPtd.{u}} (α : m ⟶ n)
    {F : (fibre (productsProj D) (nerveEquiv.symm m) : SSet.{u}) ⟶
      (fibre (productsProj D) (nerveEquiv.symm n) : SSet.{u})}
    (hF : IsAssociatedFunctor (productsProj D) (nerve.edgeMk α) F) (b : Fibre partsFunctor n) :
    AreNaturallyEquivalent (valueAt ((inverseImage α).obj b)) (F ≫ valueAt b) := by
  obtain ⟨H, ⟨hH, hc⟩, h₀, h₁⟩ := hF
  let y : (nerve FinPart.{u}) _⦋1⦌ :=
    ComposableArrows.mk₁ (pullback α (OrderDual.ofDual b.val.down))
  have h : (H ≫ (products D).ι) ≫ diagramsProj D =
      (snd _ _ ≫ yonedaEquiv.symm y) ≫ nerveMap forget := by
    refine (Category.assoc _ _ _).trans (hH.trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact congrArg (snd _ _ ≫ ·) ((Equiv.symm_apply_eq _).2 (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (nerveMap_app_mk₁ forget (pullback α (OrderDual.ofDual b.val.down))).symm))
  refine ⟨value (H ≫ (products D).ι) (snd _ _ ≫ yonedaEquiv.symm y) h, ?_, ?_, fun k => ?_⟩
  · refine (comp_value _ _ _ _).trans (value_congr ?_ ?_ _ _)
    · rw [reassoc_of% h₀]
    · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine (comp_value _ _ _ _).trans ((value_congr ?_ ?_ _ _).trans (comp_value _ _ _ _).symm)
    · rw [reassoc_of% h₁]
    · refine Eq.trans ?_ (SSet.comp_const F _).symm
      rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_value _ _ _
      (k := yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]))) ?_
      (isCartesianEdge_hom α _ fun _ hi => hi))
    exact isCoCartesianEdge_of_fullSubfamily isCoCartesianFibration_diagramsProj
      isPushforwardClosed_productDiagrams (hc k)

/-- The inverse image of the point of `{*, 1}` under `ρ^i` is the point `i`. -/
theorem inverseImage_rho (n : ℕ) (i : Fin n) :
    (inverseImage (FinPtd.rho.{u} n i)).obj (point (FinPtd.of 1) (0 : Fin 1)) =
      point (FinPtd.of n) i := by
  refine congrArg (fun S : Set (Fin n) => (⟨⟨OrderDual.toDual S⟩⟩ : Fibre partsFunctor _))
    (Set.ext fun k => ?_)
  by_cases h : k = i
  · exact iff_of_true ⟨0, rfl, if_pos h⟩ h
  · exact iff_of_false (fun ⟨j, _, hj⟩ => Option.some_ne_none j (hj.symm.trans (if_neg h))) h

section

variable [Quasicategory D]
  (hD : ∀ {ι : Type} [Finite ι] (a : ι → D _⦋0⦌), ∃ (x : D _⦋0⦌) (e : ∀ i, Edge x (a i)),
    IsProductCone (ComplementaryLemmas.edgeFan e))

include hD

/-- **Product diagrams form a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_productsProj : IsSymmetricMonoidal (productsProj D) :=
  isSymmetricMonoidal_of_isEquivalence isCoCartesianFibration_productsProj
    (v := fun n i => valueAt (D := D) (point (FinPtd.of n) i))
    (fun n => isEquivalence_valueAt hD (FinPtd.of n)) fun n i _ hF =>
      inverseImage_rho n i ▸ areNaturallyEquivalent_valueAt (FinPtd.rho n i) hF _

end

end FinPart

end InfinityCat
