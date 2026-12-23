import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Absolute
import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.BarRealization.FunctorSpaces
import Canon.Lemmas.InfinityCat.LinearFunctorSpace

/-!
# Restriction of functors, detected on spaces of functors

Restriction along a map is an equivalence from one class of functors with values in `E` to another
as soon as, for every simplex, it is a weak equivalence between the spaces of the functors with
values in the power of `E` by the simplex that lie pointwise in the classes.

## Main results

* `InfinityCat.isEquivalenceBetween_pre_of_spaces`, and the converse
  `InfinityCat.exists_functorSpace_isWeakEquivalence`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open MonoidalClosed (pre)

namespace InfinityCat

variable {A X E : SSet.{u}}

/-- An equivalence between classes of functors is one between their spaces. -/
theorem exists_functorSpace_isWeakEquivalence [Quasicategory E] {j : X ⟶ A}
    {P : Set (((ihom A).obj E) _⦋0⦌)} {Q : Set (((ihom X).obj E) _⦋0⦌)}
    (h : IsEquivalenceBetween ((pre j).app E) P Q) :
    ∃ R : (functorSpace P : SSet.{u}) ⟶ (functorSpace Q : SSet.{u}),
      R ≫ (functorSpace Q).ι = (functorSpace P).ι ≫ (pre j).app E ∧
        HigherCat.IsWeakEquivalence R := by
  obtain ⟨G, hG, hGe⟩ := h
  refine ⟨(coreInfIso P).hom ≫ coreMap G ≫ (coreInfIso Q).inv, ?_, ?_⟩
  · rw [show (functorSpace P).ι ≫ (pre j).app E = (coreInfIso P).hom ≫ (core _).ι ≫ G ≫
      (fullSubcomplex _ Q).ι by rw [hG]; rfl]
    rfl
  · have hw := isWeakEquivalence_coreMap_of_isCategoricalEquivalence
      ((isEquivalence_iff_isCategoricalEquivalence G).1 hGe)
    have := (coreInfIso P).isIso_hom
    have := (coreInfIso Q).isIso_inv
    exact (HigherCat.isWeakEquivalence_of_isIso (coreInfIso P).hom).comp
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso (coreInfIso Q).inv))

/-- **Restriction of functors is detected on spaces**: it is an equivalence between two classes of
functors with values in `E` if for every simplex it is a weak equivalence between the spaces of the
functors with values in the power of `E` that lie pointwise in the classes. -/
theorem isEquivalenceBetween_pre_of_spaces [Quasicategory E] {j : X ⟶ A}
    {P : Set (((ihom A).obj E) _⦋0⦌)} {Q : Set (((ihom X).obj E) _⦋0⦌)}
    (h : ∀ q : ℕ, ∃ R : (functorSpace (powerClass Δ[q] P) : SSet.{u}) ⟶
        (functorSpace (powerClass Δ[q] Q) : SSet.{u}),
      R ≫ (functorSpace _).ι = (functorSpace _).ι ≫ (pre j).app _ ∧
        HigherCat.IsWeakEquivalence R) :
    IsEquivalenceBetween ((pre j).app E) P Q := by
  have hPQ : ∀ v ∈ P, ((pre j).app E).app _ v ∈ Q := fun v hv => by
    obtain ⟨R, hR, -⟩ := h 0
    let c : E ⟶ (ihom Δ[0]).obj E := MonoidalClosed.curry (snd _ _)
    have hc : ∀ y, c ≫ SSet.evalAt E y = 𝟙 E := fun y => by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
    let w : ((ihom A).obj ((ihom Δ[0]).obj E)) _⦋0⦌ := SSet.diagramVertex (homOfVertex v ≫ c)
    have hw : w ∈ powerClass Δ[0] P := fun y => by
      rw [SSet.homOfVertex_diagramVertex_eq, Category.assoc, hc, Category.comp_id,
        SSet.diagramVertex_homOfVertex_eq]
      exact hv
    let w' : (functorSpace (powerClass Δ[0] P) : SSet.{u}) _⦋0⦌ := ⟨w, fun e =>
      isInvertibleEdge_of_edge_eq (f := Edge.id w) (by
        rw [SimplexCategory.isTerminalZero.hom_ext e (SimplexCategory.σ 0)]
        rfl) (isInvertibleEdge_id w), (vertex_mem_fullSubcomplex_iff _).2 hw⟩
    have h₁ : (functorSpace (powerClass Δ[0] Q)).ι.app _ (R.app _ w') =
        ((pre j).app ((ihom Δ[0]).obj E)).app _ w := by
      rw [← NatTrans.comp_app_apply, hR]
      rfl
    replace h₁ : (R.app _ w').1 = _ := h₁
    have h₂ := (vertex_mem_fullSubcomplex_iff _).1 (R.app _ w').2.2 (stdSimplex.obj₀Equiv.symm 0)
    rwa [h₁, homOfVertex_pre, SSet.homOfVertex_diagramVertex_eq, Category.assoc, Category.assoc, hc,
      Category.comp_id, ← homOfVertex_pre, SSet.diagramVertex_homOfVertex_eq] at h₂
  let G : (fullSubcomplex _ P : SSet.{u}) ⟶ fullSubcomplex _ Q :=
    Subcomplex.lift ((fullSubcomplex _ P).ι ≫ (pre j).app E) (range_le_fullSubcomplex _ fun v =>
      hPQ _ ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  have hG : G ≫ (fullSubcomplex _ Q).ι = (fullSubcomplex _ P).ι ≫ (pre j).app E :=
    Subcomplex.lift_ι _ _
  refine ⟨G, hG, (isEquivalence_iff_isCategoricalEquivalence G).2
    (isCategoricalEquivalence_of_isWeakEquivalence_coreMap G fun q =>
      isWeakEquivalence_coreMap_of_coreMap ?_)⟩
  obtain ⟨R, hR, hRw⟩ := h q
  obtain ⟨⟨a, ha⟩⟩ := nonempty_powerClassIso P Δ[q]
  obtain ⟨⟨b, hb⟩⟩ := nonempty_powerClassIso Q Δ[q]
  let φ : (functorSpace (powerClass Δ[q] P) : SSet.{u}) ≅
      (core ((ihom Δ[q]).obj (fullSubcomplex _ P : SSet.{u})) : SSet.{u}) :=
    coreInfIso _ ≪≫ coreIso a
  let ψ : (functorSpace (powerClass Δ[q] Q) : SSet.{u}) ≅
      (core ((ihom Δ[q]).obj (fullSubcomplex _ Q : SSet.{u})) : SSet.{u}) :=
    coreInfIso _ ≪≫ coreIso b
  have hφ : φ.hom ≫ (core _).ι ≫ (ihom Δ[q]).map (fullSubcomplex _ P).ι =
      (functorSpace (powerClass Δ[q] P)).ι ≫ powerSwap A Δ[q] E :=
    congrArg ((Subcomplex.homOfLE inf_le_right : (functorSpace (powerClass Δ[q] P) : SSet.{u}) ⟶
      (fullSubcomplex _ (powerClass Δ[q] P) : SSet.{u})) ≫ ·) ha
  have hψ : ψ.hom ≫ (core _).ι ≫ (ihom Δ[q]).map (fullSubcomplex _ Q).ι =
      (functorSpace (powerClass Δ[q] Q)).ι ≫ powerSwap X Δ[q] E :=
    congrArg ((Subcomplex.homOfLE inf_le_right : (functorSpace (powerClass Δ[q] Q) : SSet.{u}) ⟶
      (fullSubcomplex _ (powerClass Δ[q] Q) : SSet.{u})) ≫ ·) hb
  have e : coreMap ((ihom Δ[q]).map G) = φ.inv ≫ R ≫ ψ.hom := by
    rw [Iso.eq_inv_comp]
    refine (cancel_mono (core _).ι).1 ?_
    refine MonoidalClosed.uncurry_injective ((cancel_mono (fullSubcomplex _ Q).ι).1 ?_)
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right]
    congr 1
    simp only [Category.assoc]
    rw [hψ, reassoc_of% hR, pre_comp_powerSwap, ← reassoc_of% hφ, ← Functor.map_comp, ← hG,
      Functor.map_comp]
    rfl
  have := φ.isIso_inv
  have := ψ.isIso_hom
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso φ.inv).comp
    (hRw.comp (HigherCat.isWeakEquivalence_of_isIso ψ.hom))

end InfinityCat
