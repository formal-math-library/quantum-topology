import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.FurtherNotions.AssociatedMap.Arrows

/-!
# The source and the target of an associated map

A diagram of infinity-categories on `K × Δ¹` amounts to a map between the coCartesian fibrations
that its restrictions to the two ends classify.

## Main results

* `InfinityCat.IsAssociatedMap.exists_isClassifyingEquivalence`
* `InfinityCat.exists_isClassifyingEquivalence_diagram`: the functor of a map of algebras.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {K X Y : SSet.{u}} [Quasicategory K] {q : Y ⟶ K} {r : X ⟶ Y}

/-- The coCartesian edges over the edges `{k} × Δ¹` are determined by their starts. -/
theorem transportArrows.exists_isEquivalenceOver_start {E F : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K} (sq : IsPullback a p P ι₀) :
    ∃ c, IsEquivalenceOver p (transportArrows.proj P) c := by
  have hT := coCartesianArrowsOver.isCoCartesianFibration_proj
    (g := MonoidalClosed.curry (β_ Δ[1] K).hom) hP
  have hp := hP.of_isPullback sq
  have hK : MonoidalClosed.curry (β_ Δ[1] K).hom ≫ arrowEnd (K ⊗ Δ[1]) 0 = ι₀ :=
    FurtherNotions.AssociatedMap.cylinderEdges_arrowEnd_zero
  have hs : coCartesianArrowsOver.start P _ ≫ P = transportArrows.proj P ≫ ι₀ := by
    rw [coCartesianArrowsOver.start_comp, hK]
  have := hp.1
  have := hT.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration (transportArrows.proj P)
  have he := isEquivalence_of_trivialFibration (sq.lift _ _ hs) fun n => ⟨fun {σ b} w => by
    obtain ⟨σ', h₁, h₂, h₃⟩ := coCartesianArrowsOver.exists_extension hP _ σ (b ≫ p) (b ≫ a)
      (by rw [← w.w_assoc, sq.lift_snd])
      (by rw [Category.assoc, Category.assoc, hK, sq.w])
      (by rw [← w.w_assoc, sq.lift_fst])
    exact ⟨⟨σ', h₁, sq.hom_ext (by rw [Category.assoc, sq.lift_fst, h₃])
      (by rw [Category.assoc, sq.lift_snd, h₂])⟩⟩⟩
  obtain ⟨c, hc, -⟩ := (he.isEquivalenceOver hT hp (sq.lift_snd _ _ hs)).exists_inverse hT
  exact ⟨c, hc⟩

/-- The last part is the restriction to the last end. -/
theorem lastPart.exists_isEquivalenceOver {E F : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) {a : F ⟶ E} {p : F ⟶ K} (sq : IsPullback a p P ι₁) :
    ∃ c, IsEquivalenceOver p (lastPart.proj P) c := by
  have hp := hP.of_isPullback sq
  have := hp.1
  have := quasicategory_of_innerFibration p
  let e := sq.isoIsPullback _ _ (FurtherNotions.AssociatedMap.isPullback_lastPart P)
  exact ⟨e.hom, (isEquivalence_of_isIso e.hom).isEquivalenceOver hp
    (isCoCartesianFibration_lastPart hP) (IsPullback.isoIsPullback_hom_snd _ _ _ _)⟩

/-- **The source and the target of an associated map** are classified by the restrictions of the
diagram to the two ends. -/
theorem IsAssociatedMap.exists_isClassifyingEquivalence
    {D : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    (h : IsAssociatedMap (catElements.proj D) q r) :
    (∃ c, IsClassifyingEquivalence (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ D) (r ≫ q) c) ∧
      ∃ c, IsClassifyingEquivalence (SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ D) q c := by
  have hP := isCoCartesianFibration_catElementsProj D
  have hq := h.isCoCartesianFibration hP
  have hr := h.isCoCartesianFibration_comp hP
  obtain ⟨m, t, hm, ht, -⟩ := h
  constructor
  · obtain ⟨c, hc⟩ := transportArrows.exists_isEquivalenceOver_start hP
      (isPullback_elementsPull CatObj.forget ι₀ D)
    exact ⟨c ≫ m, hr, hc.comp hm (isCoCartesianFibration_catElementsProj _)⟩
  · obtain ⟨c, hc⟩ := lastPart.exists_isEquivalenceOver hP
      (isPullback_elementsPull CatObj.forget ι₁ D)
    exact ⟨c ≫ t, hq, hc.comp ht (isCoCartesianFibration_catElementsProj _)⟩

/-- **The functor of a map of algebras** leads from the symmetric monoidal infinity-category of the
source to that of the target. -/
theorem exists_isClassifyingEquivalence_diagram {C D : SSet.{u}} {qC : C ⟶ NFin.{u}} {f : D ⟶ C}
    {V : SSet.{u + 1}} {U : V ⟶ PrLTensor.{w, u}} {G : NFin.{u + 1} ⊗ Δ[1] ⟶ V}
    (h : IsAssociatedMap (catElements.proj ((LeftStraighten.Family.uliftTensorIso NFin.{u}
      ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫ G ≫ U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)) qC f) :
    (∃ c, IsClassifyingEquivalence (PrLTensor.diagram ((ι₀ ≫ G) ≫ U)) (f ≫ qC) c) ∧
      ∃ c, IsClassifyingEquivalence (PrLTensor.diagram ((ι₁ ≫ G) ≫ U)) qC c := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have key (i : NFin.{u} ⟶ NFin.{u} ⊗ Δ[1]) (i' : NFin.{u + 1} ⟶ NFin.{u + 1} ⊗ Δ[1])
      (hi : SSet.uliftFunctor.{u + 1, u}.map i ≫ (LeftStraighten.Family.uliftTensorIso NFin.{u}
        ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] = NFin.ofULift ≫ i') :
      SSet.uliftFunctor.{u + 1, u}.map i ≫ (LeftStraighten.Family.uliftTensorIso NFin.{u}
        ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫ G ≫ U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product =
          PrLTensor.diagram ((i' ≫ G) ≫ U) := by
    rw [PrLTensor.diagram, reassoc_of% hi]
    simp only [Category.assoc]
  rw [← key ι₀ ι₀ rfl, ← key ι₁ ι₁ rfl]
  exact h.exists_isClassifyingEquivalence

end InfinityCat
