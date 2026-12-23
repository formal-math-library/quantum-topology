import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohUniversalPoints
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.DGPoints
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PowerPoints
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TorsorFamilyClasses
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TorsorModules
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Transport
import Canon.Lemmas.SatakeTheory.Existence.Representations.SingleEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# The sheaf of a representation on the classifying stack

Modules over the points of a prestack, with coCartesian maps, are those of a quasi-coherent sheaf on
every stack that is universal under the prestack, and they determine the sheaf.  So on the
classifying stack every representation has a sheaf, unique up to equivalence.

## Main results

* `LanglandsTheory.exists_sheafSingle_of_isUniversalMapTo`: the sheaf of a family of modules.
* `LanglandsTheory.vertexIso_of_isUniversalMapTo`: sheaves with equivalent modules are equivalent.
* `LanglandsTheory.exists_hasFrameClasses`: the sheaf of a representation.
* `LanglandsTheory.vertexIso_of_hasFrameClasses`: it is unique.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Frame LanglandsStatement
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsTheory

section Modules

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : SSet.{u + 1}} (a : A ⟶ DGAlgebra k)

/-- The sections of the module family over a family of dg algebras. -/
private abbrev moduleSections :=
  underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}))

/-- The family of modules of a section. -/
private def sectionModules (σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) : A ⟶ moduleFamily k :=
  (homVertexEquiv _ _).symm σ.1.1.1

private theorem areNaturallyEquivalentOver_sectionModules
    {u v : (moduleSections a : SSet.{u + 1}) ⟶ (moduleSections a : SSet.{u + 1})}
    (h : AreNaturallyEquivalent u v) (σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionModules a (u.app _ σ))
      (sectionModules a (v.app _ σ)) := by
  have := innerFibration_moduleFamilyProj k
  let m : (moduleSections a : SSet.{u + 1}) ⟶ (ihom A).obj (moduleFamily k) :=
    (moduleSections a).ι ≫ (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _
  have hm : m ≫ (ihom A).map (moduleFamilyProj k) =
      SSet.const ((MonoidalClosed.curry (a ▷ NFin.{u + 1})).app _ (NFin.pt.{u + 1} 1)) := by
    rw [Category.assoc, Category.assoc, coCartesianSections_ι_fst_comp, ← const_comp,
      ← fibre_ι_comp]
    rfl
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const σ))
    (FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_uncurry m _ hm h)
  have key : ∀ w : (moduleSections a : SSet.{u + 1}) ⟶ (moduleSections a : SSet.{u + 1}),
      lift (𝟙 _) (SSet.const σ) ≫ MonoidalClosed.uncurry (w ≫ m) =
        sectionModules a (w.app _ σ) :=
    fun w => (homVertexEquiv_symm_app_eq_lift_comp_uncurry (w ≫ m) σ).symm
  rwa [key, key] at e

/-- The restriction of a sheaf along dg points has its modules. -/
private theorem sectionModules_restrict {Y : Prestack k}
    {s : A ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hs : s ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} = a ▷ NFin.{u + 1})
    (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) {σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌}
    (hσ : σ.1 = (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs).app _ E.1) :
    sectionModules a σ = s ≫ Prestack.sectionMap Y E := by
  have h := congrArg (· ≫ fst _ _) (coCartesianSectionsRestrictTo_ι (q := moduleFamilyProj k) s hs)
  simp only [Category.assoc, whiskerRight_fst] at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) E.1
  refine (congrArg (fun y : (coCartesianSections (moduleFamilyProj k)
    (a ▷ NFin.{u + 1}) : SSet.{u + 1}) _⦋0⦌ => (homVertexEquiv _ _).symm y.1.1) hσ).trans
      ((congrArg (homVertexEquiv _ _).symm h').trans (homVertexEquiv_symm_pre_app s _))

omit [Algebra ℚ k] in
private theorem sectionModules_eq (σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) :
    sectionModules a σ = lift (𝟙 A) (SSet.const σ) ≫ MonoidalClosed.uncurry ((moduleSections a).ι ≫
      (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _) :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry ((moduleSections a).ι ≫
    (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _) σ

omit [Algebra ℚ k] in
private theorem sectionModules_proj (σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) :
    sectionModules a σ ≫ moduleFamilyProj k = lift a (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [sectionModules_eq, Category.assoc, uncurry_coCartesianSections_comp, fibre_ι_comp]
  simp

omit [Algebra ℚ k] in
private theorem sectionModules_injective {σ σ' : (moduleSections a : SSet.{u + 1}) _⦋0⦌}
    (h : sectionModules a σ = sectionModules a σ') : σ = σ' := by
  have key (τ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) : τ.1.1.2 = NFin.pt.{u + 1} 1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1))
        (op ⦋0⦌)) τ
    exact h.trans (const_app_zero _ _)
  exact Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective h)
    ((key σ).trans (key σ').symm)))

/-- Sections with equivalent modules are equivalent. -/
private theorem vertexIso_of_sectionModules {σ σ' : (moduleSections a : SSet.{u + 1}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (sectionModules a σ)
      (sectionModules a σ')) : (moduleSections a : SSet.{u + 1}).VertexIso σ σ' := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := hM.1
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := quasicategory_moduleFamily k
  obtain ⟨t, h₀, h₁, hq, hi⟩ := h.exists_invertibleTransformation
  obtain ⟨f, hf₁, hf₂⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := a ▷ NFin.{u + 1}) t (SSet.const (NFin.pt.{u + 1} 1)) (by
      rw [hq, sectionModules_proj]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp) (fun e y => by
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        have hc (τ : (moduleSections a : SSet.{u + 1}) _⦋0⦌) :
            IsCoCartesianEdge (moduleFamilyProj k) ((sectionModules a τ).app _ e) :=
          (vertex_mem_fullSubcomplex_iff _).1 τ.1.2.2 e
        rw [← lift_id_const_app_one, ← NatTrans.comp_app_apply]
        fin_cases j
        · exact (congrArg (fun φ : A ⟶ _ => IsCoCartesianEdge _ (φ.app _ e)) h₀).mpr (hc σ)
        · exact (congrArg (fun φ : A ⟶ _ => IsCoCartesianEdge _ (φ.app _ e)) h₁).mpr (hc σ'))
  let F : (Δ[1] : SSet.{u + 1}) ⟶ (moduleSections a : SSet.{u + 1}) :=
    Subcomplex.lift f (range_le_fibre _ _ _ hf₂)
  have hF (j : Fin 2) : sectionModules a (F.app _ (stdSimplex.obj₀Equiv.symm j)) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ t :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (f ≫ (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _) _).trans
        (congrArg (lift (𝟙 _) _ ≫ ·) hf₁)
  have hF₀ : F.app _ (stdSimplex.obj₀Equiv.symm 0) = σ :=
    sectionModules_injective a ((hF 0).trans h₀)
  have hF₁ : F.app _ (stdSimplex.obj₀Equiv.symm 1) = σ' :=
    sectionModules_injective a ((hF 1).trans h₁)
  have hε : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv F)) :=
    Straightening.isInvertibleEdge_fibre (hM.isCoCartesianFibration_familiesProj) _
      ((hM.isCoCartesianEdge_familiesProj_iff _).2 fun x => by
        have hx := isCoCartesianEdge_of_isInvertibleEdge hM.1 _
          ((isInvertibleEdge_iff_edge _).1 (hi x))
        rw [← hf₁, uncurry_eq_familiesMap, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
          at hx
        have e : SSet.yonedaEquiv (lift (SSet.const x) f) = (A.σ 0 x, (SSet.yonedaEquiv F).1) :=
          Prod.ext (InfinityCat.const_app_one x (SSet.yonedaEquiv (𝟙 Δ[1]))) rfl
        exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg ((familiesMap _ _).app (op ⦋1⦌)) e))).mp hx)
  have i := nonempty_hoIso_of_edge _ hε
  have e₀ : (moduleSections a : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv F) = σ := by
    rw [← yonedaEquiv_symm_app_vertex_zero, Equiv.symm_apply_apply, hF₀]
  have e₁ : (moduleSections a : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv F) = σ' := by
    rw [← yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply, hF₁]
  rwa [e₀, e₁] at i

/-- Equivalent sheaves have equivalent modules at the dg points. -/
theorem areNaturallyEquivalentOver_sheafModules {Y : Prestack k}
    {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : (Prestack.QCoh Y : SSet.{u + 1}).VertexIso E E') :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (Prestack.sectionMap Y E)
      (Prestack.sectionMap Y E') := by
  have := Prestack.quasicategory_qcoh Y
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact (congrArg₂ (fun σ σ' => AreNaturallyEquivalentOver (moduleFamilyProj k)
    (sectionModules (Prestack.dgPoints.algebra Y) σ) (sectionModules _ σ'))
      (const_app_zero E E) (const_app_zero E' E)).mp (areNaturallyEquivalentOver_sectionModules _
        (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he) E)

end Modules

/-- Sheaves on a stack that is universal under a prestack are the sections of the module family
over dg points lifting the points of the prestack. -/
theorem isEquivalence_restrict_of_isUniversalMapTo {k : Type u} [Field k] [Algebra ℚ k]
    {T : Over (animatedAlgebras k)} [Quasicategory T.left] {Y : Prestack k} {η : T ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) {S : T.left ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hS : AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) S) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨X, q, j, hq, hj, hw⟩ := (isCoCartesianFamily_moduleFamilyProj k).exists_replacement hT
  exact Prestack.isEquivalence_restrict_universalPoints hT
    (isCoCartesianFibration_moduleFamilyProj k) hq.1 hj hw (fun c => by
      rw [Category.comp_id]
      exact isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hX' =>
        (sections_clauses_of_conerve hX hφ hX').2.2.2.1) hq.1 hj hw c) hη S hS

/-- **A family of modules with coCartesian maps is that of a sheaf on the stack** that is universal
under its prestack. -/
theorem exists_sheafSingle_of_isUniversalMapTo {k : Type u} [Field k] [Algebra ℚ k]
    {T : Over (animatedAlgebras k)} [Quasicategory T.left] {Y : Prestack k} {η : T ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) (F : T.left ⟶ singleModuleFamilies k)
    (hF : AreNaturallyEquivalent
      ((F ≫ markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]) ≫ toAnimated k)
      T.hom) :
    ∃ (S : T.left ⟶ (Prestack.dgPoints Y : SSet.{u + 1}))
      (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌),
      AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y) ∧
        AreNaturallyEquivalent (S ≫ Prestack.sheafSingle E) (F ≫ toSingleModules k) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  let a : T.left ⟶ DGAlgebra k :=
    F ≫ markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]
  -- dg points over the algebras of the modules
  obtain ⟨w, hw₁, hw₂⟩ := exists_eq_hom_of_areNaturallyEquivalent Y.property η.left
    (f := a ≫ toAnimated k) ((Over.w η).symm ▸ hF)
  let S : T.left ⟶ (Prestack.dgPoints Y : SSet.{u + 1}) :=
    (Prestack.isPullback_dgPoints Y).lift w a hw₁
  have hS₁ : S ≫ Prestack.dgPoints.point Y = w := (Prestack.isPullback_dgPoints Y).lift_fst _ _ _
  have hS₂ : S ≫ Prestack.dgPoints.algebra Y = a := (Prestack.isPullback_dgPoints Y).lift_snd _ _ _
  have hS : AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y) := by
    rw [hS₁]
    exact hw₂.symm
  have hg : S ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} = a ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, hS₂]
  -- the sections over these points are the sheaves
  have hQ : IsCoCartesianFibration (Prestack.qcohProj Y) := hM.isCoCartesianFibration_familiesProj
  have hA : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k)
    (a ▷ NFin.{u + 1})) := hM.isCoCartesianFibration_familiesProj
  obtain ⟨-, -, G, hG, -, -, hGS⟩ := CatTransfer.exists_inverse_preserving hQ hA
    (isEquivalenceOver_coCartesianSectionsRestrictTo hM S hg
      (isEquivalence_restrict_of_isUniversalMapTo hη hS))
  -- the section of the given modules
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := a ▷ NFin.{u + 1}) (fst _ (Δ[0] : SSet.{u + 1}) ≫ F ≫ moduleValue k)
    (SSet.const (NFin.pt.{u + 1} 1)) (by
      rw [Category.assoc, Category.assoc, comp_moduleValue_proj]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [a])
    (fun e _ => isCoCartesianEdge_moduleValue (F.app _ e))
  let σ : (moduleSections a : SSet.{u + 1}) _⦋0⦌ :=
    (Subcomplex.lift h (range_le_fibre _ _ _ h₂)).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hσ : sectionModules a σ = F ≫ moduleValue k := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (h ≫ (coCartesianSections (moduleFamilyProj k) (a ▷ NFin.{u + 1})).ι ≫ fst _ _)
      (stdSimplex.obj₀Equiv.symm 0)).trans ?_
    refine (congrArg (lift (𝟙 _) _ ≫ ·) h₁).trans ?_
    rw [← Category.assoc, lift_fst, Category.id_comp]
  have e := areNaturallyEquivalentOver_sectionModules a (hGS.fibreMap
    (hF := (Category.assoc _ _ _).trans
      ((congrArg (G ≫ ·) (coCartesianSectionsRestrictTo_proj _ _)).trans hG))
    (hG := Category.id_comp _) (NFin.pt.{u + 1} 1)) σ
  rw [sectionModules_restrict a hg ((fibreMap G hG (NFin.pt.{u + 1} 1)).app _ σ) rfl] at e
  refine ⟨S, (fibreMap G hG (NFin.pt.{u + 1} 1)).app _ σ, hS,
    SatakeTheory.areNaturallyEquivalent_singleModules ?_⟩
  rw [Category.assoc, Category.assoc, Prestack.sheafSingle, toSingleModules, Subcomplex.lift_ι,
    Subcomplex.lift_ι, ← hσ]
  exact e

/-- **Every representation has a sheaf on the classifying stack**: one with its classes at the
frames. -/
theorem exists_hasFrameClasses {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) (V : PowerRepresentation k H n) :
    ∃ E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, HasFrameClasses η V E := by
  classical
  obtain ⟨K, _, _, ⟨e⟩⟩ := exists_powerGroup_iso k H n
  have := quasicategory_singleModules (k := k)
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory (powerClassifying k H n).left := inferInstanceAs (Quasicategory (nerve _))
  -- the free modules of the torsors, with the action
  let b := Module.finBasis k V.carrier
  let ρ := actionHom V b e.hom
  have hρ : IsNaturalAction ρ := isNaturalAction_actionHom V b e.hom
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  let c := ClassicalPrestack.classifyingHom e.inv
  obtain ⟨S, E, hS, hE⟩ := exists_sheafSingle_of_isUniversalMapTo hη
    (nerveMap c.toFunctor ≫ F) (by
      have h := (areNaturallyEquivalent_torsorFamily ρ hρ hL hF).comp_left (nerveMap c.toFunctor)
      exact Over.w (ClassicalPrestack.animatedPointsMap c) ▸ h)
  obtain ⟨α⟩ := hS.nonempty_iso_hoFunctor
  obtain ⟨β⟩ := hE.nonempty_iso_hoFunctor
  refine ⟨E, hasFrameClasses_of_lifts
    (S := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map S)) ?_
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) ?_⟩
  · exact Functor.isoWhiskerLeft nerveToHo (eqToIso (mapHomotopyCategory_comp _ _).symm ≪≫ α.symm)
  · exact (hasActionClasses_torsorFamily e V b hL hF).of_iso
      (eqToIso (SatakeTheory.comp_nerveToHo_map c.toFunctor _) ≪≫ Functor.isoWhiskerLeft nerveToHo
        (β.symm ≪≫ eqToIso (mapHomotopyCategory_comp S (Prestack.sheafSingle E))))

/-- **Sheaves on the stack with equivalent modules at the points are equivalent.** -/
theorem vertexIso_of_isUniversalMapTo {k : Type u} [Field k] [Algebra ℚ k]
    {T : Over (animatedAlgebras k)} [Quasicategory T.left] {Y : Prestack k} {η : T ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) {S : T.left ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hS : AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y))
    {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (S ≫ Prestack.sectionMap Y E)
      (S ≫ Prestack.sectionMap Y E')) : (Prestack.QCoh Y : SSet.{u + 1}).VertexIso E E' := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  let a : T.left ⟶ DGAlgebra k := S ≫ Prestack.dgPoints.algebra Y
  have hg : S ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} = a ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm
  have hr := isEquivalenceOver_coCartesianSectionsRestrictTo hM S hg
    (isEquivalence_restrict_of_isUniversalMapTo hη hS)
  have hQ := (hM.isCoCartesianFibration_familiesProj
    (g := Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})).1
  have hA := (hM.isCoCartesianFibration_familiesProj (g := a ▷ NFin.{u + 1})).1
  let r := InfinityCat.fibreMap _ hr.1 (NFin.pt.{u + 1} 1)
  have := isEquivalence_hoFunctor_map (hr.isEquivalence_fibreMap (NFin.pt.{u + 1} 1))
  obtain ⟨i⟩ := vertexIso_of_sectionModules a (σ := r.app _ E) (σ' := r.app _ E') (by
    rw [sectionModules_restrict a hg E rfl, sectionModules_restrict a hg E' rfl]
    exact h)
  exact ⟨(hoFunctor.map r).toFunctor.preimageIso i⟩

/-- **The sheaf of a representation on the classifying stack is unique**, up to equivalence. -/
theorem vertexIso_of_hasFrameClasses {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) {V : PowerRepresentation k H n}
    {E E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : HasFrameClasses η V E)
    (h' : HasFrameClasses η V E') : (Prestack.QCoh Y : SSet.{u + 1}).VertexIso E E' := by
  have : Quasicategory (powerClassifying k H n).left := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨S, hS, hSη⟩ := exists_dgPoints_of_discrete (Z := Y)
    (η.left : nerve (PowerTorsor k H n) ⟶ Y.points) (nerveMap (ActedFunctor.QuotientPoint.forget _))
    (Over.w η)
  have e := CatTransfer.areNaturallyEquivalentOver_trans (isCoCartesianFamily_moduleFamilyProj k).1
    (areNaturallyEquivalentOver_resolvedPairs h hS hSη)
    (CatTransfer.areNaturallyEquivalentOver_symm (isCoCartesianFamily_moduleFamilyProj k).1
      (areNaturallyEquivalentOver_resolvedPairs h' hS hSη))
  have e' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveLiftHomsIso.{u + 1, u, u + 1} (PowerTorsor k H n)).hom e
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at e'
  exact vertexIso_of_isUniversalMapTo hη hSη e'

end LanglandsTheory
