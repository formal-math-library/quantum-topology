import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.TensorPairingExistence.LimitSquares

/-!
# The pairing of left modules in the algebra with objects of a module exists

For an associative algebra `A` in a symmetric monoidal infinity-category `q` and a module
`(s, r)` over it, there is a pairing `(N, m) ↦ N ⊗ m` in the sense of `IsTensorPairing`: in the
families `(c, A, …, A, N, m)`, merge the point of `N` into the marked one by coCartesian edges
(Lurie, *Higher algebra*, Remark 4.8.4.7).

## Main results

* `InfinityCat.IsCommutativeModule.exists_isTensorPairing`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty
open MonoidalClosed

namespace InfinityCat

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

variable {q s r A} in
/-- A family `(c, A, …, A, N, m)` lies over the sets in which the point of the left module is
ordinary and over the starts of the edges that forget it. -/
theorem IsLimitFamily.over {K : SSet.{u}} {h : IsCommutativeModule q s r}
    {N : K ⟶ algebraModules q A} {m : K ⟶ M} {t : K ⟶ NMarked.{u} (Fin 2)}
    {F : NDelta.{u} 1 ⊗ K ⟶ M} (hF : IsLimitFamily h N m t F) :
    F ≫ s = ((NDelta.{u} 1 ◁ t) ≫
        nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.mergePromoted)) ≫
          arrowEnd (NMarked.{u} Unit) 0 ∧
      F ≫ r = ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A) ≫ arrowEnd V 0 := by
  obtain ⟨_, hF, -⟩ := (isLimitFamily_iff h).1 hF
  refine ⟨hF.comp_base.1.trans ?_, hF.comp_algebra.1⟩
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact (nervePairArrow_arrowEnd_zero _).trans (nervePairArrow_arrowEnd_zero _).symm

namespace algebraModules

/-- The two natural coCartesian edges of a left module in `q`. -/
noncomputable def edges : NDelta.{u} 1 ⊗ algebraModules q A ⟶
    (coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q :=
  (NDelta.{u} 1 ◁ (leftModuleVertices q (selfModule.toBase q) (selfModule.toAlgebra q) A).ι) ≫
    uncurry (leftModuleData.edges q (selfModule.toBase q) (selfModule.toAlgebra q) A)

/-- The evaluation of the left modules in `q` gives their two edges. -/
theorem evaluation_snd : evaluation q A ≫ snd _ _ =
    edges q A ≫ ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι) := by
  rw [evaluation, leftModuleFamily.evaluation, edges, Category.assoc, lift_snd, Category.assoc]

/-- The sides of the two edges of a left module in `q`. -/
theorem edges_sides : edges q A ≫ (edgeSides q ⊗ₘ edgeSides q) =
    lift
      (lift (markedEdge q A ≫ arrowEnd V 1)
        (lift ((NDelta.{u} 1 ◁
            leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) ≫
          nervePairArrow (MarkedFin.keepSteps ())) (fst _ _ ≫ algebraFamily q A)))
      (lift (markedEdge q A ≫ arrowEnd V 1)
        (lift ((NDelta.{u} 1 ◁
            leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) ≫
          nervePairArrow (MarkedFin.forgetSteps ()))
          (snd _ _ ≫
            leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A))) := by
  refine Eq.trans ?_ ((leftModuleFamily.evaluation_edges (q := q) (s := selfModule.toBase q)
    (r := selfModule.toAlgebra q) (A := A)).trans ?_)
  · rw [← Category.assoc (leftModuleFamily.evaluation q _ _ A)]
    refine Eq.trans ?_ (congrArg (· ≫ _) (evaluation_snd q A).symm)
    rw [Category.assoc, tensorHom_comp_tensorHom, edgeSides]
  · simp only [markedEdge, evaluation, Category.assoc]
    rfl

end algebraModules

namespace pairingPairs

/-- The edges that forget the left module of a pair lie over merging it into the marked point, as
pointed sets. -/
theorem module_markedEdge_map :
    ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.markedEdge q A) ≫
        (ihom (Δ[1] : SSet.{u})).map q =
      ((NDelta.{u} 1 ◁ set q s r A) ≫
          nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.mergePromoted)) ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.collapse := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (algebraModules.markedEdge_map q A)).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (congrArg (_ ≫ ·)
    (mergePromoted_collapse.trans forgetPromoted_collapse).symm))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ NMarked.forgetMarkedArrow) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ uncurry (NMarked.addSteps.{u} ()))
    ((whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (_ ◁ ·) (module_toBase q s r A)).trans (whiskerLeft_comp _ _ _)))

/-- The edges to the algebra and to the coefficients of the left module of a pair have the sides
asked of the pairing. -/
theorem module_edges_sides :
    ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.edges q A ≫ fst _ _) ≫ edgeSides q =
        lift ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.markedEdge q A ≫ arrowEnd V 1)
          (lift ((NDelta.{u} 1 ◁ (set q s r A ≫ NMarked.relabel NMarked.keepBoth)) ≫
              nervePairArrow (MarkedFin.keepSteps ()))
            (fst _ _ ≫ algebraFamily q A)) ∧
      ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.edges q A ≫ snd _ _) ≫ edgeSides q =
        lift ((NDelta.{u} 1 ◁ module q s r A) ≫ algebraModules.markedEdge q A ≫ arrowEnd V 1)
          (lift ((NDelta.{u} 1 ◁ (set q s r A ≫ NMarked.relabel NMarked.keepBoth)) ≫
              nervePairArrow (MarkedFin.forgetSteps ()))
            (snd _ _ ≫ module q s r A ≫
              leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A)) := by
  have hn : (NDelta.{u} 1 ◁ module q s r A) ≫ (NDelta.{u} 1 ◁
      leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A) =
      (NDelta.{u} 1 ◁ set q s r A) ≫ (NDelta.{u} 1 ◁ NMarked.relabel NMarked.keepFst) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, module_toBase]
  have hφ : (NMarked.keepFst 0 = some () : Prop) := by simp [NMarked.keepFst]
  have hψ : (NMarked.keepBoth 0 = some () : Prop) := rfl
  constructor
  · have := (congrArg (fun t => (NDelta.{u} 1 ◁ module q s r A) ≫ t ≫ fst _ _)
      (algebraModules.edges_sides q A)).trans (congrArg (_ ≫ ·) (lift_fst _ _))
    simp only [Category.assoc, tensorHom_fst] at this
    simp only [Category.assoc]
    refine this.trans ((comp_lift _ _ _).trans (congrArg (lift _) ((comp_lift _ _ _).trans
      (congrArg₂ lift ?_ (whiskerLeft_fst_assoc _ _ _)))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (keepSteps_relabel _ _ hφ hψ)).trans
      (whiskerLeft_comp_assoc _ _ _ _).symm
  · have := (congrArg (fun t => (NDelta.{u} 1 ◁ module q s r A) ≫ t ≫ snd _ _)
      (algebraModules.edges_sides q A)).trans (congrArg (_ ≫ ·) (lift_snd _ _))
    simp only [Category.assoc, tensorHom_snd] at this
    simp only [Category.assoc]
    refine this.trans ((comp_lift _ _ _).trans (congrArg (lift _) ((comp_lift _ _ _).trans
      (congrArg₂ lift ?_ (whiskerLeft_snd_assoc _ _ _)))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) ((forgetStepsRight_collapse _ hφ).trans
      (forgetStepsRight_collapse _ hψ).symm)).trans
      (whiskerLeft_comp_assoc _ _ _ _).symm

end pairingPairs

variable {q s r}

/-- **The pairing exists.** -/
theorem pairingPairs.exists_isTensor (h : IsCommutativeModule q s r) :
    ∃ P : pairingPairs q s r A ⟶ leftModuleFamily q s r A, IsTensor h P := by
  obtain ⟨F, hF⟩ := pairingPairs.exists_isLimitFamily A h
  let S := (NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫
    nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps.{u} (0 : Fin 2))
      MarkedFin.mergePromoted)
  let G := (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫ algebraModules.markedEdge q A
  -- merge the point of the left module into the marked one
  obtain ⟨ζ, hζs, hζr, hζ₀, hζc⟩ := h.exists_homotopy_lift F (arrowHomotopy S) (arrowHomotopy G)
    ((arrowHomotopy_comp _ _).trans ((congrArg arrowHomotopy
      (pairingPairs.module_markedEdge_map q s r A)).trans (arrowHomotopy_comp _ _).symm))
    ((ι₀_arrowHomotopy S).trans hF.over.1.symm) ((ι₀_arrowHomotopy G).trans hF.over.2.symm)
    (fun k => by
      rw [yonedaEquiv_arrowHomotopy]
      exact (algebraModules.isCoCartesianEdge_edges q A _).1)
  have hG₀r : (ι₁ ≫ ζ) ≫ r = G ≫ arrowEnd V 1 := by
    rw [Category.assoc, hζr]
    exact ι₁_arrowHomotopy G
  have hG₀s : (ι₁ ≫ ζ) ≫ s = (NDelta.{u} 1 ◁ (pairingPairs.set q s r A ≫
      NMarked.relabel NMarked.keepBoth)) ≫ uncurry (NMarked.addSteps ()) := by
    rw [Category.assoc, hζs]
    refine ((ι₁_arrowHomotopy S).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((nervePairArrow_arrowEnd_one _).trans
        (pairingPairs.relabel_uncurry_addSteps NMarked.keepBoth rfl).symm)))).trans ?_
    exact (whiskerLeft_comp_assoc _ _ _ _).symm
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := h.isCoCartesianFibration.1
  have hcart : ∀ (k : (pairingPairs q s r A) _⦋0⦌) e, NDelta.IsLastVertexEdge e →
      IsCoCartesianEdge s ((ι₁ ≫ ζ).app _ (e, (pairingPairs q s r A).σ 0 k)) := fun k e he => by
    refine isCoCartesianEdge_app_end hs ζ _ ?_ hζc
    obtain ⟨x, hx⟩ : ∃ x : Δ[1] ⟶ NDelta.{u} 1 ⊗ pairingPairs q s r A,
        SSet.yonedaEquiv x = (e, (pairingPairs q s r A).σ 0 k) :=
      SSet.yonedaEquiv.surjective _
    rw [hζ₀, ← hx, ← SSet.yonedaEquiv_comp]
    refine hF.isCoCartesianEdge h x ?_ ?_
    · rw [SSet.yonedaEquiv_comp, hx]
      have hw : (NDelta.{u} 1 ◁ pairingPairs.module q s r A).app _
          (e, (pairingPairs q s r A).σ 0 k) =
          (e, (algebraModules q A).σ 0 ((pairingPairs.module q s r A).app _ k)) :=
        Prod.ext rfl (σ_naturality_apply (pairingPairs.module q s r A) 0 k :)
      exact (congrArg (fun z => IsCoCartesianEdge (selfModule.toBase q)
        ((algebraModules.evaluation q A ≫ fst _ _).app _ z)) hw).mpr
        (leftModuleFamily.isCoCartesianEdge_evaluation_fst _ he)
    · rw [SSet.yonedaEquiv_comp, hx]
      exact (congrArg (IsCoCartesianEdge s)
        (σ_naturality_apply (pairingPairs.object q s r A) 0 k)).mpr (isCoCartesianEdge_σ hs _)
  obtain ⟨hE₁, hE₂⟩ := pairingPairs.module_edges_sides q s r A
  obtain ⟨P, hPb, hPa, hPe⟩ := leftModuleFamily.exists_lift (A := A) h.isWeakEnrichment
    (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
    (bilinearDomain.toAlgebra
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r)
    (ι₁ ≫ ζ) ((NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫ algebraModules.edges q A ≫ fst _ _)
    ((NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫ algebraModules.edges q A ≫ snd _ _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (leftModuleFamily.toAlgebra_comp q _ _ A)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ NMarked.collapse) (pairingPairs.module_toBase q s r A)).trans ?_)))
      rw [Category.assoc, Category.assoc]
      refine congrArg (pairingPairs.set q s r A ≫ ·) ?_
      exact (congrArg nerveMap ((MarkedFin.relabel_collapse NMarked.keepFst).trans
        (MarkedFin.relabel_collapse NMarked.keepBoth).symm)))
    hG₀s
    (hE₁.trans (by rw [hG₀r]; simp only [G, Category.assoc]; rfl))
    (hE₂.trans (by rw [hG₀r]; simp only [G, Category.assoc]; rfl))
    hcart
  refine ⟨P, ⟨hPb, hPa, ?_⟩, F, hF, hasCoCartesianEdges_iff.2
    ⟨ζ, hζc, hζ₀, by rw [reassoc_of% hPe, lift_fst], hζs, hζr⟩⟩
  rw [reassoc_of% hPe, lift_snd, algebraModules.evaluation_snd]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (fun u => u ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
    ((lift_snd _ _).trans (Category.assoc _ _ _).symm))

end InfinityCat
