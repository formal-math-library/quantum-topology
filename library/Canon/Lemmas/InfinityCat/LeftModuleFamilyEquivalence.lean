import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Family

/-!
# Natural equivalences of left modules in a module

Two maps into the left modules over `A` in a module `(s, r)`, over the same sets and objects of `V`
and with the same edges, are naturally equivalent if their values are.

## Main results

* `InfinityCat.leftModuleFamily.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

variable {K V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

namespace leftModuleFamily

/-- The two coCartesian edges of a left module at each interval. -/
noncomputable def edges (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶
      (coCartesianArrows q : SSet.{u}) ⊗ coCartesianArrows q :=
  (NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫ uncurry (leftModuleData.edges q s r A)

/-- The two edges are the last two components of the evaluation. -/
theorem edges_ι : edges q s r A ≫ ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι) =
    evaluation q s r A ≫ snd _ _ := by
  rw [evaluation, Category.assoc, lift_snd, edges, Category.assoc]

/-- The sides of the two edges. -/
theorem edges_sides :
    edges q s r A ≫ fst _ _ ≫ edgeSides q =
        lift (evaluation q s r A ≫ fst _ _ ≫ r)
          (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.keepSteps ()))
            (fst _ _ ≫ algebraFamily q A)) ∧
      edges q s r A ≫ snd _ _ ≫ edgeSides q =
        lift (evaluation q s r A ≫ fst _ _ ≫ r)
          (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
            (snd _ _ ≫ toAlgebra q s r A)) := by
  have h := evaluation_edges (q := q) (s := s) (r := r) (A := A)
  rw [← Category.assoc (evaluation q s r A), ← edges_ι, Category.assoc,
    tensorHom_comp_tensorHom] at h
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (· ≫ fst _ _) h).trans (lift_fst _ _))
    rw [Category.assoc, tensorHom_fst, edgeSides]
  · refine Eq.trans ?_ ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))
    rw [Category.assoc, tensorHom_snd, edgeSides]

/-- **Maps into the left modules are naturally equivalent if their values are**, and the sets, the
objects of `q` and the edges agree. -/
theorem areNaturallyEquivalentOver (h : IsCommutativeModule q s r)
    {P P' : K ⟶ leftModuleFamily q s r A}
    (hb : P ≫ toBase q s r A = P' ≫ toBase q s r A)
    (ha : P ≫ toAlgebra q s r A = P' ≫ toAlgebra q s r A)
    (he : (NDelta.{u} 1 ◁ P) ≫ evaluation q s r A ≫ snd _ _ =
      (NDelta.{u} 1 ◁ P') ≫ evaluation q s r A ≫ snd _ _)
    (hv : AreNaturallyEquivalentOver h.toAlgebraOver
      ((NDelta.{u} 1 ◁ P) ≫ evaluation q s r A ≫ fst _ _)
      ((NDelta.{u} 1 ◁ P') ≫ evaluation q s r A ≫ fst _ _)) :
    AreNaturallyEquivalentOver (toBase q s r A) P P' := by
  obtain ⟨θ, h₀, h₁, hθ, hθi⟩ := hv.exists_invertibleTransformation
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  have := quasicategory A h
  have hθs : θ ≫ s = fst _ _ ≫ (NDelta.{u} 1 ◁ P) ≫ evaluation q s r A ≫ fst _ _ ≫ s := by
    have := hθ =≫ pullback.snd _ _
    simpa only [Category.assoc, h.toAlgebraOver_snd] using this
  have hθr : θ ≫ r = fst _ _ ≫ (NDelta.{u} 1 ◁ P) ≫ evaluation q s r A ≫ fst _ _ ≫ r := by
    have := hθ =≫ pullback.fst _ _
    simpa only [Category.assoc, pullback.lift_fst] using this
  let G : NDelta.{u} 1 ⊗ (K ⊗ Δ[1]) ⟶ M := (α_ _ _ _).inv ≫ θ
  let Q : NDelta.{u} 1 ⊗ (K ⊗ Δ[1]) ⟶ NDelta.{u} 1 ⊗ leftModuleFamily q s r A :=
    NDelta.{u} 1 ◁ (fst K Δ[1] ≫ P)
  have hα : (α_ (NDelta.{u} 1) K Δ[1]).inv ≫ fst _ _ ≫ (NDelta.{u} 1 ◁ P) = Q := by
    simp only [Q]
    ext : 1 <;> simp
  have hGs : G ≫ s = Q ≫ evaluation q s r A ≫ fst _ _ ≫ s := by
    rw [Category.assoc, hθs, reassoc_of% hα]
  have hGr : G ≫ r = Q ≫ evaluation q s r A ≫ fst _ _ ≫ r := by
    rw [Category.assoc, hθr, reassoc_of% hα]
  obtain ⟨hE₁, hE₂⟩ := edges_sides (q := q) (s := s) (r := r) (A := A)
  have hQ {Z : SSet.{u}} (f : leftModuleFamily q s r A ⟶ Z) :
      Q ≫ (NDelta.{u} 1 ◁ f) = NDelta.{u} 1 ◁ (fst K Δ[1] ≫ P ≫ f) := by
    rw [← whiskerLeft_comp, Category.assoc]
  obtain ⟨H, hHb, hHa, hHe⟩ := exists_lift (A := A) h.isWeakEnrichment
    (fst K Δ[1] ≫ P ≫ toBase q s r A)
    (fst K Δ[1] ≫ P ≫ toAlgebra q s r A) G (Q ≫ edges q s r A ≫ fst _ _)
    (Q ≫ edges q s r A ≫ snd _ _) (by simp only [Category.assoc, toAlgebra_comp])
    (by rw [hGs, evaluation_fst_comp, reassoc_of% hQ])
    (by
      rw [Category.assoc, Category.assoc, hE₁]
      exact (comp_lift _ _ _).trans (congrArg₂ lift hGr.symm ((comp_lift _ _ _).trans
        (congrArg₂ lift ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (hQ _))) (whiskerLeft_fst_assoc _ _ _)))))
    (by
      rw [Category.assoc, Category.assoc, hE₂]
      exact (comp_lift _ _ _).trans (congrArg₂ lift hGr.symm ((comp_lift _ _ _).trans
        (congrArg₂ lift ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (hQ _))) (whiskerLeft_snd_assoc _ _ _)))))
    (fun ⟨x, i⟩ e he' => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      have hj : G.app _ (e, (K ⊗ Δ[1] : SSet.{u}).σ 0 (x, stdSimplex.obj₀Equiv.symm j)) =
          (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ θ).app _ (e, K.σ 0 x) :=
        congrArg (θ.app _) (lift_id_const_app_one (A := NDelta.{u} 1 ⊗ K)
          (stdSimplex.obj₀Equiv.symm j) (e, K.σ 0 x)).symm
      have hc (L : K ⟶ leftModuleFamily q s r A) : IsCoCartesianEdge s
          (((NDelta.{u} 1 ◁ L) ≫ evaluation q s r A ≫ fst _ _).app _ (e, K.σ 0 x)) := by
        have := isCoCartesianEdge_evaluation_fst (L.app _ x) he'
        rwa [← σ_naturality_apply] at this
      rw [hj]
      fin_cases j
      · exact (congrArg (fun φ => IsCoCartesianEdge s (φ.app _ (e, K.σ 0 x))) h₀).mpr (hc P)
      · exact (congrArg (fun φ => IsCoCartesianEdge s (φ.app _ (e, K.σ 0 x))) h₁).mpr (hc P'))
  have := (isCoCartesianFibration_toBase A h).1
  have hHv : (NDelta.{u} 1 ◁ H) ≫ evaluation q s r A ≫ fst _ _ = G := by
    simpa only [Category.assoc, lift_fst] using hHe =≫ fst _ _
  have hHs : (NDelta.{u} 1 ◁ H) ≫ evaluation q s r A ≫ snd _ _ =
      Q ≫ evaluation q s r A ≫ snd _ _ := by
    have := hHe =≫ snd _ _
    rw [Category.assoc, lift_snd] at this
    rw [this, ← edges_ι, ← Category.assoc Q, ← Category.assoc Q, ← comp_lift, lift_fst_snd,
      Category.comp_id, Category.assoc]
  have hend (j : Fin 2) : (NDelta.{u} 1 ◁ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j))) ≫
      (α_ (NDelta.{u} 1) K Δ[1]).inv = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
    ext : 1 <;> [ext : 1; skip] <;> simp
  refine areNaturallyEquivalentOver_of_transformation H ?_ ?_ hHb fun x => ?_
  · refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hHb, ι₀_fst_assoc]
    · rw [Category.assoc, hHa, ι₀_fst_assoc]
    · rw [whiskerLeft_comp, Category.assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc]
        rw [hHv, ← h₀]
        exact (reassoc_of% (hend 0)) θ
      · simp only [Category.assoc]
        rw [hHs, ← whiskerLeft_comp_assoc, ι₀_fst_assoc]
  · refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hHb, ι₁_fst_assoc, hb]
    · rw [Category.assoc, hHa, ι₁_fst_assoc, ha]
    · rw [whiskerLeft_comp, Category.assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc]
        rw [hHv, ← h₁]
        exact (reassoc_of% (hend 1)) θ
      · simp only [Category.assoc]
        rw [hHs, ← whiskerLeft_comp_assoc, ι₁_fst_assoc, he]
  · have hco : IsCoCartesianEdge (toBase q s r A)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := by
      refine isCoCartesianEdge_of_components A h _ (fun k => ?_) ?_
      · have e : lift (SSet.const k) (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) ≫ value q s r A =
            lift (SSet.const (k, x)) (𝟙 Δ[1]) ≫ θ := by
          rw [← lift_whiskerLeft_assoc, hHv]
          rfl
        refine (congrArg (IsCoCartesianEdge s) ?_).mpr (isCoCartesianEdge_of_isInvertibleEdge hs
          (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hθi (k, x))))
        refine Eq.trans ?_ (congrArg SSet.yonedaEquiv e)
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        refine congrArg ((value q s r A).app _) (Prod.ext ?_ rfl)
        exact (const_app_one (A := Δ[1]) k _).symm
      · rw [← SSet.yonedaEquiv_comp, Category.assoc, hHa]
        exact (congrArg (IsCoCartesianEdge q) (component_fst_comp (P ≫ toAlgebra q s r A) x)).mpr
          (isCoCartesianEdge_σ h.isSymmetricMonoidal.isCoCartesianFibration.1 _)
    obtain ⟨I⟩ := hco.invStruct_of_degenerate (s := (P ≫ toBase q s r A).app _ x) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hHb]
      exact component_fst_comp (P ≫ toBase q s r A) x)
    exact (isInvertibleEdge_iff_edge _).2 ⟨I⟩

end leftModuleFamily

end InfinityCat
