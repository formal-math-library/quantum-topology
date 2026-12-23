import Canon.Lemmas.InfinityCat.LeftModuleFamily.Conservative

/-!
# The coCartesian edges of left modules in a module

An edge of left modules in a module is coCartesian over marked sets when its values and its
edge of objects of the algebra are coCartesian, and a coCartesian one has coCartesian values.

## Main results

* `InfinityCat.leftModuleFamily.isCoCartesianEdge_of_components`
* `InfinityCat.leftModuleFamily.isCoCartesianEdge_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace leftModuleFamily

variable (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) (h : IsCommutativeModule q s r)

include h

/-- An edge of left modules whose values and whose edge of objects of the algebra are coCartesian
is coCartesian over marked sets. -/
theorem isCoCartesianEdge_of_components (e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌)
    (hG : ∀ k, IsCoCartesianEdge s ((value q s r A).app _ ((NDelta.{u} 1).σ 0 k, e)))
    (hc : IsCoCartesianEdge q ((toAlgebra q s r A).app _ e)) :
    IsCoCartesianEdge (toBase q s r A) e := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hedges : IsCoCartesianEdge ((ihom (NDelta.{u} 1)).map (pairSides q))
      ((leftModuleData.edges q s r A).app _ e.1) := by
    refine isCoCartesianEdge_pairSides _ fun k i => ?_
    have hz := evaluation_edges_app A
      (((NDelta.{u} 1).σ 0 k, e) : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A) _⦋1⦌)
    have hr := h.isCoCartesianEdge_map _ (hG k)
    match i with
    | 0 => exact ⟨(congrArg (IsCoCartesianEdge q) hz.1.1).mpr hr,
        (congrArg (IsCoCartesianEdge q) hz.2.1).mpr hr⟩
    | 1 =>
      refine ⟨(congrArg (IsCoCartesianEdge q) hz.1.2.2).mpr ?_,
        (congrArg (IsCoCartesianEdge q) hz.2.2).mpr hc⟩
      change IsCoCartesianEdge q ((algebraFamily q A).app _ ((NDelta.{u} 1).σ 0 k))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ inferInstance _
  exact isCoCartesianEdge_fullSubcomplex_ι_comp
    (leftModuleData.toSections q s r A ≫ stepSections.set q s) _ e
    ((IsCoCartesianEdge.of_isPullback (leftModuleData.isPullback A h.comp_eq) hedges).comp_of_app
      (stepSections.isCoCartesianEdge_set _ hG hc))

/-- A coCartesian edge of left modules has coCartesian values. -/
theorem isCoCartesianEdge_value (e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (toBase q s r A) e) (k : (NDelta.{u} 1) _⦋0⦌) :
    IsCoCartesianEdge s ((value q s r A).app _ ((NDelta.{u} 1).σ 0 k, e)) := by
  have hb := isCoCartesianFibration_toBase A h
  have hs := h.isCoCartesianFibration
  have := hb.1
  have := hs.1
  have := quasicategory A h
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let N := (leftModuleFamily q s r A : SSet.{u})
  let f := (toBase q s r A).app _ e
  let x := N.δ 1 e
  let y := (leftModuleData.toSections q s r A).app _ x.1
  have hf : (NMarked.{u} Unit).δ 1 f = (toBase q s r A).app _ x := (δ_naturality_apply _ _ _).symm
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h.isSymmetricMonoidal.isCoCartesianFibration.2
    ((stepSections.coefficient q s).app _ y) (NMarked.collapse.app _ f) (by
      rw [← δ_naturality_apply, hf]
      exact (congrArg (fun φ => φ.app _ x) (toAlgebra_comp q s r A)).symm)
  obtain ⟨e₀, he₁, he₂, he₃, he₄⟩ := stepSections.exists_lift hs y f hf c hc₁ hc₂
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_coCartesianLift A h x e₀ he₁ he₄ (by rw [he₃]; exact hc₃)
  have hu : (toBase q s r A).app _ u = f :=
    (congrArg (fun z => (stepSections.set q s).app _ z) hu₂).trans he₂
  have huk : IsCoCartesianEdge s ((value q s r A).app _ ((NDelta.{u} 1).σ 0 k, u)) := by
    refine (congrArg (IsCoCartesianEdge s) ?_).mpr (he₄ k)
    rw [← hu₂]
    rfl
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hu₃.exists_two_simplex e hu₁.symm
    ((NMarked.{u} Unit).σ 1 f) ((δ_comp_σ_succ_apply 1 _).trans hu.symm)
    (δ_comp_σ_self_apply 1 _)
  have hγ := IsCoCartesianEdge.second_of_triangle hb.1 σ (hσ₂ ▸ hu₃) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hγ.invStruct_of_degenerate (s := (NMarked.{u} Unit).δ 0 f) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  let t := (NDelta.{u} 1).σ 0 ((NDelta.{u} 1).σ 0 k)
  let T := (value q s r A).app _ (t, σ)
  have ht : ∀ i : Fin 3, M.δ i T = (value q s r A).app _
      (((NDelta.{u} 1).σ 0 k, N.δ i σ) : (NDelta.{u} 1 ⊗ N) _⦋1⦌) := fun i => by
    refine (δ_naturality_apply (value q s r A) i _).symm.trans
      (congrArg ((value q s r A).app _) (Prod.ext ?_ rfl))
    change (NDelta.{u} 1).δ i t = (NDelta.{u} 1).σ 0 k
    fin_cases i
    · exact δ_comp_σ_self_apply (0 : Fin 2) _
    · exact δ_comp_σ_succ_apply (0 : Fin 2) _
    · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg _ (δ_comp_σ_succ_apply (0 : Fin 1) _))
  have h₂ : IsCoCartesianEdge s (M.δ 2 T) := by rw [ht, hσ₂]; exact huk
  have h₀ : IsCoCartesianEdge s (M.δ 0 T) := by
    rw [ht]
    have h' := isCoCartesianEdge_of_isInvertibleEdge hs.1
      ((Edge.mk' (N.δ 0 σ)).map (lift (SSet.const k) (𝟙 _) ≫ value q s r A)) ⟨(I.map _).ofEq rfl⟩
    refine (congrArg (IsCoCartesianEdge s) ?_).mpr h'
    exact congrArg ((value q s r A).app _) (Prod.ext (const_app_one (A := N) k (N.δ 0 σ)).symm rfl)
  have h₁ := IsCoCartesianEdge.long_of_triangle hs.1 T h₂ h₀
  rwa [ht, hσ₁] at h₁

end leftModuleFamily

end InfinityCat
