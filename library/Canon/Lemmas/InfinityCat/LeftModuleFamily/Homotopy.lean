import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift

/-!
# Homotopies of linear functors and left modules

A homotopy of functors of modules over the identity gives one of the maps of their left modules in
the modules.

## Main results

* `InfinityCat.leftModuleFamily.exists_homotopy`
* `InfinityCat.leftModuleFamily.exists_homotopy_from_id`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.leftModuleFamily

variable {V M M' : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : M' ⟶ NMarked.{u} Unit} {r' : M' ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- A homotopy of linear functors of modules over the identity gives one of the maps of their left
modules: it is applied to the families, and the edges to the algebra and to the objects are
kept. -/
theorem exists_homotopy (hM : IsCommutativeModule q s' r') (θ : M ⊗ Δ[1] ⟶ M')
    (hs : θ ≫ s' = fst _ _ ≫ s) (hr : θ ≫ r' = fst _ _ ≫ r)
    (hθ : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) e, IsCoCartesianEdge s e →
      IsCoCartesianEdge s' (θ.app (op ⦋1⦌) (e, (Δ[1] : SSet.{u}).σ 0 t))) :
    ∃ K : (leftModuleFamily q s r A : SSet.{u}) ⊗ Δ[1] ⟶ leftModuleFamily q s' r' A,
      K ≫ toBase q s' r' A = fst _ _ ≫ toBase q s r A ∧
      K ≫ toAlgebra q s' r' A = fst _ _ ≫ toAlgebra q s r A ∧
      (NDelta.{u} 1 ◁ K) ≫ evaluation q s' r' A ≫ fst _ _ =
        lift ((NDelta.{u} 1 ◁ fst _ _) ≫ evaluation q s r A ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ θ ∧
      (NDelta.{u} 1 ◁ K) ≫ evaluation q s' r' A ≫ snd _ _ =
        (NDelta.{u} 1 ◁ fst _ _) ≫ evaluation q s r A ≫ snd _ _ := by
  let ee := (NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫
    MonoidalClosed.uncurry (leftModuleData.edges q s r A)
  have he : evaluation q s r A ≫ snd _ _ =
      ee ≫ ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι) := by
    rw [evaluation, Category.assoc, lift_snd, Category.assoc]
  have hsides := evaluation_edges (q := q) (s := s) (r := r) (A := A)
  rw [← Category.assoc (evaluation q s r A), he, Category.assoc,
    tensorHom_comp_tensorHom] at hsides
  have hl : (ee ≫ fst _ _) ≫ edgeSides q = lift (evaluation q s r A ≫ fst _ _ ≫ r)
      (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.keepSteps ()))
        (fst _ _ ≫ algebraFamily q A)) := by
    have := congrArg (· ≫ fst _ _) hsides
    simp only [Category.assoc, tensorHom_fst] at this
    rw [Category.assoc]
    exact this
  have hr' : (ee ≫ snd _ _) ≫ edgeSides q = lift (evaluation q s r A ≫ fst _ _ ≫ r)
      (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
        (snd _ _ ≫ toAlgebra q s r A)) := by
    have := congrArg (· ≫ snd _ _) hsides
    simp only [Category.assoc, tensorHom_snd] at this
    rw [Category.assoc]
    exact this
  let p : (leftModuleFamily q s r A : SSet.{u}) ⊗ Δ[1] ⟶ leftModuleFamily q s r A := fst _ _
  obtain ⟨K, h₁, h₂, h₃⟩ := exists_lift (A := A) hM.isWeakEnrichment
    (p ≫ toBase q s r A) (p ≫ toAlgebra q s r A)
    (lift ((NDelta.{u} 1 ◁ p) ≫ evaluation q s r A ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ θ)
    ((NDelta.{u} 1 ◁ p) ≫ ee ≫ fst _ _) ((NDelta.{u} 1 ◁ p) ≫ ee ≫ snd _ _)
    (by rw [Category.assoc, Category.assoc, toAlgebra_comp])
    (by
      rw [Category.assoc, hs, lift_fst_assoc, whiskerLeft_comp]
      exact (congrArg ((NDelta.{u} 1 ◁ p) ≫ ·) evaluation_fst_comp))
    (by
      rw [Category.assoc, hl, Category.assoc, hr, lift_fst_assoc, whiskerLeft_comp]
      rfl)
    (by
      rw [Category.assoc, hr', Category.assoc, hr, lift_fst_assoc, whiskerLeft_comp]
      rfl)
    fun L e he => by
      have h := ((vertex_mem_fullSubcomplex_iff _).1 L.1.2).2 e he
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
        lift_id_const_app_one] at h
      exact hθ L.2 _ h
  refine ⟨K, h₁, h₂, ?_, ?_⟩
  · rw [← Category.assoc, h₃, lift_fst]
  · rw [← Category.assoc, h₃, lift_snd, he]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact (lift_fst _ _).trans (Category.assoc _ _ _).symm
    · exact (lift_snd _ _).trans (Category.assoc _ _ _).symm

/-- A homotopy from the identity to a linear functor, over the identity, gives one from the
identity of the left modules. -/
theorem exists_homotopy_from_id (hM : IsCommutativeModule q s r) (θ : M ⊗ Δ[1] ⟶ M)
    (hs : θ ≫ s = fst _ _ ≫ s) (hr : θ ≫ r = fst _ _ ≫ r) (h₀ : ι₀ ≫ θ = 𝟙 M)
    (h₁ : ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s ((ι₁ ≫ θ).app _ e)) :
    ∃ K : (leftModuleFamily q s r A : SSet.{u}) ⊗ Δ[1] ⟶ leftModuleFamily q s r A,
      K ≫ toBase q s r A = fst _ _ ≫ toBase q s r A ∧ ι₀ ≫ K = 𝟙 _ ∧
      (NDelta.{u} 1 ◁ (ι₁ ≫ K)) ≫ evaluation q s r A ≫ fst _ _ =
        evaluation q s r A ≫ fst _ _ ≫ ι₁ ≫ θ := by
  obtain ⟨K, hb, ha, hv, he⟩ := exists_homotopy (A := A) hM θ hs hr fun t e h => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match i with
    | 0 =>
      have := congrArg (fun φ => φ.app (op ⦋1⦌) e) h₀
      exact (congrArg (IsCoCartesianEdge s) this).mpr h
    | 1 => exact h₁ e h
  let v : NDelta.{u} 1 ⊗ (leftModuleFamily q s r A : SSet.{u}) ⟶ M := evaluation q s r A ≫ fst _ _
  have e₀ : (NDelta.{u} 1 ◁ ι₀) ≫ lift ((NDelta.{u} 1 ◁ fst _ _) ≫ v) (snd _ _ ≫ snd _ _) =
      v ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← whiskerLeft_comp_assoc, ι₀_fst, whiskerLeft_id,
        Category.id_comp, Category.assoc, ι₀_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₀_snd, Category.assoc, ι₀_snd,
        comp_const, comp_const]
  have e₁ : (NDelta.{u} 1 ◁ ι₁) ≫ lift ((NDelta.{u} 1 ◁ fst _ _) ≫ v) (snd _ _ ≫ snd _ _) =
      v ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← whiskerLeft_comp_assoc, ι₁_fst, whiskerLeft_id,
        Category.id_comp, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₁_snd, Category.assoc, ι₁_snd,
        comp_const, comp_const]
  refine ⟨K, hb, hom_ext ?_ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_), ?_⟩
  · rw [Category.assoc, hb, ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, ha, ι₀_fst_assoc, Category.id_comp]
  · rw [whiskerLeft_comp, Category.assoc, Category.assoc, hv, reassoc_of% e₀, h₀, Category.comp_id,
      whiskerLeft_id, Category.id_comp]
  · rw [whiskerLeft_comp, Category.assoc, Category.assoc, he, ← whiskerLeft_comp_assoc, ι₀_fst,
      Category.assoc]
  · rw [whiskerLeft_comp, Category.assoc, hv, reassoc_of% e₁, Category.assoc]

end InfinityCat.leftModuleFamily
