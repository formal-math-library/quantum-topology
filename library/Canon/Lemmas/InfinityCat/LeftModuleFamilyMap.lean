import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift

/-!
# Left modules along a map of modules

A map of modules over `q` that commutes with the structure maps and carries coCartesian edges to
coCartesian edges carries left modules over an algebra in the first module to left modules in
the second: it is applied to the families, and the edges in `q` are kept.

## Main results

* `InfinityCat.leftModuleFamily.exists_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.leftModuleFamily

variable {V M M' : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : M' ⟶ NMarked.{u} Unit} {r' : M' ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- A map of modules gives one of their left modules: it is applied to the families and the
edges to the algebra and to the objects are kept. -/
theorem exists_map (hM : IsCommutativeModule q s' r') (f : M ⟶ M') (hs : f ≫ s' = s)
    (hr : f ≫ r' = r)
    (hf : ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s' (f.app _ e)) :
    ∃ h : leftModuleFamily q s r A ⟶ leftModuleFamily q s' r' A,
      h ≫ toBase q s' r' A = toBase q s r A ∧
      h ≫ toAlgebra q s' r' A = toAlgebra q s r A ∧
      (NDelta.{u} 1 ◁ h) ≫ evaluation q s' r' A ≫ fst _ _ = evaluation q s r A ≫ fst _ _ ≫ f ∧
      (NDelta.{u} 1 ◁ h) ≫ evaluation q s' r' A ≫ snd _ _ = evaluation q s r A ≫ snd _ _ := by
  let ee := (NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫
    MonoidalClosed.uncurry (leftModuleData.edges q s r A)
  have he : evaluation q s r A ≫ snd _ _ =
      ee ≫ ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι) := by
    rw [evaluation, Category.assoc, lift_snd, Category.assoc]
  have hsides := evaluation_edges (q := q) (s := s) (r := r) (A := A)
  rw [← Category.assoc (evaluation q s r A), he, Category.assoc,
    tensorHom_comp_tensorHom] at hsides
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_lift (A := A) hM.isWeakEnrichment
    (toBase q s r A) (toAlgebra q s r A)
    (evaluation q s r A ≫ fst _ _ ≫ f) (ee ≫ fst _ _) (ee ≫ snd _ _)
    (toAlgebra_comp q s r A)
    (by simp only [Category.assoc, hs]; exact evaluation_fst_comp)
    (by
      have := congrArg (· ≫ fst _ _) hsides
      simp only [Category.assoc, tensorHom_fst] at this
      simp only [Category.assoc, hr]
      exact this)
    (by
      have := congrArg (· ≫ snd _ _) hsides
      simp only [Category.assoc, tensorHom_snd] at this
      simp only [Category.assoc, hr]
      exact this)
    fun L e he => by
      have h := ((vertex_mem_fullSubcomplex_iff _).1 L.2).2 e he
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
        lift_id_const_app_one] at h
      exact hf _ h
  refine ⟨h, h₁, h₂, ?_, ?_⟩
  · rw [← Category.assoc, h₃, lift_fst]
  · rw [← Category.assoc, h₃, lift_snd, he, lift_comp_fst_snd]

end InfinityCat.leftModuleFamily
