import Canon.Lemmas.DefectTQFT.AGS.InvolutiveStrand
import Canon.Lemmas.FurtherTheory.AGS.ModuliAction
import Canon.Lemmas.FurtherTheory.AGS.TorusAction

/-!
# A twist of the torus in the semion category

On the moduli algebra of the torus in the semion category the twist about the first loop moves the
q-trace of the holonomy of the second, to the opposite of what its inverse does.

## Main results

* `FurtherTheory.AGS.exists_semion_torusTwist`: a mapping class that acts otherwise than its
  inverse.
-/

open CategoryTheory MonoidalCategory BraidedCategory Manifold TensorCat
open DefectTQFT DefectTQFT.AGS
open _root_.AGS (Monodromy graphAlgebra graphPattern quantumTrace)

namespace FurtherTheory.AGS

/-- **The semion category.**  On the moduli algebra of the torus an element over a mapping class
moves the q-trace of some holonomy, to the opposite of what its inverse does and not to zero. -/
theorem exists_semion_torusTwist (e : FatGraph (graphPattern 1 0) (FlatTorus.orientation 2)) :
    ∃ (F : CoendAlgebra (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion),
        (tensorLeft X).IsLeftAdjoint)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 1).X) →ₗ[ℂ]
        Module.End ℂ (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1))
      (f : Surface.diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
      (ρ : MulAut (FreeGroup (Fin (2 * 1)))) (w : FreeGroup (Fin (2 * 1)))
      (M M₁ M₂ : Monodromy (graphAlgebra F 1).X)
      (V : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)),
      let θ := VecG.twist VecG.semion
      IsModuliProjection ℂ θ F 1 Fin.elim0 π ∧ IsLift 1 0 e f ρ ∧
        IsCurveMonodromy θ (standardPattern 1) F w M ∧
        IsCurveMonodromy θ (standardPattern 1) F (ρ w) M₁ ∧
        IsCurveMonodromy θ (standardPattern 1) F (ρ⁻¹ w) M₂ ∧
        π (quantumTrace θ M₂ V) = -π (quantumTrace θ M₁ V) ∧ π (quantumTrace θ M₁ V) ≠ 0 ∧
        π (quantumTrace θ M₁ V) ≠ π (quantumTrace θ M V) := by
  obtain ⟨F, hadj, M₀, π, f, f', K, s, ⟨κ, hκ, hM₀, hπ⟩, hf, hf', hK, hK', hN⟩ :=
    exists_semion_twistA_conjugation
  obtain ⟨B, hB⟩ := exists_flatSL_isLift e (ρ := twistA (0 : Fin 1)) (twistA_boundaryWord 0)
  obtain ⟨M, hM, hM₁⟩ := hf (handleB 0)
  obtain ⟨M', hM', hM₂⟩ := hf' (handleB 0)
  obtain rfl := curveMonodromy_unique hM hM'
  have hw : twistA (0 : Fin 1) (handleB 0) = handleA 0 * handleB 0 := by
    rw [(twistA_apply _ _).2, if_pos rfl]
  have hw' : (twistA (0 : Fin 1))⁻¹ (handleB 0) = (handleA 0)⁻¹ * handleB 0 := by
    apply (twistA (0 : Fin 1)).injective
    rw [MulAut.apply_inv_self, map_mul, map_inv, (twistA_apply _ _).1, hw, inv_mul_cancel_left]
  obtain ⟨h1, h2⟩ := hN _ _ (hw ▸ hM₁) (hw' ▸ hM₂)
  refine ⟨F, hadj, π, Surface.flatSL B, twistA 0, handleB 0, M, _, _, s,
    isModuliProjection_iff.2 ⟨VecG.isModular_semion, κ, M₀, hκ, hM₀, hπ⟩, hB, hM, hM₁, hM₂, h1,
    fun h0 => h2 (by rw [h1, h0, neg_zero]), fun h0 => h2 ?_⟩
  -- what the twist fixes is fixed by its inverse
  have e : ∀ φ : graphAlgebra F 1 ⟶ graphAlgebra F 1,
      quantumTrace (VecG.twist VecG.semion) M s ≫ φ.hom =
        quantumTrace (VecG.twist VecG.semion) (fun W => M W ≫ φ.hom) s :=
    fun φ => Category.assoc _ _ _
  have h3 := hK (quantumTrace (VecG.twist VecG.semion) M s)
  have h4 := hK' (quantumTrace (VecG.twist VecG.semion) M s)
  rw [e] at h3 h4
  rw [h4, h0]
  conv_lhs => rw [← h3.symm.trans h0]
  exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]

end FurtherTheory.AGS
