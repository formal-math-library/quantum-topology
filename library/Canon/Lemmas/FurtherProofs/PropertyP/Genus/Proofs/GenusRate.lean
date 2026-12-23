/-
The effect of four further insertions in a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterTubes
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRate
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveNeck

/-!
# The rate of the necks of genus two

Four further insertions in a neck of genus two multiply the numbers by a constant which is not zero.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.exists_hasRate_number`
-/

open FarTopology.InstantonClosed FloerAnalysis.Diag.Hyperelliptic
open scoped Manifold ContDiff
open Set Function

namespace FurtherProofs.PropertyP

/-- **Four further insertions in a neck of genus two** with the constant complex structure `i`
multiply the numbers by a positive constant, up to sign. -/
theorem SurfaceNeck.exists_hasRate_number {K : SurfaceNeck} (hK : K.complexity = 2)
    (hK1 : ∀ s, K.left s = 1) : ∃ R > 0, K.HasRate number R := by
  obtain ⟨up, low, α, n, u, u', r, o, e, f, d, d', p, q, h, hr, hα, he, hn, hu, hf, hN, hp, hpq⟩ :=
    exists_conformalNeck
  obtain ⟨oR⟩ := StableMappingClass.Moduli.exists_orientation_real (Curve 2)
  obtain ⟨Φ, hΦ, hΦs⟩ := K.exists_isCylinder oR (isOfType 2) h hK
  have hΦ : K.IsCylinder Φ f.toFun := by
    have h1 : K.IsCylinder Φ e.toFun := he ▸ hΦ
    obtain ⟨h1, h2, h3, h4⟩ := h1
    refine ⟨h1, h2, fun z => ?_, h4⟩
    obtain ⟨A, hA, hAe⟩ := h3 z
    obtain ⟨M, hM, hMf⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧
        ∀ i, f.toFun i z.2 = ∑ j, M j i • e.toFun j z.2 := by
      have hb := (e.positive z.2).trans (f.positive z.2).symm
      rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_reindex,
        Module.Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        Module.Basis.det_apply] at hb
      refine ⟨_, hb, fun i => ?_⟩
      have h5 := (e.isFrame.toBasisAt (mem_univ z.2)).sum_toMatrix_smul_self
        (⇑(f.isFrame.toBasisAt (mem_univ z.2))) i
      simp only [IsLocalFrameOn.toBasisAt_coe] at h5
      exact h5.symm
    obtain ⟨L, hL⟩ : ∃ L : TangentSpace (𝓡 3) z.2 →ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) z,
        ∀ (g : InstantonFloer.Closed.OrientedFrame o) (i : Fin 3),
          InstantonFloer.cylinderFrame g.toFun i.succ z = L (g.toFun i z.2) :=
      ⟨(LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)) :), fun g i => by
        first | rfl | (fin_cases i <;> rfl)⟩
    have h0 : InstantonFloer.cylinderFrame f.toFun 0 z =
      InstantonFloer.cylinderFrame e.toFun 0 z := rfl
    obtain ⟨C, h00, h0s, hs0, hss⟩ : ∃ C : Matrix (Fin 4) (Fin 4) ℝ, C 0 0 = 1 ∧
        (∀ j : Fin 3, C 0 j.succ = 0) ∧ (∀ i : Fin 3, C i.succ 0 = 0) ∧
        ∀ i j : Fin 3, C i.succ j.succ = M j i :=
      ⟨Fin.cons (α := fun _ => Fin 4 → ℝ) (Fin.cons (α := fun _ => ℝ) 1 fun _ => 0)
        fun i => Fin.cons (α := fun _ => ℝ) 0 fun j => M j i,
        rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    have hC : C.det = M.det := by
      have h6 : C.submatrix Fin.succ Fin.succ = M.transpose := by
        ext i j
        exact hss i j
      rw [Matrix.det_succ_row_zero C, Fin.sum_univ_succ]
      simp [h00, h0s, h6]
    have hcyl : ∀ i, InstantonFloer.cylinderFrame f.toFun i z =
        ∑ j, C i j • InstantonFloer.cylinderFrame e.toFun j z := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.sum_univ_succ]
        simp only [h00, h0s, h0, zero_smul, one_smul, Finset.sum_const_zero, add_zero]
      · rw [Fin.sum_univ_succ]
        simp only [hs0, hss, hL, hMf, map_sum, map_smul, zero_smul, zero_add]
    refine ⟨C * A, by rw [Matrix.det_mul, hC]; exact mul_pos hM hA, fun i => ?_⟩
    rw [hcyl, map_sum]
    simp only [map_smul, hAe, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  borelize (circleProductRoots α 0).Cover
  have ht : IsTwist f.toFun pairTwist := hf ▸ RootData.isTwist _ _
  obtain ⟨δ, hδ0, hδ⟩ := exists_forall_injective_sign ht
  have hδ := hδ δ ⟨hδ0, le_rfl⟩
  obtain ⟨κ, hκ, T, a, -, -, -, hT, hTσ, ha, hL⟩ := exists_turnedLetters h hα hr hn hu hf hN hp
    hpq zero_mem_symmOps hδ hΦ hΦs hK1 one_pos
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α 0).Cover := { toNonempty := ⟨p 0⟩ }
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  refine ⟨_, ?_, hΦ.hasRate hT (fun σ => (hTσ σ).2.2.1) (fun σ => (hTσ σ).2.2.2) zero_mem_symmOps
    hδ hΨ (isOpen_lowStrip hN.isSheet_low fun g => (ht.contMDiff_smul g).continuous)
    ⟨q (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩
    (fun g y hy => smul_mem_lowStrip g hy) ha hL⟩
  exact Int.cast_pos.2 (Finset.prod_pos fun σ _ => Finset.prod_pos fun r _ =>
    abs_pos.2 (ha σ ![1, 1, r] rfl))

end FurtherProofs.PropertyP
