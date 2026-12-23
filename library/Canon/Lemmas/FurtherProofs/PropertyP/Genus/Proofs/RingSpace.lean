/-
Rings with eight copies of a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ClosedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Alphabet
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.HoledRing
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterTubes
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.MirrorTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.MirrorTube

/-!
# Rings with copies of a surface of genus two

Two tubes over the slices of a neck of genus two, each without an odd torus, are joined to a ring.
Eight copies of the surface in this ring have a number which is not zero.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.hasClosure_of_left_eq_one`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open FarTopology.InstantonClosed SpectralFlow

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Rings with eight copies of a surface of genus two**: their numbers are not zero. -/
theorem SurfaceNeck.hasClosure_of_left_eq_one {K : SurfaceNeck} (hK : K.complexity = 2)
    (hK1 : ∀ s, K.left s = 1) : K.HasClosure 8 := by
  obtain ⟨up, low, α, n, u, u', r, o, f₀, f, c1, c2, c3, c4, h, hr, hα, hf₀, hn, hu, hf, c5⟩ :=
    exists_conformalNeck
  have key : ∀ x, ∃ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det ∧
      ∀ i, f.toFun i x = ∑ j, B i j • f₀.toFun j x := by
    intro x
    have gen {ι : Type} [Fintype ι] [DecidableEq ι]
        (a b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) (e : Fin 3 ≃ ι)
        {v w : Fin 3 → TangentSpace (𝓡 3) x} (hv : ∀ i, a i = v i) (hw : ∀ i, b i = w i)
        (h0 : (a.reindex e).orientation = (b.reindex e).orientation) :
        ∃ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det ∧ ∀ i, w i = ∑ j, B i j • v j := by
      obtain rfl : v = ⇑a := funext fun i => (hv i).symm
      obtain rfl : w = ⇑b := funext fun i => (hw i).symm
      have h1 := (Module.Basis.orientation_eq_iff_det_pos _ _).1 h0
      rw [Module.Basis.det_reindex] at h1
      have h2 : ⇑(b.reindex e) ∘ ⇑e = ⇑b := funext fun i => by simp
      rw [h2] at h1
      refine ⟨Matrix.transpose (a.toMatrix b), ?_, fun i => ?_⟩
      · rw [Matrix.det_transpose, ← Module.Basis.det_apply]
        exact h1
      · simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
        exact (a.sum_repr (b i)).symm
    have h0 := (f₀.positive x).trans (f.positive x).symm
    exact gen _ _ _ (fun i => f₀.isFrame.toBasisAt_coe (mem_univ x) i)
      (fun i => f.isFrame.toBasisAt_coe (mem_univ x) i) h0
  clear c1 c2 c3 c4 c5
  obtain ⟨d, d', p, q, hN, hp, hpq, hq⟩ := h.exists_isFramedNeck 0
  obtain ⟨oR⟩ := StableMappingClass.Moduli.exists_orientation_real (Curve 2)
  obtain ⟨Φ, e, g, v, he, h1, h2, h3, -, hv, hΦs, hΦb⟩ :=
    K.exists_isCylinderMap oR (isOfType 2) h hK
  rw [← hf₀] at hN h3
  have hΦ : K.IsCylinder Φ f.toFun := by
    refine ⟨h1, h2, ?_, e,
      fun y => (((circleProductRoots α 0).proj y).1⁻¹ : Circle) *
        v ((circleProductRoots α 0).proj y).2, by rcases he with rfl | rfl <;> norm_num,
      fun y => ?_, fun p => ?_⟩
    · intro p
      obtain ⟨A, hA, h4⟩ := h3 p
      obtain ⟨B, hB, h5⟩ := key p.2
      obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin 4) (Fin 4) ℝ, C = Matrix.of
          (Matrix.vecCons (Matrix.vecCons 1 0) fun i => Matrix.vecCons 0 (B i)) := ⟨_, rfl⟩
      have hCB : C.det = B.det := by
        have hs : C.submatrix Fin.succ (Fin.succAbove 0) = B := by
          ext i j
          simp [hC]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hs]
        simp [hC]
      have h7 : ∀ (a : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
          (c : Fin 3 → ℝ), a = ∑ j, c j • w j →
          ((0 : ℝ), a) = ∑ j, c j • ((0 : ℝ), w j) := by
        intro a w c h
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, h]
      have h6 : ∀ i, InstantonFloer.cylinderFrame f.toFun i p =
          ∑ j, C i j • InstantonFloer.cylinderFrame f₀.toFun j p := by
        refine Fin.cases ?_ fun i => ?_
        · simp [InstantonFloer.cylinderFrame, hC, Fin.sum_univ_succ]
          rfl
        · have hc0 : C i.succ 0 = 0 := by simp [hC]
          have hcs : ∀ j : Fin 3, C i.succ j.succ = B i j := fun j => by simp [hC]
          rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add]
          simp only [hcs]
          exact h7 (f.toFun i p.2) (fun j => f₀.toFun j p.2) (B i) (h5 i)
      refine ⟨C * A, by rw [Matrix.det_mul, hCB]; exact mul_pos hB hA, fun i => ?_⟩
      rw [h6, map_sum]
      simp only [map_smul, h4, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    · rw [norm_mul, hv, Circle.norm_coe, mul_one]
    · rw [plane, hΦb, mul_assoc]
  borelize (circleProductRoots α 0).Cover
  have ht : IsTwist f.toFun pairTwist := hf ▸ RootData.isTwist _ _
  obtain ⟨δ, hδ0, hδ⟩ := exists_forall_injective_sign ht
  replace hδ := hδ δ ⟨hδ0, le_rfl⟩
  obtain ⟨κ, hκ, T, a, -, -, hκ1, hT, hTσ, ha, hL⟩ := exists_turnedLetters h hα hr hn hu hf hN
    hp hpq zero_mem_symmOps hδ hΦ hΦs hK1 one_pos
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α 0).Cover := { toNonempty := ⟨p 0⟩ }
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  obtain ⟨C, -, -, hC⟩ := hN.isSheet_low.exists_torusColumn hN.anticommute
  have hV : IsOpen (lowStrip (Fin 2 → ℤˣ) q) := isOpen_lowStrip hN.isSheet_low fun g =>
    (ht.contMDiff_smul g).continuous
  have hCV : ∀ x, C.coord x ∈ lowStrip (Fin 2 → ℤˣ) q := fun x =>
    ⟨1, columnCoord x, columnCoord_mem x, by rw [one_smul, hC]⟩
  have hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ lowStrip (Fin 2 → ℤˣ) q, g • y ∈ lowStrip (Fin 2 → ℤˣ) q :=
    fun g y hy => smul_mem_lowStrip g hy
  -- the complex structure
  have hw : Piece.IsField (X := K.piece) fun x => normalField K.normal (K.base x).2 :=
    ⟨K.isStableFrame.contMDiff_normalField.comp (contMDiff_snd.comp K.contMDiff_base),
      fun _ => K.isStableFrame.normal_mul_self _, fun g x => by rw [K.base_smul]⟩
  obtain ⟨A, hA, hA', hAg, hJ⟩ := hΦ.isCylinderMap.exists_carriesField f.isFrame ht hΦ.exists_matrix
    hw
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => normalField K.normal (K.base (Φ (0, y))).2 :=
    hw.contMDiff.comp (hΦ.isCylinderMap.contMDiffOn.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) fun _ => trivial)
  have hc' := fun y => hw.mul_self (Φ (0, y))
  have hcg : ∀ (g : Fin 2 → ℤˣ) y, normalField K.normal (K.base (Φ (0, g • y))).2 =
      normalField K.normal (K.base (Φ (0, y))).2 := fun g y => by
    rw [hΦ.isCylinderMap.smul _ _ _ trivial, K.base_smul]
  have hcC : ∀ x, normalField K.normal (K.base (Φ (0, C.coord x))).2 =
      normalField K.normal (g ((circleProductRoots α 0).proj (q (0, (columnCoord x).2))).2) :=
    fun x => by rw [hΦb, hC, ← hq _ (quiet_subset (.inl (columnCoord_mem x))).1 (columnCoord x).1]
  -- the letters
  obtain ⟨m, h2⟩ := hΦ.exists_alphabet hT (fun σ => (hTσ σ).2.2.1) (fun σ => (hTσ σ).2.2.2)
    zero_mem_symmOps hδ hΨ hV ⟨_, hCV 0⟩ hVG hA hA' hAg hc hc' hcg (hL A _ hA hA' hAg hc hc' hcg)
  obtain ⟨b, h2⟩ := h2 m le_rfl
  obtain ⟨p', η, -, -, ⟨hp', -⟩, hpr, -, -, hpp, hη, hη'⟩ := h2 b le_rfl
  -- the plain tubes
  obtain ⟨t, τ, ht', hτ, h3⟩ := NetPiece.exists_forall_isTube (ϑ := Fin m) hA hA' hAg hc hc' hcg
    (fun σ => (hTσ σ).2.2.2) (fun σ => (hTσ σ).2.2.1) zero_mem_symmOps hδ hV ⟨_, hCV 0⟩ hVG
  obtain ⟨w, hw, hw1, hw2⟩ := hN.exists_isSignedField_point hκ1 (fun σ => (hTσ σ).1)
    (fun σ => (hTσ σ).2.1) (fun σ => (hTσ σ).2.2.1) (σ := 1) (σ' := -1) (s := 1) (s' := -1)
    (by simp) (by simp)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  obtain ⟨s, hs, hs'⟩ := h3 (ν := ringJoint) (fun _ _ => rfl) hw hw1 hw2 b b hU
  -- the holed tube
  obtain ⟨q', z, hq, hqc, hq0, hql, hqr, hz, hz'⟩ := NetPiece.exists_isHoledTube (ϑ := Fin m)
    hA hA' hAg hc hc' hcg (hTσ 1).2.2.2 (hTσ 1).2.2.1 zero_mem_symmOps hδ hV hVG C hCV
    (fun x r => by rw [hcC, hcC]; simp [columnCoord]) b
  obtain ⟨X, k, hk, hX, hkc, hkJ, hn⟩ := hΦ.exists_holedRing hA hA' hAg hc hc' hcg hJ hδ
    (SliceTerm.signFlow ht 0 δ) (fun σ => (hTσ σ).2.2.1.isLoopSum) hU hq hqc hq0 hql hqr z hz hz'
    (fun σ => (ht' σ).1) (fun σ => ((ht' σ).2 b).2) (fun σ => ((ht' σ).2 b).1) τ hτ
    ⟨fun i => cond i (-1) 1, fun i => cond i (-1) 1, s, Bool.forall_bool.2 ⟨rfl, rfl⟩, rfl,
      Bool.forall_bool.2 ⟨hs, hs'⟩⟩ hp' hpr hpp hη fun σ x hx => (hη' σ x hx).trans_ne (ha σ x hx)
  exact ⟨X, k, ⟨hk, hkJ⟩, hX, hkc, hn⟩

end FurtherProofs.PropertyP
