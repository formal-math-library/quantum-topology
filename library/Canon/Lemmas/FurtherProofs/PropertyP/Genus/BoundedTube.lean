/-
Bounded tubes around tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTube
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# Bounded tubes around tori

The plane is an open square.  So a tube around a torus contains bounded tubes, and these are parts
which are halves of long necks.

## Main definitions

* `FurtherProofs.PropertyP.squareMap ρ`: the plane as an open square.

## Main results

* `FurtherProofs.PropertyP.exists_isTurn_tube`: the bounded tubes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The plane as an open square. -/
def squareMap (ρ : ℝ) (z : ℂ) : ℂ := ⟨ρ * Real.arctan z.re, ρ * Real.arctan z.im⟩

theorem hasFDerivAt_squareMap (ρ : ℝ) (z : ℂ) : HasFDerivAt (squareMap ρ)
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
      ((ρ / (1 + z.re ^ 2)) • Complex.reCLM).prod ((ρ / (1 + z.im ^ 2)) • Complex.imCLM)) z := by
  have h : ∀ (x : ℝ) (l : ℂ →L[ℝ] ℝ), l z = x → HasFDerivAt (fun z => ρ * Real.arctan (l z))
      ((ρ / (1 + x ^ 2)) • l) z := by
    rintro _ l rfl
    have h1 := ((Real.hasDerivAt_arctan (l z)).const_mul ρ).comp_hasFDerivAt z l.hasFDerivAt
    rwa [mul_one_div] at h1
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((h z.re Complex.reCLM rfl).prodMk (h z.im Complex.imCLM rfl))

theorem contDiff_squareMap (ρ : ℝ) : ContDiff ℝ ∞ (squareMap ρ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_arctan.comp Complex.reCLM.contDiff)).prodMk
      (contDiff_const.mul (Real.contDiff_arctan.comp Complex.imCLM.contDiff)))

theorem injective_squareMap {ρ : ℝ} (hρ : 0 < ρ) : Function.Injective (squareMap ρ) :=
  fun _ _ h => Complex.ext
    (Real.arctan_injective (mul_left_cancel₀ hρ.ne' (congrArg Complex.re h)))
    (Real.arctan_injective (mul_left_cancel₀ hρ.ne' (congrArg Complex.im h)))

theorem norm_squareMap_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖squareMap ρ z‖ ≤ 4 * ρ := by
  have h : ∀ x, |ρ * Real.arctan x| ≤ 2 * ρ := fun x => by
    have h1 := Real.arctan_lt_pi_div_two x
    have h2 := Real.neg_pi_div_two_lt_arctan x
    rw [abs_mul, abs_of_pos hρ, mul_comm]
    have h3 := Real.pi_lt_four
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h z.re) (h z.im)).trans
    (by linarith))

/-- A disc in the square. -/
theorem exists_squareMap_eq {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (h : 2 * ‖w‖ ≤ ρ) :
    ∃ z, squareMap ρ z = w ∧ ‖z‖ ≤ 3 := by
  have h1 : ∀ x : ℝ, |x| ≤ ‖w‖ → ρ * Real.arctan (Real.tan (x / ρ)) = x ∧
      |Real.tan (x / ρ)| ≤ 1 := fun x hx => by
    have h2 : |x / ρ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      linarith
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have h5 := Real.pi_gt_three
    have h6 := Real.arctan_tan (x := x / ρ) (by linarith) (by linarith)
    refine ⟨by rw [h6, mul_div_cancel₀ _ hρ.ne'], abs_le.2 ⟨?_, ?_⟩⟩
    · rw [← Real.arctan_le_arctan_iff, h6, Real.arctan_neg, Real.arctan_one]
      linarith
    · rw [← Real.arctan_le_arctan_iff, h6, Real.arctan_one]
      linarith
  obtain ⟨h2, h3⟩ := h1 w.re (Complex.abs_re_le_norm w)
  obtain ⟨h4, h5⟩ := h1 w.im (Complex.abs_im_le_norm w)
  exact ⟨⟨Real.tan (w.re / ρ), Real.tan (w.im / ρ)⟩, Complex.ext h2 h4,
    (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h3 h5).trans (by norm_num))⟩

/-- The product of the square and the torus, in coordinates. -/
theorem mfderiv_mk_squareMap {ρ : ℝ} (p : (Fin 2 → ℝ) × ℂ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (fun p : (Fin 2 → ℝ) × ℂ =>
      torusPiece.mk 0 isLocalFrameOn_planeFrame (squareMap ρ p.2, WithLp.toLp 2 p.1)) p
        (torusBasis i) =
      (![ρ / (1 + p.2.re ^ 2), ρ / (1 + p.2.im ^ 2), 1 / 2, 1 / 2] : Fin 4 → ℝ) i •
        (torusPiece 0 isLocalFrameOn_planeFrame).frame i
          (torusPiece.mk 0 isLocalFrameOn_planeFrame (squareMap ρ p.2, WithLp.toLp 2 p.1)) := by
  have h1 := ((hasFDerivAt_squareMap ρ p.2).comp p hasFDerivAt_snd).hasMFDerivAt
  have h2 := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).hasMFDerivAt
  have h3 := h1.prodMk h2
  have h4 := torusPiece.isLocalDiffeomorph_mk 0 isLocalFrameOn_planeFrame
    (squareMap ρ p.2, WithLp.toLp 2 p.1)
  have h5 := mfderiv_comp_apply p (h4.contMDiffAt.mdifferentiableAt (by simp))
    h3.mdifferentiableAt (torusBasis i)
  refine h5.trans ?_
  rw [h3.mfderiv, ← torusPiece.mfderiv_mk]
  refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
  have h6 : Manifold.FlatTorus.torusPhase (0 : Fin 2 → ℤ) (FlatTorus.proj (WithLp.toLp 2 p.1)) =
      1 := by simp [Manifold.FlatTorus.torusPhase_proj]
  generalize ρ / (1 + p.2.re ^ 2) = a
  generalize ρ / (1 + p.2.im ^ 2) = b
  have h7 : (stableFrame planeFrame torusNormal (torusTangent 0) i (squareMap ρ p.2,
      FlatTorus.proj (WithLp.toLp 2 p.1)) : ℂ × EuclideanSpace ℝ (Fin 2)) =
      (![(1, 0), (Complex.I, 0), (0, !₂[2, 0]), (0, !₂[0, 2])] :
        Fin 4 → ℂ × EuclideanSpace ℝ (Fin 2)) i := by
    refine Fin.cases rfl (fun i => ?_) i
    have h8 : (stableFrame planeFrame torusNormal (torusTangent 0) i.succ (squareMap ρ p.2,
      FlatTorus.proj (WithLp.toLp 2 p.1)) : ℂ × EuclideanSpace ℝ (Fin 2)) =
      ((![1, 0, 0] : Fin 3 → ℝ) i • Complex.I, (![!₂[0, 0], !₂[2 * 1, 2 * 0], !₂[-2 * 0, 2 * 1]] :
        Fin 3 → EuclideanSpace ℝ (Fin 2)) i) := by
      refine Prod.ext rfl ?_
      show (torusTangent 0 i _ : EuclideanSpace ℝ (Fin 2)) = _
      rw [torusTangent, h6]
      rfl
    rw [h8]
    fin_cases i <;> refine Prod.ext ?_ (PiLp.ext fun k => ?_) <;> simp
    all_goals fin_cases k <;> simp
  refine Eq.trans ?_ (congrArg (fun w : ℂ × EuclideanSpace ℝ (Fin 2) =>
    (![a, b, 1 / 2, 1 / 2] : Fin 4 → ℝ) i • w) h7).symm
  show ((⟨a * (torusBasis i).2.re, b * (torusBasis i).2.im⟩ : ℂ),
    (WithLp.toLp 2 (torusBasis i).1 : EuclideanSpace ℝ (Fin 2))) = _
  refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun k => ?_) <;> fin_cases i <;> simp [torusBasis]
  all_goals fin_cases k <;> simp

/-- **A bounded tube around an odd torus** is a half without torus ends, up to homotopies of the
frame. -/
theorem exists_isTurn_tube {Y : Piece (Fin 2 → ℤˣ) pairTwist}
    {j : torusPiece 0 isLocalFrameOn_planeFrame → Y} (hj : Piece.IsPart j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (n : Fin 2 → ℤ) (φ : (torusHalf (.whole 1) n).toPiece → Y)
      (T : SpinTurn (torusHalf (.whole 1) n).toPiece), Piece.IsPart φ ∧ T.IsTurn φ ∧
      (∀ x, T.left x = 1 ∧ T.right x = 1) ∧ ∀ ζ p, φ (sheetCoordinates n ζ p) =
        j (torusPiece.mk 0 isLocalFrameOn_planeFrame (squareMap ρ p.2, WithLp.toLp 2 p.1)) := by
  obtain ⟨A, hA, hA0, hAg, hA1⟩ := hj.exists_matrixFun
  let κ (p : (Fin 2 → ℝ) × ℂ) : torusPiece 0 isLocalFrameOn_planeFrame :=
    torusPiece.mk 0 isLocalFrameOn_planeFrame (squareMap ρ p.2, WithLp.toLp 2 p.1)
  have hκ : ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ κ :=
    (torusPiece.isLocalDiffeomorph_mk 0 isLocalFrameOn_planeFrame).contMDiff.comp
      (((contDiff_squareMap ρ).comp contDiff_snd).contMDiff.prodMk
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp contDiff_fst).contMDiff)
  have hκG (g : Fin 2 → ℤˣ) (s : Fin 2 → ℝ) (z : ℂ) :
      g • κ (s, z) = κ (fun i => s i + if g i = 1 then 0 else 1, z) :=
    torusPiece.smul_mk 0 isLocalFrameOn_planeFrame g _ fun _ => rfl
  let d (p : (Fin 2 → ℝ) × ℂ) : Fin 4 → ℝ :=
    ![ρ / (1 + p.2.re ^ 2), ρ / (1 + p.2.im ^ 2), 1 / 2, 1 / 2]
  have hd0 (p) (i) : 0 < d p i := by
    fin_cases i <;> simp [d] <;> positivity
  have hd (i) : ContDiff ℝ ∞ fun p => d p i := by
    have h1 (l : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × ℂ => ρ / (1 + l p.2 ^ 2) :=
      contDiff_const.div (contDiff_const.add ((l.contDiff.comp contDiff_snd).pow 2)) fun p => by
        positivity
    fin_cases i
    exacts [h1 Complex.reCLM, h1 Complex.imCLM, contDiff_const, contDiff_const]
  obtain ⟨ε, γ, hγ, hγ0, hγ1, hγ2, hγ3⟩ := exists_planeTurn_path
    (M := fun p => .diagonal (d p) * A (κ p)) (fun i j => by
      simp only [Matrix.diagonal_mul]
      exact (hd i).mul ((hA i j).comp hκ).contDiff) (fun p => by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      exact mul_pos (Finset.prod_pos fun i _ => hd0 p i) (hA0 _)) fun i p => by
      let g : Fin 2 → ℤˣ := fun l => if l = i then -1 else 1
      have h1 : p + (Pi.single i 1, 0) = (fun l => p.1 l + if g l = 1 then 0 else 1, p.2) := by
        refine Prod.ext (funext fun l => ?_) (add_zero _)
        by_cases h : l = i
        · subst h
          simp [g]
        · simp [g, h]
      rw [h1]
      exact congrArg (Matrix.diagonal (d p) * ·)
        ((congrArg A (hκG g p.1 p.2).symm).trans (hAg g _))
  have h : IsTorusSystem (fun i => (ε i).val) fun (_ : rootsOfUnity 1 ℂ) p => j (κ p) := by
    refine ⟨fun _ => hj.contMDiff.comp hκ, fun _ => ⟨γ, hγ, fun p => (hγ0 p).ne', fun p => ?_, hγ3,
      fun p i => ?_⟩, fun g _ s z => ?_, fun ζ ζ' p p' => ?_⟩
    · rw [hγ1, torusAngle]
      simp
    · refine (mfderiv_comp_apply p ((hj.contMDiff _).mdifferentiableAt (by simp))
        ((hκ p).mdifferentiableAt (by simp)) _).trans ?_
      refine (congrArg _ (mfderiv_mk_squareMap p i)).trans ((map_smul _ _ _).trans ?_)
      rw [hA1, hγ2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, Matrix.diagonal_mul]
    · rw [← hj.map_smul, hκG]
    · refine hj.injective.eq_iff.trans ((torusPiece.mk_eq_iff _ _ _ _).trans ?_)
      rw [(injective_squareMap hρ).eq_iff]
      exact (and_iff_right (Subsingleton.elim ζ ζ')).symm
  exact ⟨_, h.exists_isTurn⟩

end FurtherProofs.PropertyP
