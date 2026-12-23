/-
Neighbourhoods of tori in a piece are a part of it.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusExcision
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FieldPath

/-!
# Parts around tori

Let a piece contain tori with trivial normal bundles on which both coordinates have no square root.
Then the product of a torus and copies of the plane is a part of the piece.  Up to homotopy the
complex structure is that of the product if it does not depend on one coordinate of the tori.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusSystem n Ψ`: coordinates around tori.

## Main results

* `FurtherProofs.PropertyP.IsTorusSystem.exists_isPart`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open PuncturedPlane

variable {k : ℕ} [NeZero k]

theorem mfderiv_sheetPoint (ζ : rootsOfUnity k ℂ) (z : ℂ) (i : Fin 2) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sheetPoint ζ) z
      ((whole k).factor z • (![1, Complex.I] i : ℂ)) =
        (whole k).frame i (sheetPoint ζ z) := by
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (RootSpace.proj : RootSpace k (whole k).toFun → ℂ) :=
    RootSpace.isLocalDiffeomorph_proj _ _
  refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_comp_apply z ((h1 _).contMDiffAt.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_sheetPoint ζ z).contMDiffAt.mdifferentiableAt (by simp)) _).symm.trans ?_
  refine Eq.trans ?_ ((whole k).mfderiv_proj_frame i _).symm
  rw [show RootSpace.proj ∘ sheetPoint ζ = id from rfl, mfderiv_id]
  rfl

theorem frame_sheetCoordinates (n : Fin 2 → ℤ) (ζ : rootsOfUnity k ℂ) (p : (Fin 2 → ℝ) × ℂ)
    (i : Fin 4) : (torusHalf (.whole k) n).toPiece.frame i (sheetCoordinates n ζ p) =
      mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (sheetCoordinates n ζ) p
        (∑ j, (whole k).torusMatrix n p 1 i j • torusBasis j :
          (Fin 2 → ℝ) × ℂ) := by
  let F (p : (Fin 2 → ℝ) × ℂ) : RootSpace k (whole k).toFun × _ :=
    (sheetPoint ζ p.2, WithLp.toLp 2 p.1)
  have hF : MDifferentiableAt 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) F p :=
    (((isLocalDiffeomorph_sheetPoint ζ).contMDiff.comp contDiff_snd.contMDiff).prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        contDiff_fst).contMDiff).mdifferentiableAt (by simp)
  have h1 := isLocalDiffeomorph_torusPlane (F p)
  refine (torusPiece.mfderiv_mk n _ (F p) i).symm.trans (Eq.trans (congrArg _ ?_)
    (mfderiv_comp_apply p ((torusPiece.isLocalDiffeomorph_mk n _ _).contMDiffAt.mdifferentiableAt
      (by simp)) hF _).symm)
  refine (h1.mfderivToContinuousLinearEquiv (by simp)).injective
    ((mfderiv_torusPlane n (F p) i).trans (Eq.trans ?_
      (mfderiv_comp_apply p (h1.contMDiffAt.mdifferentiableAt (by simp)) hF _)))
  rw [show torusPlane ∘ F = id from rfl, mfderiv_id]
  rfl

theorem sheetCoordinates_eq_iff (n : Fin 2 → ℤ) (ζ ζ' : rootsOfUnity k ℂ)
    (p p' : (Fin 2 → ℝ) × ℂ) : sheetCoordinates n ζ p = sheetCoordinates n ζ' p' ↔
      ζ = ζ' ∧ p.2 = p'.2 ∧ ∀ i, ∃ m : ℤ, p.1 i = p'.1 i + 2 * m := by
  refine (RootData.toPiece _ _ _).injective.eq_iff.trans (torusLift_eq_iff.trans ?_)
  rw [← and_assoc]
  refine and_congr_left' ⟨fun h => ⟨?_, congrArg RootSpace.proj h⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩
  exact Subtype.ext (Units.ext (congrArg RootSpace.root h))

theorem smul_sheetCoordinates (n : Fin 2 → ℤ) (g : Fin 2 → ℤˣ) (ζ : rootsOfUnity k ℂ)
    (s : Fin 2 → ℝ) (z : ℂ) : g • sheetCoordinates n ζ (s, z) =
      sheetCoordinates n ζ (fun i => s i + if g i = 1 then 0 else 1, z) :=
  ((torusRoots _).toPiece_smul _ _ g _).symm.trans
    (congrArg ((torusRoots _).toPiece _ _) (smul_torusLift g _ fun _ => rfl))

/-! ### The part -/

section System

variable {κ : Type*} {Y : Piece (Fin 2 → ℤˣ) pairTwist}

/-- The maps `Ψ j` are coordinates of neighbourhoods of tori in the quotient of the piece `Y`.  The
group acts by the translations of the tori, and up to homotopy the frame of `Y` turns `n i` times in
the direction `i`. -/
structure IsTorusSystem (n : Fin 2 → ℤ) (Ψ : κ → (Fin 2 → ℝ) × ℂ → Y) : Prop where
  contMDiff (j : κ) : ContMDiff 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ (Ψ j)
  exists_path (j : κ) : ∃ γ : ℝ × (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ,
    (∀ i l, ContDiff ℝ ∞ fun p => γ p i l) ∧ (∀ p, (γ p).det ≠ 0) ∧
    (∀ p, γ (0, p) = planeTurn (2 * Real.pi * ∑ i, n i * p.1 i)) ∧
    (∀ t i, Function.Periodic (fun p => γ (t, p)) (Pi.single i 1, 0)) ∧
    ∀ p i, mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (Ψ j) p (torusBasis i) =
      ∑ l, γ (1, p) i l • Y.frame l (Ψ j p)
  smul_eq (g : Fin 2 → ℤˣ) (j : κ) (s : Fin 2 → ℝ) (z : ℂ) :
    g • Ψ j (s, z) = Ψ j (fun i => s i + if g i = 1 then 0 else 1, z)
  eq_iff (j j' : κ) (p p' : (Fin 2 → ℝ) × ℂ) :
    Ψ j p = Ψ j' p' ↔ j = j' ∧ p.2 = p'.2 ∧ ∀ i, ∃ m : ℤ, p.1 i = p'.1 i + 2 * m

end System

/-- Tori in a piece have a neighbourhood which is a part, with the frame of the product up to
homotopy. -/
theorem IsTorusSystem.exists_isTurn {Y : Piece (Fin 2 → ℤˣ) pairTwist} {n : Fin 2 → ℤ}
    {Ψ : rootsOfUnity k ℂ → (Fin 2 → ℝ) × ℂ → Y} (h : IsTorusSystem n Ψ) :
    ∃ (φ : (torusHalf (.whole k) n).toPiece → Y) (T : SpinTurn (torusHalf (.whole k) n).toPiece),
      Piece.IsPart φ ∧ T.IsTurn φ ∧ (∀ x, T.left x = 1 ∧ T.right x = 1) ∧
      ∀ ζ p, φ (sheetCoordinates n ζ p) = Ψ ζ p := by
  have hA := isTorusAtlas_sheetCoordinates (k := k) n
  choose ζ₀ p₀ h₀ using hA.exists_eq
  let φ : (torusHalf (.whole k) n).toPiece → Y := fun x => Ψ (ζ₀ x) (p₀ x)
  have hφ (ζ) (p) : φ (sheetCoordinates n ζ p) = Ψ ζ p :=
    (h.eq_iff _ _ _ _).2 ((sheetCoordinates_eq_iff n _ _ _ _).1 (h₀ _))
  have hφi : Function.Injective φ := fun x y hxy => by
    rw [← h₀ x, ← h₀ y]
    exact (sheetCoordinates_eq_iff n _ _ _ _).2 ((h.eq_iff _ _ _ _).1 hxy)
  have hφs : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := fun x => by
    rw [← h₀ x]
    refine (hA.isLocalDiffeomorph _ _).contMDiffAt_comp_iff.1 ?_
    exact ((h.contMDiff (ζ₀ x)).congr (hφ (ζ₀ x))).contMDiffAt
  have hφG (g : Fin 2 → ℤˣ) (x) : φ (g • x) = g • φ x := by
    conv_lhs => rw [← h₀ x]
    exact (congrArg φ (smul_sheetCoordinates n g _ _ _)).trans ((hφ _ _).trans
      (h.smul_eq g _ _ _).symm)
  choose γ hγ hγdet hγ0 hγper hγ1 using h.exists_path
  obtain ⟨G, hG, hG1, hG2⟩ := hA.exists_eq_apply (V := Fin 4 → Fin 4 → ℝ)
    (F := fun ζ p => (whole k).torusMatrix n p.2 p.1 * γ ζ p) (fun ζ => contDiff_pi.2 fun i =>
      contDiff_pi.2 fun j => by
        simp only [Matrix.mul_apply]
        exact ContDiff.sum fun l _ => ((contDiff_iff_contDiffAt.2 fun p =>
          contDiffAt_torusMatrix (Z := whole k) n i l one_ne_zero).mul (hγ ζ l j)))
    fun ζ t i p => congrArg₂ (· * ·) (periodic_torusMatrix n t i p) (hγper ζ t i p)
  let M : ℝ × (torusHalf (.whole k) n).toPiece → Matrix (Fin 4) (Fin 4) ℝ := G
  have hM (t) (x) : M (t, x) = (whole k).torusMatrix n (p₀ x) t * γ (ζ₀ x) (t, p₀ x) := by
    conv_lhs => rw [← h₀ x]
    exact hG1 _ _ _
  let T : SpinTurn (torusHalf (.whole k) n).toPiece :=
    { left := fun _ => 1
      right := fun _ => 1
      path := M
      contMDiff_left := contMDiff_const
      contMDiff_right := contMDiff_const
      contMDiff_path := fun i j => contMDiff_pi_space.1 (contMDiff_pi_space.1 hG i) j
      norm_left := fun _ => norm_one
      norm_right := fun _ => norm_one
      det_ne_zero := fun ⟨t, x⟩ => by
        rw [hM, Matrix.det_mul]
        exact mul_ne_zero (det_torusMatrix_pos n _ t).ne' (hγdet _ _)
      left_smul := fun _ _ => rfl
      right_smul := fun _ _ => rfl
      path_smul := hG2
      path_zero := fun x => by
        rw [hM, hγ0, torusMatrix_zero, planeTurn_mul, neg_add_cancel, planeTurn_zero] }
  have hT (x) : T.matrix x = (whole k).torusMatrix n (p₀ x) 1 * γ (ζ₀ x) (1, p₀ x) := by
    rw [← hM]
    exact (congrArg (M (1, x) * ·) pairTurn_one).trans (mul_one _)
  have hT' : T.IsTurn φ := fun i x => by
    have h1 (ζ) (p) : mfderiv (𝓡 4) (𝓡 4) φ (sheetCoordinates n ζ p)
        ((torusHalf (.whole k) n).toPiece.frame i (sheetCoordinates n ζ p)) =
        ∑ j, ((whole k).torusMatrix n p 1 * γ ζ (1, p)) i j •
          Y.frame j (φ (sheetCoordinates n ζ p)) := by
      rw [frame_sheetCoordinates, hφ]
      refine (mfderiv_comp_apply p ((hφs _).mdifferentiableAt (by simp))
        ((hA.isLocalDiffeomorph ζ p).contMDiffAt.mdifferentiableAt (by simp)) _).symm.trans ?_
      rw [show φ ∘ sheetCoordinates n ζ = Ψ ζ from funext (hφ ζ)]
      refine (map_sum (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (Ψ ζ) p) _ _).trans (Eq.trans ?_
        (sum_smul_sum_smul _ _ _ _))
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ (hγ1 ζ p j))
    have h2 := h1 (ζ₀ x) (p₀ x)
    rwa [h₀, ← hT] at h2
  exact ⟨φ, T, hT'.isPart hφi hφs hφG, hT', fun _ => ⟨rfl, rfl⟩, hφ⟩

/-- **Tori in a piece** have a neighbourhood which is a part. -/
theorem IsTorusSystem.exists_isPart {Y : Piece (Fin 2 → ℤˣ) pairTwist} {n : Fin 2 → ℤ}
    {Ψ : rootsOfUnity k ℂ → (Fin 2 → ℝ) × ℂ → Y} (h : IsTorusSystem n Ψ) {J : Y → ℍ[ℝ]}
    (hJ : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ J) (hJ1 : ∀ x, J x * J x = -1)
    (hJG : ∀ (g : Fin 2 → ℤˣ) x, J (g • x) = J x)
    (hJΨ : ∀ j s s' z, s 1 = s' 1 → J (Ψ j (s, z)) = J (Ψ j (s', z))) :
    ∃ φ : (torusHalf (.whole k) n).toPiece → Y, Piece.IsPart φ ∧
      Piece.CarriesField φ (fun _ => unitI) J ∧
      ∀ ζ p, φ (sheetCoordinates n ζ p) = Ψ ζ p := by
  obtain ⟨φ, T, hφ, hT, hT1, hφΨ⟩ := h.exists_isTurn
  have hA := isTorusAtlas_sheetCoordinates (k := k) n
  choose w hw hw1 hwJ hwp using fun ζ => exists_conj_unitI
    (q := fun p : ℝ × ℂ => J (Ψ ζ (fun _ => p.1, p.2)))
    ((hJ.comp (h.contMDiff ζ)).contDiff.comp (by fun_prop)) fun p => hJ1 _
  have hwp' (ζ) (i : Fin 2) (p : (Fin 2 → ℝ) × ℂ) :
      w ζ (p.1 1 + (Pi.single i 1 : Fin 2 → ℝ) 1, p.2) = w ζ (p.1 1, p.2) := by
    refine hwp ζ _ _ (fun b => ?_) _
    have h1 := (congrArg J (h.smul_eq (fun l => if l = i then -1 else 1) ζ p.1 b)).symm.trans
      (hJG _ _)
    refine (hJΨ ζ _ _ b ?_).trans (h1.trans (hJΨ ζ _ _ b rfl))
    fin_cases i <;> simp
  obtain ⟨f, hf, hf1, hf2⟩ := hA.exists_eq_apply (F := fun ζ p => w ζ (p.2.1 1, p.2.2))
    (fun ζ => (hw ζ).comp (by fun_prop)) fun ζ t i p => by simpa using hwp' ζ i p
  have hf3 (x) : ‖f (0, x)‖ = 1 := by
    obtain ⟨ζ, p, rfl⟩ := hA.exists_eq x
    rw [hf1, hw1]
  have hf4 : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f (0, x) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨H, hH⟩ := hA.exists_isUnitHomotopy hf4 hf3 fun g x => hf2 g 0 x
  -- the frame of the product is turned to the complex structure
  let S : SpinTurn (torusHalf (.whole k) n).toPiece :=
    { left := fun x => f (0, x)
      right := fun _ => 1
      path := fun p => T.path p * (pairTurn (H p) 1)ᵀ
      contMDiff_left := hf4
      contMDiff_right := contMDiff_const
      contMDiff_path := fun i j p => contMDiffAt_mul_apply (fun i j => T.contMDiff_path i j p)
        (fun i j => contMDiffAt_pairTurn (hH.contMDiff p) contMDiffAt_const j i) i j
      norm_left := hf3
      norm_right := fun _ => norm_one
      det_ne_zero := fun p => by
        rw [Matrix.det_mul, Matrix.det_transpose, det_pairTurn, hH.norm_eq, norm_one]
        simpa using T.det_ne_zero p
      left_smul := fun g x => hf2 g 0 x
      right_smul := fun _ _ => rfl
      path_smul := fun g t x => by rw [hH.smul_eq, T.path_smul]
      path_zero := fun x => by
        rw [hH.apply_zero, pairTurn_one, Matrix.transpose_one, mul_one, T.path_zero] }
  have hS (x) : S.matrix x = T.matrix x := by
    show T.path (1, x) * (pairTurn (H (1, x)) 1)ᵀ * pairTurn (f (0, x)) 1 = T.matrix x
    rw [hH.apply_one, mul_assoc, transpose_pairTurn, pairTurn_star_mul (hf3 x) norm_one,
      SpinTurn.matrix, (hT1 x).1, (hT1 x).2, pairTurn_one]
  refine ⟨φ, hφ, ⟨S, fun i x => by rw [hS]; exact hT i x, fun x => ?_⟩, hφΨ⟩
  obtain ⟨ζ, p, rfl⟩ := hA.exists_eq x
  show J (φ _) = star (f (0, _)) * unitI * f (0, _)
  rw [hf1, ← hwJ, hφΨ]
  exact hJΨ _ _ _ _ rfl

end FurtherProofs.PropertyP
