/-
The tori over the core of a band in a piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugTube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Turns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# The tori over the core of a band, in a piece

The neighbourhoods of the tori over the core of a band in a cyclic covering of a neck become a torus
system in every piece which has the neck as a part: the frame of the piece turns equally often along
all the tori.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_isTorusSystem`
-/

open scoped Manifold ContDiff
open Set Function Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)

namespace BandedSurface

variable {B : BandedSurface} {k : ℕ} [NeZero k] {T : B.neck.Tube}

/-- The basis of the coordinates in the frame of the covering. -/
theorem IsTubeMap.mfderiv_sheetCoordinates {n : Fin 2 → ℤ}
    {τ : (torusHalf (.whole k) n).toPiece → B.piece isPlaneFun_one k} (hτ : IsTubeMap T τ)
    (ζ : rootsOfUnity k ℂ) (p : (Fin 2 → ℝ) × ℂ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (fun p => τ (sheetCoordinates n ζ p)) p (torusBasis i) =
      ∑ j, T.matrix p i j • (B.piece isPlaneFun_one k).frame j (τ (sheetCoordinates n ζ p)) := by
  refine mfderiv_eq_sum_of_comp (isLocalDiffeomorph_proj_base _) (fun j => mfderiv_proj_base _ j)
    (((hτ.isPart.contMDiff _).comp p ((isTorusAtlas_sheetCoordinates n).isLocalDiffeomorph ζ
      p).contMDiffAt).mdifferentiableAt (by simp)) (G := T.point)
    (.of_forall fun p => hτ.proj_base _) ?_
  exact (T.mfderiv_point p i).trans (congrArg (fun w => ∑ j, T.matrix p i j •
    (stableFrame planeFrame B.normal B.tangent j w : ℂ × EuclideanSpace ℝ (Fin 2)))
      (hτ.proj_base (sheetPoint ζ p.2, WithLp.toLp 2 p.1)).symm)

/-- **The tori over the core of the band** in a piece: their frames turn equally often. -/
theorem exists_isTorusSystem (hT : T.band = B.band) (hT0 : T.slope = 0)
    {Y : Piece (Fin 2 → ℤˣ) pairTwist} {G : B.piece isPlaneFun_one k → Y} (hG : Piece.IsPart G) :
    ∃ n : Fin 2 → ℤ, ∀ τ : (torusHalf (.whole k) n).toPiece → B.piece isPlaneFun_one k,
      IsTubeMap T τ → IsTorusSystem n fun (ζ : rootsOfUnity k ℂ) p =>
        G (τ (sheetCoordinates n ζ p)) := by
  obtain ⟨A, hA, hA0, hAg, hA1⟩ := hG.exists_matrixFun
  obtain ⟨ε, γ, hγ, hγ0, hγ1, hγ2, hγ3⟩ := exists_planeTurn_path T.contDiff_matrix T.det_matrix_pos
    T.periodic_matrix
  -- the frame over the product of the plane and the surface
  obtain ⟨h, hh, -, hhs⟩ := exists_descend (M := RootSpace k (B.hole isPlaneFun_one))
    (Φ := B.base isPlaneFun_one k) (S := univ) (J := 𝓡 4) (I := 𝓘(ℝ, ℂ).prod (𝓡 2))
    (K := 𝓘(ℝ, Fin 4 → Fin 4 → ℝ)) (Q := Fin 4 → Fin 4 → ℝ) (F := A) isOpen_univ
    (fun x _ => IsLabelling.isLocalDiffeomorph_base x)
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j).contMDiffOn
    (fun x _ y _ hxy => by
      obtain ⟨g, rfl⟩ := IsLabelling.base_eq_iff.1 hxy
      exact (hAg g x).symm) 0
  let c (p : ℝ × RootSpace k (bandFun B.isAnnularBand)) : RootSpace k (B.hole isPlaneFun_one) :=
    .mk (Complex.exp (2 * Real.pi * ((T.sign : ℤ) * p.1) * Complex.I), p.2.proj) p.2.root
      p.2.root_ne_zero ((B.hole_one_apply _).trans p.2.root_pow.symm)
  have hc2 : Continuous fun p : ℝ × RootSpace k (bandFun B.isAnnularBand) => p.2.root :=
    RootSpace.continuous_root.comp continuous_snd
  have hc : Continuous c := RootSpace.continuous_iff.2 ⟨Continuous.prodMk (by fun_prop)
    (RootSpace.continuous_proj.comp continuous_snd), hc2⟩
  have hc1 (p) : ∃ x, B.base isPlaneFun_one k x = c p := by
    refine (IsLabelling.range_base (hA := B.isLabelling isPlaneFun_one k)
      (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn isPlaneFun_one k)).superset ?_
    have h1 : ‖(c p).proj.1‖ = 1 := by
      rw [show (c p).proj.1 = Complex.exp ((2 * Real.pi * ((T.sign : ℤ) * p.1) : ℝ) * Complex.I) by
        push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
    show Real.exp (-1) < ‖(c p).proj.1‖ ∧ ‖(c p).proj.1‖ < Real.exp 1
    rw [h1]
    exact ⟨Real.exp_lt_one_iff.2 (by norm_num), Real.one_lt_exp_iff.2 one_pos⟩
  have hM : Continuous fun p => (h (c p) : Matrix (Fin 4) (Fin 4) ℝ) :=
    continuous_iff_continuousAt.2 fun p => by
      obtain ⟨x, hx⟩ := hc1 p
      exact ContinuousAt.comp (f := c) (hx ▸ (hhs x trivial).continuousAt) hc.continuousAt
  obtain ⟨m, hm⟩ := B.exists_turns hM (fun p => by
    obtain ⟨x, hx⟩ := hc1 p
    rw [← hx, hh x trivial]
    exact hA0 x) fun q t => by
      refine congrArg h (RootSpace.ext (Prod.ext (Complex.exp_eq_exp_iff_exists_int.2
        ⟨(T.sign : ℤ), ?_⟩) rfl) rfl)
      push_cast
      ring
  refine ⟨fun i => (ε i).val + m i, fun τ hτ => ⟨fun ζ => ?_, fun ζ => ?_, fun g ζ s z => ?_,
    fun ζ ζ' p p' => (hG.injective.comp hτ.isPart.injective).eq_iff.trans
      (sheetCoordinates_eq_iff _ ζ ζ' p p')⟩⟩
  · exact (hG.contMDiff.comp hτ.isPart.contMDiff).comp
      ((isTorusAtlas_sheetCoordinates _).isLocalDiffeomorph ζ).contMDiff
  · have hsheet := ((isTorusAtlas_sheetCoordinates
      (fun i => ((ε i).val + m i : ℤ))).isLocalDiffeomorph ζ).contMDiff
    let N (p : (Fin 2 → ℝ) × ℂ) := A (τ (sheetCoordinates _ ζ p))
    have hN : ∀ i, Periodic N (Pi.single i 1, 0) := fun i p => by
      let g : Fin 2 → ℤˣ := fun l => if l = i then -1 else 1
      have h1 : p + (Pi.single i 1, 0) = (fun l => p.1 l + if g l = 1 then 0 else 1, p.2) := by
        refine Prod.ext (funext fun l => ?_) (add_zero _)
        by_cases h : l = i
        · subst h
          simp [g]
        · simp [g, h]
      show A (τ (sheetCoordinates _ ζ (p + (Pi.single i 1, 0)))) = A (τ (sheetCoordinates _ ζ p))
      rw [h1, ← smul_sheetCoordinates, hτ.isPart.map_smul, hAg]
    obtain ⟨δ, hδ, hδ0, hδ1, hδ2, hδ3⟩ := hm (fun t => .mk (B.band (t, 0))
      (((ζ : ℂˣ) : ℂ) * phaseRoot k 0) (mul_ne_zero (Units.ne_zero _) (phaseRoot_ne_zero k 0))
      ((congrArg ((↑) : Circle → ℂ) (B.isAnnularBand.dualMap_apply (t, 0))).trans (by
        rw [mul_pow, phaseRoot_pow, (mem_rootsOfUnity' k _).1 ζ.2, one_mul]))) N
      (RootSpace.continuous_iff.2 ⟨B.isAnnularBand.contMDiff.continuous.comp (by fun_prop),
        continuous_const⟩) (fun _ => rfl)
      (fun i j => ((hA i j).comp (hτ.isPart.contMDiff.comp hsheet)).contDiff) (fun p => hA0 _) hN
      (fun s => by
        refine (hh _ trivial).symm.trans (congrArg h (RootSpace.ext ?_ (hτ.root_base _)))
        refine (hτ.proj_base _).trans (Prod.ext ?_ (congrFun hT _))
        have h1 : logRadius 0 = 0 := by
          rw [logRadius, tubeTime_eq_self (by norm_num), zero_div, add_zero, Real.log_one, zero_div]
        show Complex.exp ⟨logRadius 0, 2 * Real.pi * ((T.sign : ℤ) * s 0 + T.slope * s 1)⟩ =
          Complex.exp (2 * Real.pi * ((T.sign : ℤ) * s 0) * Complex.I)
        rw [h1, hT0, Complex.mk_eq_add_mul_I]
        congr 1
        push_cast
        ring)
    refine ⟨fun p => γ p * δ p, fun i l => ?_, fun p => ?_, fun p => ?_, fun t i p => ?_,
      fun p i => ?_⟩
    · simp only [Matrix.mul_apply]
      exact ContDiff.sum fun j _ => (hγ i j).mul (hδ j l)
    · rw [Matrix.det_mul]
      exact (mul_pos (hγ0 p) (hδ0 p)).ne'
    · refine (congrArg₂ (· * ·) (hγ1 p) (hδ1 p)).trans ?_
      rw [planeTurn_mul, torusAngle, ← mul_add, ← Finset.sum_add_distrib]
      simp only [← add_mul]
      push_cast
      rfl
    · exact congrArg₂ (· * ·) (hγ3 t i p) (hδ3 t i p)
    · show _ = ∑ l, (γ (1, p) * δ (1, p)) i l • Y.frame l (G (τ (sheetCoordinates _ ζ p)))
      rw [hγ2, hδ2]
      refine (mfderiv_comp_apply p ((hG.contMDiff _).mdifferentiableAt (by simp))
        ((hτ.isPart.contMDiff.comp hsheet p).mdifferentiableAt (by simp)) _).trans ?_
      refine (congrArg _ (hτ.mfderiv_sheetCoordinates ζ p i)).trans
        ((map_sum (mfderiv (𝓡 4) (𝓡 4) G _) _ _).trans (Eq.trans ?_ (sum_smul_sum_smul _ _ _ _)))
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ (hA1 _ j))
  · rw [← hG.map_smul, ← hτ.isPart.map_smul, smul_sheetCoordinates]

end BandedSurface

end FurtherProofs.PropertyP
