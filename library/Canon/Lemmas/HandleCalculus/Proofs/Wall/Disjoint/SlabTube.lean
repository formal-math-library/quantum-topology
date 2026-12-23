/-
A circle tube in a collar over a tube of the level.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Straighten
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.TangentBundleLift

/-!
# Circle tubes in a slab

A periodic tube of a curve in a level and the height of a collar together make a circle tube in
the four-manifold.  Its frames along the core are a fixed linear change of positive determinant of
the frames made of the velocity, the two normal vectors in the level and the vector across it, so
the tube is positive when those are, and the two closed curves of frames have one class.

## Main results

* `HandleCalculus.Wall.preservesAt_of_isPositiveTangentFrame`: one frame decides orientation.
* `HandleCalculus.Wall.exists_slabTube`: the tube with its frames.
-/

open Set Function Filter Topology Metric Module Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Wall

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **One frame decides orientation**: a map with bijective differential which carries one
positive frame to a positive frame preserves orientation there. -/
theorem preservesAt_of_isPositiveTangentFrame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o' : Manifold.Orientation J N} {g : M → N} {x : M} {e : Fin 4 → TangentBundle I M}
    (hx : (e 0).proj = x) (hb : Bijective (mfderiv I J g x))
    (he : IsPositiveTangentFrame o.toOther e)
    (he' : IsPositiveTangentFrame o'.toOther fun i => tangentMap I J g (e i)) :
    o.PreservesAt o' g x := by
  obtain ⟨x', hn, hx', hp⟩ := he
  obtain rfl : x' = x := (hx' 0).symm.trans hx
  obtain ⟨y, hn', hy, hp'⟩ := he'
  obtain rfl : y = g x' := (hy 0).symm.trans (congrArg g (hx' 0))
  have : FiniteDimensional ℝ (TangentSpace I x') := ‹FiniteDimensional ℝ E›
  refine (o.preservesAt_iff_other o' g x').2
    ((Canon.preservesOrientation_or_neg hb _ _).resolve_right fun hneg => ?_)
  obtain ⟨hd, hiff⟩ := hneg
  refine hp'.not_neg ?_
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).1 ((hiff _).1 hp)
  show mfderiv I J g x' (e _).2 = mfderiv I J g (e _).proj (e _).2
  rw [hx']
  rfl

/-- A vector at a point of the core of the model, by its normal part and its speed. -/
private def coreVec (x : (R3 × ℝ) × Circle) : TangentBundle ((𝓡 3).prod (𝓡 1)) CircleModel :=
  ⟨((0 : R3), x.2), (x.1.1, x.1.2 • Surface.circleTangent x.2)⟩

/-- It depends continuously on the coefficients and the point. -/
private theorem continuous_coreVec : Continuous coreVec := by
  have hp : Continuous (equivTangentBundleProd (𝓡 3) R3 (𝓡 1) Circle).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h1 : Continuous fun x : (R3 × ℝ) × Circle =>
      (⟨(0 : R3), x.1.1⟩ : TangentBundle (𝓡 3) R3) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (continuous_const.prodMk (continuous_fst.comp continuous_fst))
  have h2 : Continuous fun x : (R3 × ℝ) × Circle =>
      (⟨x.2, x.1.2 • Surface.circleTangent x.2⟩ : TangentBundle (𝓡 1) Circle) :=
    continuous_iff_continuousAt.2 fun x => by
      have hτ : Continuous fun x : (R3 × ℝ) × Circle =>
          (⟨x.2, Surface.circleTangent x.2⟩ : TangentBundle (𝓡 1) Circle) :=
        Surface.continuous_circleTangent.comp continuous_snd
      have h := Manifold.continuousWithinAt_smul_add_smul (I := 𝓡 1) (M := Circle) (s := univ)
        (p := fun x : (R3 × ℝ) × Circle => x.2) (a := fun x => x.1.2) (b := fun _ => (0 : ℝ))
        (x₀ := x) hτ.continuousWithinAt hτ.continuousWithinAt
        (continuous_snd.comp continuous_fst).continuousWithinAt continuous_const.continuousWithinAt
      simp only [zero_smul, add_zero] at h
      exact (continuousWithinAt_univ _ _).1 h
  exact (hp.comp (h1.prodMk h2)).congr fun x => rfl

/-- The dimension of the model, as an index change. -/
private abbrev cast4 (i : Fin 4) : Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1))) :=
  Fin.cast finrank_circleModel.symm i

/-- The coefficients of a column of a matrix. -/
private def column (A : Matrix (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1))))
    (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1)))) ℝ)
    (i : Fin 4) : R3 × ℝ :=
  (A (cast4 0) (cast4 i) • EuclideanSpace.single 0 1 +
    A (cast4 1) (cast4 i) • EuclideanSpace.single 1 1 +
    A (cast4 2) (cast4 i) • EuclideanSpace.single 2 1, A (cast4 3) (cast4 i))

/-- The model frames changed by a matrix. -/
private theorem otherHomeomorph_frameOfMatrix_coreFrame (θ : Circle)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1)))))) (i : Fin 4) :
    (Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
      (Manifold.OrientedFrameBundle.frameOfMatrix (coreFrame θ) A)).1 i =
        coreVec (column A.1 i, θ) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show ∑ j, A.1 j (cast4 i) • (coreBasis θ j : R3 × EuclideanSpace ℝ (Fin 1)) = _
  rw [← (finCongr finrank_circleModel.symm).sum_comp, Fin.sum_univ_four]
  simp only [finCongr_apply, coreBasis_cast]
  have h : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (a b c d : ℝ),
      a • ((EuclideanSpace.single 0 1, 0) : R3 × EuclideanSpace ℝ (Fin 1)) +
        b • (EuclideanSpace.single 1 1, 0) + c • (EuclideanSpace.single 2 1, 0) + d • (0, τ) =
      (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
        c • EuclideanSpace.single 2 1, d • τ) := by simp
  exact h _ _ _ _ _

/-- The matrix which takes the frames of the slab tube to the given ones. -/
private def slabMatrix (ρ η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, ρ⁻¹, 0, 0; 0, 0, η * ρ⁻¹, 0; 0, 0, 0, -(η * ρ⁻¹); 2 * π, 0, 0, 0]

/-- Its determinant is positive. -/
private theorem det_slabMatrix_pos {ρ η : ℝ} (hρ : 0 < ρ) (hη : η = 1 ∨ η = -1) :
    0 < (slabMatrix ρ η).det := by
  have h : (slabMatrix ρ η).det = 2 * π * ρ⁻¹ * (η * ρ⁻¹) * (η * ρ⁻¹) := by
    simp [slabMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [h]
  rcases hη with rfl | rfl <;> ring_nf <;> positivity

/-- The linear change from space and angle to height and the cylinder. -/
private def slabLinear {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (R3 × ℝ) ≃ₘ^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × (ℝ × ℂ)) where
  toFun p := (η * p.1 2, p.2 / (2 * π), (p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)
  invFun q := (!₂[q.2.2.re, q.2.2.im, η * q.1], 2 * π * q.2.1)
  left_inv p := by
    refine Prod.ext (PiLp.ext fun i => ?_) (by field_simp)
    rcases hη with rfl | rfl <;> fin_cases i <;> simp
  right_inv q := by
    refine Prod.ext ?_ (Prod.ext (by field_simp) ?_)
    · rcases hη with rfl | rfl <;> simp
    · refine Complex.ext ?_ ?_ <;> simp
  contMDiff_toFun := by
    refine (((contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff).comp
        contMDiff_fst).prodMk (((contDiff_id.div_const (2 * π)).contMDiff.comp
          contMDiff_snd).prodMk_space ?_)
    exact (((Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul
        contDiff_const)).contMDiff).comp contMDiff_fst
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) =>
        ((!₂[q.2.2.re, q.2.2.im, η * q.1] : R3), 2 * π * q.2.1) := by
      refine ((contDiff_piLp 2).2 fun i => ?_).prodMk
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
      fin_cases i
      · exact Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
      · exact Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
      · exact contDiff_const.mul contDiff_fst
    have h' := h.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℂ))))
    exact ((contDiff_fst.contMDiff).comp h').prodMk ((contDiff_snd.contMDiff).comp h')

variable {W : ClosedFour} {N : BordismB.ClosedOrientedManifold 3}

/-- The point of the collar over a vector in space and an angle. -/
private def slabLift (b : ℝ × N.carrier → W.carrier) (σ : ℝ × ℂ → N.carrier) (ρ η : ℝ)
    (p : R3 × ℝ) : W.carrier :=
  b (η * squash ρ p.1 2,
    σ (p.2 / (2 * π), (squash ρ p.1 0 : ℂ) + (squash ρ p.1 1 : ℂ) * Complex.I))

/-- Closed solid tubes of a periodic map form a compact set. -/
theorem isCompact_closedTube {X : Type} [TopologicalSpace X] {σ : ℝ × ℂ → X} (hσ : Continuous σ)
    (hper : ∀ t z, σ (t + 1, z) = σ (t, z)) (ρ : ℝ) :
    IsCompact (σ '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ)) ∧
      ∀ t z, ‖z‖ ≤ ρ → σ (t, z) ∈ σ '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ρ) := by
  refine ⟨(isCompact_Icc.prod (isCompact_closedBall _ _)).image hσ, fun t z hz => ?_⟩
  obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀ (f := fun t => σ (t, z)) (fun t => hper t z)
    one_pos t
  exact ⟨(u, z), ⟨Ico_subset_Icc_self hu, mem_closedBall_zero_iff.2 hz⟩, e.symm⟩

/-- The two parts of a vector are not longer than it. -/
theorem norm_coords_le (w : R3) :
    ‖((w 0 : ℝ) : ℂ) + ((w 1 : ℝ) : ℂ) * Complex.I‖ ≤ ‖w‖ ∧ |w 2| ≤ ‖w‖ := by
  refine ⟨?_, by simpa using PiLp.norm_apply_le w 2⟩
  rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact Real.sqrt_le_sqrt (by simp [sq_abs]; positivity)

/-- The height of a point of the slab is small. -/
private theorem abs_height_lt {ρ δ η : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hη : η = 1 ∨ η = -1)
    (a : R3) : |η * squash ρ a 2| < δ := by
  rw [abs_mul, show |η| = 1 by rcases hη with rfl | rfl <;> simp, one_mul]
  exact (norm_coords_le _).2.trans_lt ((norm_squash_lt hρ a).trans_le hρδ)

/-- The lift is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_slabLift {b : ℝ × N.carrier → W.carrier}
    {σ : ℝ × ℂ → N.carrier} {X : Set N.carrier} {δ ρ η : ℝ}
    (hb : ∀ p : ℝ × N.carrier, |p.1| < δ → p.2 ∈ X →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p)
    (hσ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ)
    (hσX : ∀ t z, ‖z‖ < ρ → σ (t, z) ∈ X) (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
    (hη : η = 1 ∨ η = -1) :
    IsLocalDiffeomorph 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) ∞ (slabLift b σ ρ η) := fun p => by
  have h1 : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (squash ρ) id : R3 × ℝ → R3 × ℝ) p :=
    (isLocalDiffeomorph_squash (E := R3) hρ p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  have h2 := IsLocalDiffeomorphAt.comp (g := slabLinear hη) _ _ h1
    ((slabLinear hη).isLocalDiffeomorph _)
  have h3 := IsLocalDiffeomorphAt.comp (g := Prod.map (id : ℝ → ℝ) σ) _ _ h2
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (hσ _))
  have h4 := IsLocalDiffeomorphAt.comp (g := b) _ _ h3 (hb _ (abs_height_lt hρ hρδ hη p.1)
    (hσX _ _ ((norm_coords_le _).1.trans_lt (norm_squash_lt hρ p.1))))
  have h5 : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (slabLift b σ ρ η) p := h4
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h5
  exact h5

/-- The differential of the lift along the core. -/
private theorem tangentMap_slabLift {b : ℝ × N.carrier → W.carrier}
    {σ : ℝ × ℂ → N.carrier} {ρ η : ℝ}
    (hb : ∀ t, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b (0, σ (t, 0)))
    (hσ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ) (s : ℝ) (v : R3) (x : ℝ) :
    tangentMap 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) (slabLift b σ ρ η) ⟨((0 : R3), s), (v, x)⟩ =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b ⟨((0 : ℝ), σ (s / (2 * π), 0)),
        (η * (ρ * v 2), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (s / (2 * π), 0)
          (x / (2 * π), ((ρ * v 0 : ℝ) : ℂ) + ((ρ * v 1 : ℝ) : ℂ) * Complex.I))⟩ := by
  let p : R3 × ℝ := ((0 : R3), s)
  let Z : R3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  let Q : R3 × ℝ →L[ℝ] R3 :=
    (ρ • ContinuousLinearMap.id ℝ R3).comp (ContinuousLinearMap.fst ℝ R3 ℝ)
  have hsq : HasFDerivAt (fun q : R3 × ℝ => squash ρ q.1) Q p :=
    (hasFDerivAt_squash_zero (E := R3) ρ).comp p (f := Prod.fst) hasFDerivAt_fst
  have hh : HasMFDerivAt 𝓘(ℝ, R3 × ℝ) 𝓘(ℝ, ℝ) (fun q : R3 × ℝ => η * squash ρ q.1 2) p
      (η • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp Q) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp p hsq).const_mul η).hasMFDerivAt
  have hz : HasFDerivAt (fun q : R3 × ℝ => (squash ρ q.1 0 : ℂ) + (squash ρ q.1 1 : ℂ) * Complex.I)
      (Z.comp Q) p := by
    refine (Z.hasFDerivAt.comp p hsq).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp [Z, mul_comm]
  have hin : HasMFDerivAt 𝓘(ℝ, R3 × ℝ) 𝓘(ℝ, ℝ × ℂ)
      (fun q : R3 × ℝ =>
        (q.2 / (2 * π), (squash ρ q.1 0 : ℂ) + (squash ρ q.1 1 : ℂ) * Complex.I)) p
      ((((2 * π)⁻¹) • ContinuousLinearMap.snd ℝ R3 ℝ).prod (Z.comp Q)) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    refine ((((2 * π)⁻¹) • ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.prodMk
      hz).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp [div_eq_inv_mul]
  have hσ' : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ
      ((fun q : R3 × ℝ =>
        (q.2 / (2 * π), (squash ρ q.1 0 : ℂ) + (squash ρ q.1 1 : ℂ) * Complex.I)) p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (s / (2 * π), 0)) := by
    rw [show ((fun q : R3 × ℝ =>
        (q.2 / (2 * π), (squash ρ q.1 0 : ℂ) + (squash ρ q.1 1 : ℂ) * Complex.I)) p) =
          (s / (2 * π), 0) by simp [p, squash_zero]]
    exact (hσ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hin' := hh.prodMk (HasMFDerivAt.comp p hσ' hin)
  have hb0 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b (η * squash ρ p.1 2,
      σ (p.2 / (2 * π), (squash ρ p.1 0 : ℂ) + (squash ρ p.1 1 : ℂ) * Complex.I)) :=
    by simpa [p, squash_zero] using hb (s / (2 * π))
  let F : R3 × ℝ → ℝ × N.carrier := fun q => (η * squash ρ q.1 2,
    σ (q.2 / (2 * π), (squash ρ q.1 0 : ℂ) + (squash ρ q.1 1 : ℂ) * Complex.I))
  let w : TangentBundle 𝓘(ℝ, R3 × ℝ) (R3 × ℝ) := ⟨p, (v, x)⟩
  have key : tangentMap 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) (b ∘ F) w =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
        (tangentMap 𝓘(ℝ, R3 × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F w) :=
    tangentMap_comp_at w hb0 hin'.mdifferentiableAt
  refine key.trans (congrArg (tangentMap _ _ b) ?_)
  refine Bundle.TotalSpace.ext (by simp [F, w, p, tangentMap, squash_zero]) (heq_of_eq ?_)
  refine (DFunLike.congr_fun hin'.mfderiv (v, x)).trans ?_
  show (η * (ρ • v) 2, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (s / (2 * π), 0)
    ((2 * π)⁻¹ • x, Z (ρ • v))) = _
  simp [Z, div_eq_inv_mul, mul_comm Complex.I, mul_assoc]
  rfl

/-- The differential of the covering of the model along the core. -/
private theorem tangentMap_coverModel (s : ℝ) (v : R3) (x : ℝ) :
    tangentMap 𝓘(ℝ, R3 × ℝ) ((𝓡 3).prod (𝓡 1)) coverModel ⟨((0 : R3), s), (v, x)⟩ =
      coreVec ((v, x), Circle.exp s) := by
  refine Bundle.TotalSpace.ext (by simp [tangentMap, coverModel, coreVec]) (heq_of_eq ?_)
  have he : HasMFDerivAt 𝓘(ℝ, R3 × ℝ) (𝓡 1) (fun q : R3 × ℝ => Circle.exp q.2)
      ((0 : R3), s) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s).comp
        (ContinuousLinearMap.snd ℝ R3 ℝ)) :=
    HasMFDerivAt.comp (g := Circle.exp) ((0 : R3), s)
      ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
      (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt
  refine (DFunLike.congr_fun (((hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt
    (f := (Prod.fst : R3 × ℝ → R3))).prodMk he).mfderiv (v, x)).trans ?_
  refine Prod.ext rfl ?_
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
  exact ((congrArg D (show x = x • (1 : ℝ) from (mul_one x).symm)).trans (D.map_smul x 1)).trans
    (congrArg (x • ·) ((Surface.circleTangent_exp s).trans (one_smul _ _)).symm)

/-- The frames along the core of the model come from the coordinate vectors. -/
theorem coreLoop_exp (s : ℝ) (i : Fin 4) : (coreLoop (Circle.exp s)).1.1 i =
    tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ((𝓡 3).prod (𝓡 1)) coverModel ⟨(0, s),
      ![(EuclideanSpace.single 0 1, 0), (EuclideanSpace.single 1 1, 0),
        (EuclideanSpace.single 2 1, 0), (0, 1)] i⟩ := by
  have h : ∀ u : R3 × ℝ, tangentMap 𝓘(ℝ, R3 × ℝ) ((𝓡 3).prod (𝓡 1)) coverModel ⟨(0, s), u⟩ =
    coreVec (u, Circle.exp s) := fun u => tangentMap_coverModel s u.1 u.2
  refine .trans ?_ (h _).symm
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ((coreBasis_cast _ i).trans ?_))
  fin_cases i <;> simp [coreVec] <;> rfl

/-- **The circle tube over a solid tube of the level**, with the class of its frames in any set
holding its core.  The collar is one of a part of the level that contains the solid tube. -/
theorem exists_slabTube {b : ℝ × N.carrier → W.carrier} {X : Set N.carrier} {δ ρ : ℝ}
    (hb : ∀ p : ℝ × N.carrier, |p.1| < δ → p.2 ∈ X →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p)
    (hbi : InjOn b {p | |p.1| < δ ∧ p.2 ∈ X}) {σ : ℝ × ℂ → N.carrier}
    (hσ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ) (hσX : ∀ t z, ‖z‖ < ρ → σ (t, z) ∈ X)
    (hper : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hinj : ∀ p q, σ p = σ q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) {η : ℝ} (hη : η = 1 ∨ η = -1)
    {S : Set W.carrier} (L : C(Circle, ↥(framesOn W.orientation S)))
    (hL : ∀ t : ℝ,
      (L (Circle.exp (2 * π * t))).1.1 0 = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4)
        (fun p : ℝ × ℂ => b (0, σ p)) ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
      (L (Circle.exp (2 * π * t))).1.1 1 = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4)
        (fun p : ℝ × ℂ => b (0, σ p)) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ ∧
      (L (Circle.exp (2 * π * t))).1.1 2 = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4)
        (fun p : ℝ × ℂ => b (0, σ p)) ⟨(t, 0), ((0 : ℝ), η • Complex.I)⟩ ∧
      (L (Circle.exp (2 * π * t))).1.1 3 = tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4)
        (fun s : ℝ => b (s, σ (t, 0))) ⟨(0 : ℝ), (-1 : ℝ)⟩) :
    ∃ (U : CircleModel → W.carrier) (hU : IsCircleTube W U) (hUS : ∀ θ, U (0, θ) ∈ S),
      (∀ (a : R3) (t : ℝ), U (a, Circle.exp (2 * π * t)) =
        b (η * squash ρ a 2, σ (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I))) ∧
      closedCurveClass (hU.frameLoop hUS) = closedCurveClass L := by
  let U : CircleModel → W.carrier := fun p => slabLift b σ ρ η (p.1, Complex.arg (p.2 : ℂ))
  have hUP : ∀ p, U (coverModel p) = slabLift b σ ρ η p := fun p => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp p.2))
    simp only [U, coverModel, slabLift]
    rw [hk, show (p.2 + k * (2 * π)) / (2 * π) = p.2 / (2 * π) + k by field_simp]
    refine congrArg b (Prod.ext rfl ?_)
    have h : Periodic (fun t => σ (t, (squash ρ p.1 0 : ℂ) + (squash ρ p.1 1 : ℂ) * Complex.I)) 1 :=
      fun t => hper t _
    simpa using h.int_mul k (p.2 / (2 * π))
  have hsurj : Surjective coverModel := fun ⟨a, θ⟩ => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    exact ⟨(a, s), rfl⟩
  have hloc : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ U := fun q => by
    obtain ⟨p, rfl⟩ := hsurj q
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_coverModel p)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_slabLift hb hσ hσX hρ hρδ hη p)
        (Eventually.of_forall fun q => (hUP q).symm))
  have hX : ∀ t (a : R3), σ (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I) ∈ X :=
    fun t a => hσX t _ ((norm_coords_le _).1.trans_lt (norm_squash_lt hρ a))
  have hinjU : Injective U := fun q q' hqq => by
    obtain ⟨⟨a, t⟩, rfl⟩ := hsurj q
    obtain ⟨⟨a', t'⟩, rfl⟩ := hsurj q'
    rw [hUP, hUP] at hqq
    obtain ⟨h2, h3⟩ := Prod.mk.inj
      (hbi ⟨abs_height_lt hρ hρδ hη a, hX _ a⟩ ⟨abs_height_lt hρ hρδ hη a', hX _ a'⟩ hqq)
    obtain ⟨hz, k, hk⟩ := hinj _ _ h3
    have ha : a = a' := injective_squash hρ (PiLp.ext fun i => by
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im] at hre him
      fin_cases i
      · simpa using hre
      · simpa using him
      · rcases hη with rfl | rfl <;> simpa using h2)
    refine Prod.ext ha (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
    have hk' : t' / (2 * π) = t / (2 * π) + k := hk
    show t = t' + ((-k : ℤ) : ℝ) * (2 * π)
    field_simp at hk'
    push_cast
    linarith
  have hb0 : ∀ t, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b (0, σ (t, 0)) := fun t =>
    (hb _ (by simpa using hρ.trans_le hρδ) (hσX t 0 (by simpa))).mdifferentiableAt (by simp)
  -- the differential along the core
  have hdU : ∀ (c : R3 × ℝ) (s : ℝ), tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U
      (coreVec (c, Circle.exp s)) =
        tangentMap 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) (slabLift b σ ρ η) ⟨((0 : R3), s), (c.1, c.2)⟩ :=
    fun c s => by
    rw [← tangentMap_coverModel]
    refine (tangentMap_comp_at (⟨((0 : R3), s), (c.1, c.2)⟩ : TangentBundle 𝓘(ℝ, R3 × ℝ) (R3 × ℝ))
      (hloc.contMDiff.mdifferentiableAt (by simp))
      (isLocalDiffeomorph_coverModel.contMDiff.mdifferentiableAt (by simp))).symm.trans ?_
    rw [show U ∘ coverModel = slabLift b σ ρ η from funext hUP]
  have hσ0 : ∀ (t : ℝ) (w : ℝ × ℂ), tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4)
      (fun p : ℝ × ℂ => b (0, σ p)) ⟨(t, 0), w⟩ =
        tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
          ⟨((0 : ℝ), σ (t, 0)), ((0 : ℝ), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (t, 0) w)⟩ := fun t w => by
    have hd := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (t, (0 : ℂ))).prodMk
      (hσ.contMDiff.mdifferentiableAt (by simp) (x := (t, (0 : ℂ)))).hasMFDerivAt
    refine (tangentMap_comp_at (g := b) (f := fun p : ℝ × ℂ => ((0 : ℝ), σ p)) _
      (hb0 t)
      hd.mdifferentiableAt).trans (congrArg (tangentMap _ _ b) ?_)
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun hd.mfderiv w))
  have hσ3 : ∀ t : ℝ, tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s : ℝ => b (s, σ (t, 0)))
      ⟨(0 : ℝ), (-1 : ℝ)⟩ = tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
        ⟨((0 : ℝ), σ (t, 0)), ((-1 : ℝ), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ (t, 0) 0)⟩ := fun t => by
    have hd := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (σ (t, 0)) (0 : ℝ))
    refine (tangentMap_comp_at (g := b) (f := fun s : ℝ => (s, σ (t, 0))) _
      (hb0 t)
      hd.mdifferentiableAt).trans (congrArg (tangentMap _ _ b) ?_)
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ((DFunLike.congr_fun hd.mfderiv _).trans ?_))
    exact Prod.ext rfl (map_zero _).symm
  -- the matrix
  let B₀ := (slabMatrix ρ η).submatrix (finCongr finrank_circleModel)
    (finCongr finrank_circleModel)
  have hB₀ : B₀ ∈ Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1)))) := by
    show 0 < B₀.det
    rw [Matrix.det_submatrix_equiv_self]
    exact det_slabMatrix_pos hρ hη
  let B : ↥(Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1))))) := ⟨B₀, hB₀⟩
  have hcol : ∀ i, column B₀ i = ![((0 : R3), 2 * π), (ρ⁻¹ • EuclideanSpace.single 0 1, 0),
      ((η * ρ⁻¹) • EuclideanSpace.single 1 1, 0),
      ((-(η * ρ⁻¹)) • EuclideanSpace.single 2 1, 0)] i := fun i => by
    fin_cases i <;> simp [column, B₀, slabMatrix, cast4]
  have hLB : ∀ θ i, (L θ).1.1 i =
      tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U (coreVec (column B₀ i, θ)) := fun θ i => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = θ := by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
      exact ⟨s / (2 * π), congrArg Circle.exp (by field_simp)⟩
    obtain ⟨h0, h1, h2, h3⟩ := hL t
    rw [hdU, tangentMap_slabLift hb0 hσ, hcol,
      show 2 * π * t / (2 * π) = t by field_simp]
    fin_cases i
    · refine h0.trans ((hσ0 t _).trans ?_)
      simp [Real.pi_ne_zero]
    · refine h1.trans ((hσ0 t _).trans ?_)
      simp [hρ.ne']
    · refine h2.trans ((hσ0 t _).trans ?_)
      rcases hη with rfl | rfl <;> simp [hρ.ne']
    · refine h3.trans ((hσ3 t).trans ?_)
      rcases hη with rfl | rfl <;> simp [hρ.ne'] <;>
        exact congrArg (tangentMap _ _ b)
          (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext rfl (map_zero _).symm)))
  let H₀ : Circle → ↥(Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1))))) →
      ↥(framesOn modelOrientation univ) := fun θ A =>
    ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
      (Manifold.OrientedFrameBundle.frameOfMatrix (coreFrame θ) A), trivial⟩
  have hLH : ∀ θ, (fun i => tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U ((H₀ θ B).1.1 i)) =
      (L θ).1.1 := fun θ => funext fun i => by
    rw [hLB, otherHomeomorph_frameOfMatrix_coreFrame]
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hpres : modelOrientation.Preserves W.orientation U :=
    Manifold.Orientation.preserves_of_connected hloc (x₀ := ((0 : R3), (1 : Circle)))
      (preservesAt_of_isPositiveTangentFrame (e := (H₀ 1 B).1.1)
        (congrArg Bundle.TotalSpace.proj (otherHomeomorph_frameOfMatrix_coreFrame 1 B 0))
        ((hloc _).mfderivToContinuousLinearEquiv (by simp)).bijective (H₀ 1 B).1.2
        (by rw [hLH]; exact (L 1).1.2))
  let hU : IsCircleTube W U := ⟨hloc, hinjU, hpres⟩
  have hUS : ∀ θ, U (0, θ) ∈ S := fun θ => by
    have h : ((L θ).1.1 0).proj ∈ S := (L θ).2
    rw [hLB, show (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U (coreVec (column B₀ 0, θ))).proj =
      U (0, θ) from rfl] at h
    exact h
  refine ⟨U, hU, hUS, fun a t => (hUP (a, 2 * π * t)).trans ?_, ?_⟩
  · rw [slabLift, show 2 * π * t / (2 * π) = t by field_simp]
  -- the homotopy through the matrices
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1))))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨A⟩ := PathConnectedSpace.joined
    (1 : ↥(Matrix.DetPos (Fin (finrank ℝ (R3 × EuclideanSpace ℝ (Fin 1)))))) B
  have hH₀ : Continuous fun x : unitInterval × Circle => H₀ x.2 (A x.1) := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    refine (continuous_coreVec.comp (Continuous.prodMk ?_ continuous_snd)).congr fun x =>
      (otherHomeomorph_frameOfMatrix_coreFrame x.2 (A x.1) i).symm
    have hA : Continuous fun x : unitInterval × Circle => (A x.1).1 :=
      continuous_subtype_val.comp (A.continuous.comp continuous_fst)
    have he : ∀ j k, Continuous fun x : unitInterval × Circle => (A x.1).1 j k := fun j k =>
      (continuous_apply k).comp ((continuous_apply j).comp hA)
    exact ((((he _ _).smul continuous_const).add ((he _ _).smul continuous_const)).add
      ((he _ _).smul continuous_const)).prodMk (he _ _)
  have hfoot : ∀ x : unitInterval × Circle,
      Canon.PositiveFrames.foot W.orientation.toOther 4
        ((hU.pushModel isOpen_univ (mapsTo_univ U univ) (H₀ x.2 (A x.1))).1) ∈ S := fun x => by
    show U (((H₀ x.2 (A x.1)).1.1 0).proj) ∈ S
    rw [otherHomeomorph_frameOfMatrix_coreFrame]
    exact hUS x.2
  refine closedCurveClass_eq_of_homotopic
    ⟨⟨⟨fun x => ⟨(hU.pushModel isOpen_univ (mapsTo_univ U univ) (H₀ x.2 (A x.1))).1, hfoot x⟩,
      (continuous_subtype_val.comp ((hU.pushModel isOpen_univ (mapsTo_univ U univ)).continuous.comp
        hH₀)).subtype_mk _⟩, fun θ => ?_, fun θ => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    show tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U ((H₀ θ (A 0)).1.1 i) =
      tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U ((coreLoop θ).1.1 i)
    rw [A.source]
    show tangentMap _ _ U ((Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
      (Manifold.OrientedFrameBundle.frameOfMatrix (coreFrame θ) 1)).1 i) = _
    rw [Manifold.OrientedFrameBundle.frameOfMatrix_one]
    rfl
  · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    show tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) U ((H₀ θ (A 1)).1.1 i) = _
    rw [A.target]
    exact congrFun (hLH θ) i

end HandleCalculus.Wall
