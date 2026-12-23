import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn

/-!
# Maps into a Brieskorn manifold through its embedding

A map into a Brieskorn manifold is smooth if it is smooth in `ℂ³`; it preserves orientation where
its differential in `ℂ³`, after the outward vector, is a positive frame of the surface.  For a
differential written in a complex frame `(X, iX, V, iV)` with `X` outward this is the sign of a
determinant.

## Main results

* `FurtherProofs.DInvariant.Manifold3.contMDiffAt_of_brieskornEmbedding`
* `FurtherProofs.DInvariant.Manifold3.preservesAt_of_kahlerSquare_pos`
* `FurtherProofs.DInvariant.Manifold3.kahlerSquare_frame_pos`
-/

open scoped Manifold ContDiff Topology

open Module Complex Set Filter

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

variable {p : Fin 3 → ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : M → EuclideanSpace ℂ (Fin 3)}

/-- A map into the manifold is smooth where it is smooth through the embedding. -/
theorem contMDiffAt_of_brieskornEmbedding
    (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F) {g : ℝ × ℂ → M}
    {G : ℝ × ℂ → EuclideanSpace ℂ (Fin 3)}
    {O : Set (ℝ × ℂ)} (hO : IsOpen O) (hG : ∀ y ∈ O, ContDiffAt ℝ ∞ G y)
    (hg : ∀ y ∈ O, F (g y) = G y) {x : ℝ × ℂ} (hx : x ∈ O) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g x := by
  let U : TopologicalSpace.Opens (ℝ × ℂ) := ⟨O, hO⟩
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 ?_
  have hGU : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ fun y : U => G y := fun y =>
    contMDiffAt_subtype_iff.2 (hG y y.2).contMDiffAt
  refine Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hF.contMDiff hGU ?_
    (fun y : U => hg y y.2) (hF.isImmersion.injective_mfderiv (by simp) _)
  rw [hF.isEmbedding.isInducing.continuous_iff]
  exact (continuous_congr fun y : U => hg y y.2).2 hGU.continuous

/-- A map into the manifold preserves orientation where the outward vector and the images of the
standard frame are positive in the surface. -/
theorem preservesAt_of_kahlerSquare_pos
    (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
    (hor : IsLinkOrientationAlong p F o)
    {g : ℝ × ℂ → M} {G : ℝ × ℂ → EuclideanSpace ℂ (Fin 3)} {x : ℝ × ℂ}
    {D : ℝ × ℂ →L[ℝ] (EuclideanSpace ℂ (Fin 3))}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g x) (hFg : ∀ᶠ y in 𝓝 x, F (g y) = G y)
    (hD : HasFDerivAt G D x)
    (hpos : 0 < kahlerSquare
      (Fin.cons (brieskornOutward p (F (g x))) fun i => D (realComplexBasis i))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o g x := by
  have hcomp : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F (g x)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g x v) = D v := fun v => by
    have h := mfderiv_comp x ((hF.contMDiff _).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
    rw [(show F ∘ g =ᶠ[𝓝 x] G from hFg).mfderiv_eq, mfderiv_eq_fderiv, hD.fderiv] at h
    exact (congrArg (fun T : ℝ × ℂ →L[ℝ] (EuclideanSpace ℂ (Fin 3)) => T v) h).symm
  set T : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g x).toLinearMap
  have hli : LinearIndependent ℝ (T ∘ realComplexBasis) := by
    by_contra hdep
    refine hpos.ne' ((kahlerForm.map_linearDependent _ fun h => hdep ?_))
    have h' := h.comp Fin.succ (Fin.succ_injective _)
    rw [show (Fin.cons (brieskornOutward p (F (g x))) fun i => D (realComplexBasis i)) ∘ Fin.succ =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F (g x)).toLinearMap ∘ (T ∘ realComplexBasis)
      from
      funext fun i => (hcomp _).symm] at h'
    exact LinearIndependent.of_comp (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F
        (g x)).toLinearMap h'
  have hinj : Function.Injective T :=
    LinearMap.injective_of_linearIndependent realComplexBasis.span_eq hli
  have hdim : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    finrank_real_prod_complex.trans finrank_euclideanSpace_fin.symm
  let A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective T
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  refine ⟨A, fun v => rfl, ?_⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((realComplexBasis.reindex (finCongr finrank_real_prod_complex.symm)).map A).reindex
      (finCongr A.finrank_eq)
  change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A.finrank_eq)
    (_root_.Orientation.map _ A stdOrientationRealComplex) = o.toFun (g x)
  rw [stdOrientationRealComplex_eq, ← Basis.orientation_map, ← Basis.orientation_reindex]
  change b.orientation = _
  refine (b.orientation_eq_or_eq_neg (o.toFun (g x))).elim Eq.symm fun hneg => ?_
  set i₀ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (0 : Fin 3)
  have hb' := hor (g x) (b.unitsSMul (Function.update 1 i₀ (-1)))
    ((Basis.orientation_neg_single b i₀).trans hneg.symm)
  have hb0 : ∀ i : Fin 3, b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i) =
      T (realComplexBasis i) := fun i => by
    simp only [b, A, Basis.reindex_apply, Basis.map_apply]
    rfl
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℂ (Fin 3)) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F (g x)
  have hflip : (Fin.cons (brieskornOutward p (F (g x))) fun i : Fin 3 =>
      L (b.unitsSMul (Function.update 1 i₀ (-1))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i))) =
      Function.update (Fin.cons (α := fun _ => (EuclideanSpace ℂ (Fin 3)))
          (brieskornOutward p (F (g x)))
        fun i => D (realComplexBasis i)) 1
        ((-1 : ℝ) • D (realComplexBasis 0)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · have hbi : L (T (realComplexBasis i)) = D (realComplexBasis i) := hcomp _
      rw [Fin.cons_succ, Basis.unitsSMul_apply, Units.smul_def, map_smul, hb0, hbi]
      by_cases hi : i = 0
      · subst hi
        simp [i₀]
      · rw [Function.update_of_ne fun h => hi ((Equiv.injective _) h),
          Function.update_of_ne (a := i.succ)
            (show i.succ ≠ (1 : Fin 4) from fun h => hi (Fin.succ_injective _ h))]
        simp
  replace hb' : 0 < kahlerSquare (Fin.cons (brieskornOutward p (F (g x))) fun i : Fin 3 =>
      L (b.unitsSMul (Function.update 1 i₀ (-1))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i))) := hb'
  rw [hflip] at hb'
  set w : Fin 4 → (EuclideanSpace ℂ (Fin 3)) :=
    Fin.cons (brieskornOutward p (F (g x))) fun i => D (realComplexBasis i)
  have hw : D (realComplexBasis 0) = w 1 := rfl
  have := kahlerForm.map_update_smul w 1 (-1 : ℝ) (w 1)
  rw [Function.update_eq_self] at this
  rw [hw] at hb'
  have hneg' : 0 < (-1 : ℝ) * kahlerSquare w := hb'.trans_eq this
  linarith

/-- A differential in the frame `(X, iX, U, iU)` with positive determinant in the last three
coordinates gives, after a positive multiple of `X`, a positive frame. -/
theorem kahlerSquare_frame_pos {D : ℝ × ℂ →L[ℝ] (EuclideanSpace ℂ (Fin 3))}
    {X U : EuclideanSpace ℂ (Fin 3)} {a : ℝ} (ha : 0 < a)
    (hXU : LinearIndependent ℂ ![X, U]) {r : ℝ × ℂ → ℝ} {T : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ}
    (hD : ∀ v, D v = r v • X + (T v).1 • (I • X) + (T v).2 • U) (hT : 0 < LinearMap.det T) :
    0 < kahlerSquare (Fin.cons (a • X) fun i => D (realComplexBasis i)) := by
  have hX : X ≠ 0 := hXU.ne_zero 0
  have hU : U ≠ 0 := hXU.ne_zero 1
  have hlt : ‖inner ℂ X U‖ < ‖X‖ * ‖U‖ := by
    refine lt_of_le_of_ne (norm_inner_le_norm X U) fun h => ?_
    obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff hX hU).1 h
    exact (linearIndependent_fin2.1 hXU).2 c⁻¹ (by
      have hc0 : c ≠ 0 := fun h0 => hU (by simp [hc, h0])
      simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  have key : kahlerSquare (Fin.cons (a • X) fun i => D (realComplexBasis i)) =
      a * LinearMap.det T * (‖X‖ ^ 2 * ‖U‖ ^ 2 - ‖inner ℂ X U‖ ^ 2) := by
    have hω : ∀ (s s' θ θ' : ℝ) (μ μ' : ℂ),
        (inner ℂ (s • X + θ • (I • X) + μ • U) (s' • X + θ' • (I • X) + μ' • U)).im =
          ‖X‖ ^ 2 * (s * θ' - θ * s') + ‖U‖ ^ 2 * (μ.re * μ'.im - μ.im * μ'.re) +
            (inner ℂ X U).im * (s * μ'.re - s' * μ.re + (θ * μ'.im - θ' * μ.im)) +
            (inner ℂ X U).re * (s * μ'.im - s' * μ.im - (θ * μ'.re - θ' * μ.re)) := by
      intro s s' θ θ' μ μ'
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := (EuclideanSpace ℂ (Fin 3))),
          inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      rw [← inner_conj_symm U X]
      simp [← ofReal_pow, -inner_conj_symm]
      ring
    have ha' : a • X = a • X + (0 : ℝ) • (I • X) + (0 : ℂ) • U := by simp
    rw [det_eq_det_matrix, Matrix.det_fin_three, kahlerSquare, Fin.cons_zero, ha']
    simp only [show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
      show (3 : Fin 4) = Fin.succ 2 from rfl, Fin.cons_succ, hD, hω, Matrix.of_apply,
      realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]
    rw [Complex.sq_norm (inner ℂ X U), normSq_apply]
    simp
    ring
  rw [key]
  have : 0 < ‖X‖ ^ 2 * ‖U‖ ^ 2 - ‖inner ℂ X U‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ X U)]
  positivity

end FurtherProofs.DInvariant.Manifold3
