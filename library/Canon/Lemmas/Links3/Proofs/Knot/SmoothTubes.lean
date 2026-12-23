import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeExamples
import Canon.Other.Proofs.Manifold.LinkingForm

/-!
# Smooth tubes of knots

A tube of a knot of the 3-sphere is a map of the solid torus `S¹ × D²`.  `Canon.IsSmoothTube` asks
for a smooth embedding; these are the solid tori of the official tubes `Knot.Tube` of one knot.
The official `KnotTube` asks for a topological embedding only: every smooth tube is one about its
core, and some `KnotTube` is not smooth.  The meridians agree.

## Main results

* `Published3.Links.SmoothTubes.isSmoothTube_iff_exists_tube`: smooth tubes and `Knot.Tube`.
* `Published3.Links.SmoothTubes.exists_knotTube`: a smooth tube is a `KnotTube`.
* `Published3.Links.SmoothTubes.exists_knotTube_not_isSmoothTube`: the converse fails.
* `Published3.Links.SmoothTubes.meridian_eq`, `tube_meridian_eq`: the meridians.
-/

noncomputable section

open Metric Topology Knot
open scoped Manifold ContDiff

namespace Published3.Links.SmoothTubes

/-- **Smooth tubes**: a map of the solid torus into the 3-sphere is a smooth tube in the sense of
`Canon.IsSmoothTube` exactly when it is the solid torus of an official tube of a knot, which is
parametrized by the angle of the circle. -/
theorem isSmoothTube_iff_exists_tube
    {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    Canon.IsSmoothTube τ ↔
      ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K),
        ∀ (t : ℝ) (w : Canon.ClosedDisc), τ (Circle.exp t, w) = T 0 (t, w) := by
  constructor
  · intro h
    obtain ⟨K, T, rfl⟩ := SharedLemmasB.exists_tube_solidTorus_eq h
    exact ⟨K, T, fun t w => T.circleTube_exp 0 t w⟩
  · rintro ⟨K, T, hT⟩
    obtain rfl : τ = T.solidTorus := funext fun p => by
      obtain ⟨z, w⟩ := p
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact (hT t w).trans (T.circleTube_exp 0 t w).symm
    exact T.isSmoothTube_solidTorus

/-- A smooth tube is a topological tube about its core. -/
theorem exists_knotTube {τ : Canon.SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Canon.IsSmoothTube τ) : ∃ T : KnotTube (τ ∘ Canon.SolidTorus.core), T.toFun = τ := by
  obtain ⟨f, hf, -, -, hτ⟩ := h
  exact ⟨⟨τ, Canon.IsTube.isEmbedding ⟨f, hf, hτ⟩, fun _ => rfl⟩, rfl⟩

/-- The map `w ↦ ‖w‖ w` of the closed unit disc. -/
def slowDisc (w : Canon.ClosedDisc) : Canon.ClosedDisc :=
  ⟨‖(w : ℂ)‖ • (w : ℂ), by
    have h := mem_closedBall_zero_iff.1 w.2
    rw [mem_closedBall_zero_iff, norm_smul, norm_norm]
    exact mul_le_one₀ h (norm_nonneg _) h⟩

/-- The map `w ↦ ‖w‖ w` is injective. -/
theorem injective_slowDisc : Function.Injective slowDisc := by
  intro v w h
  have h1 : ‖(v : ℂ)‖ • (v : ℂ) = ‖(w : ℂ)‖ • (w : ℂ) := congrArg Subtype.val h
  have h2 : ‖(v : ℂ)‖ = ‖(w : ℂ)‖ := by
    have := congrArg norm h1
    rw [norm_smul, norm_smul, norm_norm, norm_norm] at this
    nlinarith [norm_nonneg (v : ℂ), norm_nonneg (w : ℂ)]
  rcases eq_or_ne ‖(w : ℂ)‖ 0 with h0 | h0
  · exact Subtype.ext ((norm_eq_zero.1 (h2.trans h0)).trans (norm_eq_zero.1 h0).symm)
  · rw [h2] at h1
    exact Subtype.ext (smul_right_injective ℂ h0 h1)

/-- **A topological tube need not be smooth**: some official `KnotTube` is not a smooth tube. -/
theorem exists_knotTube_not_isSmoothTube :
    ∃ (f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (T : KnotTube f),
      ¬ Canon.IsSmoothTube T.toFun := by
  obtain ⟨f₀, hf₀, hs₀, -, hτ⟩ := Canon.isSmoothTube_standardTube
  have hc : Continuous fun p : Canon.SolidTorus => f₀ (p.1, (slowDisc p.2 : ℂ)) :=
    hf₀.continuous.comp (continuous_fst.prodMk
      ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_snd)))
  have hi : Function.Injective fun p : Canon.SolidTorus => f₀ (p.1, (slowDisc p.2 : ℂ)) :=
    fun p q h => by
      have h1 := Prod.ext_iff.1 (hf₀.injective h)
      exact Prod.ext h1.1 (injective_slowDisc (Subtype.ext h1.2))
  refine ⟨_, ⟨_, (hc.isClosedEmbedding hi).isEmbedding, fun _ => rfl⟩, ?_⟩
  rintro ⟨f, -, hs, hd, hf⟩
  -- the curve `t ↦ f (1, t)` has velocity zero at `t = 0`
  let γ : ℝ → Circle × ℂ := fun t => (1, (t : ℂ))
  let δ : ℝ → Circle × ℂ := fun t => (1, ((|t| * t : ℝ) : ℂ))
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) γ 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod Complex.ofRealCLM) :=
    (hasMFDerivAt_const (1 : Circle) (0 : ℝ)).prodMk Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt
  have hδ' : HasDerivAt (fun t : ℝ => |t| * t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp
  have hδ : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) δ 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (0 : ℝ →L[ℝ] ℂ)) := by
    refine (hasMFDerivAt_const (1 : Circle) (0 : ℝ)).prodMk (HasFDerivAt.hasMFDerivAt ?_)
    exact (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ) hδ'.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun t => by simp)
  have he : f ∘ γ =ᶠ[nhds 0] f₀ ∘ δ := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have h1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      exact (mem_ball_zero_iff.1 ht).le
    have h2 := hf (1, ⟨t, mem_closedBall_zero_iff.2 h1⟩)
    refine h2.symm.trans (congrArg f₀ (Prod.ext rfl ?_))
    show ‖(t : ℂ)‖ • (t : ℂ) = ((|t| * t : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.real_smul, Complex.ofReal_mul]
  have h1 := ((hs.mdifferentiableAt (by simp) (x := γ 0)).hasMFDerivAt).comp 0 hγ
  have h2 := ((hs₀.mdifferentiableAt (by simp) (x := δ 0)).hasMFDerivAt).comp 0 hδ
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq he)
  have h4 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (γ 0) ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℂ)) =
      0 := by
    have h5 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h3
    refine Eq.trans (congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (γ 0))
      (Prod.ext rfl Complex.ofReal_one.symm)) (h5.trans ?_)
    exact map_zero (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f₀ (δ 0))
  have h6 := hd (γ 0) (h4.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h6)

/-! ### Meridians -/

variable {o : Canon.ManifoldOrientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- An oriented tube in the 3-sphere restricts to a topological tube about its core. -/
def knotTube (hτ : Canon.IsOrientedTube o K τ) : KnotTube hτ.core where
  toFun p := τ (p.1, p.2)
  isEmbedding := hτ.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  toFun_zero _ := rfl

/-- **Meridians** in the 3-sphere: the official meridian of the tube runs once through the meridian
`Canon.IsOrientedTube.meridian`. -/
theorem meridian_eq (hτ : Canon.IsOrientedTube o K τ) (t : unitInterval) :
    ((knotTube hτ).meridian t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      hτ.meridian (Circle.exp (2 * Real.pi * t)) := rfl

/-- **Meridians** in any 3-manifold: the official meridian knot of a tube of a link is the meridian
`Canon.IsOrientedTube.meridian` of the same tube, parametrized by the angle. -/
theorem tube_meridian_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}
    (hτ : Canon.IsOrientedTube o K τ) {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
    (hT : ∀ t w, T i (t, w) = τ (Circle.exp t, w)) (θ : ℝ) :
    T.meridian i 0 θ = hτ.meridian (Circle.exp θ) :=
  (hT _ _).trans (congrArg τ (Prod.ext Circle.exp_zero (Circle.coe_exp θ).symm))

end Published3.Links.SmoothTubes

end
