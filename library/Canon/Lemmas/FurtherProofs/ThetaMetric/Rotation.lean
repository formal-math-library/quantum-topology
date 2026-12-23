/-
Every velocity of a curve of representations has a rotated one.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Harmonic
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.QuotientTangentIdentification
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.ThetaMetric.SurfaceGroup
import Canon.Lemmas.FurtherProofs.ThetaMetric.Velocity

/-!
# Rotated velocities

The harmonic map of a cocycle of skew-Hermitian matrices is, up to its adjoint, a holomorphic
function, whose periods are the cocycle rotated by the complex structure.

## Main results

* `ThetaMetric.exists_holomorphic_periods`: every cocycle of skew-Hermitian matrices is the
  imaginary part of the periods of a holomorphic function.
* `ThetaMetric.isPeriodRotation_of_forall`: a complex structure of a space of classes that agrees
  with the holomorphic periods rotates all velocities.
-/

noncomputable section

open Complex Matrix Set Goldman LieGroup LieGroup.ChartCalculus LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace ThetaMetric

variable {N : ℕ}

/-- On the half-plane a holomorphic function with Hermitian values is constant. -/
theorem eq_of_star_eq {f : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (h : ∀ z ∈ upperHalfPlaneSet, star (f z) = f z)
    {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) : f z = f w := by
  refine isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hf (fun u hu => ?_) hz hw
  have hd := (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hu)).hasDerivAt
  have h1 := hd.hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.star).unique (h1.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hu) h))
  have h3 := DFunLike.congr_fun h2 1
  have h4 := DFunLike.congr_fun h2 I
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h3 h4
  have h5 : star (deriv f u) = deriv f u := h3
  have h6 : star (I • deriv f u) = I • deriv f u := h4
  rw [star_smul, h5, star_def, conj_I, neg_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ,
    smul_smul] at h6
  exact (smul_eq_zero.1 h6).resolve_left (by simp)

/-- **Every cocycle of skew-Hermitian matrices** is the imaginary part of the periods of a
holomorphic function. -/
theorem exists_holomorphic_periods {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    (h : IsProperCocompact ι) {S : Γ →* Matrix.specialUnitaryGroup (Fin N) ℂ}
    {c : Γ → Matrix (Fin N) (Fin N) ℂ}
    (hc : ∀ γ δ, c (γ * δ) = c γ + (S γ).1 * c δ * star (S γ).1) (hc' : ∀ γ, star (c γ) = -c γ) :
    ∃ (H : ℂ → Matrix (Fin N) (Fin N) ℂ) (b : Γ → Matrix (Fin N) (Fin N) ℂ),
      DifferentiableOn ℂ H upperHalfPlaneSet ∧ (∀ γ, star (b γ) = -b γ) ∧
        (∀ γ δ, b (γ * δ) = b γ + (S γ).1 * b δ * star (S γ).1) ∧
        ∀ γ, ∀ z ∈ upperHalfPlaneSet, H (moebius (ι γ) z) =
          b γ - I • c γ + (S γ).1 * H z * star (S γ).1 := by
  have hU := isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  let T : EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  obtain ⟨P, hPe, hP, hPh, hPa⟩ := exists_harmonic_equivariant (R := adjointHom.comp S)
    (c := fun γ => toVec (c γ)) h fun γ δ => by
      rw [hc, map_add]
      exact congrArg _ (adjointIso_toVec (S γ) (c δ)).symm
  -- the holomorphic form
  set F : ℂ → Matrix (Fin N) (Fin N) ℂ := fun w => T (dz P w) - star (T (dzbar P w))
  have hF : DifferentiableOn ℂ F upperHalfPlaneSet := by
    refine (T.differentiable.comp_differentiableOn hPh).sub
      (differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_)
    exact (hPa (EuclideanSpace.single (j, i) 1)).congr fun w _ => by
      simp [EuclideanSpace.inner_single_right, T]
  obtain ⟨G, hG⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hF
  have hGd : ∀ w ∈ upperHalfPlaneSet, HasDerivAt G (F w) w := fun w hw =>
    (hG w hw).hasDerivAt (hU.mem_nhds hw)
  -- twice the skew part of the map and that of the primitive differ by a constant
  set Q : ℂ → Matrix (Fin N) (Fin N) ℂ := fun w => T (P w) - star (T (P w))
  have hQ : ∀ w ∈ upperHalfPlaneSet, Q w - (G w - star (G w)) = Q I - (G I - star (G I)) := by
    intro w hw
    have hd : ∀ u ∈ upperHalfPlaneSet, HasFDerivAt (fun u => Q u - (G u - star (G u)))
        (0 : ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ) u := fun u hu => by
      have h1 := (T.restrictScalars ℝ).hasFDerivAt.comp u
        ((hP.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)).hasFDerivAt
      have h2 := (hGd u hu).hasFDerivAt.restrictScalars ℝ
      refine ((h1.sub h1.star).sub (h2.sub h2.star)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz,
        ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, ContinuousLinearEquiv.coe_coe,
        starL'_apply, star_smul, RCLike.star_def, RingHomCompTriple.comp_apply,
        RingHom.id_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_sub, star_sub, star_star,
        _root_.zero_apply, F]
      abel
    exact hU.is_const_of_fderiv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).fderiv) hw hI
  set K := Q I - (G I - star (G I)) with hK
  set A : ℂ → Matrix (Fin N) (Fin N) ℂ := fun w => G w + (2⁻¹ : ℂ) • K with hA
  have hAd : DifferentiableOn ℂ A upperHalfPlaneSet := fun w hw =>
    ((hGd w hw).differentiableAt.add_const _).differentiableWithinAt
  have hAQ : ∀ w ∈ upperHalfPlaneSet, A w - star (A w) = Q w := fun w hw => by
    have h1 : star K = -K := by
      simp only [hK, Q, star_sub, star_star]
      abel
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [sub_eq_iff_eq_add.1 (hQ w hw)]
    simp only [hA, star_add, star_smul, h1, h2]
    module
  have hT : ∀ γ v, T (adjointHom (S γ) v) = (S γ).1 * T v * star (S γ).1 := fun γ v => by
    obtain ⟨B, rfl⟩ := toVec.surjective v
    exact congrArg toVec.symm (adjointIso_toVec (S γ) B)
  -- the periods are constant
  set α : Γ → ℂ → Matrix (Fin N) (Fin N) ℂ := fun γ z =>
    A (moebius (ι γ) z) - (S γ).1 * A z * star (S γ).1 - c γ with hα
  have hs : ∀ γ, ∀ z ∈ upperHalfPlaneSet, star (α γ z) = α γ z := fun γ z hz => by
    have h1 := hAQ _ (moebius_mem (ι γ) hz)
    have h2 := congrArg (fun X => (S γ).1 * X * star (S γ).1) (hAQ z hz)
    have h3 : Q (moebius (ι γ) z) = c γ - star (c γ) + (S γ).1 * Q z * star (S γ).1 := by
      simp only [Q, hPe γ z hz, map_add, MonoidHom.comp_apply, hT, star_add, star_mul, star_star]
      change c γ + _ - (star (c γ) + _) = _
      simp only [mul_sub, sub_mul, ← mul_assoc]
      abel
    rw [h3, hc', ← h2] at h1
    simp only [hα, star_sub, star_mul, star_star, hc']
    simp only [mul_sub, sub_mul, ← mul_assoc] at h1 ⊢
    rw [← sub_eq_zero] at h1 ⊢
    rw [← neg_eq_zero, ← h1]
    abel
  have hαI : ∀ γ, ∀ z ∈ upperHalfPlaneSet, α γ z = α γ I := fun γ z hz => by
    refine eq_of_star_eq (((hAd.comp (differentiableOn_halfPlane_moebius _)
      fun z hz => moebius_mem _ hz).sub ?_).sub_const _) (hs γ) hz hI
    exact ((differentiableOn_const _).mul hAd).mul (differentiableOn_const _)
  refine ⟨fun z => -I • A z, fun γ => -I • α γ I, hAd.fun_const_smul _, fun γ => ?_,
    fun γ δ => ?_, fun γ z hz => ?_⟩
  · rw [star_smul, hs γ I hI]
    simp
  · beta_reduce
    rw [← hαI γ _ (moebius_mem (ι δ) hI), Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    simp only [hα, map_mul, moebius_mul _ _ hI, hc, Submonoid.coe_mul, star_mul, mul_sub, sub_mul,
      ← mul_assoc]
    congr 1
    abel
  · beta_reduce
    rw [← hαI γ z hz]
    simp only [hα, smul_sub, neg_smul, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel

section Cocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ} (hV : Continuous V)
  (hV' : Function.Injective V)

include hV hV' in
/-- The differential of an injective representation has an equivariant retraction that vanishes on
the Hermitian matrices. -/
theorem exists_retraction : ∃ p : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] E,
    (∀ X, p (repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) X) = X) ∧
      (∀ A, star A = A → p A = 0) ∧
        ∀ k A, p ((V k).1 * A * star (V k).1) = chartAd 𝓘(ℝ, E) k (p A) := by
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := Module.Finite.trans ℂ _
  let T : Matrix (Fin N) (Fin N) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin N) →L[ℂ]
    EuclideanSpace ℂ (Fin N)) := toEuclideanCLM
  let Tl : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] (EuclideanSpace ℂ (Fin N) →L[ℂ]
    EuclideanSpace ℂ (Fin N)) := T.toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ
  have hT : ∀ A B C, T (A * B * C) = T A * T B * T C := fun A B C => by rw [map_mul, map_mul]
  obtain ⟨q, hq, hq0, -, hqe⟩ := ChernSimons.Universal.exists_projection
    (D := LinearMap.toContinuousLinearMap (Tl ∘ₗ (repDeriv (E := E)
      ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V)).toLinearMap))
    (T.injective.comp (repDeriv_injective (continuous_subtype_val.comp hV)
      (Subtype.val_injective.comp hV'))) fun X =>
        (map_star T _).symm.trans ((congrArg T (star_repDeriv hV X)).trans (map_neg T _))
  refine ⟨q.toLinearMap ∘ₗ Tl, hq, fun A hA => hq0 _ ?_, fun k A => ?_⟩
  · exact (map_star T A).symm.trans (congrArg T hA)
  · refine (congrArg q (hT _ _ _)).trans (hqe (T (V k).1) (T (star (V k).1)) (chartAd 𝓘(ℝ, E) k)
      (chartAd 𝓘(ℝ, E) k⁻¹) (map_star T _).symm (fun X => ?_) (fun X => ?_) (T A))
    · exact (congrArg T (repDeriv_chartAd hV k X)).trans (hT _ _ _)
    · refine (congrArg T ((repDeriv_chartAd hV k⁻¹ X).trans ?_)).trans (hT _ _ _)
      rw [map_inv]
      exact congrArg _ (star_star _)

include hV hV' in
/-- **Every cocycle in the Lie algebra has a rotated one.** -/
theorem exists_rotated_cocycle {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} (h : IsProperCocompact ι)
    {φ : Γ →* G} {u : Γ → E} (hu : ∀ γ δ, u (γ * δ) = u γ + chartAd 𝓘(ℝ, E) (φ γ) (u δ)) :
    ∃ (v : Γ → E) (H : ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ γ δ, v (γ * δ) = v γ + chartAd 𝓘(ℝ, E) (φ γ) (v δ)) ∧
        DifferentiableOn ℂ H upperHalfPlaneSet ∧ ∀ γ, ∀ z ∈ upperHalfPlaneSet,
          H (moebius (ι γ) z) =
            repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) (v γ) -
              I • repDeriv ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) (u γ) +
                (V (φ γ)).1 * H z * star (V (φ γ)).1 := by
  have : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) ℂ) := Module.Finite.trans ℂ _
  set D := repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V)
  obtain ⟨p, hpD, hp0, hpV⟩ := exists_retraction (E := E) hV hV'
  obtain ⟨H, b, hH, hb, hbm, hHb⟩ := exists_holomorphic_periods h (S := V.comp φ)
    (c := fun γ => D (u γ)) (fun γ δ => by rw [hu, map_add, repDeriv_chartAd hV]; rfl)
    fun γ => star_repDeriv hV _
  -- the complex linear extension of the retraction
  let q : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun A => D (p A) - I • D (p (I • A))
      map_add' := fun A B => by
        simp only [smul_add, map_add]
        abel
      map_smul' := fun c A => by
        have h1 : c • A = c.re • A + c.im • I • A := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
        have h2 : I • c • A = c.re • I • A - c.im • A := by
          rw [h1, smul_add, smul_comm I c.re, smul_comm I c.im, smul_smul I I, I_mul_I,
            neg_one_smul, smul_neg, sub_eq_add_neg]
        rw [h2, h1]
        simp only [map_add, map_sub, map_smul]
        match_scalars <;> apply Complex.ext <;> simp }
  have hqs : ∀ A, star A = -A → q A = D (p A) := fun A hA => by
    have h1 : p (I • A) = 0 := hp0 _ (by simp [hA])
    change D (p A) - I • D (p (I • A)) = D (p A)
    rw [h1, map_zero, smul_zero, sub_zero]
  have hqV : ∀ k A, q ((V k).1 * A * star (V k).1) = (V k).1 * q A * star (V k).1 := fun k A => by
    change D (p _) - I • D (p _) = (V k).1 * (D (p A) - I • D (p (I • A))) * star (V k).1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hpV, hpV, repDeriv_chartAd hV, repDeriv_chartAd hV,
      mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun γ => p (b γ), fun z => q (H z), fun γ δ => ?_,
    (LinearMap.toContinuousLinearMap q).differentiable.comp_differentiableOn hH, fun γ z hz => ?_⟩
  · exact (congrArg p (hbm γ δ)).trans ((map_add _ _ _).trans (congrArg _ (hpV _ _)))
  · refine (congrArg q (hHb γ z hz)).trans ?_
    rw [map_add, map_sub, map_smul, hqs _ (hb γ), hqs _ (star_repDeriv hV _), hpD]
    exact congrArg _ (hqV _ _)

end Cocycle

section Quotient

variable {π : Type} [Group π] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {d : ℕ} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  {U : Set (π →* G)} {p : U → M} {J : ∀ y : M, TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y}
  {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ} {g : ℕ} {e : π ≃* SurfaceGroup g}
  {h : FlatConnection.SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Curves of representations with the same velocity in the quotient have velocities that differ by
a coboundary. -/
theorem exists_velocity_eq (e : π ≃* SurfaceGroup g) (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)
    (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) {a b : ℝ → U} (hab : a 0 = b 0)
    (ha : IsSmoothCurve 𝓘(ℝ, E) fun t => (a t).1) (hb : IsSmoothCurve 𝓘(ℝ, E) fun t => (b t).1)
    (h : @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) =
      @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ b) 0 (1 : ℝ))) :
    ∃ X : E, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun t => (b t).1 γ) 0 (1 : ℝ) =
      rightLogDeriv 𝓘(ℝ, E) (fun t => (a t).1 γ) 0 (1 : ℝ) +
        (X - chartAd 𝓘(ℝ, E) ((a 0).1 γ) X) := by
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨B, hB, hsym, hdef⟩ := exists_invariant_posDef E G
  obtain ⟨Θ, hΘ⟩ := hp.exists_linearEquiv_H1 e B hB hsym (fun a h => hdef a (h a)) hU (a 0)
  obtain ⟨u, hu, hua⟩ := hΘ a 0 ha.contMDiffAt rfl 1
  obtain ⟨v, hv, hvb⟩ := hΘ b 0 hb.contMDiffAt hab.symm 1
  have h1 : groupCohomology.H1π _ (v - u) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact Θ.injective ((hvb.symm.trans h.symm).trans hua)
  obtain ⟨Y, hY⟩ := (groupCohomology.H1π_eq_zero_iff _).1 h1
  refine ⟨-@id E Y, fun γ => ?_⟩
  have h2 := congrFun hY γ
  rw [groupCohomology.d₀₁_hom_apply] at h2
  have h3 : chartAd 𝓘(ℝ, E) ((a 0).1 γ) (@id E Y) - @id E Y = @id E (v γ) - @id E (u γ) :=
    ((congrArg (fun z : E => z - @id E Y)
      (adRepresentation_apply ((a 0).1 γ) (@id E Y))).symm).trans h2
  rw [← hu γ, ← hv γ, map_neg]
  change @id E (v γ) = @id E (u γ) + _
  rw [← sub_eq_iff_eq_add', ← h3]
  abel

/-- **Rotated velocities exist**, so a complex structure that agrees with the holomorphic periods
rotates them. -/
theorem isPeriodRotation_of_forall (hg : 2 ≤ g) (hh : QuantumRep.SUn.IsTeichmullerPoint h)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)
    (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) (hV : Continuous V)
    (hV' : Function.Injective V)
    (hJ : ∀ a b : ℝ → U, a 0 = b 0 → IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) →
      IsSmoothCurve 𝓘(ℝ, E) (fun t => (b t).1) →
        IsRotation h (rep V e (a 0).1) (velocity (fun t => rep V e (a t).1) 0 1)
          (velocity (fun t => rep V e (b t).1) 0 1) →
            J (p (a 0)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) =
              mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ b) 0 (1 : ℝ)) :
    IsPeriodRotation E h (fun φ : U => rep V e φ.1) p J := by
  intro a b hab ha hb hJab
  obtain ⟨ε, hε⟩ := exists_pairGenerator_equiv g
  set φ := (a 0).1
  obtain ⟨v, H, hv, hH, hHv⟩ := exists_rotated_cocycle (E := E) hV hV'
    (FurtherProofs.LaszloSection.isProperCocompact_mirrorHom hg hh)
    (φ := φ.comp (e.symm.toMonoidHom.comp ε.toMonoidHom))
    (u := fun γ => rightLogDeriv 𝓘(ℝ, E) (fun t => (a t).1 (e.symm (ε γ))) 0 1) fun γ δ => by
      rw [map_mul, map_mul, rightLogDeriv_map_mul 𝓘(ℝ, E) (ρ := fun t => (a t).1) ha.contMDiffAt]
      rfl
  -- a function with the rotated periods
  have key : ∀ (c : ℝ → U) (X : E), IsSmoothCurve 𝓘(ℝ, E) (fun t => (c t).1) →
      (∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun t => (c t).1 γ) 0 1 =
        v (ε.symm (e γ)) + (X - chartAd 𝓘(ℝ, E) (φ γ) X)) →
      IsRotation h (rep V e φ) (velocity (fun t => rep V e (a t).1) 0 1)
        (velocity (fun t => rep V e (c t).1) 0 1) := fun c X hc hcX => by
    set D := repDeriv (E := E) ((Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V)
    have hHX : DifferentiableOn ℂ (fun z => H z + D X) upperHalfPlaneSet := hH.add_const _
    refine ⟨fun z => H z + D X, hHX, fun i j => ?_, fun x z hz => ?_⟩
    · exact (differentiableOn_pi.1 (differentiableOn_pi.1 hHX i) j).mono fun z hz => hz.1
    · have h1 := hHv (PresentedGroup.of x) z z.im_pos
      have h2 : ε.symm (e (e.symm (pairGenerator g x))) = PresentedGroup.of x := by
        rw [e.apply_symm_apply, ← hε, ε.symm_apply_apply]
      have h3 : φ.comp (e.symm.toMonoidHom.comp ε.toMonoidHom) (PresentedGroup.of x) =
          φ (e.symm (pairGenerator g x)) := congrArg (fun y => φ (e.symm y)) (hε x)
      rw [FurtherProofs.LaszloSection.mirrorHom_of hg hh, moebius_coe, h3, hε] at h1
      have h4 : ∀ c : ℝ → U, IsSmoothCurve 𝓘(ℝ, E) (fun t => (c t).1) →
          velocity (fun t => rep V e (c t).1) 0 1 (FreeGroup.of x) =
            D (rightLogDeriv 𝓘(ℝ, E) (fun t => (c t).1 (e.symm (pairGenerator g x))) 0 1) :=
        fun c hc => by
          rw [velocity_rep hV hc, FreeGroup.lift_apply_of,
            velocity_eq_rightLogDeriv _ (hc.contMDiffAt _)]
      rw [h1, h4 c hc, h4 a ha, hcX, h2, map_add, map_sub, repDeriv_chartAd hV]
      change _ = _ + (V (φ (e.symm (pairGenerator g x)))).1 * (H z + D X) *
        star (V (φ (e.symm (pairGenerator g x)))).1
      rw [mul_add, add_mul]
      abel
  obtain ⟨c, hc, hc0, hcv⟩ := (hp.isSmoothPoint φ (a 0).2).exists_isSmoothCurve hp.isOpen (a 0).2
    (u := fun γ => show GroupLieAlgebra 𝓘(ℝ, E) G from v (ε.symm (e γ))) fun γ δ => by
      rw [map_mul, map_mul, hv]
      refine congrArg (fun z : E => v (ε.symm (e γ)) + z) (Eq.trans ?_
        (adRepresentation_apply (φ γ) _).symm)
      simp
  have hc' : ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun t => (c t).1 γ) 0 1 = v (ε.symm (e γ)) := fun γ =>
    (velocity_eq_rightLogDeriv γ (hc.contMDiffAt γ)).symm.trans (hcv γ).symm
  have h1 := hJ a c (Subtype.ext hc0.symm) ha hc (key c 0 hc fun γ => by simp [hc'])
  obtain ⟨X, hX⟩ := exists_velocity_eq e hp hU ((Subtype.ext hc0).trans hab) hc hb
    (h1.symm.trans hJab)
  exact key b X hb fun γ => by rw [hX, hc', hc0]

end Quotient

end ThetaMetric
