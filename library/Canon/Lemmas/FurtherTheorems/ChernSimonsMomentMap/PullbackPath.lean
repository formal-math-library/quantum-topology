/-
Smooth paths of gauge transformations from the identity and their velocities.
-/
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.InfinitesimalAction

/-!
# Velocities of paths of gauge transformations

A smooth path `Φ` of gauge transformations from the identity has a section of the adjoint bundle as
its velocity, and acts on a connection `A` by the path `Φ_t^*A`, whose derivative is the covariant
derivative of the velocity.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.HasVelocity`: the velocity of a path.
* `FurtherTheorems.ChernSimonsMomentMap.exists_velocity`: every path has one.
* `FurtherTheorems.ChernSimonsMomentMap.exists_pullbackPath`: the action on a connection.
* `FurtherTheorems.ChernSimonsMomentMap.HasVelocity.variation_eq`: its derivative.
* `FurtherTheorems.ChernSimonsMomentMap.exists_translatePath`: paths with a given derivative.
* `FurtherTheorems.ChernSimonsMomentMap.exists_segment`: the segment between two connections.
-/

open Bundle MulOpposite Set ChernSimons
open FurtherTheorems.ClassicalChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The path `Φ` of gauge transformations is smooth and starts at the identity, where its velocity
is the vertical vector field of the function `ζ`. -/
structure HasVelocity {P : SurfaceBundle I G} (Φ : ℝ → P.Gauge)
    (ζ : P.bundle.E → GroupLieAlgebra I G) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
    fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2
  zero_apply : ∀ q, (Φ 0).toDiffeomorph q = q
  mfderiv_eq : ∀ q, @id P.EQ (mfderiv 𝓘(ℝ, ℝ) P.IQ (fun t => (Φ t).toDiffeomorph q) 0 (1 : ℝ)) =
    @id P.EQ (mfderiv I P.IQ (fun g : G => op g • q) 1 (ζ q))

variable [LieGroup I ∞ G] {P : SurfaceBundle I G} {Φ : ℝ → P.Gauge}

/-- A smooth path of connections with a given start and derivative. -/
theorem exists_translatePath (A : P.Connection) (a : P.Variation) :
    ∃ δ : ℝ → P.Connection, P.IsSmoothFamily δ ∧ δ 0 = A ∧ P.HasVariation δ 0 1 a := by
  obtain ⟨hδ, -⟩ := SurfaceBundle.affineSquare_spec A a 0
  refine ⟨fun t => SurfaceBundle.affineSquare A a 0 (t, 0),
    hδ.comp (contDiff_id.prodMk contDiff_const), Subtype.ext ?_, ?_⟩
  · simp [SurfaceBundle.affineSquare]
  · have h := SurfaceBundle.hasVariation_affineSquare_comp A a 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    rwa [one_smul, zero_smul, add_zero] at h

/-- The segment between two connections, which has a constant derivative. -/
theorem exists_segment (A B : P.Connection) :
    ∃ (δ : ℝ → P.Connection) (a : P.Variation), δ 0 = A ∧ δ 1 = B ∧
      ∀ t, P.IsSmoothFamily (fun s => δ (t + s)) ∧ P.HasVariation (fun s => δ (t + s)) 0 1 a := by
  let a : P.Variation := ⟨B.1 - A.1, by
    have h := AffineSubspace.vsub_mem_direction B.2 A.2
    rwa [vsub_eq_sub] at h⟩
  refine ⟨fun t => SurfaceBundle.affineSquare A a 0 (t, 0), a, Subtype.ext ?_, Subtype.ext ?_,
    fun t => ⟨(SurfaceBundle.affineSquare_spec A a 0).1.comp
      ((contDiff_const.add contDiff_id).prodMk contDiff_const), ?_⟩⟩
  · simp [SurfaceBundle.affineSquare]
  · simp [SurfaceBundle.affineSquare, a]
  · have h := SurfaceBundle.hasVariation_affineSquare_comp A a 0
      (((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    rwa [one_smul, zero_smul, add_zero] at h

/-- The path of pullbacks of a connection. -/
theorem exists_pullbackPath (hΦ : ∀ q, (Φ 0).toDiffeomorph q = q) (A : P.Connection) :
    ∃ γ : ℝ → P.Connection, γ 0 = A ∧ ∀ t, P.IsPullback (Φ t) (γ t) (γ 0) := by
  choose γ hγ using fun t => SurfaceBundle.exists_isPullback (Φ t) A
  have h0 : γ 0 = A := by
    have h : P.IsPullback (SurfaceBundle.gaugeRefl P) (γ 0) A := by
      refine Eq.trans (hγ 0) (funext fun q => ?_)
      show A.1 ((Φ 0).toDiffeomorph q) ∘L mfderiv P.IQ P.IQ (Φ 0).toDiffeomorph q =
        A.1 q ∘L mfderiv P.IQ P.IQ id q
      rw [show ((Φ 0).toDiffeomorph : P.bundle.E → P.bundle.E) = id from funext hΦ]
      rfl
    exact Subtype.ext (Eq.trans h (Eq.symm (SurfaceBundle.IsPullback.refl A)))
  exact ⟨γ, h0, fun t => h0.symm ▸ hγ t⟩

/-- The velocity of a smooth path of gauge transformations from the identity is a section of the
adjoint bundle. -/
theorem exists_velocity (A : P.Connection)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      (fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2))
    (h0 : ∀ q, (Φ 0).toDiffeomorph q = q) :
    ∃ ζ : P.bundle.E → GroupLieAlgebra I G, ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) ∧
      (∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) ∧ HasVelocity Φ ζ := by
  have hΦ' : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ) := hΦ
  refine ⟨fun q => gaugeVelocity A Φ (0, q), (contMDiff_gaugeVelocity A hΦ').comp
    (contMDiff_const.prodMk contMDiff_id), fun g q => gaugeVelocity_smul hΦ' g 0 q, hΦ', h0,
    fun q => ?_⟩
  -- the velocity is vertical
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  have key : ∀ (p : P.bundle.E) (u : P.EQ), p = q →
      (mfderiv P.IQ (𝓡 2) P.bundle.proj p u : EuclideanSpace ℝ (Fin 2)) = 0 →
      u = (mfderiv I P.IQ (fun g : G => op g • q) 1 (A.1 p u) : P.EQ) := by
    rintro _ u rfl hu
    obtain ⟨η, hη⟩ := SurfaceBundle.exists_eq_mfderiv_orbit _ hu
    have h : A.1 _ u = η := (congrArg (fun x : P.EQ => A.1 _ x) hη.symm).trans (hA.vertical _ η)
    exact hη.symm.trans (congrArg (fun x : GroupLieAlgebra I G =>
      (mfderiv I P.IQ (fun g : G => op g • _) 1 x : P.EQ)) h.symm)
  have hd := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := fun t => (Φ t).toDiffeomorph q)
    (0 : ℝ) (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
    ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) rfl (1 : ℝ)
  rw [show (P.bundle.proj ∘ fun t => (Φ t).toDiffeomorph q) = fun _ => P.bundle.proj q from
    funext fun t => (Φ t).proj_apply q, mfderiv_const] at hd
  refine (key _ _ (h0 q) hd.symm).trans ?_
  exact congrArg (fun x : P.EQ => (mfderiv I P.IQ (fun g : G => op g • q) 1
    (A.1 (gaugePathMap Φ (0, q)) x) : P.EQ)) (mfderiv_gaugePathMap_line hΦ' 0 q).symm

/-- The derivative of the pullbacks of a connection is the covariant derivative of the velocity. -/
theorem HasVelocity.variation_eq [FiniteDimensional ℝ E] {ζ : P.bundle.E → GroupLieAlgebra I G}
    (h : HasVelocity Φ ζ) {γ : ℝ → P.Connection} (hγ : ∀ t, P.IsPullback (Φ t) (γ t) (γ 0))
    {a : P.Variation} (ha : P.HasVariation γ 0 1 a) (q : P.bundle.E) (w : TangentSpace P.IQ q) :
    a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q w) +
      ⁅(γ 0).1 q w, ζ q⁆ := by
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth (γ 0).1 := (γ 0).2
  have key : ∀ (q p : P.bundle.E) (v : P.EQ), p = q →
      v = (mfderiv I P.IQ (fun g : G => op g • q) 1 (ζ q) : P.EQ) → (γ 0).1 p v = ζ q := by
    rintro q _ _ rfl rfl
    exact hA.vertical _ _
  rw [show ζ = fun q => gaugeVelocity (γ 0) Φ (0, q) from funext fun q =>
    (key q _ _ (h.zero_apply q)
      ((mfderiv_gaugePathMap_line h.contMDiff 0 q).trans (h.mfderiv_eq q))).symm]
  exact variation_gaugePath h.contMDiff hγ ha q w

end FurtherTheorems.ChernSimonsMomentMap
