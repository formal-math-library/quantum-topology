/-
Smooth rational surgery on a knot of the 3-sphere and oriented Dehn surgery.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.Other.Proofs.Lemmas.Knot.Seifert.TubeGerm
import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport

/-!
# Smooth rational surgery is oriented Dehn surgery

`Canon.IsSmoothRationalSurgery o K p q` says that an oriented manifold is the result of surgery
with coefficient `p / q` on a knot `K` of the 3-sphere, by an open gluing along some Seifert-framed
tube.  `Manifold3.IsOrientedDehnSurgery` is surgery on an oriented 3-manifold along a given tube of
a link.  The two agree for the tubes of `K` whose parallel is null-homologous in the complement.

## Main results

* `Published2.Links.Manifold3.isSmoothRationalSurgery_carrier_iff`: for a knot and any such tube.
* `Published2.Links.Manifold3.isSmoothRationalSurgery_iff`: for an arbitrary subset `K`.
* `Published2.Links.Manifold3.t2Space_of_isRationalSurgeryGluing`: the surgered manifold is
  Hausdorff, which the first notion does not ask.
-/

noncomputable section

open Module Set Topology Function
open scoped Manifold ContDiff

namespace Published2.Links.Manifold3

open Canon (unroll IsOrientedTube SphereThree)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Canon.ManifoldOrientation (𝓡 3) N} {K : Set SphereThree} {p q : ℤ}
  {τ : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N} {ψ : SphereThree → N}

/-- The change of coordinates of a punctured solid torus near `(0, 1)` given by the integral
matrix with columns `(e, f)` and `(q, p)` on the angles. -/
private def angleChange (e f p q : ℤ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (e * x.1 + q * Complex.imCLM (Complex.log x.2),
    Complex.exp (Complex.ofRealCLM (Complex.reCLM (Complex.log x.2)) +
      Complex.ofRealCLM (f * x.1 + p * Complex.imCLM (Complex.log x.2)) * Complex.I))

/-- Near `(0, 1)` the change of coordinates is smooth with Jacobian determinant that of the
matrix. -/
private theorem contDiffAt_angleChange (e f p q : ℤ) :
    ContDiffAt ℝ ∞ (angleChange e f p q) ((0 : ℝ), (1 : ℂ)) ∧
      (fderiv ℝ (angleChange e f p q) ((0 : ℝ), (1 : ℂ))).det = e * p - q * f := by
  have hlog : HasFDerivAt (fun x : ℝ × ℂ => Complex.log x.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) ((0 : ℝ), (1 : ℂ)) := by
    have h1 := (Complex.hasStrictDerivAt_log (x := (1 : ℂ))
        (by simp)).hasStrictFDerivAt.restrictScalars ℝ
    have h2 := h1.comp ((0 : ℝ), (1 : ℂ))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (1 : ℂ))))
    refine h2.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have him := Complex.imCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) hlog
  have hre := Complex.reCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) hlog
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (1 : ℂ)))).const_mul (e : ℝ)).add
    (him.const_mul (q : ℝ))
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (1 : ℂ)))).const_mul (f : ℝ)).add
    (him.const_mul (p : ℝ))
  have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) h2).mul_const Complex.I)).cexp
  have hd : HasFDerivAt (angleChange e f p q) _ ((0 : ℝ), (1 : ℂ)) := h1.prodMk h3
  constructor
  · have hlog' : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => Complex.log x.2) ((0 : ℝ), (1 : ℂ)) :=
      ((Complex.contDiffAt_log (by simp)).restrict_scalars ℝ).comp _ contDiffAt_snd
    have him' := Complex.imCLM.contDiff.contDiffAt.comp ((0 : ℝ), (1 : ℂ)) hlog'
    have hre' := Complex.reCLM.contDiff.contDiffAt.comp ((0 : ℝ), (1 : ℂ)) hlog'
    refine ((contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul him')).prodMk ?_
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hre').add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul him'))).mul
          contDiffAt_const)).cexp
  · rw [hd.fderiv, ContinuousLinearMap.det, _root_.Manifold3.det_eq_det_matrix,
      Matrix.det_fin_three]
    simp [_root_.Manifold3.realComplexBasis_repr_zero, _root_.Manifold3.realComplexBasis_repr_one,
      _root_.Manifold3.realComplexBasis_repr_two, _root_.Manifold3.realComplexBasis_zero,
      _root_.Manifold3.realComplexBasis_one, _root_.Manifold3.realComplexBasis_two]

/-- The complement of the knot is embedded by the complement map of a surgery gluing. -/
private theorem isOpenEmbedding_compl (g : Canon.IsRationalSurgeryGluing o K p q τ σ ψ)
    (hτ : IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K τ) :
    IsOpenEmbedding (fun y : hτ.link.complement => ψ y) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : hτ.link.complement => ψ y := by
  have hKc : IsOpen Kᶜ := by
    rw [← hτ.carrier_link]
    exact hτ.link.complement.isOpen
  have hmem : ∀ {y : SphereThree}, y ∈ hτ.link.complement ↔ y ∉ K := fun {y} => by
    show y ∈ hτ.link.carrierᶜ ↔ _
    rw [hτ.carrier_link]; rfl
  have hat : ∀ {y : SphereThree}, y ∉ K → ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun {y} hy =>
    g.contMDiffOn.contMDiffAt (hKc.mem_nhds hy)
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : hτ.link.complement => ψ y := fun y =>
    (hat (hmem.1 y.2)).comp y contMDiff_subtype_val.contMDiffAt
  have hloc : ∀ y : hτ.link.complement,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : hτ.link.complement => ψ y) y := by
    intro y
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun z => he.contMDiffAt) ?_
    rw [show (fun z : hτ.link.complement => ψ z) = ψ ∘ Subtype.val from rfl,
      mfderiv_comp y ((hat (hmem.1 y.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact (g.orientation y (hmem.1 y.2)).bijective
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap he.continuous
    (fun y z e => Subtype.ext (g.injOn (hmem.1 y.2) (hmem.1 z.2) e))
    (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ _ from hloc).isLocalHomeomorph.isOpenMap, he⟩

/-- The result of smooth rational surgery is Hausdorff, though this is not asked of it. -/
theorem t2Space_of_isRationalSurgeryGluing (g : Canon.IsRationalSurgeryGluing o K p q τ σ ψ) :
    T2Space N := by
  obtain ⟨hτ, -⟩ := g.tube
  obtain ⟨hemb, -⟩ := isOpenEmbedding_compl g hτ
  have hcl : IsClosed K := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hmem : ∀ {y : SphereThree}, y ∈ hτ.link.complement ↔ y ∉ K := fun {y} => by
    show y ∈ hτ.link.carrierᶜ ↔ _
    rw [hτ.carrier_link]; rfl
  have hψ : ∀ W, IsOpen W → W ⊆ Kᶜ → IsOpen (ψ '' W) := fun W hW hsub => by
    have h : ψ '' W = (fun y : hτ.link.complement => ψ y) '' (Subtype.val ⁻¹' W) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hmem.2 (hsub hy)⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [h]
    exact hemb.isOpenMap _ (hW.preimage continuous_subtype_val)
  have hσ := g.newTube_isOpenEmbedding
  have hcore : ∀ a y, y ∉ K → ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧
      σ (a, 0) ∈ U ∧ ψ y ∈ V ∧ Disjoint U V := fun a y hy => by
    obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, 0 < ε ∧ y ∉ τ '' (univ ×ˢ Metric.closedBall 0 ε) := by
      by_cases h : ∃ x, τ x = y
      · obtain ⟨⟨b, z⟩, rfl⟩ := h
        have hz : z ≠ 0 := fun h0 => hy (hτ.range_core ▸ ⟨b, by rw [h0]⟩)
        refine ⟨‖z‖ / 2, by positivity, fun ⟨x, hx, e⟩ => ?_⟩
        obtain rfl := hτ.isOpenEmbedding.injective e
        have := norm_pos_iff.2 hz
        linarith [mem_closedBall_zero_iff.1 hx.2]
      · exact ⟨1, one_pos, fun ⟨x, _, e⟩ => h ⟨x, e⟩⟩
    have hC : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 ε)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        hτ.isOpenEmbedding.continuous).isClosed
    refine ⟨_, _, hσ.isOpenMap _ (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ε))),
      hψ _ (hcl.isOpen_compl.inter hC.isOpen_compl) inter_subset_left,
      ⟨_, ⟨mem_univ _, Metric.mem_ball_self hε⟩, rfl⟩, ⟨y, ⟨hy, hεy⟩, rfl⟩, ?_⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨b, z⟩, ⟨-, hz⟩, rfl⟩ ⟨y', ⟨hy', hyC⟩, e⟩
    by_cases h0 : z = 0
    · subst h0
      exact (g.image_compl.subset ⟨y', hy', e⟩) ⟨b, rfl⟩
    · obtain ⟨e', f', -, hglue⟩ := g.gluing
      have hz' : z = (‖z‖ : ℂ) * Circle.exp z.arg := by
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      have h1 := hglue b (Circle.exp z.arg) ‖z‖ (norm_pos_iff.2 h0)
      rw [← hz'] at h1
      rw [h1] at e
      refine hyC ⟨_, ⟨mem_univ _, ?_⟩, (g.injOn hy' (hτ.notMem ?_) e).symm⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          norm_norm]
        exact (mem_ball_zero_iff.1 hz).le
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) (Circle.coe_ne_zero _)
  refine ⟨fun x y hxy => ?_⟩
  have hcov : ∀ x, (∃ y, y ∉ K ∧ ψ y = x) ∨ ∃ a : Circle, σ (a, 0) = x := fun x => by
    by_cases h : x ∈ range fun z : Circle => σ (z, 0)
    · exact .inr h
    · exact .inl (g.image_compl.symm.subset h)
  rcases hcov x with ⟨y₁, h₁, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcov y with ⟨y₂, h₂, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := t2_separation fun e => hxy (congrArg ψ e)
    refine ⟨_, _, hψ _ (hU.inter hcl.isOpen_compl) inter_subset_right,
      hψ _ (hV.inter hcl.isOpen_compl) inter_subset_right, ⟨y₁, ⟨h1U, h₁⟩, rfl⟩,
      ⟨y₂, ⟨h2V, h₂⟩, rfl⟩, ?_⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨z', ⟨hz', hzK'⟩, e⟩
    exact disjoint_left.1 hUV hz (g.injOn hzK' hzK e ▸ hz')
  · obtain ⟨U, V, hU, hV, hbU, hyV, hUV⟩ := hcore b y₁ h₁
    exact ⟨V, U, hV, hU, hyV, hbU, hUV.symm⟩
  · exact hcore a y₂ h₂
  · obtain ⟨U, V, hU, hV, haU, haV, hUV⟩ :=
      t2_separation (x := (a, (0 : ℂ))) (y := (b, (0 : ℂ))) fun e => hxy (by rw [e])
    exact ⟨_, _, hσ.isOpenMap U hU, hσ.isOpenMap V hV, ⟨_, haU, rfl⟩, ⟨_, haV, rfl⟩,
      disjoint_image_of_injective hσ.injective hUV⟩

/-- A smooth surgery gluing with coefficient `p / q` exhibits oriented Dehn surgery with that
coefficient along its tube, with the angle unrolled. -/
theorem isOrientedDehnSurgery_of_isRationalSurgeryGluing
    (g : Canon.IsRationalSurgeryGluing o K p q τ σ ψ)
    (hτ : IsOrientedTube (Canon.ManifoldOrientation.sphere 3) K τ) :
    _root_.Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) hτ.tube ![p] ![q]
      (Manifold.Orientation.ofOther o) := by
  set o₁ := Manifold.sphereOrientation 3
  have ho₁ : o₁ = Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3) := by
    rw [← Manifold.toOther_sphereOrientation, Manifold.Orientation.ofOther_toOther]
  set o₂ := Manifold.Orientation.ofOther o
  have hpres : hτ.tube.PreservesOrientation o₁ := ho₁ ▸ hτ.preservesOrientation_tube
  obtain ⟨hemb, he⟩ := isOpenEmbedding_compl g hτ
  obtain ⟨a, b, hab, hglue⟩ := g.gluing
  have hKc : IsOpen Kᶜ := by
    rw [← hτ.carrier_link]
    exact hτ.link.complement.isOpen
  have hmem : ∀ {y : SphereThree}, y ∈ hτ.link.complement ↔ y ∉ K := fun {y} => by
    show y ∈ hτ.link.carrierᶜ ↔ _
    rw [hτ.carrier_link]; rfl
  have hat : ∀ {y : SphereThree}, y ∉ K → ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun {y} hy =>
    g.contMDiffOn.contMDiffAt (hKc.mem_nhds hy)
  have hor : ∀ {y : SphereThree}, y ∉ K → o₁.PreservesAt o₂ ψ y := fun {y} hy => by
    refine (o₁.preservesAt_iff_other o₂ ψ y).2 ?_
    rw [ho₁]
    exact g.orientation y hy
  have hσs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (unroll σ) := by
    have h := fun p =>
      (Canon.isLocalDiffeomorphAt_unroll g.newTube_isLocalDiffeomorph p).contMDiffAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hσb : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (unroll σ) p) := fun p => by
    have h : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (unroll σ) p) :=
      ((Canon.isLocalDiffeomorphAt_unroll g.newTube_isLocalDiffeomorph
        p).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  -- the gluing in the angles
  have hpow : ∀ (m : ℤ) (x : ℝ), Circle.exp x ^ m = Circle.exp (m * x) := fun m x =>
    (Circle.exp_intCast_mul _ _).symm
  have hang : ∀ t u θ : ℝ, unroll σ (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      ψ (unroll τ ((q : ℝ) * θ + (a : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (b : ℝ) * t : ℝ) : ℂ) * Complex.I))) := by
    intro t u θ
    have h := hglue (Circle.exp t) (Circle.exp θ) (Real.exp u) (Real.exp_pos u)
    rw [hpow, hpow, hpow, hpow, ← Circle.exp_add, ← Circle.exp_add] at h
    have hpolar : ∀ x : ℝ, ((Real.exp u : ℂ) * (Circle.exp x : ℂ)) =
        Complex.exp ((u : ℂ) + (x : ℂ) * Complex.I) := fun x => by
      rw [Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
    rw [hpolar, hpolar] at h
    rw [add_comm ((q : ℝ) * θ), add_comm ((p : ℝ) * θ)]
    exact h
  refine ⟨t2Space_of_isRationalSurgeryGluing g, hpres, fun y => ψ y, fun _ => unroll σ,
    fun _ => b, fun _ => a, hemb, he,
    ⟨o₁.restrictOpens _, o₁.restrictOpens_preserves _, fun y => ?_⟩, fun _ => hσs, fun _ => ?_,
    ?_, fun i => ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (o' := o₁) (g := ψ) (hor (hmem.1 y.2))
      (o₁.restrictOpens_preserves _ y) ((hat (hmem.1 y.2)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  · intro x
    show Manifold.Orientation.PreservesAt _ o₂ (unroll σ) x
    refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun q _ => (hσs.of_le (by simp)).contMDiffAt) (fun q _ => hσb q)
      (x₀ := ((0 : ℝ), (1 : ℂ))) (mem_univ _) ?_ (mem_univ x)
    obtain ⟨hG, hdet⟩ := contDiffAt_angleChange a b p q
    have hG0 : angleChange a b p q ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (1 : ℂ)) := by
      simp [angleChange]
    have hy : unroll τ (angleChange a b p q ((0 : ℝ), (1 : ℂ))) ∉ K := by
      rw [hG0]; exact hτ.notMem one_ne_zero
    have hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        _root_.Manifold3.stdOrientationRealComplex).PreservesAt
        o₁ (unroll τ ∘ angleChange a b p q) ((0 : ℝ), (1 : ℂ)) :=
      Manifold.Orientation.PreservesAt.comp (hpres 0 _)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
          rw [hdet]
          exact_mod_cast hab ▸ one_pos))
        (((hτ.tube.contMDiff_self 0) _).mdifferentiableAt (by simp))
        ((hG.contMDiffAt).mdifferentiableAt (by simp))
    have hψ := Manifold.Orientation.PreservesAt.comp (g := ψ) (f := unroll τ ∘ angleChange a b p q)
      (x := ((0 : ℝ), (1 : ℂ))) (hor hy) hT
      ((hat hy).mdifferentiableAt (by simp))
      ((((hτ.tube.contMDiff_self 0) _).mdifferentiableAt (by simp)).comp ((0 : ℝ), (1 : ℂ))
        ((hG.contMDiffAt).mdifferentiableAt (by simp)))
    refine hψ.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), (1 : ℂ)).2 ≠ 0 from one_ne_zero)] with x hx
    have h := hang x.1 (Complex.log x.2).re (Complex.log x.2).im
    rw [Complex.re_add_im, Complex.exp_log hx] at h
    refine Eq.symm (h.trans (congrArg (fun y => ψ (unroll τ y)) (Prod.ext ?_ ?_)))
    · simp [angleChange, add_comm]
    · simp [angleChange, add_comm]
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range fun z : Circle => σ (z, 0)
    · obtain ⟨z, rfl⟩ := hx
      exact Or.inr (mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), 0),
        congrArg σ (Prod.ext (Circle.exp_arg z) rfl)⟩)
    · obtain ⟨y, hy, rfl⟩ := g.image_compl.symm.subset hx
      exact Or.inl ⟨⟨y, hmem.2 hy⟩, rfl⟩
  · obtain rfl := Subsingleton.elim i 0
    simpa using hab
  · intro i y t u θ hy
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg ψ hy).trans (hang t u θ).symm

/-- **Smooth rational surgery is oriented Dehn surgery along a zero-framed tube.**  The oriented
manifold `N` is the result of smooth surgery with coefficient `p / q` on the subset `K` of the
3-sphere exactly when `K` is the image of a smooth knot with a tubular neighbourhood `T`, whose
parallel is null-homologous in the complement, and `N` is obtained from the 3-sphere by oriented
Dehn surgery along `T` with coefficient `p / q`. -/
theorem isSmoothRationalSurgery_iff :
    Canon.IsSmoothRationalSurgery o K p q ↔
      ∃ (L : Knot.Link (𝓡 3) SphereThree 1) (T : Knot.Tube L), L.carrier = K ∧ T.IsZeroFramed ∧
        _root_.Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q]
          (Manifold.Orientation.ofOther o) := by
  constructor
  · rintro ⟨τ, σ, ψ, g⟩
    obtain ⟨hτ, h0⟩ := id g.tube
    have h := isOrientedDehnSurgery_of_isRationalSurgeryGluing g hτ
    refine ⟨hτ.link, hτ.tube, hτ.carrier_link, ?_, h⟩
    refine (hτ.tube.isZeroFramed_iff_isSeifertFramedTube h.2.1).2 fun i => ?_
    rw [hτ.range_link, hτ.circleTube_tube, Manifold.toOther_sphereOrientation]
    exact g.tube
  · rintro ⟨L, T, rfl, h0, h⟩
    exact h.isSmoothRationalSurgery h0

/-- **Smooth rational surgery on a knot does not depend on the zero-framed tube.**  Let `T` be a
zero-framed tubular neighbourhood of the knot `L` in the 3-sphere which preserves orientation.  The
oriented manifold `N` is the result of smooth surgery with coefficient `p / q` on the image of `L`
exactly when it is obtained by oriented Dehn surgery along `T` with coefficient `p / q`. -/
theorem isSmoothRationalSurgery_carrier_iff {L : Knot.Link (𝓡 3) SphereThree 1} {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (h0 : T.IsZeroFramed) :
    Canon.IsSmoothRationalSurgery o L.carrier p q ↔
      _root_.Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q]
        (Manifold.Orientation.ofOther o) := by
  refine ⟨fun ⟨τ, σ, ψ, g⟩ => ?_, fun h => h.isSmoothRationalSurgery h0⟩
  have hτ' := T.isSeifertFramedTube_sphere h0 hT
  obtain ⟨Φ, R, δ, hΦ, hΦK, hR, hδ, hgerm⟩ := g.tube.exists_diffeomorph_germ hτ'
  have hRR : ∀ x, R (R x) = x := by
    rcases hR with rfl | rfl
    · exact fun _ => rfl
    · exact fun x => by simp [Canon.tubeReversal_apply]
  have hRn : ∀ x, ‖(R x).2‖ = ‖x.2‖ := by
    rcases hR with rfl | rfl
    · exact fun _ => rfl
    · exact fun x => by simp [Canon.tubeReversal_apply]
  have g₁ := g.comp_diffeomorph Φ hΦ
  rw [hΦK] at g₁
  obtain ⟨σ', g₂⟩ := g₁.of_germ hτ' hR hδ fun x hx => by
    rw [comp_apply, hgerm _ (by rwa [hRn]), hRR]
  have hu : ∀ i, unroll (T.circleTube 0) = T i := fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact T.circleTube_comp_exp 0
  obtain ⟨hτo, -⟩ := hτ'
  exact (isOrientedDehnSurgery_of_isRationalSurgeryGluing g₂ hτo).of_tube_eq
    (Knot.Link.ext fun i t => (congrFun (hu i) (t, 0)).trans (T.core i t)) fun i x =>
      congrFun (hu i) x

end Published2.Links.Manifold3
