/-
The derivative of the integral of the curvature against a section of the adjoint bundle.
-/
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvaturePairing

/-!
# The moment map and the two-form

For a section `ζ` of the adjoint bundle the function `μ_ζ(A) = 2 ∫ ⟨Ω(A), ζ⟩` of the connections
is a quadratic polynomial, with the derivative `a ↦ ω(d_A ζ, a)` for the two-form
`ω = -2 ∫ ⟨a ∧ b⟩`.

## Main results

* `FurtherTheorems.ClassicalChernSimons.exists_covariantDerivative`: the variation `d_A ζ`.
* `FurtherTheorems.ClassicalChernSimons.hasDerivAt_integral_curvaturePairing`: the differential.
* `FurtherTheorems.ClassicalChernSimons.curvaturePairing_pullback`: equivariance.
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [IsTopologicalGroup G] in
/-- The covariant derivative `d_A ζ = dζ + [A, ζ]` of a section of the adjoint bundle is a
variation. -/
theorem exists_covariantDerivative (A : P.Connection) {ζ : P.bundle.E → GroupLieAlgebra I G}
    (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) :
    ∃ a : P.Variation, ∀ q (u : TangentSpace P.IQ q), a.1 q u =
      @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q u) +
        ⁅A.1 q u, ζ q⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
  let dζ (q : P.bundle.E) : P.EQ →L[ℝ] E := mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q
  let η (q : P.bundle.E) : TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G :=
    (show P.EQ →L[ℝ] E from dζ q + B.flip (@id E (ζ q)) ∘L (show P.EQ →L[ℝ] E from A.1 q))
  refine ⟨⟨η, SurfaceBundle.mem_direction_of_contMDiff A ?_ (fun g q u => ?_) fun q X => ?_⟩,
    fun q u => rfl⟩
  · exact ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
      (hζ.contMDiff_tangentMap le_rfl)).add ((B.contMDiff.comp A.2.contMDiff).clm_apply
        (hζ.comp (contMDiff_proj (TangentSpace P.IQ))))
  · have hR : MDifferentiableAt P.IQ P.IQ (fun r : P.bundle.E => op g • r) q :=
      (P.isSmooth.contMDiff_smul.comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    let L : E →L[ℝ] E := LieGroup.adjoint I G g⁻¹
    have h1 := mfderiv_comp_apply_of_eq (g := fun q => @id E (ζ q))
      (f := fun r : P.bundle.E => op g • r) q (hζ.mdifferentiableAt (by simp)) hR rfl u
    have h2 := mfderiv_comp_apply_of_eq (g := L) (f := fun q => @id E (ζ q)) q
      L.differentiableAt.mdifferentiableAt (hζ.mdifferentiableAt (by simp)) rfl u
    rw [show ((fun q => @id E (ζ q)) ∘ fun r : P.bundle.E => op g • r) =
      L ∘ fun q => @id E (ζ q) from funext fun r => hζg g r, h2, mfderiv_eq_fderiv, L.fderiv] at h1
    have h3 : ⁅A.1 (op g • q) (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op g • r) q u),
        ζ (op g • q)⁆ = LieGroup.adjoint I G g⁻¹ ⁅A.1 q u, ζ q⁆ := by
      rw [A.2.equivariant, hζg, LieGroup.adjoint_lie]
    exact (congrArg₂ (fun x y : E => x + y) h1.symm h3).trans (L.map_add _ _).symm
  · have h1 := mfderiv_comp_apply_of_eq (g := fun q => @id E (ζ q)) (f := fun a : G => op a • q) 1
      (hζ.mdifferentiableAt (x := q) (by simp))
      ((P.isSmooth.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) (by simp) X
    rw [show ((fun q => @id E (ζ q)) ∘ fun a : G => op a • q) =
      fun a : G => @id E (LieGroup.adjoint I G a⁻¹ (ζ q)) from funext fun a => hζg a q] at h1
    have h2 : ⁅A.1 q (mfderiv I P.IQ (fun a : G => op a • q) 1 X), ζ q⁆ = ⁅X, ζ q⁆ := by
      rw [A.2.vertical]
    exact (congrArg₂ (fun x y : E => x + y)
      (h1.symm.trans (LieGroup.mfderiv_adjoint_inv_apply I X (ζ q))) h2).trans
        (neg_add_cancel (@id E (⁅X, ζ q⁆ : GroupLieAlgebra I G)))

omit [FiniteDimensional ℝ E] in
/-- The identity behind the derivative of the moment map, for a symmetric invariant pairing `B` and
a skew bracket `L`. -/
theorem moment_algebra {B : E →L[ℝ] E →L[ℝ] ℝ} {L : E →L[ℝ] E →L[ℝ] E}
    (hB : ∀ x y, B x y = B y x) (hL : ∀ x y, L y x = -L x y)
    (hBL : ∀ x y z, B x (L y z) = B (L x y) z) (x y p q z du dv da k : E) :
    B (k + da + (L (x + p) (y + q) - L x y)) z - B k z =
      (B du q - B dv p + B z da) - (2 : ℝ)⁻¹ *
        ((B (du + L x z) q - B (dv + L y z) p) +
          (B (du + L (x + p) z) q - B (dv + L (y + q) z) p)) := by
  have h : ∀ a b, B (L a z) b = -B (L a b) z := fun a b => by
    rw [hL z a, map_neg, neg_apply, ← hBL, hB]
  simp only [map_add, map_sub, add_apply, sub_apply, h, hL p y, hL q p, hB da z,
    map_neg, neg_apply]
  ring

omit [IsTopologicalGroup G] in
/-- **The moment map on two connections** `A` and `A + a`: the difference of the values at `ζ` is
the mean of `ω(d_A ζ, a)` and `ω(d_{A + a} ζ, a)`. -/
theorem integral_curvaturePairing_sub {pol : LieGroup.InvariantQuadraticForm I G}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol w)
    {A A' : P.Connection} {a c c' : P.Variation} (ha : ∀ q, A'.1 q = A.1 q + a.1 q)
    {ζ : P.bundle.E → GroupLieAlgebra I G}
    (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q))
    (hc : ∀ q (u : TangentSpace P.IQ q), c.1 q u =
      @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q u) + ⁅A.1 q u, ζ q⁆)
    (hc' : ∀ q (u : TangentSpace P.IQ q), c'.1 q u =
      @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q u) + ⁅A'.1 q u, ζ q⁆)
    {β β' : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 2) β) (hβ' : Manifold.IsSmoothForm (𝓡 2) β')
    (hβA : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ q])
    (hβA' : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β' (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        pol.1 ![LieGroup.curvatureForm I P.IQ A'.1 q u v, ζ q])
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    2 * Manifold.chainIntegral (𝓡 2) β' y.chain - 2 * Manifold.chainIntegral (𝓡 2) β y.chain =
      (w c a + w c' a) / 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set B := invariantPairing pol with hB
  have hΛ : Manifold.IsSmoothForm P.IQ fun q =>
      (B (@id E (ζ q))).compContinuousAlternatingMap (variationForm a q) :=
    Manifold.IsSmoothForm.bilinear_comp B hζ (isSmoothForm_variationForm a)
  obtain ⟨θ, hθ, hπ⟩ := exists_descendedForm hΛ fun q g u u' hu => by
    show B (@id E (ζ (op g • q))) (a.1 (op g • q) (u' 0)) = B (@id E (ζ q)) (a.1 q (u 0))
    rw [SurfaceBundle.variation_apply_congr a q g (u 0) (u' 0) (hu 0), hζg g q]
    exact invariantPairing_adjoint pol g⁻¹ (ζ q) (a.1 q (u 0))
  have hform : β' - β = Manifold.extDeriv (𝓡 2) θ -
      (2 : ℝ)⁻¹ • (surfaceForm pol c a + surfaceForm pol c' a) := by
    refine surfaceForm_ext fun q u v => ?_
    have hd := congrArg (fun T : P.EQ [⋀^Fin 2]→L[ℝ] ℝ => T ![u, v])
      (congrFun (Manifold.extDeriv_pullback hθ P.isSmooth.contMDiff_proj) q)
    rw [hπ] at hd
    have hdΛ := Manifold.extDeriv_bilinear_comp_apply B (f := fun q => @id E (ζ q))
      (hζ.mdifferentiableAt (x := q) (by simp))
      (isSmoothForm_variationForm a |>.differentiableWithinAt q) ![u, v]
    rw [Fin.sum_univ_two] at hdΛ
    have hk := Universal.curvatureForm_eq_extDeriv A.1 q u v
    have hk' := Universal.curvatureForm_eq_extDeriv A'.1 q u v
    have he : LieGroup.oneForm A'.1 = LieGroup.oneForm A.1 + variationForm a := funext fun q => by
      rw [LieGroup.oneForm, ha]
      rfl
    rw [he, Manifold.extDeriv_add (LieGroup.isSmoothForm_oneForm A.2.contMDiff)
      (isSmoothForm_variationForm a), ha] at hk'
    show β' _ _ - β _ _ = Manifold.extDeriv (𝓡 2) θ _ _ -
      (2 : ℝ)⁻¹ * (surfaceForm pol c a _ _ + surfaceForm pol c' a _ _)
    rw [hβA, hβA', surfaceForm_proj, surfaceForm_proj, bracketForm_apply, bracketForm_apply, hc, hc,
      hc', hc', ha]
    let L : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
    have key := moment_algebra (B := B) (L := L) (invariantPairing_comm pol)
      Universal.lieBracketCLM_skew (Universal.trCLM_lie pol) (@id E (A.1 q u)) (@id E (A.1 q v))
      (@id E (a.1 q u)) (@id E (a.1 q v)) (@id E (ζ q))
      (@id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q u))
      (@id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q v))
      (Manifold.extDeriv P.IQ (variationForm a) q ![u, v])
      (@id E (LieGroup.curvatureForm I P.IQ A.1 q u v))
    have hΩ : @id E (LieGroup.curvatureForm I P.IQ A'.1 q u v) =
        @id E (LieGroup.curvatureForm I P.IQ A.1 q u v) +
          Manifold.extDeriv P.IQ (variationForm a) q ![u, v] +
          (L (@id E (A.1 q u) + @id E (a.1 q u)) (@id E (A.1 q v) + @id E (a.1 q v)) -
            L (@id E (A.1 q u)) (@id E (A.1 q v))) := by
      have h : ∀ d e l m : E, d + e + l = d + m + e + (l - m) := fun d e l m => by abel
      rw [hk, hk']
      exact h _ _ _ _
    rw [← hΩ] at key
    refine key.trans (congrArg₂ (fun x y : ℝ => x - (2 : ℝ)⁻¹ * y) ?_ rfl)
    refine Eq.trans ?_ ((hdΛ.symm.trans hd).trans (congrArg (Manifold.extDeriv (𝓡 2) θ
      (P.bundle.proj q)) (funext fun i => by fin_cases i <;> rfl)))
    show _ = ((-1 : ℤ) ^ 0 • B _ (a.1 q v) + (-1 : ℤ) ^ 1 • B _ (a.1 q u)) + _
    rw [pow_zero, pow_one, one_smul, neg_one_zsmul, ← sub_eq_add_neg]
    rfl
  have hw' : IsAtiyahBottForm P pol (-(-w)) := by rwa [neg_neg]
  have h1 := hw'.apply_eq c a y
  have h2 := hw'.apply_eq c' a y
  have hs := (isSmoothForm_surfaceForm pol c a).add (isSmoothForm_surfaceForm pol c' a)
  have h3 : β' + (2 : ℝ)⁻¹ • (surfaceForm pol c a + surfaceForm pol c' a) =
      β + Manifold.extDeriv (𝓡 2) θ := by
    rw [← sub_eq_iff_eq_add', add_sub_right_comm, hform, sub_add_cancel]
  have h4 := congrArg (fun η : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ =>
    Manifold.chainIntegral (𝓡 2) η y.chain) h3
  simp only [Manifold.chainIntegral_add hβ' (hs.const_smul _), Manifold.chainIntegral_add hβ
    hθ.extDeriv, Manifold.chainIntegral_const_smul, y.chainIntegral_extDeriv_eq_zero hθ,
    Manifold.chainIntegral_add (isSmoothForm_surfaceForm pol c a)
      (isSmoothForm_surfaceForm pol c' a)] at h4
  simp only [LinearMap.neg_apply] at h1 h2
  linarith

omit [IsTopologicalGroup G] in
/-- **The differential of the moment map.** Along a smooth path of connections with the derivative
`a` the function `2 ∫ ⟨Ω, ζ⟩` has the derivative `ω(d_A ζ, a)`. -/
theorem hasDerivAt_integral_curvaturePairing {pol : LieGroup.InvariantQuadraticForm I G}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol w)
    {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a c : P.Variation}
    (ha : P.HasVariation γ 0 1 a) {ζ : P.bundle.E → GroupLieAlgebra I G}
    (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q))
    (hc : ∀ q (u : TangentSpace P.IQ q), c.1 q u =
      @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) q u) +
        ⁅(γ 0).1 q u, ζ q⁆)
    {β : ℝ → (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡 2) (β t))
    (hβγ : ∀ t (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β t (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        pol.1 ![LieGroup.curvatureForm I P.IQ (γ t).1 q u v, ζ q])
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    HasDerivAt (fun t => 2 * Manifold.chainIntegral (𝓡 2) (β t) y.chain) (w c a) 0 := by
  have hw' : IsAtiyahBottForm P pol (-(-w)) := by rwa [neg_neg]
  choose d hd using fun t => exists_covariantDerivative (γ t) hζ hζg
  have hd0 : d 0 = c := Subtype.ext (funext fun q => ContinuousLinearMap.ext fun u =>
    (hd 0 q u).trans (hc q u).symm)
  let b (t : ℝ) : P.Variation :=
    ⟨(γ t).1 -ᵥ (γ 0).1, AffineSubspace.vsub_mem_direction (γ t).2 (γ 0).2⟩
  have hb : P.IsSmoothVariationFamily b :=
    ContMDiff.sub (G := E) hγ ((γ 0).2.contMDiff.comp contMDiff_snd)
  have hds : P.IsSmoothVariationFamily d := by
    let B : E →L[ℝ] E →L[ℝ] E := LieGroup.lieBracketCLM I G
    refine ContMDiff.congr (f := fun z : ℝ × TangentBundle P.IQ P.bundle.E =>
      @id E (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ q)) z.2.1 z.2.2) +
        B (@id E ((γ z.1).1 z.2.1 z.2.2)) (@id E (ζ z.2.1))) ?_ fun z => hd z.1 z.2.1 z.2.2
    exact (((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
      (hζ.contMDiff_tangentMap le_rfl)).comp contMDiff_snd).add
        ((B.contMDiff.comp hγ).clm_apply
          ((hζ.comp (contMDiff_proj (TangentSpace P.IQ))).comp contMDiff_snd))
  have hb' : ∀ q (x : TangentSpace P.IQ q),
      HasDerivAt (fun t : ℝ => @id E ((b (0 + t • 1)).1 q x)) (@id E (a.1 q x)) 0 := fun q x =>
    (ha q x).sub_const (@id E ((γ 0).1 q x))
  have hval : ∀ t, 2 * Manifold.chainIntegral (𝓡 2) (β t) y.chain =
      2 * Manifold.chainIntegral (𝓡 2) (β 0) y.chain + (w c (b t) + w (d t) (b t)) / 2 := by
    intro t
    rw [← integral_curvaturePairing_sub hw (A := γ 0) (A' := γ t) (a := b t) (c := c) (c' := d t)
      (fun q => (add_sub_cancel ((γ 0).1 q) ((γ t).1 q)).symm) hζ hζg hc (hd t) (hβ 0) (hβ t)
      (hβγ 0) (hβγ t) y, add_sub_cancel]
  obtain ⟨e, he⟩ := SurfaceBundle.exists_variation_hasDerivAt (γ 0) hds
  have hcs : P.IsSmoothVariationFamily fun _ : ℝ => c :=
    (SurfaceBundle.variation_contMDiff c).comp contMDiff_snd
  have h1 := (((hw'.contDiff hcs hb).differentiable (by simp)) 0).hasDerivAt
  have h2 := (((hw'.contDiff hds hb).differentiable (by simp)) 0).hasDerivAt
  rw [← fderiv_apply_one_eq_deriv, hw'.fderiv_apply hcs hb (a' := 0)
    (fun q x => hasDerivAt_const _ _) hb'] at h1
  rw [← fderiv_apply_one_eq_deriv, hw'.fderiv_apply hds hb (he 0 1) hb', hd0] at h2
  have hb0 : b 0 = 0 := Subtype.ext (sub_self (γ 0).1)
  have h3 := ((h1.add h2).neg.div_const 2).const_add
    (2 * Manifold.chainIntegral (𝓡 2) (β 0) y.chain)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [hval t, Pi.add_apply, Pi.neg_apply, LinearMap.neg_apply]
    ring
  · simp only [hb0, map_zero, LinearMap.neg_apply]
    ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **The moment map is equivariant**: the pairing of the curvature of `φ^*A` with `ζ ∘ φ` is that
of the curvature of `A` with `ζ`. -/
theorem curvaturePairing_pullback {pol : LieGroup.InvariantQuadraticForm I G} {φ : P.Gauge}
    {A A' : P.Connection} (h : P.IsPullback φ A' A) {ζ : P.bundle.E → GroupLieAlgebra I G}
    {β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ q])
    (q : P.bundle.E) (u v : TangentSpace P.IQ q) :
    β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
      pol.1 ![LieGroup.curvatureForm I P.IQ A'.1 q u v, ζ (φ.toDiffeomorph q)] := by
  have hd : ∀ u : TangentSpace P.IQ q,
      (mfderiv P.IQ (𝓡 2) P.bundle.proj q u : EuclideanSpace ℝ (Fin 2)) =
        (mfderiv P.IQ (𝓡 2) P.bundle.proj (φ.toDiffeomorph q)
          (mfderiv P.IQ P.IQ φ.toDiffeomorph q u) : EuclideanSpace ℝ (Fin 2)) := fun u => by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj)
      (f := (φ.toDiffeomorph : P.bundle.E → P.bundle.E)) q
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) rfl u
    rwa [show (P.bundle.proj ∘ φ.toDiffeomorph) = P.bundle.proj from funext φ.proj_apply] at h
  have hφ := LieGroup.curvatureForm_comp_mfderiv φ.toDiffeomorph.contMDiff
    (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections A.2) q u v
  have e : A'.1 = fun p => A.1 (φ.toDiffeomorph p) ∘L mfderiv P.IQ P.IQ φ.toDiffeomorph p := h
  rw [e, hφ, ← hβ]
  have key : ∀ (x : P.surface.carrier) (a b c d : EuclideanSpace ℝ (Fin 2)),
      x = P.bundle.proj q → a = c → b = d → β (P.bundle.proj q) ![a, b] = β x ![c, d] := by
    rintro _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ (φ.proj_apply q) (hd u) (hd v)

end FurtherTheorems.ClassicalChernSimons
