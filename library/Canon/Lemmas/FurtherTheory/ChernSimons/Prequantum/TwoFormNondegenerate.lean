/-
Nondegeneracy of the two-form on the variations of connections.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.ChernSimons.Prequantum.TwoForm
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Nondegeneracy of the two-form

Near a point the products of a cutoff function, the differential of a coordinate of the surface
and a fixed element of the Lie algebra, moved by a trivialisation, are variations, and their
multiples by functions of the surface are variations too. So a variation orthogonal to all
variations pairs pointwise to zero with them, and is zero when the invariant form is
nondegenerate.

## Main results

* `ChernSimons.exists_coordinateVariation`: the variations supported near a point.
* `ChernSimons.IsAtiyahBottForm.eq_zero_of_forall`: nondegeneracy.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- At a point `q₀` there are, for each coordinate `i` of the surface and each `Z` in the Lie
algebra, variations `η f`, one for each function `f` of the surface, with `η f = f • η 1` and
`η 1` equal to `(dπ)ᵢ • Z` at `q₀`. -/
theorem exists_coordinateVariation (A : P.Connection) (q₀ : P.bundle.E) (i : Fin 2)
    (Z : GroupLieAlgebra I G) :
    ∃ η : (f : P.surface.carrier → ℝ) → ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → P.Variation,
      (∀ f hf q (u : TangentSpace P.IQ q),
        (η f hf).1 q u = f (P.bundle.proj q) • (η (fun _ => 1) contMDiff_const).1 q u) ∧
      ∀ u : TangentSpace P.IQ q₀, (η (fun _ => 1) contMDiff_const).1 q₀ u =
        (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv P.IQ (𝓡 2) P.bundle.proj q₀ u)) i • Z := by
  classical
  obtain ⟨e, hb, heq, hes, -⟩ := P.isSmooth.exists_trivialization (P.bundle.proj q₀)
  set x₀ := P.bundle.proj q₀ with hx₀
  obtain ⟨χ, -, hχe⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x₀).mem_iff).1
    (e.open_baseSet.mem_nhds hb)
  set τ : P.bundle.E → G := fun q => (e q).2 with hτ
  set Y : GroupLieAlgebra I G := LieGroup.adjoint I G (τ q₀) Z with hY
  set g : P.surface.carrier → ℝ := fun y =>
    χ y • (@id (EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀ y)) i with hg
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g := χ.contMDiff_smul
    (g := fun y => (@id (EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀ y)) i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  set gπ : P.bundle.E → ℝ := fun q => g (P.bundle.proj q) with hgπdef
  have hgπ : ContMDiff P.IQ 𝓘(ℝ, ℝ) ∞ gπ := hgs.comp P.isSmooth.contMDiff_proj
  have hτs : ContMDiffOn P.IQ I ∞ τ e.source := contMDiff_snd.comp_contMDiffOn hes
  have hAd : ∀ (a b : G) (X : GroupLieAlgebra I G), @id E (LieGroup.adjoint I G (a * b) X) =
      @id E (LieGroup.adjoint I G a (LieGroup.adjoint I G b X)) := fun a b X =>
    LinearMap.congr_fun (map_mul (LieGroup.adRepresentation I G) a b) X
  let k (f : P.surface.carrier → ℝ) (q : P.bundle.E) : E :=
    (f (P.bundle.proj q) * χ (P.bundle.proj q)) • @id E (LieGroup.adjoint I G (τ q)⁻¹ Y)
  have hk : ∀ f, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → ContMDiff P.IQ 𝓘(ℝ, E) ∞ (k f) := by
    intro f hf q
    by_cases hq : P.bundle.proj q ∈ tsupport χ
    · have hs : q ∈ e.source := e.mem_source.mpr (hχe hq)
      refine ContMDiffAt.smul
        ((hf.comp P.isSmooth.contMDiff_proj).mul
          (χ.contMDiff.comp P.isSmooth.contMDiff_proj)).contMDiffAt ?_
      exact ((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
        (hτs.inv.prodMk contMDiffOn_const)).contMDiffAt (e.open_source.mem_nhds hs)
    · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [P.isSmooth.contMDiff_proj.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hq)] with r hr
      show (f (P.bundle.proj r) * χ (P.bundle.proj r)) • _ = (0 : E)
      rw [image_eq_zero_of_notMem_tsupport hr, mul_zero, zero_smul]
  let θ (f : P.surface.carrier → ℝ) (q : P.bundle.E) :
      TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G :=
    (show P.EQ →L[ℝ] E from
      (show P.EQ →L[ℝ] ℝ from mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q).smulRight (k f q))
  have hθ : ∀ f, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
      θ f ∈ (P.bundle.connections I P.IQ P.isSmooth).direction := by
    intro f hf
    refine SurfaceBundle.mem_direction_of_contMDiff A ?_ (fun h q u => ?_) fun q ζ => ?_
    · exact (((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
        (hgπ.contMDiff_tangentMap le_rfl)).smul
          ((hk f hf).comp (contMDiff_proj (TangentSpace P.IQ))) :)
    · have hd := mfderiv_comp_apply_of_eq (g := gπ) (f := fun r : P.bundle.E => op h • r) q
        (hgπ.mdifferentiableAt (by simp))
        ((P.isSmooth.contMDiff_smul.comp
          (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) rfl u
      rw [show (gπ ∘ fun r : P.bundle.E => op h • r) = gπ from
        funext fun r => congrArg g (P.bundle.proj_smul _ _)] at hd
      have hd' : @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ (op h • q)
          (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op h • r) q u)) =
          @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q u) := hd.symm
      show (@id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ (op h • q)
          (mfderiv P.IQ P.IQ (fun r : P.bundle.E => op h • r) q u))) • k f (op h • q) =
        (show E →L[ℝ] E from LieGroup.adjoint I G h⁻¹)
          (@id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q u) • k f q)
      rw [hd', map_smul]
      congr 1
      by_cases hq : P.bundle.proj q ∈ tsupport χ
      · have hs : q ∈ e.source := e.mem_source.mpr (hχe hq)
        simp only [k, P.bundle.proj_smul]
        show (f (P.bundle.proj q) * χ (P.bundle.proj q)) •
            @id E (LieGroup.adjoint I G (e (op h • q)).2⁻¹ Y) =
          (show E →L[ℝ] E from LieGroup.adjoint I G h⁻¹)
            ((f (P.bundle.proj q) * χ (P.bundle.proj q)) •
              @id E (LieGroup.adjoint I G (e q).2⁻¹ Y))
        rw [map_smul, heq q hs h, mul_inv_rev]
        exact congrArg (fun z : E => (f (P.bundle.proj q) * χ (P.bundle.proj q)) • z) (hAd _ _ Y)
      · simp only [k, P.bundle.proj_smul, image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul]
        exact (map_zero (show E →L[ℝ] E from LieGroup.adjoint I G h⁻¹)).symm
    · have hd := mfderiv_comp_apply_of_eq (g := gπ) (f := fun a : G => op a • q) 1
        (hgπ.mdifferentiableAt (x := q) (by simp))
        ((P.isSmooth.contMDiff_smul.comp
          (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) (by simp) ζ
      rw [show (gπ ∘ fun a : G => op a • q) = fun _ => gπ q from
        funext fun a => congrArg g (P.bundle.proj_smul _ _), mfderiv_const] at hd
      show (@id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q
          (mfderiv I P.IQ (fun a : G => op a • q) 1 ζ))) • k f q = (0 : E)
      rw [show @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q
        (mfderiv I P.IQ (fun a : G => op a • q) 1 ζ)) = (0 : ℝ) from hd.symm, zero_smul]
  refine ⟨fun f hf => ⟨θ f, hθ f hf⟩, fun f hf q u => ?_, fun u => ?_⟩
  · show @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q u) • k f q =
      f (P.bundle.proj q) • (@id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q u) • k (fun _ => 1) q)
    simp only [k, one_mul, smul_smul]
    congr 1
    ring
  · have hk0 : k (fun _ => 1) q₀ = @id E Z := by
      simp only [k, one_mul, ← hx₀, χ.eq_one, one_smul]
      refine (hAd (τ q₀)⁻¹ (τ q₀) Z).symm.trans ?_
      rw [inv_mul_cancel]
      exact LinearMap.congr_fun (map_one (LieGroup.adRepresentation I G)) Z
    have hφ : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ)
        (fun y => (@id (EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀ y)) i) x₀
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
            mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀) x₀)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt.comp x₀
        (mdifferentiableAt_extChartAt (mem_chart_source _ x₀)).hasMFDerivAt
    have hev : g =ᶠ[𝓝 x₀] fun y => (@id (EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡 2) x₀ y)) i := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [hg, hy, Pi.one_apply, one_smul]
    have h1 := mfderiv_comp_apply_of_eq (g := g) (f := P.bundle.proj) q₀
      (hgs.mdifferentiableAt (by simp))
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp)) rfl u
    rw [hev.mfderiv_eq, hφ.mfderiv,
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ x₀)] at h1
    have h2 : @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q₀ u) =
        (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv P.IQ (𝓡 2) P.bundle.proj q₀ u)) i :=
      h1.trans (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i)
        (tangentCoordChange_self (I := 𝓡 2) (mem_extChartAt_source x₀)))
    show @id ℝ (mfderiv P.IQ 𝓘(ℝ, ℝ) gπ q₀ u) • k (fun _ => 1) q₀ = _
    rw [h2, hk0]
    rfl

variable {pol : LieGroup.invariantForms I G 2} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [IsTopologicalGroup G] in
/-- **The two-form is nondegenerate when the invariant form is.** -/
theorem IsAtiyahBottForm.eq_zero_of_forall (hw : IsAtiyahBottForm P pol (-w))
    (hnd : ∀ x, (∀ y, pol.1 ![x, y] = 0) → x = 0) {a : P.Variation} (h : ∀ b, w a b = 0) :
    a = 0 := by
  obtain ha | ⟨A, -, -⟩ := SurfaceBundle.variation_eq_sub a
  · exact Subtype.ext ha
  refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have key : ∀ (i : Fin 2) (u v : TangentSpace P.IQ q),
      (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv P.IQ (𝓡 2) P.bundle.proj q v)) i • a.1 q u =
      (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv P.IQ (𝓡 2) P.bundle.proj q u)) i • a.1 q v := by
    intro i u v
    refine sub_eq_zero.1 (hnd _ fun Z => ?_)
    obtain ⟨η, hη, hη₀⟩ := exists_coordinateVariation A q i Z
    set b := η (fun _ => 1) contMDiff_const
    have hzero : surfaceForm pol a b = 0 := by
      refine y.eq_zero_of_forall_chainIntegral_eq_zero (isSmoothForm_surfaceForm pol a b)
        fun f hf => ?_
      have hf' : surfaceForm pol a (η f hf) = fun x => f x • surfaceForm pol a b x := by
        refine surfaceForm_ext fun q' u' v' => ?_
        show _ = f (P.bundle.proj q') * surfaceForm pol a b _ _
        simp only [surfaceForm_proj, bracketForm_apply, hη f hf]
        have hsm : ∀ (X Y : GroupLieAlgebra I G) (c : ℝ),
            invariantPairing pol X (c • Y) = c * invariantPairing pol X Y := fun X Y c =>
          ((invariantBilinear pol X).map_smul c Y :)
        rw [hsm, hsm]
        ring
      have hw' := (hw.apply_eq a (η f hf) y).symm.trans (h _)
      rw [hf'] at hw'
      exact (mul_eq_zero.1 hw').resolve_left two_ne_zero
    have h3 := (surfaceForm_proj pol a b q u v).symm.trans
      (by rw [hzero]; rfl : surfaceForm pol a b (P.bundle.proj q)
        ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u, mfderiv P.IQ (𝓡 2) P.bundle.proj q v] = 0)
    rw [bracketForm_apply, hη₀, hη₀] at h3
    rw [← invariantPairing_apply]
    refine Eq.trans ?_ h3
    show invariantBilinear pol (_ • a.1 q u - _ • a.1 q v) Z =
      invariantBilinear pol (a.1 q u) (_ • Z) - invariantBilinear pol (a.1 q v) (_ • Z)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  obtain ⟨v₀, hv₀⟩ := P.isSmooth.surjective_mfderiv_proj q
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  obtain ⟨v₁, hv₁⟩ := P.isSmooth.surjective_mfderiv_proj q
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h₀ := key 1 v₀ v₁
  rw [hv₀, hv₁] at h₀
  have hv0 : a.1 q v₀ = 0 := by simpa using h₀
  have hu := key 0 u v₀
  rw [hv₀, hv0, smul_zero] at hu
  simpa using hu

end ChernSimons
