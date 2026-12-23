/-
One-forms of twisted holomorphic forms along families of representations, reducible ones included.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FlatCurvature
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFrame

/-!
# One-forms along families of representations

A field of twisted holomorphic forms is a one-form on the irreducible locus.  Along a smooth family
of representations with several parameters it is the restriction of a smooth one-form on the
parameters, also near those with reducible representations.

## Main result

* `FurtherTheory.Faithful.IsHiggsForm.exists_contDiffOn`
-/

open Complex Matrix MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P}
  {G : P → centralHolonomyVariety g _ (specialUnitaryCentre n d)} {y : P}

/-- The values of a smooth family of representations at a word are smooth. -/
theorem contDiffAt_wordHom (hG : ContDiffAt ℝ ∞ (fun y => entries (G y)) y)
    (w : FreeGroup (Fin g × Fin 2)) : ContDiffAt ℝ ∞ (fun y => wordHom (G y) w) y := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contDiffAt_const
  | of x =>
    refine contDiffAt_matrix_iff.2 fun i j => ?_
    simpa [wordHom, entries] using contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 hG x) i) j
  | inv_of x hx =>
    simp only [wordHom_inv]
    exact (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp y hx
  | mul v w hv hw => simpa using hv.mul hw

section Curve

variable (hV : IsOpen V) (hG : ∀ y ∈ V, ContDiffAt ℝ ∞ (fun y => entries (G y)) y) (hy : y ∈ V)
  (e : P)
include hV hG hy

/-- The variation of a smooth family of representations is the velocity of a smooth curve. -/
theorem exists_curveVelocity_eq : ∃ γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d),
    IsSmoothCurve γ ∧ γ 0 = G y ∧
      curveVelocity γ 0 = variation (fun y => wordHom (G y)) y e := by
  obtain ⟨c, hc, rfl, hce, hcV⟩ := exists_contDiff_curve hV hy e
  refine ⟨fun t => G (c t), fun x i j => contDiff_iff_contDiffAt.2 fun t => ?_, rfl,
    funext fun w => ?_⟩
  · exact ContDiffAt.comp t (contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1
      (hG _ (hcV t)) x) i) j) hc.contDiffAt
  · have h1 := ((contDiffAt_wordHom (hG _ hy) w).differentiableAt (by simp)).hasFDerivAt
    rw [curveVelocity, variation, variation, fderiv_apply_one_eq_deriv]
    exact congrArg (· * _) (h1.comp_hasDerivAt 0 hce).deriv

end Curve

variable [FiniteDimensional ℝ P] {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {O : Set (SpecialUnitaryModuli g n d)}
  {b : centralHolonomyVariety g _ (specialUnitaryCentre n d) → ℂ → Matrix (Fin n) (Fin n) ℂ}
  {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}

/-- The value of the one-form of a field at a vector is smooth in the parameters. -/
theorem IsHiggsForm.exists_contDiffOn_apply (hh : IsTeichmullerPoint h)
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' O) (fun ρ => b ρ.1) β)
    (hb : ∀ ρ, Quotient.mk'' ρ ∈ O → IsVarietyForm h ρ (b ρ))
    (hbs : ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet,
      IsEntrySmoothAt (fun (x : ℂ) ρ => b ρ x) x ρ)
    (hV : IsOpen V) (hG : ∀ y ∈ V, ContDiffAt ℝ ∞ (fun y => entries (G y)) y)
    (hO : ∀ y ∈ V, Quotient.mk'' (G y) ∈ O) (e : P) :
    ∃ f : P → ℂ, ContDiffOn ℝ ∞ f V ∧ ∀ y ∈ V, ∀ F : P → IrreducibleRep g n d,
      (∀ᶠ q in 𝓝 y, (F q).1 = G q) → formAlong Q β F y e = f y := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hpc := isProperCocompact_markingHom hg hh
  have hcc : ∀ y ∈ V, (∀ a a', surfaceCocycle (variation (fun y => wordHom (G y)) y e) (a * a') =
      surfaceCocycle (variation (fun y => wordHom (G y)) y e) a +
        varietyAdjoint (G y) a (surfaceCocycle (variation (fun y => wordHom (G y)) y e) a')) ∧
      ∀ w, surfaceCocycle (variation (fun y => wordHom (G y)) y e) (PresentedGroup.mk _ w) =
        toVec (variation (fun y => wordHom (G y)) y e w) := fun y hy => by
    obtain ⟨γ, hγ, h0, hv⟩ := exists_curveVelocity_eq hV hG hy e
    rw [← hv, ← h0]
    exact ⟨hγ.surfaceCocycle_mul 0, hγ.surfaceCocycle_mk 0⟩
  have hbG : ContDiffOn ℝ ∞ (fun p : P × ℂ => b (G p.1) p.2) (V ×ˢ upperHalfPlaneSet) :=
    fun p hp => (IsEntrySmoothAt.comp (τ := Prod.snd) (F := fun p : P × ℂ => G p.1)
      (hbs _ (hO _ hp.1) _ hp.2) contDiffAt_snd
      (ContDiffAt.comp p (hG _ hp.1) contDiffAt_fst)).contDiffWithinAt
  obtain ⟨f, hf, hfp⟩ := exists_contDiffOn_dualPairing (ι := fun _ : P => markingHom h)
    (R := fun y => varietyAdjoint (G y))
    (c := fun y => surfaceCocycle (variation (fun y => wordHom (G y)) y e))
    (b := fun y x => traceDual n (b (G y) x)) hV (fun _ _ => hpc)
    (fun _ _ _ _ _ => contDiffAt_const)
    (fun y hy a => ((toVecCLM n).restrictScalars ℝ).contDiff.contDiffAt.comp y
      ((((contDiffAt_wordHom (hG y hy) _).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).mul (contDiffAt_wordHom (hG y hy) _)))
    (fun y hy => (hcc y hy).1) (((traceDual n).restrictScalars ℝ).contDiff.comp_contDiffOn hbG)
    (fun y hy => (hb _ (hO y hy)).isFlatDualForm hg hh)
  refine ⟨fun y => conj ((π : ℂ)⁻¹ * f y), conjCLE.contDiff.comp_contDiffOn
    (contDiffOn_const.mul hf), fun y hy F hF => ?_⟩
  have hFs : ∀ᶠ q in 𝓝 y, IsSmoothFamilyAt 𝓘(ℝ, P) F q := by
    filter_upwards [hF.eventually_nhds, hV.mem_nhds hy] with q hq hqV x i j
    exact ((contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 (hG q hqV) x) i)
      j).congr_of_eventuallyEq (hq.mono fun r hr => by
        simp [IrreducibleRep.holonomy, hr, entries])).contMDiffAt
  obtain ⟨c, rfl, hcd, hcs⟩ := exists_curve_of_isSmoothFamilyAt hFs e
  have hd := (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (by omega)
    hFs.self_of_nhds).mdifferentiableAt (by simp)
  have h1 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ) hd hcd.differentiableAt.mdifferentiableAt)
  have h2 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, P) c 0 (1 : ℝ) : P) = e :=
    (congrArg (fun A : ℝ →L[ℝ] P => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans hcd.deriv)
  have hw : ∀ᶠ s in 𝓝 0, ∀ w, (F (c s)).holonomy w = wordHom (G (c s)) w :=
    (hcd.continuousAt.eventually hF).mono fun s hs w => by rw [← hs]; rfl
  have hv : ∀ w, velocity (fun s => F (c s)) w = variation (fun y => wordHom (G y)) (c 0) e w :=
    fun w => by
      have e1 := ((((contDiffAt_wordHom (hG _ hy) w).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt 0 hcd).congr_of_eventuallyEq
          (hw.mono fun s hs => hs w))
      have e2 : ∀ i j, deriv (fun s => (F (c s)).holonomy w i j) 0 =
          fderiv ℝ (fun y => wordHom (G y) w) (c 0) e i j := fun i j =>
        ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
          e1).deriv
      simp only [velocity, e2, hw.self_of_nhds, variation, wordHom_inv]
      rfl
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  obtain ⟨p, hp, hps, -⟩ := exists_harmonic_equivariant hpc (hcc _ hy).1
  have h3 := hfp _ hy χ p hχ hp hps
  have h4 : (F (c 0)).1 = G (c 0) := hF.self_of_nhds
  have h6 := hβ (fun s => F (c s)) χ (fun x => matCLM n (p x)) (markingHom h) hcs
    (show Quotient.mk'' (F (c 0)).1 ∈ O from h4 ▸ hO _ hy) (markingHom_of hg hh) hχ
    ⟨((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hps, fun x y hy' => ?_⟩
  · refine Eq.trans ?_ (h6.trans ?_)
    · exact (congrArg (β (F (c 0)).toModuli) (h1.trans
        (congrArg (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun s => (F s).toModuli) (c 0)) h2))).symm
    · refine congrArg conj (congrArg ((π : ℂ)⁻¹ * ·) (Eq.trans
        (integral_congr_ae (Eventually.of_forall fun x => ?_)) h3))
      by_cases hx : x ∈ upperHalfPlaneSet
      · beta_reduce
        rw [h4, (dz_clm (matCLM n) ((hps.differentiableOn (by simp)).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds hx))).2]
        rfl
      · simp [image_eq_zero_of_notMem_tsupport fun hn => hx (hχ.tsupport_subset hn)]
  · have h7 := hp (PresentedGroup.mk _ (FreeGroup.of x)) y hy'
    obtain ⟨A, hA⟩ := toVec.surjective (p y)
    rw [(hcc _ hy).2, ← hA, varietyAdjoint_mk, ← map_add] at h7
    beta_reduce
    rw [← markingHom_of hg hh, hv, hw.self_of_nhds, ← hA]
    exact congrArg toVec.symm h7

/-- **One-forms along families of representations**, reducible ones included. -/
theorem IsHiggsForm.exists_contDiffOn (hh : IsTeichmullerPoint h)
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' O) (fun ρ => b ρ.1) β)
    (hb : ∀ ρ, Quotient.mk'' ρ ∈ O → IsVarietyForm h ρ (b ρ))
    (hbs : ∀ ρ, Quotient.mk'' ρ ∈ O → ∀ x ∈ upperHalfPlaneSet,
      IsEntrySmoothAt (fun (x : ℂ) ρ => b ρ x) x ρ)
    (hV : IsOpen V) (hG : ∀ y ∈ V, ContDiffAt ℝ ∞ (fun y => entries (G y)) y)
    (hO : ∀ y ∈ V, Quotient.mk'' (G y) ∈ O) :
    ∃ a : P → P →L[ℝ] ℂ, ContDiffOn ℝ ∞ a V ∧ ∀ y ∈ V, ∀ F : P → IrreducibleRep g n d,
      (∀ᶠ q in 𝓝 y, (F q).1 = G q) → formAlong Q β F y = a y := by
  let B := Module.finBasis ℝ P
  choose f hf hfF using fun i => hβ.exists_contDiffOn_apply hh hb hbs hV hG hO (B i)
  refine ⟨fun y => ∑ i, (LinearMap.toContinuousLinearMap (B.coord i)).smulRight (f i y),
    ContDiffOn.sum fun i _ => contDiffOn_clm_apply.2 fun v => contDiffOn_const.smul (hf i),
    fun y hy F hF => ContinuousLinearMap.ext fun v => ?_⟩
  conv_lhs => rw [← B.sum_repr v, map_sum]
  simp [hfF _ y hy F hF]

end FurtherTheory.Faithful
