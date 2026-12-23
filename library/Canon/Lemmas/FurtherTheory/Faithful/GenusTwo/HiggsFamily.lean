/-
The one-forms of smooth families of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentSum

/-!
# Smooth families of one-forms

The one-forms on the irreducible locus that belong to twisted holomorphic forms are smooth in the
class of the representation and in the point of Teichmüller space together, as soon as the forms
are.

## Main results

* `FurtherTheory.Faithful.contDiffOn_higgsPairing`: the pairing is smooth in parameters.
* `FurtherTheory.Faithful.contDiffOn_higgsForm`: the one-forms along a family of marked surfaces
  with representations.
* `FurtherTheory.Faithful.exists_contDiffOn_higgsForm`: the same on a product of two parameter
  spaces.
-/

open Complex Matrix MeasureTheory Set Filter Topology Function
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- **The pairing of smooth families of forms and functions** is smooth in the parameters. -/
theorem contDiffOn_higgsPairing {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {χ : P → ℂ → ℝ}
    (hχ : ContDiffOn ℝ ∞ (uncurry χ) (U ×ˢ univ)) (hχL : ∀ q ∈ U, tsupport (χ q) ⊆ L)
    {b p : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hp : ContDiffOn ℝ ∞ (uncurry p) (U ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (fun q => higgsPairing (χ q) (b q) (p q)) U := by
  let t : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℂ)
  have h1 : ContDiffOn ℝ ∞ (fun r : P × ℂ => χ r.1 r.2 • (b r.1 r.2 * dzbar (p r.1) r.2).trace)
      (U ×ˢ upperHalfPlaneSet) :=
    (hχ.mono (prod_mono_right (subset_univ _))).smul
      (t.contDiff.comp_contDiffOn (hb.mul (contDiffOn_dz_param hU hp).2))
  refine contDiffOn_const.mul ((ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) hU
    isOpen_upperHalfPlaneSet.uniqueDiffOn hL hLU (w := fun _ => 1) continuousOn_const h1).congr
    fun q hq => ?_)
  simp only [one_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun hn => hz (hχL q hq hn), zero_smul]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {h : P → SurfaceGroupExtension g →* SL(2, ℝ)} {F : P → IrreducibleRep g n d}

/-- **One-forms of twisted holomorphic forms** are smooth along smooth families of marked surfaces
with representations. -/
theorem contDiffOn_higgsForm [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)] [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) (hS : IsSurfaceFamily h F U)
    {b : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    {β : P → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : ∀ q ∈ U, ∀ (γ : ℝ → IrreducibleRep g n d) χ p, IsSmoothRepCurve γ → γ 0 = F q →
      IsCutoff (markingHom (h q)) χ →
      IsAffineSection (h q) (F q) (fun x => velocity γ (FreeGroup.of x)) p →
      β q (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) = conj (higgsPairing χ (b q) p)) (v : P) :
    ContDiffOn ℝ ∞ (fun q => β q
      (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) q v :
        EuclideanSpace ℝ (Fin (moduliDim g n)))) U := by
  obtain ⟨Ψ, hΨs, hΨ⟩ := hS.exists_harmonicPrimitive_variation hg v
  intro q₀ hq₀
  obtain ⟨U', L, χ, hU', hq₀', hU'U, hL, hLU, hχ, hχ'⟩ := exists_cutoffFamily hS.isOpen
    (fun q hq => isProperCocompact_markingHom hg (hS.isTeichmullerPoint q hq))
    (fun q hq γ i j => hS.contDiffAt_markingHom hg hq γ i j) hq₀
  have h1 := contDiffOn_higgsPairing hU' hL hLU hχ (fun q hq => (hχ' q hq).2)
    (hb.mono (prod_mono_left hU'U)) (p := fun q z => matCLM n (Ψ q z))
    (((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn (hΨs.mono (prod_mono_left hU'U)))
  refine ((conjCLE.contDiff.comp_contDiffOn h1).contDiffAt (hU'.mem_nhds hq₀')
    |>.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU'.mem_nhds hq₀'] with q hq
  have hF := eventually_of_mem (hS.isOpen.mem_nhds (hU'U hq)) hS.isSmoothFamilyAt
  obtain ⟨c, hc0, hcv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF v
  have h0 : F (c 0) = F q := by rw [hc0]
  have hvel : ∀ w, velocity (fun t => F (c t)) w = variation (fun q => holonomyHom (F q)) q v w :=
    hF.self_of_nhds.velocity_comp hc0 hcv
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by omega) (F q)
  refine (congrArg (β q) ?_).trans (hβ q (hU'U hq) (fun t => F (c t)) (χ q) _ hc h0 (hχ' q hq).1 ?_)
  · exact (hL.mfderiv_family hF ((hA.contMDiffAt_toModuli (by omega)
      hF.self_of_nhds).mdifferentiableAt (by simp)) v).trans ((congrArg L (Subtype.ext
        (funext fun w => (hvel w).symm))).trans (hL.mfderiv_eq _ hc h0).symm)
  · simp only [hvel]
    exact (hΨ q (hU'U hq)).isAffineSection

/-- **The one-forms of a smooth family of fields of twisted holomorphic forms**, along a smooth
family of representations, depend smoothly on the point of Teichmüller space and the representation
together. -/
theorem exists_contDiffOn_higgsForm (Q : QuantumModuli g n d) {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T] {W : Set T} (hW : IsOpen W) (hU : IsOpen U)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ z ∈ W, IsTeichmullerPoint (h z))
    (hs : ∀ z ∈ W, ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    (hF : ∀ x ∈ U, IsSmoothFamilyAt 𝓘(ℝ, P) F x)
    {b : T → IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (fun y : (T × P) × ℂ => b y.1.1 (F y.1.2) y.2)
      ((W ×ˢ U) ×ˢ upperHalfPlaneSet)) {O : T → Set (irreducibleModuli g n d)}
    (hO : ∀ z ∈ W, ∀ x ∈ U, (F x).toModuli ∈ O z)
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : letI := Q.charted
      ∀ z ∈ W, ∀ (γ : ℝ → IrreducibleRep g n d) (χ : ℂ → ℝ) (p : ℂ → Matrix (Fin n) (Fin n) ℂ)
        (ι : RelatorGroup g →* SL(2, ℝ)), IsSmoothRepCurve γ → (γ 0).toModuli ∈ O z →
        (∀ x, ι (PresentedGroup.of x) = markedGenerator (h z) x) → IsCutoff ι χ →
        IsAffineSection (h z) (γ 0) (fun x => velocity γ (FreeGroup.of x)) p →
        β z (γ 0).toModuli (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) = conj (higgsPairing χ (b z (γ 0)) p)) :
    letI := Q.charted
    ∃ a : T × P → P →L[ℝ] ℂ, ContDiffOn ℝ ∞ a (W ×ˢ U) ∧ ∀ z ∈ W, ∀ x ∈ U, ∀ v,
      a (z, x) v = β z (F x).toModuli
        (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) x v :
          EuclideanSpace ℝ (Fin (moduliDim g n))) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  let D : P → P →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) := fun x =>
    mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) x
  have hS : IsSurfaceFamily (fun r : T × P => h r.1) (fun r => F r.2) (W ×ˢ U) :=
    ⟨hW.prod hU, fun r hr => hh _ hr.1, fun r hr x i j => (hs _ hr.1 x i j).comp r contDiffAt_fst,
      fun r hr => (hF _ hr.2).comp contDiff_snd.contMDiff.contMDiffAt⟩
  refine ⟨fun r => β r.1 (F r.2).toModuli ∘L D r.2, contDiffOn_clm_apply.2 fun v => ?_,
    fun z _ x _ v => rfl⟩
  refine (contDiffOn_higgsForm (b := fun r => b r.1 (F r.2))
    (β := fun r => β r.1 (F r.2).toModuli) Q.smooth_iff hg hS hb
    (fun r hr γ χ p hγ h0 hχ hp => ?_) (0, v)).congr fun r hr => congrArg (β r.1 _) ?_
  · rw [← h0] at hp ⊢
    exact hβ _ hr.1 γ χ p _ hγ (h0 ▸ hO _ hr.1 _ hr.2) (markingHom_of hg (hh _ hr.1)) hχ hp
  · have hd := (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (by omega)
      (hF _ hr.2)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I := 𝓘(ℝ, T × P)) r hd differentiableAt_snd.mdifferentiableAt
    have h2 := congrArg (fun A : T × P →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A (0, v)) h1
    refine Eq.trans ?_ h2.symm
    change _ = D r.2 (mfderiv 𝓘(ℝ, T × P) 𝓘(ℝ, P) Prod.snd r (0, v))
    rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl

end FurtherTheory.Faithful
