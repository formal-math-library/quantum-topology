/-
The coefficients of a model near a twisted curve for an arbitrary path of endomorphisms.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelFamily
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# The model in the path of structures

The coefficients of a model near a twisted curve are affine in the path of structures once the
reference path of the cut-off is kept, so they make sense for every path of endomorphisms.  For
smooth families of paths they are smooth coefficients, for continuous families continuous families
of coefficients, with the terms of order zero fixed far up and down.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.pathLead`, `BorderedFloer.Isotopy.CurveModel.pathZero`: the
  coefficients.

## Main results

* `BorderedFloer.Isotopy.CurveModel.lead_eq_pathLead`: they extend those of the model.
* `BorderedFloer.Isotopy.CurveModel.isSmoothStripCoeff_family`: smooth families.
* `BorderedFloer.Isotopy.CurveModel.isContinuousStripFamily_path`: continuous families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- Far up and down the twist does not drift along the height. -/
theorem Twist.drift_I {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    (T : Twist H) {z : ℂ} (hz : T.height < |z.im|) (a : H.Surface) :
    T.drift z a Complex.I = 0 := by
  let g : ℂ → H.Surface := fun y => T y a
  let l : ℝ → ℂ := fun t => z + t * Complex.I
  have hl : HasFDerivAt l (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
    rw [Complex.ofReal_one, one_mul] at h
    exact h.hasFDerivAt
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (l 0) :=
    (T.contMDiff_toFun.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
  have hev : g ∘ l =ᶠ[𝓝 0] fun _ => T z a := by
    have hc : Tendsto (fun t : ℝ => z.im + t) (𝓝 0) (𝓝 z.im) :=
      (by fun_prop : Continuous fun t : ℝ => z.im + t).tendsto' 0 _ (by simp)
    rcases lt_abs.1 hz with h | h
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
      exact congrFun (T.apply_eq_of_re_eq (by simp [l]) (.inl ⟨by simpa [l] using ht.le, h.le⟩)) a
    · filter_upwards [hc.eventually (gt_mem_nhds (show z.im < -T.height by linarith))] with t ht
      exact congrFun (T.apply_eq_of_re_eq (by simp [l])
        (.inr ⟨by simpa [l] using ht.le, by linarith⟩)) a
  have h0 := DFunLike.congr_fun ((hg.hasMFDerivAt.comp 0 hl.hasMFDerivAt).mfderiv.symm.trans
    (hev.mfderiv_eq.trans mfderiv_const)) (1 : ℝ)
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (l 0) Complex.I : ℂ) = 0 :=
    (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (l 0) w : ℂ))
      (one_smul ℝ Complex.I).symm).trans h0
  have hmove : ∀ y, y = z → T.velocity z a Complex.I =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g y Complex.I : ℂ) := by
    rintro y rfl
    rfl
  exact (congrArg (T.derivInv z a) ((hmove (l 0) (by simp [l])).trans h1)).trans (map_zero _)

/-- A function continuous in a parameter and a point of a compact set is uniformly continuous in
the parameter. -/
private theorem eventually_forall_norm_sub_le {ι Z E : Type*} [TopologicalSpace ι]
    [TopologicalSpace Z] [NormedAddCommGroup E] {C : Set Z} (hC : IsCompact C) {f : ι → Z → E}
    (hf : ContinuousOn (fun a : ι × Z => f a.1 a.2) (univ ×ˢ C)) (L : ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L' in 𝓝 L, ∀ z ∈ C, ‖f L' z - f L z‖ ≤ ε := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hc : Continuous fun a : ι × C => f a.1 a.2 :=
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun a => ⟨mem_univ _, a.2.2⟩
  have hev : ∀ z ∈ (univ : Set C), ∀ᶠ a : ι × C in 𝓝 (L, z), ‖f a.1 a.2 - f L a.2‖ < ε :=
    fun z _ => by
      have h : Continuous fun a : ι × C => ‖f a.1 a.2 - f L a.2‖ :=
        (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
      exact h.continuousAt.eventually (gt_mem_nhds (show ‖f L z - f L z‖ < ε by simpa using hε))
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun L' (z : C) => ‖f L' z - f L z‖ < ε) hev] with L' hL' z hz
  exact (hL' ⟨z, hz⟩ (mem_univ _)).le

/-- A vector less itself is short. -/
private theorem norm_sub_self_le {G : Type*} [NormedAddCommGroup G] (w : G) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖w - w‖ ≤ ε := by
  rw [sub_self, norm_zero]; exact hε

/-- A linear map less itself is short. -/
private theorem norm_clm_sub_self_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖T - T‖ ≤ ε := by
  rw [sub_self, norm_zero]; exact hε

/-- Composition on both sides is affine in the middle map. -/
private theorem clm_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L M a b : E →L[ℝ] E) (t : ℝ) :
    L.comp ((a + t • (b - a)).comp M) =
      L.comp (a.comp M) + t • (L.comp (b.comp M) - L.comp (a.comp M)) := by
  ext v
  simp

/-- The derivative in the second variable of a function smooth in two. -/
private theorem hasFDerivAt_section {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × ℝ)} {O : Set Y} (hO : IsOpen O)
    {f : ℝ × ℝ → Y → E} (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Y => f q.1 q.2) (S ×ˢ O))
    {x : ℝ × ℝ} (hx : x ∈ S) {y : Y} (hy : y ∈ O) :
    HasFDerivAt (f x) ((fderivWithin ℝ (fun q : (ℝ × ℝ) × Y => f q.1 q.2) (S ×ˢ O) (x, y)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Y)) y :=
  (((hf (x, y) ⟨hx, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp y
    (hasFDerivAt_prodMk_right x y).hasFDerivWithinAt
    fun w (hw : w ∈ O) => (⟨hx, hw⟩ : (x, w) ∈ S ×ˢ O)).hasFDerivAt (hO.mem_nhds hy)

/-- A smooth function of the values of a family with continuous first derivatives, read through a
smooth map, is continuous with its derivative in the second variable. -/
private theorem continuousOn_read_jet {ι : Type*} [TopologicalSpace ι] {Y Q E₁ E₂ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {D : Set Q} {O : Set Y} (hO : IsOpen O)
    {f : ι → Q → E₁} (hf : ContinuousOn (fun a : ι × Q => f a.1 a.2) (univ ×ˢ D))
    (hdf : ContinuousOn (fun a : ι × Q => fderivWithin ℝ (f a.1) D a.2) (univ ×ˢ D))
    (hd : ∀ i, DifferentiableOn ℝ (f i) D) {σ : (ℝ × ℝ) × Y → Q}
    (hσ : ContDiffOn ℝ ∞ σ (S ×ˢ O)) (hm : MapsTo σ (S ×ˢ O) D) {G : (ℝ × ℝ) × E₁ × Y → E₂}
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ univ ×ˢ O)) {g : ι → ℝ × ℝ → Y → E₂}
    (hg : ∀ i x y, g i x y = G (x, f i (σ (x, y)), y)) :
    (∀ i, ∀ x ∈ S, ∀ y ∈ O, DifferentiableAt ℝ (g i x) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => g a.1 a.2.1 a.2.2) (univ ×ˢ S ×ˢ O) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => fderiv ℝ (g a.1 a.2.1) a.2.2)
        (univ ×ˢ S ×ˢ O) := by
  set C : Set ((ℝ × ℝ) × E₁ × Y) := S ×ˢ univ ×ˢ O
  have hD : ∀ i, ∀ q ∈ S ×ˢ O, HasFDerivAt (g i q.1)
      (((fderivWithin ℝ G C (q.1, f i (σ q), q.2)).comp
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Y).prod
          (((fderivWithin ℝ (f i) D (σ q)).comp (fderivWithin ℝ σ (S ×ˢ O) q)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Y)))).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Y)) q.2 := by
    rintro i ⟨x, y⟩ ⟨hx, hy⟩
    have hgi : g i x = fun y => G (x, f i (σ (x, y)), y) := funext (hg i x)
    have h1 := (hd i _ (hm ⟨hx, hy⟩)).hasFDerivWithinAt.comp (x, y)
      ((hσ (x, y) ⟨hx, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt hm
    have h2 := ((hG (x, f i (σ (x, y)), y) ⟨hx, mem_univ _, hy⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp (t := C) (f := fun q => (q.1, f i (σ q), q.2)) (x, y)
        ((hasFDerivWithinAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := Y)).prodMk
          (h1.prodMk hasFDerivWithinAt_snd))
        fun q hq => ⟨hq.1, mem_univ _, hq.2⟩
    rw [hgi]
    exact (h2.comp y (hasFDerivAt_prodMk_right x y).hasFDerivWithinAt
      fun w (hw : w ∈ O) => (⟨hx, hw⟩ : (x, w) ∈ S ×ˢ O)).hasFDerivAt (hO.mem_nhds hy)
  have hσc : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => (a.1, σ a.2)) (univ ×ˢ S ×ˢ O) :=
    continuousOn_fst.prodMk (hσ.continuousOn.comp continuousOn_snd fun a ha => ha.2)
  have hσm : MapsTo (fun a : ι × (ℝ × ℝ) × Y => (a.1, σ a.2)) (univ ×ˢ S ×ˢ O) (univ ×ˢ D) :=
    fun a ha => ⟨mem_univ _, hm ha.2⟩
  have hτ : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => (a.2.1, f a.1 (σ a.2), a.2.2))
      (univ ×ˢ S ×ˢ O) :=
    (continuous_fst.comp continuous_snd).continuousOn.prodMk
      ((hf.comp hσc hσm).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hτm : MapsTo (fun a : ι × (ℝ × ℝ) × Y => (a.2.1, f a.1 (σ a.2), a.2.2))
      (univ ×ˢ S ×ˢ O) C := fun a ha => ⟨ha.2.1, mem_univ _, ha.2.2⟩
  refine ⟨fun i x hx y hy => (hD i (x, y) ⟨hx, hy⟩).differentiableAt,
    (hG.continuousOn.comp hτ hτm).congr fun a _ => hg _ _ _,
    ContinuousOn.congr ?_ fun a ha => (hD a.1 a.2 ha.2).fderiv⟩
  have h1 := (hdf.comp hσc hσm).clm_comp ((hσ.continuousOn_fderivWithin (hS.prod hO.uniqueDiffOn)
    (by simp)).comp continuousOn_snd fun a ha => ha.2)
  have h2 := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    (h1.prodMk (continuousOn_const (c := ContinuousLinearMap.snd ℝ (ℝ × ℝ) Y)))
  have h3 := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
    ((continuousOn_const (c := ContinuousLinearMap.fst ℝ (ℝ × ℝ) Y)).prodMk h2)
  exact (((hG.continuousOn_fderivWithin (hS.prod ((isOpen_univ.prod hO).uniqueDiffOn))
    (by simp)).comp hτ hτm).clm_comp h3).clm_comp continuousOn_const

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {P B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The leading coefficient as a function of the value of the pulled back path. -/
private def readLead {B : Type*} (F : B → ℂ → ℂ) : TR.LeadCoeff 1 ((ℂ →L[ℝ] ℂ) × B) := fun x z =>
  scalarMap (deformedLead z.1.1 (pulledStructure (F z.1.2) (toC x)))

/-- The term of order zero as a function of the value of the pulled back path. -/
private def readTerm {B : Type*} (c : OpenPartialHomeomorph H.Surface ℂ) (F : B → ℂ → ℂ) :
    TR.ZeroCoeff 1 ((ℂ →L[ℝ] ℂ) × B) := fun x z =>
  driftAlong H.twist c F x (z.1.2, z.2) 1 +
    readLead F x z (driftAlong H.twist c F x (z.1.2, z.2) Complex.I)

/-- The leading coefficient in fibre coordinates for the path `K`. -/
private abbrev pathPulledLead {B : Type*} (c : OpenPartialHomeomorph H.Surface ℂ) (F : B → ℂ → ℂ)
    (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) :
    TR.LeadCoeff 1 B := fun x z =>
  pullLead (fibreChart E A) (equationLead c (fun L => L) F) x ((K, z.1), z.2)

/-- The term of order zero in fibre coordinates for the path `K`. -/
private abbrev pathPulledZero {B : Type*} (c : OpenPartialHomeomorph H.Surface ℂ) (F : B → ℂ → ℂ)
    (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) :
    TR.ZeroCoeff 1 B := fun x z => pulledZero c (fun L => L) F E A W x ((K, z.1), z.2)

namespace FlatChartData

variable {c : OpenPartialHomeomorph H.Surface ℂ} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R)
include h

/-- The coefficients are smooth functions of the value of the pulled back path. -/
private theorem contDiffOn_read :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) => readLead F q.1 q.2)
        ((strip ∩ W) ×ˢ (univ ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) => readTerm c F q.1 q.2)
        ((strip ∩ W) ×ˢ (univ ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  set S := (strip ∩ W) ×ˢ ((univ : Set (ℂ →L[ℝ] ℂ)) ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)
  set L : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) → B × ℂ := fun q => (q.2.1.2, toC q.1)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk (toC.contDiff.comp contDiff_fst)
  have hB : ContDiffOn ℝ ∞ ((fun q : B × ℂ => pulledStructure (F q.1) q.2) ∘ L) S := fun q hq =>
    (h.smooth_structure _ hq.2.1.2 _ hq.1).comp_contDiffWithinAt q hL.contDiffAt.contDiffWithinAt
  have hj : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) =>
      readLead F q.1 q.2) S :=
    contDiffOn_const.clm_comp ((contDiff_deformedLead.comp_contDiffOn
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.prodMk hB)).clm_comp
        contDiffOn_const)
  have hD : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) =>
      driftAlong H.twist c F q.1 (q.2.1.2, q.2.2)) S :=
    (contDiffOn_driftAlong H.twist h.mem_maximalAtlas h.smooth_model).comp
      (f := fun q : (ℝ × ℝ) × ((ℂ →L[ℝ] ℂ) × B) × (Fin 1 → ℂ) => (q.1, (q.2.1.2, q.2.2)))
      (contDiff_fst.prodMk ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffOn fun q hq => ⟨mem_univ _, mem_univ _, hq.2.2⟩
  exact ⟨hj, (hD.clm_apply contDiffOn_const).add (hj.clm_apply (hD.clm_apply contDiffOn_const))⟩

/-- **Continuity in the path.**  For a continuous family of smooth paths the coefficients in fibre
coordinates are differentiable in the parameter and the value and continuous with these
derivatives. -/
theorem continuousOn_pulled {ι : Type*} [TopologicalSpace ι]
    {K : ι → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hK : Continuous K)
    (hsm : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (K i) x₀) (PathSpace.chartDomain ℂ x₀)) :
    ((∀ i, ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ ball 0 ρ, DifferentiableAt ℝ
        (pathPulledLead c F E A (K i) x) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        pathPulledLead c F E A (K a.1) a.2.1 a.2.2) (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        fderiv ℝ (pathPulledLead c F E A (K a.1) a.2.1) a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ)) ∧
    (∀ i, ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ ball 0 ρ, DifferentiableAt ℝ
        (pathPulledZero c F E A W (K i) x) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        pathPulledZero c F E A W (K a.1) a.2.1 a.2.2) (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        fderiv ℝ (pathPulledZero c F E A W (K a.1) a.2.1) a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) := by
  obtain ⟨hPs, hP⟩ := h.fibre_facts
  have hinv : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      (fderiv ℝ (fibreChart E A x) v).IsInvertible := fun x hx v hv => (hP x hx v hv).1
  have hS := h.uniqueDiffOn
  have hO : IsOpen (U₁ ×ˢ ball (0 : Fin 1 → ℂ) ρ) := h.isOpen_param.2.1.prod isOpen_ball
  obtain ⟨hv, hdv⟩ := H.twist.continuousOn_pullCoeff_jet hK hsm h.mem_maximalAtlas
  have hd : ∀ i, DifferentiableOn ℝ (H.twist.pullCoeff c (K i))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ c.target)) := fun i =>
    ((H.twist.contDiffOn_pullCoeff_family (P := fun _ : ℝ => K i) (U := univ) (fun x₀ =>
      (hsm i x₀).comp contDiffOn_snd fun _ h => h.2) h.mem_maximalAtlas).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
          fun q hq => ⟨mem_univ (0 : ℝ), hq⟩).differentiableOn (by simp)
  -- the point at which the pulled back path is read
  have hF : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => F q.2.1 (toC q.1) :=
    h.smooth_model.comp ((contDiff_fst.comp contDiff_snd).prodMk (toC.contDiff.comp contDiff_fst))
  have hσ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => (F q.2.1 (toC q.1),
      ((F q.2.1 (toC q.1)).re, scalarEquiv (fibreChart E A q.1 q.2.2))))
      ((strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) :=
    hF.contDiffOn.prodMk ((Complex.reCLM.contDiff.comp hF).contDiffOn.prodMk
      (scalarEquiv.contDiff.comp_contDiffOn (hPs.comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
          fun q hq => ⟨hq.1, hq.2.2⟩)))
  have hσm : MapsTo (fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => (F q.2.1 (toC q.1),
      ((F q.2.1 (toC q.1)).re, scalarEquiv (fibreChart E A q.1 q.2.2))))
      ((strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ c.target)) := fun q hq =>
    ⟨mem_univ _, h.re_mem _ hq.2.1 _ hq.1, (hP q.1 hq.1 q.2.2 hq.2.2).2⟩
  obtain ⟨hj, hb⟩ := h.contDiffOn_read
  have hτ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℂ →L[ℝ] ℂ) × B × (Fin 1 → ℂ) =>
      (q.1, ((q.2.1, q.2.2.1), q.2.2.2)) :=
    contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hτm : MapsTo (fun q : (ℝ × ℝ) × (ℂ →L[ℝ] ℂ) × B × (Fin 1 → ℂ) =>
      (q.1, ((q.2.1, q.2.2.1), q.2.2.2))) ((strip ∩ W) ×ˢ univ ×ˢ U₁ ×ˢ ball 0 ρ)
      ((strip ∩ W) ×ˢ (univ ×ˢ U₁) ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, ⟨mem_univ _, hq.2.2.1⟩, hq.2.2.2⟩
  have hT : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      fibreChart E A x v ∈ scalarEquiv ⁻¹' c.target := fun x hx v hv => (hP x hx v hv).2
  exact ⟨continuousOn_read_jet hS hO hv hdv hd hσ hσm
      ((contDiffOn_pullLead hS isOpen_ball hPs hinv hT hj).comp hτ.contDiffOn hτm)
      fun _ _ _ => rfl,
    continuousOn_read_jet hS hO hv hdv hd hσ hσm
      (((contDiffOn_pullZero hS isOpen_ball hPs hinv hT hj).add
        (contDiffOn_pullTerm hS isOpen_ball hPs hinv hT hb)).comp hτ.contDiffOn hτm)
      fun _ _ _ => rfl⟩

/-- Far up and down the term of order zero in fibre coordinates does not see the path. -/
private theorem pulledZero_eq_of_static (K K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) {x : ℝ × ℝ}
    (hx : x ∈ strip ∩ W) (hR : R < |x.2|) {y : B × (Fin 1 → ℂ)} (hy : y ∈ U₁ ×ˢ ball 0 ρ) :
    pulledZero c (fun L => L) F E A W x ((K, y.1), y.2) =
      pulledZero c (fun L => L) F E A W x ((K', y.1), y.2) := by
  have hdrift : driftAlong H.twist c F x (y.1, fibreChart E A x y.2) Complex.I = 0 := by
    have hev := h.model_id x hx hR _ hy.1
    have him : H.twist.height < |(toC x).im| := by
      rw [show (toC x).im = x.2 by simp [Complex.equivRealProdCLM_symm_apply]]
      exact h.height_le.trans_lt hR
    have h0 : ∀ a, H.twist.driftCoeff c (toC x, a) Complex.I = 0 := fun a =>
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm a)) (H.twist.drift_I him _)).trans (map_zero _)
    show scalarEquiv.symm (H.twist.driftCoeff c (F y.1 (toC x), _)
      (fderiv ℝ (F y.1) (toC x) Complex.I)) = 0
    rw [hev.self_of_nhds, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, id_eq, h0,
      map_zero]
  have hterm : ∀ L : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface,
      equationTerm c (fun L => L) F x ((L, y.1), fibreChart E A x y.2) =
        driftAlong H.twist c F x (y.1, fibreChart E A x y.2) 1 := fun L => by
    simp only [equationTerm, twistedTerm, hdrift, map_zero, add_zero]
  simp only [pulledZero, Pi.add_apply, pullTerm, hterm]
  congr 1
  exact h.toFlatChartData.pullZero_eq_of_static hx hR (twistedCoeff H.twist c K F)
    (twistedCoeff H.twist c K' F) (z := y) (z' := y) hy.2 rfl

end FlatChartData

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace CurveModel

variable {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

open scoped Classical in
/-- The leading coefficient of a chart for the path `K`, cut off about the path of the model. -/
def pathLead (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (i : Fin M.cover.size) :
    TR.LeadCoeff 1 M.data.Parameter := fun x z =>
  if Disjoint (M.cover.nbhd i) E then
    chartLead (M.cover.readingChart i) (fun L => L) (chartModel M.data M.disc M.scale i)
      (M.expMap i) (M.map i) (M.cutoff i) (J p₀, 0) x ((K, z.1), z.2)
  else eastLead (chartModel M.data M.disc M.scale i) (M.cutoff i) M.base x ((p₀, z.1), z.2)

open scoped Classical in
/-- The term of order zero of a chart for the path `K`. -/
def pathZero (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (i : Fin M.cover.size) :
    TR.ZeroCoeff 1 M.data.Parameter := fun x z =>
  if Disjoint (M.cover.nbhd i) E then
    chartZero (M.cover.readingChart i) (fun L => L) (chartModel M.data M.disc M.scale i)
      (M.expMap i) (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i) x ((K, z.1), z.2)
  else eastZero (chartModel M.data M.disc M.scale i)
    (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
    (chartPart (M.cover.chart i)) (M.cutoff i) x ((p₀, z.1), z.2)

/-- The leading coefficient of the model is that of the path of the family. -/
theorem lead_eq_pathLead (i : Fin M.cover.size) :
    M.lead i = fun x z => M.pathLead (J z.1.1) i x (z.1.2, z.2) := by
  unfold lead pathLead
  split_ifs <;> rfl

/-- So is the term of order zero. -/
theorem zero_eq_pathZero (i : Fin M.cover.size) :
    M.zero i = fun x z => M.pathZero (J z.1.1) i x (z.1.2, z.2) := by
  unfold zero pathZero
  split_ifs <;> rfl

/-- **Smooth families of paths give smooth coefficients.** -/
theorem isSmoothStripCoeff_family {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Jt : Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U : Set Q} (hU : IsOpen U) {e₀ : Q}
    (he₀ : e₀ ∈ U) (hsm : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : Q × (ℝ × ℂ) => coefficients (Jt q.1) x₀ q.2) (U ×ˢ PathSpace.chartDomain ℂ x₀))
    (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff (U ×ˢ M.params) M.radius (M.height + 1)
      (fun x z => M.pathLead (Jt z.1.1) i x (z.1.2, z.2))
      fun x z => M.pathZero (Jt z.1.1) i x (z.1.2, z.2) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hd := M.twist_data i hi
    set J' : ℝ × Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface :=
      fun q s a => J p₀ s a + q.1 • (Jt q.2 s a - J p₀ s a) with hJ'
    have h0 : J' (0, e₀) = J p₀ := funext fun s => funext fun a => by simp [J']
    have h1 : ∀ e, J' (1, e) = Jt e := fun e => funext fun s => funext fun a => by simp [J']
    have hc : ∀ (q : ℝ × Q) (x₀ : H.Surface) (p : ℝ × ℂ), coefficients (J' q) x₀ p =
        coefficients (J p₀) x₀ p + q.1 • (coefficients (Jt q.2) x₀ p - coefficients (J p₀) x₀ p) :=
      fun q x₀ p => clm_comp_affine (E := ℂ) _ _ _ _ _
    have hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (J p₀) x₀) (PathSpace.chartDomain ℂ x₀) :=
      fun x₀ => (hd.smooth_family x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun p hp => ⟨M.isOpen_params.2.1, hp⟩
    have hd' := hd.withFamily (J' := J') (U' := univ ×ˢ U) (p' := (0, e₀)) (fun x₀ => by
        simp only [hc]
        have hJs : ContDiffOn ℝ ∞ (fun a : (ℝ × Q) × (ℝ × ℂ) => coefficients (J p₀) x₀ a.2)
            ((univ ×ˢ U) ×ˢ PathSpace.chartDomain ℂ x₀) :=
          (hJ₀ x₀).comp contDiffOn_snd fun a ha => ha.2
        exact hJs.add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
          (((hsm x₀).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
            fun a ha => ⟨ha.1.2, ha.2⟩).sub hJs)))
      (isOpen_univ.prod hU) ⟨mem_univ _, he₀⟩ (by rw [h0]; exact hd.split)
    have hkey := isSmoothStripCoeff_comp hd'.isSmoothStripCoeff
      (φ := fun z : Q × M.data.Parameter => (((1 : ℝ), z.1), z.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd) (hU.prod hd.isOpen_param.2.1)
      fun z hz => ⟨⟨mem_univ _, hz.1⟩, hz.2⟩
    convert hkey using 1
    · funext x z
      simp only [pathLead, if_pos hi, chartLead, extendLead, pullLead, equationLead, h0, h1]
      rfl
    · funext x z
      simp only [pathZero, if_pos hi, chartZero, extendZero, pulledZero, Pi.add_apply, pullZero,
        pullTerm, equationLead, equationTerm, h1]
      rfl
  · have hd := isSmoothStripCoeff_comp (M.isSmoothStripCoeff i)
      (φ := fun z : Q × M.data.Parameter => (p₀, z.2)) (contDiff_const.prodMk contDiff_snd)
      (hU.prod M.isOpen_params.2.2.1) fun z hz => ⟨M.isOpen_params.2.1, hz.2⟩
    simpa only [lead, zero, pathLead, pathZero, if_neg hi] using hd

/-- **A smooth path gives smooth coefficients.** -/
theorem isSmoothStripCoeff_path {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : ∀ x₀, ContDiffOn ℝ ∞ (coefficients K x₀) (PathSpace.chartDomain ℂ x₀))
    (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff M.params M.radius (M.height + 1) (M.pathLead K i) (M.pathZero K i) :=
  isSmoothStripCoeff_comp
    (M.isSmoothStripCoeff_family (Jt := fun _ : ℝ => K) isOpen_univ (mem_univ (0 : ℝ))
      (fun x₀ => (hK x₀).comp contDiffOn_snd fun _ h => h.2) i)
    (φ := fun b : M.data.Parameter => ((0 : ℝ), b)) (contDiff_const.prodMk contDiff_id)
    M.isOpen_params.2.2.1 fun _ hb => ⟨mem_univ _, hb⟩

/-- The data of a chart off east infinity along the reading of the centre. -/
theorem flatData {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) :
    FlatChartData H (M.cover.readingChart i) V J U₀ (chartModel M.data M.disc M.scale i) M.params
      (p₀, 0) (M.expMap i) M.radius (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i) M.height :=
  M.twist_data i hi

/-- The coefficients of two paths differ by the cut-off times those in fibre coordinates. -/
theorem pathLead_sub {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E)
    (K K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (x : ℝ × ℝ)
    (y : M.data.Parameter × (Fin 1 → ℂ)) :
    let F := chartModel M.data M.disc M.scale i
    let l := pullLead (fibreChart (M.expMap i) (M.map i))
      (equationLead (M.cover.readingChart i) (fun L => L) F)
    let b := pulledZero (M.cover.readingChart i) (fun L => L) F (M.expMap i) (M.map i)
      (chartPart (M.cover.chart i))
    M.pathLead K' i x y - M.pathLead K i x y =
        M.cutoff i x • (l x ((K', y.1), y.2) - l x ((K, y.1), y.2)) ∧
      M.pathZero K' i x y - M.pathZero K i x y =
        M.cutoff i x • (b x ((K', y.1), y.2) - b x ((K, y.1), y.2)) := by
  simp only [pathLead, pathZero, if_pos hi, chartLead, chartZero, extendLead, extendZero]
  constructor <;> module

variable {𝒥 : Type*} [TopologicalSpace 𝒥] {K : 𝒥 → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  (hKc : Continuous K)
  (hKs : ∀ J x₀, ContDiffOn ℝ ∞ (coefficients (K J) x₀) (PathSpace.chartDomain ℂ x₀))
include hKc hKs

omit [TopologicalSpace 𝒥] hKc in
/-- Far up and down nothing changes with the height, in the value or the derivative. -/
private theorem pathCoeff_static (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ strip)
    {R : ℝ} (hR : R = M.height + 1) (hxR : |R| < |x.2|) :
    ∃ x', x' ∈ strip ∧ |x'.2| ≤ |R| ∧ ∀ J, ∀ y ∈ M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius,
      M.pathLead (K J) i x y = M.pathLead (K J) i x' y ∧
      M.pathZero (K J) i x y = M.pathZero (K J) i x' y ∧
      fderiv ℝ (M.pathLead (K J) i x) y = fderiv ℝ (M.pathLead (K J) i x') y ∧
      fderiv ℝ (M.pathZero (K J) i x) y = fderiv ℝ (M.pathZero (K J) i x') y := by
  subst hR
  set R := M.height + 1
  have hopen : IsOpen (M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius) :=
    M.isOpen_params.2.2.1.prod isOpen_ball
  rcases lt_abs.1 hxR with h | h
  all_goals
    refine ⟨(x.1, if 0 < x.2 then R else -R), ⟨hx.1, trivial⟩, by split_ifs <;> simp, fun J => ?_⟩
  · rw [if_pos ((abs_nonneg R).trans_lt h)]
    have he := fun y hy => (M.isSmoothStripCoeff_path (hKs J) i).static_pos x.1 hx.1 x.2
      ((le_abs_self R).trans h.le) y hy
    exact fun y hy => ⟨(he y hy).1, (he y hy).2,
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).1),
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).2)⟩
  · rw [if_neg (by linarith [abs_nonneg R])]
    have he := fun y hy => (M.isSmoothStripCoeff_path (hKs J) i).static_neg x.1 hx.1 x.2
      (by linarith [le_abs_self R]) y hy
    exact fun y hy => ⟨(he y hy).1, (he y hy).2,
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).1),
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).2)⟩

/-- The coefficients are uniformly continuous in the path on compact sets of parameters and
values. -/
private theorem eventually_pathCoeff (i : Fin M.cover.size) (hi : Disjoint (M.cover.nbhd i) E)
    (J : 𝒥) {C : Set (M.data.Parameter × (Fin 1 → ℂ))}
    (hC : C ⊆ M.params ×ˢ ball 0 M.radius) (hCc : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J' in 𝓝 J, ∀ x ∈ strip, ∀ y ∈ C,
      ‖M.pathLead (K J') i x y - M.pathLead (K J) i x y‖ ≤ ε ∧
      ‖M.pathZero (K J') i x y - M.pathZero (K J) i x y‖ ≤ ε ∧
      ‖fderiv ℝ (M.pathLead (K J') i x) y - fderiv ℝ (M.pathLead (K J) i x) y‖ ≤ ε ∧
      ‖fderiv ℝ (M.pathZero (K J') i x) y - fderiv ℝ (M.pathZero (K J) i x) y‖ ≤ ε := by
  have hd := M.flatData hi
  set R := M.height + 1
  set χ := M.cutoff i
  set X₀ : Set (ℝ × ℝ) := tsupport χ ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|)
  have hX₀ : IsCompact X₀ := (isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_tsupport χ)
  have hX₀' : X₀ ⊆ strip ∩ chartPart (M.cover.chart i) := fun x hx =>
    ⟨⟨hx.2.1, trivial⟩, hd.cutoff.2.2 ⟨hx.1, ⟨hx.2.1, trivial⟩⟩⟩
  obtain ⟨⟨hL1, hL2, hL3⟩, hZ1, hZ2, hZ3⟩ := hd.continuousOn_pulled hKc hKs
  have hsub : (univ : Set 𝒥) ×ˢ (X₀ ×ˢ C) ⊆
      univ ×ˢ (strip ∩ chartPart (M.cover.chart i)) ×ˢ M.params ×ˢ ball 0 M.radius :=
    prod_mono Subset.rfl (prod_mono hX₀' hC)
  have hXC := hX₀.prod hCc
  set rL := fun J => pathPulledLead (M.cover.readingChart i) (chartModel M.data M.disc M.scale i)
    (M.expMap i) (M.map i) (K J) with hrL
  set rZ := fun J => pathPulledZero (M.cover.readingChart i) (chartModel M.data M.disc M.scale i)
    (M.expMap i) (M.map i) (chartPart (M.cover.chart i)) (K J) with hrZ
  have e1 := eventually_forall_norm_sub_le hXC (f := fun J q => rL J q.1 q.2)
    (hL2.mono hsub) J hε
  have e2 := eventually_forall_norm_sub_le hXC (f := fun J q => rZ J q.1 q.2)
    (hZ2.mono hsub) J hε
  have e3 := eventually_forall_norm_sub_le hXC (f := fun J q => fderiv ℝ (rL J q.1) q.2)
    (hL3.mono hsub) J hε
  have e4 := eventually_forall_norm_sub_le hXC
    (f := fun J q => fderiv ℝ (rZ J q.1) q.2) (hZ3.mono hsub) J hε
  filter_upwards [e1, e2, e3, e4] with J' h1 h2 h3 h4 x₁ hx₁ y hy
  -- it suffices to look at bounded heights
  obtain ⟨x, hx, hbox, hsame⟩ : ∃ x, x ∈ strip ∧ |x.2| ≤ |R| ∧ ∀ J : 𝒥,
      M.pathLead (K J) i x₁ y = M.pathLead (K J) i x y ∧
      M.pathZero (K J) i x₁ y = M.pathZero (K J) i x y ∧
      fderiv ℝ (M.pathLead (K J) i x₁) y = fderiv ℝ (M.pathLead (K J) i x) y ∧
      fderiv ℝ (M.pathZero (K J) i x₁) y = fderiv ℝ (M.pathZero (K J) i x) y := by
    rcases le_or_gt |x₁.2| |R| with h | h
    · exact ⟨x₁, hx₁, h, fun J => ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨x', h5, h6, h7⟩ := M.pathCoeff_static hKs i hx₁ rfl h
      exact ⟨x', h5, h6, fun J => h7 J y (hC hy)⟩
  simp only [(hsame J').1, (hsame J').2.1, (hsame J').2.2.1, (hsame J').2.2.2, (hsame J).1,
    (hsame J).2.1, (hsame J).2.2.1, (hsame J).2.2.2]
  have hdiff : ∀ J, DifferentiableAt ℝ (M.pathLead (K J) i x) y ∧
      DifferentiableAt ℝ (M.pathZero (K J) i x) y := fun J =>
    ⟨(hasFDerivAt_section (M.isOpen_params.2.2.1.prod isOpen_ball)
        (M.isSmoothStripCoeff_path (hKs J) i).contDiffOn_lead hx (hC hy)).differentiableAt,
      (hasFDerivAt_section (M.isOpen_params.2.2.1.prod isOpen_ball)
        (M.isSmoothStripCoeff_path (hKs J) i).contDiffOn_zero hx (hC hy)).differentiableAt⟩
  have hl : M.pathLead (K J') i x - M.pathLead (K J) i x =
      fun w => χ x • (rL J' x w - rL J x w) :=
    funext fun w => (M.pathLead_sub hi (K J) (K J') x w).1
  have hz : M.pathZero (K J') i x - M.pathZero (K J) i x =
      fun w => χ x • (rZ J' x w - rZ J x w) :=
    funext fun w => (M.pathLead_sub hi (K J) (K J') x w).2
  rcases eq_or_ne (χ x) 0 with h0 | h0
  · have e1 : M.pathLead (K J') i x = M.pathLead (K J) i x := funext fun w =>
      sub_eq_zero.1 ((congrFun hl w).trans
        ((congrArg (fun t : ℝ => t • (rL J' x w - rL J x w)) h0).trans
          (zero_smul ℝ (rL J' x w - rL J x w))))
    have e2 : M.pathZero (K J') i x = M.pathZero (K J) i x := funext fun w =>
      sub_eq_zero.1 ((congrFun hz w).trans
        ((congrArg (fun t : ℝ => t • (rZ J' x w - rZ J x w)) h0).trans
          (zero_smul ℝ (rZ J' x w - rZ J x w))))
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact norm_clm_sub_self_le _ hε.le | exact norm_sub_self_le _ hε.le
  rw [show M.pathLead (K J') i x y - M.pathLead (K J) i x y = _ from congrFun hl y,
    show M.pathZero (K J') i x y - M.pathZero (K J) i x y = _ from congrFun hz y,
    ← fderiv_sub (hdiff J').1 (hdiff J).1, ← fderiv_sub (hdiff J').2 (hdiff J).2, hl, hz]
  have hxX : x ∈ X₀ := ⟨subset_tsupport _ h0, hx.1, abs_le.1 hbox⟩
  have hb : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {w : G},
      ‖w‖ ≤ ε → ‖χ x • w‖ ≤ ε := fun hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd.cutoff.2.1 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd.cutoff.2.1 x).2).trans hw
  have hdl := fun J => hL1 J x (hX₀' hxX) y (hC hy)
  have hdz := fun J => hZ1 J x (hX₀' hxX) y (hC hy)
  refine ⟨hb (h1 (x, y) ⟨hxX, hy⟩), hb (h2 (x, y) ⟨hxX, hy⟩), ?_, ?_⟩
  · rw [fderiv_fun_const_smul ((hdl J').fun_sub (hdl J)), fderiv_fun_sub (hdl J') (hdl J)]
    exact hb (h3 (x, y) ⟨hxX, hy⟩)
  · rw [fderiv_fun_const_smul ((hdz J').fun_sub (hdz J)), fderiv_fun_sub (hdz J') (hdz J)]
    exact hb (h4 (x, y) ⟨hxX, hy⟩)

/-- **Continuous families of paths give continuous families of coefficients.** -/
theorem isContinuousStripFamily_path :
    IsContinuousStripFamily (univ : Set 𝒥) M.params (fun _ => M.radius) (fun _ => M.height + 1)
      (M.height + 1) (fun J i => M.pathLead (K J) i) fun J i => M.pathZero (K J) i where
  smooth J _ i := M.isSmoothStripCoeff_path (hKs J) i
  fixed J _ J' _ i x hx hT y hy := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · rw [← sub_eq_zero, (M.pathLead_sub hi (K J) (K J') x y).2]
      rcases eq_or_ne (M.cutoff i x) 0 with h0 | h0
      · simp [h0]
      · have hd := M.flatData hi
        rw [hd.pulledZero_eq_of_static (K J') (K J)
          ⟨hx, hd.cutoff.2.2 ⟨subset_tsupport _ h0, hx⟩⟩ (by linarith) hy, sub_self, smul_zero]
    · simp only [pathZero, if_neg hi]
  tendsto J _ i C hC hCc ε hε := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · exact M.eventually_pathCoeff hKc hKs i hi J hC hCc hε
    · refine Eventually.of_forall fun J' x _ y _ => ?_
      have h1 : M.pathLead (K J') i x = M.pathLead (K J) i x :=
        funext fun y => by simp only [pathLead, if_neg hi]
      have h2 : M.pathZero (K J') i x = M.pathZero (K J) i x :=
        funext fun y => by simp only [pathZero, if_neg hi]
      rw [h1, h2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        first | exact norm_clm_sub_self_le _ hε.le | exact norm_sub_self_le _ hε.le

end CurveModel

end BorderedFloer.Isotopy

