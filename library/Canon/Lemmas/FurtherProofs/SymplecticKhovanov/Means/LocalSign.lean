/-
The sign of conditions on holomorphic discs near a disc.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Borders
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Sign
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The sign of conditions near a disc

Conditions on the sections of a chart family that vary continuously with the section, and complete
the linearised equation at a disc to a bijection, have one sign at all discs nearby.  They are
compared with the values of forms at points, which frame the linearised equations there.

## Main results

* `SeidelSmith.exists_pointForms`: forms at points as coordinates of a space of sections.
* `SeidelSmith.hasFieldSign_of_pointForms`: the sign of conditions, from forms at points.
* `SeidelSmith.exists_eventually_hasFieldSign`: the sign near a disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (evalForm evalAt)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- A continuous family of maps to `ℝⁿ` that are coordinates on the kernels of a continuous family
of operators differs from fixed such coordinates by matrices of one sign. -/
theorem exists_eventually_sign_det {T B L : Type*} [TopologicalSpace T] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {n : ℕ} {D : T → B →L[ℝ] L} {E : T → B →L[ℝ] (Fin n → ℝ)} {t₀ : T} (hD : ContinuousAt D t₀)
    (hE : ContinuousAt E t₀) {f : B →L[ℝ] (Fin n → ℝ)}
    (hf : Function.Bijective fun v => (D t₀ v, f v))
    (hb : Function.Bijective fun v => (D t₀ v, E t₀ v)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ᶠ t in 𝓝 t₀, (Function.Bijective fun v => (D t v, f v)) ∧
      ∃ A : Matrix (Fin n) (Fin n) ℝ, (SignType.sign A.det : ℤ) = s ∧
        ∀ v, D t v = 0 → E t v = A.mulVec (f v) := by
  set G : T → B →L[ℝ] L × (Fin n → ℝ) := fun t => (D t).prod f with hG
  let e : B ≃L[ℝ] L × (Fin n → ℝ) := ContinuousLinearEquiv.ofBijective (G t₀)
    (LinearMap.ker_eq_bot.2 hf.1) (LinearMap.range_eq_top.2 hf.2)
  have he : (e : B →L[ℝ] L × (Fin n → ℝ)) = G t₀ := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hGc : ContinuousAt G t₀ := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
    (hD.prodMk (continuousAt_const (y := f)))
  have hTc : ContinuousAt (fun t => (G t).inverse) t₀ :=
    (he ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt :
      ContinuousAt ContinuousLinearMap.inverse (G t₀)).comp hGc
  set A : T → Matrix (Fin n) (Fin n) ℝ := fun t =>
    Matrix.of fun i j => E t ((G t).inverse (0, Pi.single j 1)) i with hA
  have hAc : ContinuousAt (fun t => (A t).det) t₀ :=
    (Continuous.matrix_det continuous_id).continuousAt.comp (continuousAt_pi.2 fun i =>
      continuousAt_pi.2 fun j => (continuous_apply i).continuousAt.comp
        (hE.clm_apply (hTc.clm_apply continuousAt_const)))
  have key : ∀ t, (∃ e' : B ≃L[ℝ] L × (Fin n → ℝ), (e' : B →L[ℝ] _) = G t) →
      (Function.Bijective fun v => (D t v, f v)) ∧ ∀ v, D t v = 0 → E t v = (A t).mulVec (f v) := by
    rintro t ⟨e', he'⟩
    have hev : ∀ v, e' v = (D t v, f v) := fun v => DFunLike.congr_fun he' v
    refine ⟨by simpa only [← hev] using e'.bijective, fun v hv => ?_⟩
    have h₁ : v = ∑ j, f v j • e'.symm (0, Pi.single j 1) := by
      refine e'.injective ?_
      rw [map_sum]
      simp only [map_smul, e'.apply_symm_apply]
      rw [hev v, hv]
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    have h₂ : (G t).inverse = (e'.symm : L × (Fin n → ℝ) →L[ℝ] B) := by
      rw [← he', ContinuousLinearMap.inverse_equiv]
    funext i
    conv_lhs => rw [h₁]
    simp [hA, h₂, Matrix.mulVec, dotProduct, mul_comm]
  have hdet : (A t₀).det ≠ 0 := by
    obtain ⟨-, h₀⟩ := key t₀ ⟨e, he⟩
    refine ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.mulVec_surjective_iff_isUnit.1 fun z => ?_)).ne_zero
    obtain ⟨v, hv⟩ := hb.2 (0, z)
    exact ⟨f v, (h₀ v (congrArg Prod.fst hv)).symm.trans (congrArg Prod.snd hv)⟩
  have hs : ∀ᶠ t in 𝓝 t₀, SignType.sign (A t).det = SignType.sign (A t₀).det := by
    rcases lt_or_gt_of_ne hdet with h | h
    · filter_upwards [hAc.eventually_lt_const h] with t ht
      rw [sign_neg ht, sign_neg h]
    · filter_upwards [hAc.eventually_const_lt h] with t ht
      rw [sign_pos ht, sign_pos h]
  refine ⟨(SignType.sign (A t₀).det : ℤ), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hdet with h | h <;> simp [sign_neg, sign_pos, h]
  · filter_upwards [hs, hGc.eventually_mem (he ▸ ContinuousLinearEquiv.nhds e)] with t ht hGt
    exact ⟨(key t hGt).1, A t, by rw [ht], (key t hGt).2⟩

variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a subspace of finite dimension of the sections some forms at points are coordinates; the
points may be taken in any set on which no other section of the subspace vanishes than zero. -/
theorem exists_pointForms_mem (K : Submodule ℝ (StripSections d p)) [FiniteDimensional ℝ K]
    (hn : Module.finrank ℝ K = n) {S : Set (ℝ × ℝ)}
    (hS : ∀ v ∈ K, (∀ x ∈ S, CR.rep v x = 0) → v = 0) :
    ∃ (q : Fin n → ℝ × ℝ) (ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ), (∀ i, q i ∈ S) ∧
      Function.Bijective fun v : K => fun i => ℓ i (CR.rep v.1 (q i)) := by
  let f : (ℝ × ℝ) × ((Fin d → ℂ) →L[ℝ] ℝ) → Module.Dual ℝ K := fun a =>
    a.2.toLinearMap ∘ₗ LinearMap.proj (φ := fun _ => Fin d → ℂ) a.1 ∘ₗ CR.rep ∘ₗ K.subtype
  let s : Set (Module.Dual ℝ K) := f '' (S ×ˢ univ)
  have : FiniteDimensional ℝ (Module.Dual ℝ K) := Subspace.instModuleDualFiniteDimensional
  have : FiniteDimensional ℝ (Submodule.span ℝ s) := FiniteDimensional.finiteDimensional_submodule _
  have hs : Submodule.span ℝ s = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ s)]
    suffices h : (Submodule.span ℝ s).dualCoannihilator = ⊥ by simp [h]
    refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext (hS v.1 v.2 fun x hx =>
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_)
    exact (Submodule.mem_dualCoannihilator v).1 hv _
      (Submodule.subset_span ⟨(x, ℓ), ⟨hx, mem_univ _⟩, rfl⟩)
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent ℝ s
  rw [hs] at htspan
  let γ := Module.Basis.mk hli (by simp [htspan])
  let e := γ.indexEquiv (Module.finBasisOfFinrankEq ℝ (Module.Dual ℝ K)
    ((Subspace.dual_finrank_eq (K := ℝ) (V := K)).trans hn))
  choose a ha haf using fun i : Fin n => hts (e.symm i).2
  let F : K →ₗ[ℝ] Fin n → ℝ := LinearMap.pi fun i => f (a i)
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun v hv =>
    (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => by
      have : φ ∈ Submodule.span ℝ t := htspan ▸ Submodule.mem_top
      induction this using Submodule.span_induction with
      | mem φ hφ =>
        have := congrFun hv (e ⟨φ, hφ⟩)
        have h := haf (e ⟨φ, hφ⟩)
        rw [e.symm_apply_apply] at h
        exact (congrArg (fun ψ : Module.Dual ℝ K => ψ v) h).symm.trans this
      | zero => rfl
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
  exact ⟨fun i => (a i).1, fun i => (a i).2, fun i => (ha i).1, hF,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).1 hF⟩

/-- On a subspace of finite dimension of the sections some forms at points are coordinates. -/
theorem exists_pointForms (K : Submodule ℝ (StripSections d p)) [FiniteDimensional ℝ K]
    (hn : Module.finrank ℝ K = n) :
    ∃ (q : Fin n → ℝ × ℝ) (ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ), (∀ i, q i ∈ HeegaardFloer.strip) ∧
      Function.Bijective fun v : K => fun i => ℓ i (CR.rep v.1 (q i)) :=
  exists_pointForms_mem K hn fun v _ h => Orientation.eq_zero_of_rep (funext fun x => by
    by_cases hx : x ∈ HeegaardFloer.strip
    exacts [h x hx, CR.rep_of_notMem _ hx])

/-- Together with a map onto another one is bijective if it is so on the kernel. -/
theorem bijective_prod_iff_ker {V L W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] [AddCommGroup W] [Module ℝ W] {D : V →ₗ[ℝ] L} (hD : Function.Surjective D)
    (f : V →ₗ[ℝ] W) :
    (Function.Bijective fun v => (D v, f v)) ↔ Function.Bijective fun v : D.ker => f v := by
  refine ⟨fun h => ⟨fun v w hvw => Subtype.ext (h.1 (Prod.ext (v.2.trans w.2.symm) hvw)),
    fun z => ?_⟩, fun h => ⟨fun v w hvw => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, hv⟩ := h.2 (0, z)
    exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  · have h₁ : v - w ∈ D.ker := by
      rw [LinearMap.mem_ker, map_sub, show D v = D w from congrArg Prod.fst hvw, sub_self]
    have h₂ : f (v - w) = f 0 := by
      rw [map_sub, show f v = f w from congrArg Prod.snd hvw, sub_self, map_zero]
    exact sub_eq_zero.1 (congrArg Subtype.val (@h.1 ⟨v - w, h₁⟩ 0 h₂))
  · obtain ⟨v, hv⟩ := hD z.1
    obtain ⟨w, hw⟩ := h.2 (z.2 - f v)
    refine ⟨v + w, Prod.ext ?_ ?_⟩
    · simp [hv, LinearMap.mem_ker.1 w.2]
    · simp only [map_add]
      rw [show f w = z.2 - f v from hw, add_sub_cancel]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {S : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {w : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- The border of the values of the forms `ℓ` at the points `q`. -/
def pointBorder (q : Fin n → ℝ × ℝ) (ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) : StripBorder d :=
  ⟨0, n, Fin.elim0, fun v i => ℓ i (v (q i)), 0⟩

section Frame

variable {q : Fin n → ℝ × ℝ} {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
  (hq : ∀ i, q i ∈ HeegaardFloer.strip) (hS : IsOrbitSetting p F J S φ)
  (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
include hq hS hc

/-- Forms at points that complete the derivative of the equation at a decaying section to a
bijection frame its linearisation. -/
theorem isFraming_pointBorder (hξ : Continuation.IsDecayingSection ρ (CR.rep ξ))
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v, fun i => ℓ i (CR.rep v (q i)))) :
    (pointBorder q ℓ).IsFraming
      (Orientation.fieldOperator (Orientation.familyLead (memberRep Φ (fun _ => J) (CR.rep ξ))
        fun _ => J) (memberRep Φ (fun _ => J) (CR.rep ξ)).potential)
      (stripSections d) (stripTargets d) (stripForms d) := by
  obtain ⟨v, hv, hvu⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc a.2 a'.2 hξ.isBallSection
  refine (isFraming_pointForms_iff hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight.toIsTamedJoining (hS.straight.isOver hc hξ hv hvu) hq fun _ _ => rfl).2 ?_
  rwa [← hS.straight.fderiv_eq hS.two_lt hS.ne_top hc hv hξ hvu]

/-- **The sign of conditions from forms at points**: if on the kernel the conditions are the forms
after a matrix, their sign is that of the forms times that of the determinant. -/
theorem hasFieldSign_of_pointForms (h𝒥 : ∀ K, Orientation.IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hJ : Orientation.IsTamedPath Tα Tβ J)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hξ : IsSectionOf Φ ρ ξ w)
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v, fun i => ℓ i (CR.rep v (q i))))
    {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : ∀ v : StripSections d p, fderiv ℝ (equation (p := p) Φ fun _ => J) ξ v = 0 →
      Λ (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) =
        A.mulVec fun i => ℓ i (CR.rep v (q i))) :
    HasFieldSign o J φ w Λ (Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ))
      (fun _ => J) (pointBorder q ℓ) * (SignType.sign A.det : ℤ)) := by
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  have hf := hS.isDecayingSection hc hw hξ
  have hr : (memberRep Φ (fun _ => J) (CR.rep ξ)).IsOver φ := hS.isOver_chartRep hc hw hξ
  have hfr := isFraming_pointBorder hq hS hc hf hb
  rw [Orientation.fieldOperator_familyLead_const] at hfr
  rw [Orientation.familySign_const hI hS.extendsLocally hJ (h𝒥 J hJ)
    (fun c hc => h𝒥 _ (hJ.scaled hc)) hr hfr]
  refine ⟨h𝒥 J hJ, _, _, A, Orientation.isSmoothlyOver_of_isOver hr,
    fun q hq => (hξ.2 q hq).symm, hS.isLinearization_chartRep hc hw hξ, hfr,
    fun u hu hu0 => ?_, rfl⟩
  have hR := hS.straight.toIsTamedJoining.realises (p := p) hS.two_lt hS.ne_top hS.extendsLocally hr
  set ζ := Orientation.sectionEmb (p := p) hS.ne_top ⟨u, hu⟩ with hζ
  have hrep : CR.rep ζ = u := Orientation.rep_sectionEmb hS.ne_top _
  have h₀ : fderiv ℝ (equation (p := p) Φ fun _ => J) ξ ζ = 0 := by
    rw [hS.straight.fderiv_eq hS.two_lt hS.ne_top hc hw.2.1 hf hξ.2]
    exact (hR.comm ⟨u, hu⟩).trans ((congrArg _ (Subtype.ext ((congrFun
      (Orientation.fieldOperator_familyLead_const _ J) u).trans hu0))).trans (map_zero _))
  have h₁ := hΛ ζ h₀
  simp only [hrep] at h₁
  exact h₁

end Frame

/-- **Conditions that vary continuously have one sign near a disc.** -/
theorem exists_eventually_hasFieldSign (h𝒥 : ∀ K, Orientation.IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hJ : Orientation.IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p F J S φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hξ : IsSectionOf Φ ρ ξ w)
    {E : StripSections d p → StripSections d p →L[ℝ] (Fin n → ℝ)} (hE : ContinuousAt E ξ)
    (hb : Function.Bijective fun ζ : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ ζ, E ξ ζ)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ η in 𝓝 ξ,
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, IsSectionOf Φ ρ η v →
        ∀ Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ, (∀ ζ : StripSections d p,
          Λ (fun q => GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep ζ q)) = E η ζ) →
            HasFieldSign o J φ v Λ ε := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hK.isStripCoeff hc)
  set D := fun η => fderiv ℝ (equation (p := p) Φ fun _ => J) η with hD
  have hDc : ContinuousAt D ξ :=
    ((heq.contDiffAt (hU.mem_nhds hξ.1)).fderiv_right (m := 0) (by simp)).continuousAt
  have hDs : Function.Surjective (D ξ).toLinearMap := fun z =>
    (hb.2 (z, 0)).imp fun _ h => congrArg Prod.fst h
  -- forms at points that are coordinates of the kernel
  have hEk := (bijective_prod_iff_ker hDs (E ξ).toLinearMap).1 hb
  have : FiniteDimensional ℝ (D ξ).toLinearMap.ker := FiniteDimensional.of_injective
    ((E ξ).toLinearMap.domRestrict (D ξ).toLinearMap.ker) hEk.1
  obtain ⟨q, ℓ, hq, hqb⟩ := exists_pointForms (n := n) (D ξ).toLinearMap.ker (by
    simpa using (LinearEquiv.ofBijective
      ((E ξ).toLinearMap.domRestrict (D ξ).toLinearMap.ker) hEk).finrank_eq)
  obtain ⟨s, hs, hev⟩ := exists_eventually_sign_det hDc hE
    (f := ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q i, hq i⟩ (ℓ i))
    ((bijective_prod_iff_ker hDs _).2 hqb) hb
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hf := hS.isDecayingSection hc hw hξ
  have hover : ∀ g, Continuation.IsDecayingSection ρ g → (memberRep Φ (fun _ => J) g).IsOver φ :=
    fun g hg => by
      rw [← hw.2.2.1]
      exact hK.isOver_of_ball hc a.2 a'.2 hg hf.isBallSection hw.2.1 hξ.2
  have hε := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining (hover _ hf)
    (isFraming_pointBorder hq hS hc hf (hball ξ (mem_ball_self hδ)).1)
  refine ⟨Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
    (pointBorder q ℓ) * s, ?_, ?_⟩
  · rcases hε with h₁ | h₁ <;> rcases hs with h₂ | h₂ <;> simp [h₁, h₂]
  filter_upwards [ball_mem_nhds ξ hδ] with η hη v hv hηv Λ hΛ
  have hfη := hS.isDecayingSection hc hv hηv
  obtain ⟨hb', A, rfl, hAE⟩ := hball η hη
  rw [← Continuation.familySign_segment hI hF hK hc hf hfη hover fun τ hτ => by
    have hrep : CR.rep ((1 - τ) • ξ + τ • η) = fun q => (1 - τ) • CR.rep ξ q + τ • CR.rep η q := by
      funext q
      simp
    have := isFraming_pointBorder hq hS hc (hrep ▸ hf.segment hfη hτ)
      (hball ((1 - τ) • ξ + τ • η) (convex_ball ξ δ (mem_ball_self hδ) hη (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel 1 τ))).1
    rwa [hrep] at this]
  exact hasFieldSign_of_pointForms hq hS hc h𝒥 hJ hv hηv hb' fun ζ hζ =>
    (hΛ ζ).trans (hAE ζ hζ)

end SeidelSmith
