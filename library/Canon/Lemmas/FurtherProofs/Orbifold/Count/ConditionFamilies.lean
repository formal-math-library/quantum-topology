/-
Conditions along smooth families of connections, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.LocalMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Variation
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.FamilyJets
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.SmoothFamily

/-!
# Conditions along smooth families over orbifolds

A condition only depends on the connection on a compact set.  So it is of class `C²` along smooth
families of connections, and the linearised problem gives its derivatives.  It does not change in
the directions of the gauge group.

## Main results

* `FurtherProofs.Orbifold.Theory.IsCondition.contDiffOn`: conditions along families.
* `FurtherProofs.Orbifold.Problem.IsLinearization.snd_apply_eq_fderiv`: their derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm contDiff_top_cayley exists_contDiff_eventuallyEq_id imaginaryPart
  imaginaryPart_toForm toForm toForm_imaginaryPart variation variation_apply)
open FurtherProofs.PropertyP (FormSpace cayley cayleyInv hasFDerivAt_cayley norm_cayley
  norm_fderiv_cayley_le)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- Conditions only depend on the connection on a compact set. -/
private theorem exists_isCompact_eq [I.Boundaryless] {C : Λ → (M → FormSpace) → Φ}
    (hC : F.theory.IsCondition C) :
    ∃ K : Set M, IsCompact K ∧ ∀ l A B, F.theory.IsField A → F.theory.IsField B →
      (∀ x ∈ K, A x = B x) → C l A = C l B := by
  obtain ⟨K, hK, h⟩ := hC.exists_isCompact
  refine ⟨K, hK, fun l A B hA hB hAB => ?_⟩
  refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))).symm
  obtain ⟨δ, hδ, h⟩ := h l A hA ε hε
  refine (h l B hB (by simpa using hδ) fun x hx => ?_).trans_eq (zero_add ε).symm
  rwa [hAB x hx, sub_self, norm_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Functions which are one near a compact set and vanish far out. -/
private theorem exists_isBoundedCutoff [I.Boundaryless] [T2Space M] (T : MetricFrame I M 4)
    {K : Set M} (hK : IsCompact K) : ∃ θ : M → ℝ, IsSmoothFunction I θ ∧ HasCompactSupport θ ∧
      T.IsBoundedCutoff θ ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, θ y = 1 := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ, h1, h0, -⟩ := exists_isSmoothFunction_one_nhds (I := I) hK.isClosed hKL
  exact ⟨θ, hθ, .intro hL h0, MetricBundle.isBoundedCutoff_of_hasCompactSupport T hθ (.intro hL h0),
    fun x hx => h1.filter_mono (nhds_le_nhdsSet hx)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Sums of a bounded connection and of forms with compact support. -/
private theorem isField_add [I.Boundaryless] {A : M → FormSpace} (hA : F.theory.IsField A)
    {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsSmooth w) (hc : HasCompactSupport w)
    (s : ℝ) : F.theory.IsField (A + s • fun x => toForm (w x)) := by
  obtain ⟨C, hC⟩ := hw.continuous_norm.bounded_above_of_compact_support hc.norm
  obtain ⟨K, hK⟩ := hA.2
  refine ⟨hA.1.add ((F.isConnection_toForm hw).const_smul s), K + |s| * C, fun x =>
    norm_add_le_of_le (hK x) ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, toForm.norm_map]
  exact mul_le_mul_of_nonneg_left (by simpa using hC x) (abs_nonneg s)

section Cutoff

variable [I.Boundaryless] {P : Problem F.theory Λ Φ} {l : Λ} {A : M → FormSpace}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ} {K : Set M}

/-- The derivatives of the condition only depend on the variations on a compact set. -/
private theorem snd_apply_jetSmul (hL : P.IsLinearization (l, A) L) (hA : F.theory.IsField A)
    (hK : ∀ l A B, F.theory.IsField A → F.theory.IsField B → (∀ x ∈ K, A x = B x) →
      P.condition l A = P.condition l B) {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
    (h1 : ∀ x ∈ K, θ x = 1) (J : F.imaginaryForms.jets) :
    (L (0, F.imaginaryForms.jetSmul hθ J)).2 = (L (0, J)).2 := by
  refine MetricBundle.jets_induction
    (P := fun J => (L (0, F.imaginaryForms.jetSmul hθ J)).2 = (L (0, J)).2)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
  refine (hL 0 (F.imaginaryForms.jetSmul hθ J) _ (hJ.smulJet hθ)).2.unique
    ((hL 0 J w hJ).2.congr_of_eventuallyEq (.of_forall fun s => hK _ _ _ ?_ ?_ fun x hx => ?_))
  · exact isField_add hA (hJ.smulJet hθ).isSmooth (hw.smul_left (f := θ)) s
  · exact isField_add hA hJ.isSmooth hw s
  · show A x + s • toForm (θ x • w x) = A x + s • toForm (w x)
    rw [h1 x hx, one_smul]

end Cutoff

section Family

variable [I.Boundaryless] {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) {U : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {V : Set U} (hV : IsOpen V)
  {B : U → M → FormSpace} (hB : F.forms.IsSmoothFamily V B) (hf : ∀ u ∈ V, F.theory.IsField (B u))
  {s : U} (hs : s ∈ V)
include hV hB hf hs

/-- Near the member `s` of a smooth family the connections are equal to sums of this one and of
forms of class `L²_1`, on a compact set. -/
private theorem exists_jets [T2Space M] {K : Set M} {θ : M → ℝ} (hθ : IsSmoothFunction I θ)
    (hc : HasCompactSupport θ) (h1 : ∀ x ∈ K, θ x = 1) :
    ∃ j : U → F.imaginaryForms.jets, ContDiff ℝ ∞ j ∧ j s = 0 ∧
      (∀ v, F.imaginaryForms.IsJet (fderiv ℝ j s v).1 fun x =>
        θ x • imaginaryPart (variation B s v x)) ∧
      ∀ᶠ u in 𝓝 s, ∃ w, F.imaginaryForms.IsJet (j u).1 w ∧
        F.theory.IsField (B s + fun x => toForm (w x)) ∧ F.theory.IsField (B u) ∧
          ∀ x ∈ K, B u x = B s x + toForm (w x) := by
  obtain ⟨ψ, hψ, hψV, h2⟩ := exists_contDiff_eventuallyEq_id hV hs
  have hB' : F.imaginaryForms.IsSmoothFamily univ fun u x =>
      imaginaryPart (B (ψ u) x - B s x) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily
      ((hB.comp_param hψ.contDiffOn fun q _ => hψV q).sub (hf s hs).1.1.isSmoothFamily)
  have hw : F.imaginaryForms.IsSmoothFamily univ fun u x =>
      θ x • imaginaryPart (B (ψ u) x - B s x) :=
    fun k => ((hθ.comp contMDiff_snd).contMDiffOn.smul (hB' k)).congr fun _ _ => map_smul _ _ _
  have hw0 (u : U) (x : M) (hx : x ∉ tsupport θ) : θ x • imaginaryPart (B (ψ u) x - B s x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  choose j hj using hw.exists_isJet hc hw0
  have hj' := hw.contDiff_jets hc hw0 hj
  have hψs : ψ s = s := h2.self_of_nhds
  have hBs (x : M) : DifferentiableAt ℝ (fun u => B u x) s :=
    ((hB.contDiffOn x).contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  refine ⟨j, hj', ?_, fun v => ?_, ?_⟩
  · have h3 : (fun x => θ x • imaginaryPart (B (ψ s) x - B s x)) = 0 :=
      funext fun x => by rw [hψs, sub_self, map_zero, smul_zero, Pi.zero_apply]
    exact Subtype.ext ((h3 ▸ hj s).eq .zero)
  · convert MetricBundle.isJet_fderiv isOpen_univ (mem_univ s) (hj'.differentiable (by simp) s)
      (fun q _ => hj q) hw v using 2 with x
    refine (DFunLike.congr_fun (HasFDerivAt.fderiv (((imaginaryPart.hasFDerivAt.comp s
      ((hBs x).hasFDerivAt.sub_const (B s x))).const_smul (θ x)).congr_of_eventuallyEq
        (h2.mono fun q hq => ?_))) v).symm
    simp [show ψ q = q from hq]
  · filter_upwards [h2, hV.mem_nhds hs] with u hu huV
    refine ⟨_, hj u, ?_, hf u huV, fun x hx => ?_⟩
    · simpa using isField_add (hf s hs) (hj u).isSmooth (.intro hc (hw0 u)) 1
    · rw [h1 x hx, one_smul, show ψ u = u from hu, toForm_imaginaryPart fun i => by
        rw [PiLp.sub_apply, Quaternion.re_sub, (hf u huV).1.2, (hf s hs).1.2, sub_zero],
        add_sub_cancel]

include hC in
/-- Near the member `s` the values of a condition are those on forms of class `L²_1`. -/
private theorem exists_condition_eq [T2Space M] {K : Set M} (hK : ∀ l A B, F.theory.IsField A →
      F.theory.IsField B → (∀ x ∈ K, A x = B x) → C l A = C l B) {θ : M → ℝ}
    (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ) (h1 : ∀ x ∈ K, θ x = 1) (l : Λ) :
    ∃ (j : U → F.imaginaryForms.jets) (c : F.imaginaryForms.jets → Φ), ContDiff ℝ ∞ j ∧ j s = 0 ∧
      (∀ v, F.imaginaryForms.IsJet (fderiv ℝ j s v).1 fun x =>
        θ x • imaginaryPart (variation B s v x)) ∧ ContDiff ℝ 2 c ∧
      (∀ J w, F.imaginaryForms.IsJet J.1 w → C l (B s + fun x => toForm (w x)) = c J) ∧
      (fun u => C l (B u)) =ᶠ[𝓝 s] fun u => c (j u) := by
  obtain ⟨j, hj, hj0, hj', h2⟩ := exists_jets hV hB hf hs hθ hc h1
  obtain ⟨c, hc, h3⟩ := hC.exists_contDiff (hf s hs)
  refine ⟨j, fun J => c (l, J), hj, hj0, hj', hc.comp (contDiff_const.prodMk contDiff_id),
    fun J w => h3 l J w, h2.mono fun u ⟨w, hw, h4, h5, h6⟩ => ?_⟩
  exact (hK l _ _ h5 h4 h6).trans (h3 l _ w hw)

omit hs in
include hC in
/-- **Conditions along smooth families** of connections are of class `C²`. -/
theorem Theory.IsCondition.contDiffOn [T2Space M] (l : Λ) :
    ContDiffOn ℝ 2 (fun u => C l (B u)) V := by
  intro s hs
  obtain ⟨K, hK, h⟩ := exists_isCompact_eq hC
  obtain ⟨θ, hθ, hc, -, h1⟩ := exists_isBoundedCutoff T hK
  obtain ⟨j, c, hj, -, -, hc, -, h2⟩ := exists_condition_eq hC hV hB hf hs h hθ hc
    (fun x hx => (h1 x hx).self_of_nhds) l
  exact ((hc.comp (hj.of_le ENat.LEInfty.out)).contDiffAt.congr_of_eventuallyEq h2).contDiffWithinAt

/-- The derivatives of conditions, if the linearised problem is evaluated at a variation which is
that of the family on a compact set. -/
private theorem snd_apply_eq_fderiv [T2Space M] {P : Problem F.theory Λ Φ}
    (hC : F.theory.IsCondition P.condition) {l : Λ}
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l, B s) L) {K : Set M} (hK : ∀ l A B, F.theory.IsField A →
      F.theory.IsField B → (∀ x ∈ K, A x = B x) → P.condition l A = P.condition l B) {θ : M → ℝ}
    (hθ : IsSmoothFunction I θ) (hc : HasCompactSupport θ) (hθ' : T.IsBoundedCutoff θ)
    (h1 : ∀ x ∈ K, θ x = 1) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) {v : U}
    (hw : ∀ x, θ x • w x = θ x • imaginaryPart (variation B s v x)) :
    (L (0, J)).2 = fderiv ℝ (fun u => P.condition l (B u)) s v := by
  obtain ⟨j, c, hj, hj0, hj', hc, hc', h2⟩ := exists_condition_eq hC hV hB hf hs hK hθ hc h1 l
  have h4 : fderiv ℝ j s v = F.imaginaryForms.jetSmul hθ' J :=
    Subtype.ext (((funext hw : (fun x => θ x • w x) = _) ▸ hj' v).eq (hJ.smulJet hθ'))
  have h5 : HasDerivAt (fun r : ℝ => c (0 + r • fderiv ℝ j s v))
      (fderiv ℝ c 0 (fderiv ℝ j s v)) 0 :=
    (hc.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt _
  have h6 : (L (0, fderiv ℝ j s v)).2 = fderiv ℝ c 0 (fderiv ℝ j s v) := by
    refine ((hL 0 _ _ (hj' v)).2.congr_of_eventuallyEq (.of_forall fun r => ?_)).unique h5
    refine ((congrArg c (zero_add _)).trans (hc' (r • fderiv ℝ j s v) _
      ((hj' v).smul r)).symm).trans (congrArg₂ P.condition (by simp) (funext fun x => ?_))
    exact congrArg (B s x + ·) (toForm.map_smul _ _)
  rw [← snd_apply_jetSmul hL (hf s hs) hK hθ' h1, ← h4, h2.fderiv_eq, h6, ← hj0]
  exact DFunLike.congr_fun (((hc.differentiable (by simp) (j s)).hasFDerivAt.comp s
    (hj.differentiable (by simp) s).hasFDerivAt).fderiv).symm v

end Family

section Gauge

variable {A : M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The transforms of a connection by a path of gauge transformations which begins in the direction
of a section with compact support. -/
private theorem exists_family_gaugeTransform [T2Space M] [I.Boundaryless] (hA : F.theory.IsField A)
    {η : M → ℍ[ℝ]} (hη : F.IsTest η) :
    ∃ B : ℝ → M → FormSpace, F.forms.IsSmoothFamily univ B ∧ B 0 = A ∧
      (∀ r, F.theory.IsField (B r) ∧ F.IsGaugeEquivalent A (B r)) ∧
        ∀ x, variation B 0 1 x = (-2 : ℝ) • F.covForm A η x := by
  set u : ℝ → M → ℍ[ℝ] := fun r x => cayley 1 (r • η x) with hu
  have h1 : F.IsSmoothFamily univ u := by
    intro k
    rw [show (fun z : ℝ × Cover I M => F.cover.read k (u z.1 ∘ proj) z.2) = fun z =>
      cayley 1 (F.cover.read k (fun y => z.1 • η (proj y)) z.2) from funext fun z =>
        congrFun ((F.isParallelMap_cayley 1).read_comp k _) z.2]
    exact (contDiff_top_cayley 1).contMDiff.comp_contMDiffOn
      (MetricBundle.IsSmooth.isSmoothFamily_smul contDiff_id hη.isSmooth k)
  have h2 (r : ℝ) : u r ∈ F.gaugeGroup := ⟨h1.isSmooth (mem_univ r), fun x => norm_cayley _ _⟩
  have h3 (r : ℝ) : (⟨u r, h2 r⟩ : F.gaugeGroup) ∈ F.boundedGaugeGroup := by
    obtain ⟨C, hC⟩ := (hη.smul r).isSmooth.exists_norm_deriv_le (hη.smul r).hasCompactSupport
    refine ⟨2 * C.toNNReal, fun x i => ?_⟩
    refine (congrArg norm ((F.isParallelMap_cayley 1).deriv
      ((hη.smul r).isSmooth.isDiffAt x) i)).trans_le ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_cayley_le 1 _) _).trans ?_
    rw [abs_one, mul_one, NNReal.coe_mul, NNReal.coe_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    by_cases hx : x ∈ tsupport (r • η)
    · exact (hC x hx i).trans (Real.le_coe_toNNReal C)
    · rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i hx, norm_zero]
      exact NNReal.coe_nonneg _
  have h4 (x : M) : fderiv ℝ (fun r => u r x) 0 1 = (-2 : ℝ) • η x := by
    have h5 : (ℝ ∙ (1 : ℍ[ℝ])).starProjection (η x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2
        (PropertyP.mem_orthogonal_one.2 (hη.re_eq_zero x))
    rw [fderiv_apply_one_eq_deriv]
    refine (((hasFDerivAt_cayley 1 ((0 : ℝ) • η x)).comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).smul_const (η x))).congr_deriv ?_).deriv
    simp [cayleyInv, h5]
  have h5 : u 0 = 1 := funext fun x => by simp [hu, cayley, cayleyInv, two_smul]
  refine ⟨fun r => F.gaugeTransform (u r) A, QuaternionBundle.isSmoothFamily_gaugeTransform
    isOpen_univ h1 (fun r _ => h2 r) hA.1.1.isSmoothFamily, ?_, fun r =>
      ⟨QuaternionBundle.isField_gaugeTransform ⟨_, h3 r⟩ hA, u r, h2 r, rfl⟩, fun x => ?_⟩
  · show F.gaugeTransform (u 0) A = A
    rw [h5, QuaternionBundle.gaugeTransform_one]
  · rw [variation_apply, QuaternionBundle.fderiv_gaugeTransform isOpen_univ h1 (fun r _ => h2 r)
      hA.1.1.isSmoothFamily (mem_univ 0)]
    have h6 : (fun y => (u 0 y)⁻¹ * fderiv ℝ (fun r => u r y) 0 1) = (-2 : ℝ) • η :=
      funext fun y => by rw [h4, h5, Pi.one_apply, inv_one, one_mul, Pi.smul_apply]
    rw [h6, h5, QuaternionBundle.gaugeTransform_one, QuaternionBundle.covForm_smul _ hη.isSmooth]
    simp
    rfl

/-- Conditions do not change in the directions of the gauge group. -/
private theorem exists_snd_apply_eq_zero [I.Boundaryless] [T2Space M] {P : Problem F.theory Λ Φ}
    (hC : F.theory.IsCondition P.condition) (hA : F.theory.IsField A) {l : Λ}
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l, A) L) {η : M → ℍ[ℝ]} (hη : F.IsTest η) :
    ∃ J : F.imaginaryForms.jets, (L (0, J)).2 = 0 ∧
      F.imaginaryForms.IsJet J.1 fun x => imaginaryPart (F.covForm A η x) := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_eq hC
  obtain ⟨θ, hθ, hc, hθ', h1⟩ := exists_isBoundedCutoff T hK
  obtain ⟨B, hB, rfl, hB', hB0⟩ := exists_family_gaugeTransform hA hη
  have ha := hA.1.covForm hη.isSmooth hη.re_eq_zero
  obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet
    ((HasCompactSupport.intro hη.hasCompactSupport fun x hx =>
      QuaternionBundle.covForm_eq_zero_of_notMem_tsupport _ hx).comp_left (map_zero imaginaryPart))
  refine ⟨J, ?_, hJ⟩
  have h3 : (L (0, (-2 : ℝ) • J)).2 = fderiv ℝ (fun u => P.condition l (B u)) 0 1 :=
    snd_apply_eq_fderiv isOpen_univ hB (fun r _ => (hB' r).1) (mem_univ 0) hC hL h hθ hc hθ'
      (fun x hx => (h1 x hx).self_of_nhds) (hJ.smul (-2)) fun x => by rw [hB0, map_smul]
  have h4 : (fun u => P.condition l (B u)) = fun _ => P.condition l (B 0) :=
    funext fun u => (hC.eq_of_isGaugeEquivalent l hA (hB' u).2).symm
  have h5 : ((0 : Λ), (-2 : ℝ) • J) = (-2 : ℝ) • ((0 : Λ), J) := by rw [Prod.smul_mk, smul_zero]
  rw [h4, fderiv_const_apply, h5, map_smul] at h3
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- **The derivatives of conditions along smooth families** are given by the linearised problem.
The directions of the gauge group do not matter. -/
theorem Problem.IsLinearization.snd_apply_eq_fderiv [I.Boundaryless] [T2Space M]
    {P : Problem F.theory Λ Φ} (hC : F.theory.IsCondition P.condition) {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {V : Set U} (hV : IsOpen V)
    {B : U → M → FormSpace} (hB : F.forms.IsSmoothFamily V B) (hf : ∀ u ∈ V, F.theory.IsField (B u))
    {s : U} (hs : s ∈ V) {l : Λ}
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l, B s) L) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) {ξ : M → ℍ[ℝ]} (hξ : F.IsSmooth ξ) (h0 : ∀ x, (ξ x).re = 0)
    {v : U} (hv : ∀ x, variation B s v x = toForm (w x) + F.covForm (B s) ξ x) :
    (L (0, J)).2 = fderiv ℝ (fun u => P.condition l (B u)) s v := by
  obtain ⟨K, hK, h⟩ := exists_isCompact_eq hC
  obtain ⟨θ, hθ, hc, hθ', h1⟩ := exists_isBoundedCutoff T hK
  obtain ⟨χ, hχ, hχc, -, h2⟩ := exists_isBoundedCutoff T hc
  have hη : F.IsTest fun x => χ x • ξ x :=
    ⟨hξ.smul hχ, hχc.smul_right, fun x => by rw [Quaternion.re_smul, h0, smul_zero]⟩
  obtain ⟨J', h3, hJ'⟩ := exists_snd_apply_eq_zero hC (hf s hs) hL hη
  have h4 : (L (0, J + J')).2 = fderiv ℝ (fun u => P.condition l (B u)) s v := by
    refine Orbifold.snd_apply_eq_fderiv hV hB hf hs hC hL h hθ hc hθ'
      (fun x hx => (h1 x hx).self_of_nhds) (hJ.add hJ') fun x => ?_
    by_cases hx : x ∈ tsupport θ
    · have h6 : (fun x => χ x • ξ x) =ᶠ[𝓝 x] ξ := (h2 x hx).mono fun y hy =>
        (congrArg (· • ξ y) hy).trans (one_smul ℝ (ξ y))
      have h7 : F.covForm (B s) (fun x => χ x • ξ x) x = F.covForm (B s) ξ x := by
        refine PiLp.ext fun i => ?_
        rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
          MetricBundle.deriv_congr_of_eventuallyEq h6]
        exact congrArg (_ + ⁅B s x i, ·⁆) h6.self_of_nhds
      rw [hv, map_add, imaginaryPart_toForm, ← h7]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  have h5 : ((0 : Λ), J + J') = (0, J) + (0, J') := by rw [Prod.mk_add_mk, add_zero]
  rw [← h4, h5, map_add, Prod.snd_add, h3, add_zero]

end Gauge

end FurtherProofs.Orbifold
