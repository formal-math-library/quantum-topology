/-
Conjugation of one-forms of Sobolev class on the cylinder over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ConjugatedJets
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator
import Canon.Lemmas.FurtherProofs.SingularSigns.OntoLimits

/-!
# Conjugation in Sobolev spaces

On the cylinder over a three-orbifold let a gauge transformation `u` carry a connection to another
one, where both have `k ≥ 3` square integrable derivatives.  Then `a ↦ u a u⁻¹` preserves the
one-forms with `j` such derivatives, for `j ≤ k`.  This follows by induction, because `u` carries
the deformation operators to each other, and these gain derivatives.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.jetValue_mem_limitSpace_iff`: one-forms as right
  sides.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_twistForm_mem_limitSpace`,
  `FurtherProofs.Orbifold.SliceDatum.exists_mem_limitSpace_conj`: **conjugation.**
-/

open scoped Manifold Quaternion ENNReal NNReal Topology
open Filter MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm conjugate imaginaryBracket imaginaryPart re_toForm
  toForm toForm_conjugate toForm_imaginaryBracket toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace norm_twistForm_apply twistForm)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The inverse of a quaternion of length one. -/
private theorem inv_eq_star {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q⁻¹ = star q :=
  inv_eq_of_mul_eq_one_right <| by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one,
      Quaternion.coe_one]

/-- Conjugates of square integrable one-forms. -/
private theorem exists_twistForm {M : Type*} [MeasurableSpace M] {μ : Measure M} {u : M → ℍ[ℝ]}
    (hu : AEStronglyMeasurable u μ) (h1 : ∀ x, ‖u x‖ = 1) (y : Lp (ImaginaryForm 4) 2 μ) :
    ∃ y' : Lp (ImaginaryForm 4) 2 μ, ∀ᵐ x ∂μ, toForm (y' x) = twistForm u x (toForm (y x)) := by
  have h2 : Continuous fun q : ℍ[ℝ] × ImaginaryForm 4 => imaginaryPart (n := 4)
      (WithLp.toLp 2 fun i => q.1 * toForm q.2 i * star q.1) := by
    fun_prop
  have h3 : AEStronglyMeasurable (fun x => conjugate u x (y x)) μ := by
    refine (h2.comp_aestronglyMeasurable (hu.prodMk (Lp.aestronglyMeasurable y))).congr
      (.of_forall fun x => congrArg _ (PiLp.ext fun i => ?_))
    exact congrArg (u x * toForm (y x) i * ·) (inv_eq_star (h1 x)).symm
  have h4 : MemLp (fun x => conjugate u x (y x)) 2 μ := (Lp.memLp y).of_le h3 <|
    .of_forall fun x => by
      rw [← toForm.norm_map, toForm_conjugate, norm_twistForm_apply (h1 x), toForm.norm_map]
  exact ⟨h4.toLp, h4.coeFn_toLp.mono fun x hx =>
    (congrArg toForm hx).trans (toForm_conjugate u x _)⟩

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} (hF : F.values = F.forms) {j k m : ℕ}
include hF

/-- The right sides are the one-forms, with the same sizes. -/
private theorem exists_equiv : ∃ e : W.decayingValues ≃ₗ[ℝ] W.decayingForms,
    (∀ v, F.imaginaryForms.jetValue (W.formJet (e v)) = W.valueClass v) ∧
      ∀ m v, W.formSize m (e v) = W.valueSize m v := by
  have h1 : W.decayingValues = W.decayingForms := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hF] at h1 h3
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [← hF] at h1 h3
      exact ⟨h1, h2, h3⟩
  refine ⟨.ofEq _ _ h1, fun v => Lp.ext ?_, fun m v => ?_⟩
  · filter_upwards [(isJet_formJet (LinearEquiv.ofEq _ _ h1 v)).fst_ae_eq,
      toForm_valueClass v] with x h2 h3
    exact toForm.injective ((congrArg toForm h2).trans ((toForm_imaginaryPart (v.2.2.1 x)).trans
      h3.symm))
  · change (eLpNorm (F.forms.orderSize m v.1) 2 T.volume).toReal = _
    rw [← hF]
    rfl

/-- Right sides with `m + 1` square integrable derivatives are one-forms with such derivatives. -/
theorem exists_jetValue_eq {y : Lp (ImaginaryForm 4) 2 T.volume}
    (hy : y ∈ limitSpace W.valueClass (W.valueSize (m + 1))) :
    ∃ K ∈ limitSpace W.formJet (W.formSize (m + 1)), F.imaginaryForms.jetValue K = y := by
  obtain ⟨e, he, hs⟩ := exists_equiv (W := W) hF
  obtain ⟨v, hv⟩ := hy
  have h1 (a b : W.decayingValues) : ‖W.formJet (e a) - W.formJet (e b)‖ ≤
      2 * W.valueSize (m + 1) (a - b) := by
    rw [← map_sub, ← map_sub, ← hs]
    exact (norm_formJet_le _).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (eLpNorm_orderSize_ne_top W (m + 1) (e (a - b)).2.2) (eLpNorm_mono_enorm fun x =>
        MetricBundle.orderSize_le_orderSize (by omega))) two_pos.le)
  have h2 : CauchySeq fun n => W.formJet (e (v n)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_eq_norm _ _).trans_le (h1 (v n.1) (v n.2)))
        (by simpa using hv.tendsto_sub.const_mul 2))
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨K, ⟨fun n => e (v n), hK, hv.tendsto_sub.congr fun n => ?_⟩, ?_⟩
  · rw [← map_sub e, hs]
  · exact tendsto_nhds_unique (((F.imaginaryForms.jetValue.continuous.tendsto K).comp hK).congr
      fun n => he (v n)) hv.tendsto

/-- **One-forms as right sides** have as many square integrable derivatives. -/
theorem jetValue_mem_limitSpace_iff {K : F.imaginaryForms.jets} :
    F.imaginaryForms.jetValue K ∈ limitSpace W.valueClass (W.valueSize m) ↔
      K ∈ limitSpace W.formJet (W.formSize m) := by
  refine ⟨fun h => ?_, fun hK => ?_⟩
  · cases m with
    | zero =>
      refine mem_limitSpace_of_le denseRange_formJet (C := 1) (fun u => ?_) K
      rw [one_mul, ← toReal_enorm]
      exact ENNReal.toReal_mono enorm_ne_top (eLpNorm_orderSize_zero_le u)
    | succ m =>
      obtain ⟨K', h1, h2⟩ := exists_jetValue_eq hF h
      rwa [← F.imaginaryForms.injective_jetValue h2]
  · obtain ⟨e, he, hs⟩ := exists_equiv (W := W) hF
    refine (exists_limitSize_map_le injective_valueClass (K := 1) (fun u => ⟨e.symm u, ?_, ?_⟩)
      ⟨K, hK⟩).1
    · rw [← he, e.apply_symm_apply]
    · rw [← hs, e.apply_symm_apply, NNReal.coe_one, one_mul]

/-- **Conjugation preserves one-forms with `j` square integrable derivatives.** -/
theorem exists_twistForm_mem_limitSpace [SigmaCompactSpace M] {P : Perturbation F}
    {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hA' : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ K)
    (hB' : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m B x ≤ K) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hL : IsGaining W.formJet W.valueClass W.formSize W.valueSize (P.sliceDeriv hA hAb hC 0))
    (hk : 3 ≤ k) {a b : F.imaginaryForms.jets} (ha : a ∈ limitSpace W.formJet (W.formSize k))
    (hb : b ∈ limitSpace W.formJet (W.formSize k)) {u : M → ℍ[ℝ]}
    (hu : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue a x))
      (B + fun x => toForm (F.imaginaryForms.jetValue b x)) u) (hj : j ≤ k)
    {y : Lp (ImaginaryForm 4) 2 T.volume} (hy : y ∈ limitSpace W.valueClass (W.valueSize j)) :
    ∃ y' ∈ limitSpace W.valueClass (W.valueSize j),
      ∀ᵐ x ∂T.volume, toForm (y' x) = twistForm u x (toForm (y x)) := by
  have hm {A : M → FormSpace} (hA : F.IsConnection A) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
      MemLp A ∞ T.volume := hAb.elim fun c hc =>
    memLp_top_of_bound hA.1.stronglyMeasurable.aestronglyMeasurable c (.of_forall hc)
  have ha' := memLp_top_jetValue hk ha
  have hb' := memLp_top_jetValue hk hb
  induction j generalizing y with
  | zero =>
    obtain ⟨y', hy'⟩ := exists_twistForm hu.aestronglyMeasurable hu.norm_eq_one y
    refine ⟨y', mem_limitSpace_of_le (C := 1) denseRange_valueClass (fun v => ?_) y', hy'⟩
    rw [one_mul, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_enorm_ae ?_)
    filter_upwards [toForm_valueClass v] with x hx
    rw [enorm_eq_self, MetricBundle.orderSize_zero, ← toForm.enorm_map (W.valueClass v x), hx]
  | succ j ih =>
    obtain ⟨K, hK, rfl⟩ := exists_jetValue_eq hF hy
    have hKj := limitSpace_mono (hL.monotone_left j.le_succ) hK
    obtain ⟨K', hK'⟩ := hu.exists_jet_twistForm (fun x i => by simp [hA.2 x i, re_toForm])
      (fun x i => by simp [hB.2 x i, re_toForm]) ((hm hA hAb).add ha') ((hm hB hBb).add hb') K
    have h1 := hu.toForm_deformationOperator hA hAb hB hBb (fun x i => re_toForm _ i) ha'
      (fun x i => re_toForm _ i) hb' hK'
    obtain ⟨z, hz, h2⟩ := ih (by omega) (add_mem (deformationOperator_mem_limitSpace hB hB' hBb hK)
      (jetProduct_mem_limitSpace hC hk (by omega) hb hKj))
    have hKj' : K' ∈ limitSpace W.formJet (W.formSize j) := by
      obtain ⟨y, hy, h3⟩ := ih (by omega) ((jetValue_mem_limitSpace_iff hF).2 hKj)
      have h4 : y = F.imaginaryForms.jetValue K' := Lp.ext <| by
        filter_upwards [hK', h3] with x h5 h6
        exact toForm.injective (h6.trans h5.symm)
      exact (jetValue_mem_limitSpace_iff hF).1 (h4 ▸ hy)
    have h3 : F.deformationOperator hA hAb K' =
        z - MetricBundle.jetProduct hC imaginaryBracket a K' := by
      refine Lp.ext ?_
      filter_upwards [h1, h2, Lp.coeFn_sub z (MetricBundle.jetProduct hC imaginaryBracket a K'),
        MetricBundle.coeFn_jetProduct hC imaginaryBracket a K',
        Lp.coeFn_add (F.deformationOperator hB hBb K)
          (MetricBundle.jetProduct hC imaginaryBracket b K),
        MetricBundle.coeFn_jetProduct hC imaginaryBracket b K] with x h1 h2 h3 h4 h5 h6
      refine toForm.injective ((eq_sub_of_add_eq h1).trans ?_)
      rw [h3, Pi.sub_apply, map_sub, h2, h4, h5, Pi.add_apply, h6, map_add toForm,
        toForm_imaginaryBracket, toForm_imaginaryBracket]
    have h4 := add_mem (sliceDeriv_sub_mem_limitSpace hA hA' hAb P hC hL.exists_eq hKj')
      (h3 ▸ sub_mem hz (jetProduct_mem_limitSpace hC hk (by omega) ha hKj'))
    rw [sub_add_cancel] at h4
    exact ⟨_, (jetValue_mem_limitSpace_iff hF).2 (hL.mem_limitSpace h4), hK'⟩

/-- Conjugation with a gauge transformation to a smooth connection, and with its inverse. -/
private theorem exists_conj_mem_limitSpace [SigmaCompactSpace M] {P : Perturbation F}
    {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hA' : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ K)
    (hB' : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m B x ≤ K) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hLA : IsGaining W.formJet W.valueClass W.formSize W.valueSize (P.sliceDeriv hA hAb hC 0))
    (hLB : IsGaining W.formJet W.valueClass W.formSize W.valueSize (P.sliceDeriv hB hBb hC 0))
    (hk : 3 ≤ k) {a : Lp (ImaginaryForm 4) 2 T.volume}
    (ha : a ∈ limitSpace W.valueClass (W.valueSize k)) {u : M → ℍ[ℝ]}
    (hu : F.IsWeakGauge (fun x => A x + toForm (a x)) B u) (hj : j ≤ k)
    {y : Lp (ImaginaryForm 4) 2 T.volume} (hy : y ∈ limitSpace W.valueClass (W.valueSize j)) :
    (∃ y' ∈ limitSpace W.valueClass (W.valueSize j), ∀ᵐ x ∂T.volume,
      toForm (y' x) = WithLp.toLp 2 fun i => star (u x) * toForm (y x) i * u x) ∧
    ∃ y' ∈ limitSpace W.valueClass (W.valueSize j), ∀ᵐ x ∂T.volume,
      toForm (y' x) = WithLp.toLp 2 fun i => u x * toForm (y x) i * star (u x) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, hb, rfl⟩ := exists_jetValue_eq hF ha
  have h0 : B =ᵐ[T.volume] B + fun x => toForm (F.imaginaryForms.jetValue 0 x) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
    rw [Pi.add_apply, hx, Pi.zero_apply, map_zero, add_zero]
  have hu' := hu.congr .rfl h0
  have h1 (x : M) : (star (u x))⁻¹ = u x := by
    rw [inv_eq_star ((norm_star _).trans (hu.norm_eq_one x)), star_star]
  obtain ⟨y₁, hy₁, h2⟩ := exists_twistForm_mem_limitSpace hF hB hA hB' hA' hBb hAb hC hLB hk
    (zero_mem _) hb (hu'.symm (fun x i => by simp [hA.2 x i, re_toForm])
      fun x i => by simp [hB.2 x i, re_toForm]) hj hy
  obtain ⟨y₂, hy₂, h3⟩ := exists_twistForm_mem_limitSpace hF hA hB hA' hB' hAb hBb hC hLA hk hb
    (zero_mem _) hu' hj hy
  refine ⟨⟨y₁, hy₁, h2.mono fun x hx => hx.trans (PiLp.ext fun i => ?_)⟩,
    y₂, hy₂, h3.mono fun x hx => hx.trans (PiLp.ext fun i => ?_)⟩
  · exact congrArg (star (u x) * toForm (y x) i * ·) (h1 x)
  · exact congrArg (u x * toForm (y x) i * ·) (inv_eq_star (hu.norm_eq_one x))

end QuaternionBundle.Ends

/-- **Conjugation on a cylinder.**  A gauge transformation which carries a connection with `k ≥ 3`
square integrable derivatives to a smooth one preserves the one-forms with `j` such derivatives, for
`j ≤ k`, and so does its inverse. -/
theorem SliceDatum.exists_mem_limitSpace_conj {N : SliceDatum (𝓡 3)}
    {A c : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.theory.IsField A)
    (hc : N.bundle.cylinder.theory.IsField c)
    (hA' : ∀ m, ∃ K : ℝ≥0, ∀ p, N.bundle.cylinder.forms.orderSize m A p ≤ K)
    (hc' : ∀ m, ∃ K : ℝ≥0, ∀ p, N.bundle.cylinder.forms.orderSize m c p ≤ K)
    (hLA : IsGaining N.cylinder.formJet N.cylinder.valueClass N.cylinder.formSize
      N.cylinder.valueSize (N.operator A))
    (hLc : IsGaining N.cylinder.formJet N.cylinder.valueClass N.cylinder.formSize
      N.cylinder.valueSize (N.operator c)) {k : ℕ} (hk : 3 ≤ k)
    {a : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (ha : a ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize k)) {g : ℝ × N.Slice → ℍ[ℝ]}
    (hg : N.bundle.cylinder.IsWeakGauge (fun p => A p + toForm (a p)) c g) {j : ℕ} (hj : j ≤ k)
    {y : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hy : y ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize j)) :
    (∃ y' ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize j),
      ∀ᵐ p ∂N.frame.cylinder.volume,
        toForm (y' p) = WithLp.toLp 2 fun i => star (g p) * toForm (y p) i * g p) ∧
    ∃ y' ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize j),
      ∀ᵐ p ∂N.frame.cylinder.volume,
        toForm (y' p) = WithLp.toLp 2 fun i => g p * toForm (y p) i * star (g p) := by
  have h := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded h.choose_spec
  rw [operator_eq hA hC] at hLA
  rw [operator_eq hc hC] at hLc
  exact QuaternionBundle.Ends.exists_conj_mem_limitSpace (W := N.cylinder)
    N.bundle.toMetricBundle.cylinder_values hA.1 hc.1 hA' hc' hA.2 hc.2 hC hLA hLc hk ha hg hj hy

end FurtherProofs.Orbifold
