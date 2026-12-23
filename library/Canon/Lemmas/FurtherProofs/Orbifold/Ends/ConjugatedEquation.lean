/-
The linearised equation at connections of Sobolev class.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ConjugatedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ConjugatedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff

/-!
# The linearised equation at connections of Sobolev class

On an orbifold with cylindrical ends let a connection with `k + 1` square integrable derivatives be
the transform of a smooth one by a gauge transformation of low regularity.  If the linearised
equation at the smooth connection is onto, then so is the equation at the given connection, between
the Sobolev spaces of the orders `k + 1` and `k`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_gaugedDeriv_eq`: **onto equations.**
-/

open scoped Quaternion ENNReal NNReal
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace twistForm_twistForm_inv)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A c : M → FormSpace}
  {C : ℝ≥0} [I.Boundaryless] [T2Space M]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [J'.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J'}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- What is chosen has the property that it is chosen by. -/
private theorem spec_of_eq_choose {α : Sort*} {p : α → Prop} {a : α} (h : ∃ b, p b)
    (ha : a = h.choose) : p a := by
  subst ha
  exact h.choose_spec

namespace QuaternionBundle.Ends

/-- **Onto equations**: if the linearised equation at the smooth connection `c` is onto, then so is
the equation at a connection `A + J` of Sobolev class that a gauge transformation carries to `c`. -/
theorem exists_gaugedDeriv_eq [SigmaCompactSpace M] (hF : F.values = F.forms)
    (hA : F.IsConnection A) (hA' : ∀ m, ∃ K : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ K)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hLA : IsGaining W.formJet W.valueClass W.formSize W.valueSize (P.sliceDeriv hA hb hC 0))
    (hc : F.IsConnection c) (hcb : ∃ K, ∀ x, ‖c x‖ ≤ K)
    (hLc : IsGaining W.formJet W.valueClass W.formSize W.valueSize (P.sliceDeriv hc hcb hC 0))
    (hs : Function.Surjective (P.sliceDeriv hc hcb hC 0)) (hd : c - A ∈ W.decayingForms) {k : ℕ}
    (hk : 2 ≤ k) {J : F.imaginaryForms.jets} (hJ : J ∈ limitSpace W.formJet (W.formSize (k + 1)))
    {u : M → ℍ[ℝ]}
    (hu : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue J x)) c u)
    {y : Lp (ImaginaryForm 4) 2 T.volume} (hy : y ∈ limitSpace W.valueClass (W.valueSize k)) :
    ∃ K ∈ limitSpace W.formJet (W.formSize (k + 1)), P.gaugedDeriv hA hb hC J K = y := by
  set w : W.decayingForms := ⟨c - A, hd⟩
  set J' := W.formJet w
  have hJ' := W.isJet_formJet w
  have hw (x : M) : c x = A x + toForm (imaginaryPart (w.1 x)) := by
    rw [toForm_imaginaryPart (w.2.1.2 x)]
    exact (add_sub_cancel (A x) (c x)).symm
  have hJ'm : J' ∈ limitSpace W.formJet (W.formSize (k + 1)) := mem_limitSpace _ w
  have h1 : F.IsWeakGauge (A + fun x => toForm (F.imaginaryForms.jetValue J x))
      (A + fun x => toForm (F.imaginaryForms.jetValue J' x)) u := hu.congr .rfl <| by
    filter_upwards [hJ'.fst_ae_eq] with x hx
    rw [hw, Pi.add_apply, show F.imaginaryForms.jetValue J' x = _ from hx]
  have h2 := h1.symm (fun x i => by simp [hA.2 x i]) fun x i => by simp [hA.2 x i]
  have h3 (x : M) : (star (u x))⁻¹ = u x := inv_eq_of_mul_eq_one_right <| by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu.norm_eq_one, mul_one,
      Quaternion.coe_one]
  obtain ⟨y', hy', hyy⟩ := exists_twistForm_mem_limitSpace (W := W) hF hA hA hA' hA' hb hb hC hLA
    (k := k + 1) (by omega) hJ'm hJ h2 (j := k) (by omega) hy
  obtain ⟨x, hx, hxy⟩ := (hLc.surjective_iff k).1 hs y' hy'
  obtain ⟨z, hz, hxz⟩ := exists_twistForm_mem_limitSpace (W := W) hF hA hA hA' hA' hb hb hC hLA
    (k := k + 1) (by omega) hJ hJ'm h1 le_rfl ((jetValue_mem_limitSpace_iff (W := W) hF).2 hx)
  obtain ⟨K, hK, rfl⟩ := exists_jetValue_eq (W := W) hF hz
  refine ⟨K, hK, ?_⟩
  obtain ⟨χ, hχ⟩ := W.isEndSystem.exists_isSlowCutoff
  have h4 := P.ae_gaugedDeriv hχ hA hb hC (memLp_top_jetValue (W := W) (by omega) hJ)
    (memLp_top_jetValue (W := W) (by omega) hJ'm) h1 hxz
  -- `h6` below: `Perturbation.jetDeriv` is determined by its values at the jets of smooth sections,
  -- these are dense, and `J'` is one of them.
  have hcJ : P.gaugedDeriv hA hb hC J' x = P.sliceDeriv hc hcb hC 0 x := by
    have h5 : deformationOperator hA hb x +
        MetricBundle.jetProduct hC InstantonKnot.imaginaryBracket J' x =
        deformationOperator hc hcb x := by
      clear * - hJ' hw
      have hv (z : F.imaginaryForms.jets) :
          ⇑(hC.value z) =ᵐ[T.volume] ⇑(F.imaginaryForms.jetValue z) := by
        simp only [MetricBundle.IsEmbedded.value, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact MemLp.coeFn_toLp _
      have key {a : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} (ha : MemLp a ∞ T.volume)
          (z : Lp (ImaginaryForm 4) 2 T.volume) :
          ⇑(ContinuousLinearMap.holder 2
            (ContinuousLinearMap.id ℝ (ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) (ha.toLp a) z)
            =ᵐ[T.volume] fun p => a p (z p) := by
        filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2)
          (ContinuousLinearMap.id ℝ (ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) (ha.toLp a) z,
          ha.coeFn_toLp] with p h1 h2
        rw [h1, h2]
        rfl
      simp [deformationOperator, MetricBundle.jetProduct, MetricBundle.diracOperator, fieldMulL, hw]
      rw [add_assoc, add_right_inj]
      refine Lp.ext ((Lp.coeFn_add _ _).trans ?_)
      refine Filter.EventuallyEq.trans
        (Filter.EventuallyEq.add (key _ _) (ContinuousLinearMap.coeFn_holder ..))
        (Filter.EventuallyEq.trans ?_ (key _ _).symm)
      filter_upwards [hJ'.fst_ae_eq, hv J', hv x] with p h1 h2 h3
      have h1' : F.imaginaryForms.jetValue J' p = imaginaryPart (w.1 p) := h1
      simp [h1', h2, h3]
    have h6 : P.jetDeriv hA hC J' x = P.jetDeriv hc hC 0 x := by
      -- at smooth sections the derivative depends only on the sum of the connection and the section
      have h7 {B B' : M → FormSpace} (hB : F.IsConnection B) (hB' : F.IsConnection B')
          (s s' v : F.imaginaryForms.smoothSections)
          (h : ∀ p, B p + toForm (s.1 p) = B' p + toForm (s'.1 p)) :
          P.jetDeriv hB hC (F.imaginaryForms.smoothJet s) (F.imaginaryForms.smoothJet v) =
            P.jetDeriv hB' hC (F.imaginaryForms.smoothJet s') (F.imaginaryForms.smoothJet v) := by
        have h' (f : M → FormSpace) (hf : f = fun p => toForm (s.1 p)) :
            B + f = B' + fun p => toForm (s'.1 p) := by
          subst hf
          exact funext h
        have e1 := spec_of_eq_choose (a := P.jetDeriv hB hC) _ rfl
        have e2 := spec_of_eq_choose (a := P.jetDeriv hB' hC) _ rfl
        refine (e1.2.1 s v).trans (Eq.trans ?_ (e2.2.1 s' v).symm)
        refine Subtype.ext (AEEqFun.mk_eq_mk.2 ?_)
        refine Filter.Eventually.of_forall fun p => ?_
        rw [h']
        all_goals rfl
      have h8 (v : F.imaginaryForms.smoothSections) :
          F.imaginaryForms.IsJet (F.imaginaryForms.smoothJet v).1 v.1 := by
        first
          | exact F.imaginaryForms.isJet_smoothJet v
          | exact v.2.choose_spec
      have h9 {a b : F.imaginaryForms.jets} {z : M → ImaginaryForm 4}
          (ha : F.imaginaryForms.IsJet a.1 z) (hb : F.imaginaryForms.IsJet b.1 z) : a = b := by
        first
          | exact Subtype.ext (ha.unique hb)
          | exact Subtype.ext (ha.eq hb)
          | exact Subtype.ext (Prod.ext (Lp.ext (ha.1.trans hb.1.symm))
              (Lp.ext (ha.2.trans hb.2.symm)))
          | exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (Lp.ext (ha.1.trans hb.1.symm))
              (Lp.ext (ha.2.trans hb.2.symm))))
      have h10 : DenseRange fun v : F.imaginaryForms.smoothSections =>
          F.imaginaryForms.smoothJet v := by
        intro z
        have hz : z.1 ∈ closure (F.imaginaryForms.compactJets :
            Set (MetricBundle.JetSpace T (ImaginaryForm 4))) := z.2
        refine closure_subtype.2 (closure_mono (fun q hq => ?_) hz)
        have hq' : q ∈ F.imaginaryForms.jets :=
          F.imaginaryForms.compactJets.le_topologicalClosure hq
        obtain ⟨v, hv⟩ := hq
        have hv' : F.imaginaryForms.IsJet q v := by
          first
            | exact hv.2.2
            | exact hv.2.1
            | exact hv.2
            | exact hv.1
            | exact hv
        exact ⟨⟨q, hq'⟩, ⟨⟨v, ⟨⟨q, hq'⟩, hv'⟩⟩, h9 (h8 _) hv'⟩, rfl⟩
      have hs' : (fun p => imaginaryPart (w.1 p)) ∈ F.imaginaryForms.smoothSections := ⟨J', hJ'⟩
      have h11 : F.imaginaryForms.smoothJet ⟨_, hs'⟩ = J' := h9 (h8 _) hJ'
      have h12 : F.imaginaryForms.smoothJet 0 = 0 := map_zero _
      refine congrFun (h10.equalizer (P.jetDeriv hA hC J').continuous
        (P.jetDeriv hc hC 0).continuous (funext fun v => ?_)) x
      have h13 := h7 hA hc ⟨_, hs'⟩ 0 v fun p => (hw p).symm.trans (by simp)
      rw [h11, h12] at h13
      exact h13
    simp [Perturbation.gaugedDeriv, Perturbation.sliceDeriv, ← h5, h6]
  rw [hcJ, hxy] at h4
  refine Lp.ext ?_
  filter_upwards [h4, hyy] with p h5 h6
  refine toForm.injective (h5.trans ?_)
  rw [h6, show (fun x => star (u x)) = fun x => (u x)⁻¹ from
    funext fun x => inv_eq_iff_eq_inv.1 (h3 x)]
  exact twistForm_twistForm_inv (fun x => norm_ne_zero_iff.1 (hu.norm_eq_one x ▸ one_ne_zero)) p _

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
