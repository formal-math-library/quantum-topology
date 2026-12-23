/-
The cokernel of the linearised equation of anti-self-duality over an orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detection
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions

/-!
# Obstructions over an orbifold with ends

Let the equation of anti-self-duality over a four-orbifold with cylindrical ends have perturbations
of the slices on the ends as its terms.  Off the ends the equation is local, and on the ends the
derivatives of its terms are symmetric.  So the square-integrable forms orthogonal to the range of
the linearised equation are smooth: they are the obstructions.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetricAfter W P δ`: the perturbation `P` is
  zero before the time `δ`, and it is symmetric and only depends on the slices on the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetricAfter.exists_isObstruction`: forms
  orthogonal to the range are obstructions.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetricAfter.isOntoWith`: the linearised
  equation is onto together with some terms if no obstruction is orthogonal to them.
-/

open scoped ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginarySymbol isDiracSymbol_imaginarySymbol
  toForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {φ : ℝ → ℝ}
  {S : ∀ k, SliceTerm (N k).bundle} {P : Perturbation F} {δ : ℝ}

/-- The perturbation only depends on the slices. -/
theorem HasTerms.isSliced (hP : W.HasTerms φ S P) (h0 : ∀ t < δ, φ t = 0) :
    F.IsSliced {x | W.time x < δ} (fun k x => ((W.toEnd k).toEnd.map.symm x).1)
      (fun k => (W.toEnd k).toEnd.map.target) P.toFun where
  eq_zero {A x} hA hx := by
    rcases le_or_gt (W.time x) 0 with h1 | h1
    · exact hP.toFun_eq_zero hA h1
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h1
      have h2 : φ (ε k * p.1) = 0 := h0 _ ((W.isEndSystem.apply_map k p hp).symm.trans_lt hx)
      exact (hP.isWeightedTerm k A hA p.1 (((W.endAt k).mem_source_map p).1 hp) p.2).trans
        ((congrArg (· • _) h2).trans (zero_smul ℝ _))
  eq_of_slice k A B x hA hB hx hAB := by
    obtain ⟨p, hp, rfl⟩ := (W.toEnd k).toEnd.map.image_source_eq_target.superset hx
    have hp' := ((W.endAt k).mem_source_map p).1 hp
    have h1 : (W.toEnd k).slice A p.1 = (W.toEnd k).slice B p.1 := funext fun y => by
      have h2 : (p.1, y) ∈ (W.toEnd k).toEnd.map.source := ((W.endAt k).mem_source_map _).2 hp'
      refine PiLp.ext fun i => congrArg (fun a : FormSpace => a i.succ)
        (hAB _ ((W.toEnd k).toEnd.map.map_source h2) ?_)
      rw [(W.toEnd k).toEnd.map.left_inv h2, (W.toEnd k).toEnd.map.left_inv hp]
    refine (hP.isWeightedTerm k A hA p.1 hp' p.2).trans (Eq.trans ?_
      (hP.isWeightedTerm k B hB p.1 hp' p.2).symm)
    rw [h1]

variable (W P δ) in
/-- Before the time `δ` the perturbation `P` is zero.  On the ends it only depends on the slices,
and its derivatives are symmetric. -/
structure IsSymmetricAfter : Prop where
  isSliced : F.IsSliced {x | W.time x < δ} (fun k x => ((W.toEnd k).toEnd.map.symm x).1)
    (fun k => (W.toEnd k).toEnd.map.target) P.toFun
  isSymmetricOn (k : κ) : P.IsSymmetricOn (W.toEnd k).toEnd.map.target

variable [I.Boundaryless] [T2Space M]

/-- Slice terms with a weight on the ends. -/
theorem HasTerms.isSymmetricAfter [J.Boundaryless] (hP : W.HasTerms φ S P)
    (h0 : ∀ t < δ, φ t = 0) : W.IsSymmetricAfter P δ :=
  have := sigmaCompactSpace_quotient I M
  ⟨hP.isSliced h0, fun k => ((hP.isWeightedTerm k).isSymmetricOn fun _ ht => ht).mono fun _ hx =>
    ⟨hx, ((W.endAt k).mem_source_map _).1 ((W.toEnd k).toEnd.map.map_target hx)⟩⟩

namespace IsSymmetricAfter

/-- Sums. -/
theorem add {Q : Perturbation F} (hP : W.IsSymmetricAfter P δ) (hQ : W.IsSymmetricAfter Q δ) :
    W.IsSymmetricAfter (P + Q) δ :=
  have := sigmaCompactSpace_quotient I M
  ⟨hP.isSliced.add hQ.isSliced, fun k => (hP.isSymmetricOn k).add (hQ.isSymmetricOn k)⟩

variable [J.Boundaryless] [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
  (hP : W.IsSymmetricAfter P δ) (hδ : 0 < δ)
include hP hδ

section Cokernel

variable {A : M → FormSpace} (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C) {p : Lp (ImaginaryForm 4) 2 T.volume}
  (hp : ∀ J, ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0)
include hp

omit [J.Boundaryless] [Finite κ] in
/-- Forms orthogonal to the range are smooth on an end. -/
private theorem exists_isSmooth_end [Nonempty M] (k : κ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t ∈ tsupport χ, 0 < ε k * t) :
    ∃ w : M → ImaginaryForm 4, F.imaginaryValues.IsSmooth w ∧ ∀ᵐ x ∂T.volume, w x =
      (W.toEnd k).toEnd.map.target.indicator
        (fun x => χ ((W.toEnd k).toEnd.map.symm x).1) x • p x := by
  have (k : κ) : PreconnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (PreconnectedSpace (N k).Slice)
  have hPS := W.isEndSystem.isProductSystem (Φ := fun k => (W.toEnd k).toEnd) hδ
  have hD := hP.isSliced.dependsOn hPS
  have hL := (W.toEnd k).toEnd.isProduct
  obtain ⟨hm, he⟩ := P.exists_sliceDeriv_eq hA hC hb
  obtain ⟨f, w, -, -, hw, hwp, -⟩ :=
    isParallelSymbol_imaginarySymbol.exists_isSmooth_indicator isDiracSymbol_imaginarySymbol hL
      (fun x hx => sum_frameDeriv_smul hL (W.toEnd k).isIdentification.toIsIdentification rfl
        (fun q hq => congrArg Prod.fst ((W.toEnd k).toEnd.map.left_inv hq)) hx) hm
      (fun {χ} hχ => hD.valueDeriv_lpSmul hA hC hχ fun x y hy => by
        obtain ⟨-, l, hx, hy, hyt⟩ := hy
        by_cases hlk : l = k
        · subst hlk
          rw [indicator_of_mem hy, indicator_of_mem hx]
          exact congrArg χ hyt
        · rw [indicator_of_notMem fun h => hlk (hPS.eq_of_mem l k y hy h),
            indicator_of_notMem fun h => hlk (hPS.eq_of_mem l k x hx h)])
      (fun K => by rw [← he]; exact hp K) (fun u hu =>
        InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F.onCover)
          (QuaternionBundle.isConnection_comp_proj_iff.2 hA) hu) hL.isOpen_times subset_rfl
      (fun m f hf => Perturbation.memLoc_valueDeriv hA hC hf)
      (fun {ψ} hψ hψ' hψc hψO f g => by
        obtain ⟨-, h2, h3⟩ := hL.contMDiff_indicator hψ' hψc hψO
        exact (hP.isSymmetricOn k).inner_valueDeriv hA hC hψ h2
          (h3.trans inter_subset_left) f g)
      hχ hχc hχ0
  exact ⟨w, hw, hwp⟩

omit [J.Boundaryless] in
/-- Forms orthogonal to the range are smooth on the ends. -/
private theorem exists_isSmooth_time [Nonempty M] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : tsupport χ ⊆ Ioi 0) :
    ∃ w : M → ImaginaryForm 4, F.imaginaryValues.IsSmooth w ∧
      ∀ᵐ x ∂T.volume, w x = χ (W.time x) • p x := by
  have := Fintype.ofFinite κ
  have hε (k : κ) : ε k ≠ 0 := fun h => by simpa [h] using W.sign_mul_self k
  choose w hw hwp using fun k => exists_isSmooth_end hP hδ hA hb hC hp k
    (χ := fun t => χ (ε k * t)) (hχ.comp (contDiff_const.mul contDiff_id))
    (hχc.comp_homeomorph (Homeomorph.mulLeft₀ (ε k) (hε k)))
    fun t ht => hχ0 (tsupport_comp_subset_preimage χ (continuous_const_mul (ε k)) ht)
  refine ⟨fun x => ∑ k, w k x, MetricBundle.isSmooth_sum _ hw, ?_⟩
  filter_upwards [ae_all_iff.2 hwp] with x hx
  simp only [hx]
  rcases le_or_gt (W.time x) 0 with h | h
  · rw [image_eq_zero_of_notMem_tsupport fun h' => (hχ0 h').not_ge h, zero_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [indicator_of_notMem fun h' => ?_, zero_smul]
    exact (W.isEndSystem.iUnion_target.subset (mem_iUnion_of_mem k h')).not_ge h
  · obtain ⟨k, q, hq, hqx⟩ := W.isEndSystem.exists_map_eq h
    have h1 : x ∈ (W.toEnd k).toEnd.map.target := hqx ▸ (W.toEnd k).toEnd.map.map_source hq
    rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), indicator_of_mem h1]
    · refine congrArg (fun t => χ t • p x) ((congrArg (ε k * ·) ?_).trans
        ((W.isEndSystem.apply_map k q hq).symm.trans (congrArg W.time hqx)))
      exact (congrArg (fun x => ((W.toEnd k).toEnd.map.symm x).1) hqx.symm).trans
        (congrArg Prod.fst ((W.toEnd k).toEnd.map.left_inv hq))
    · rw [indicator_of_notMem fun h' => ?_, zero_smul]
      exact (W.isEndSystem.disjoint hl).notMem_of_mem_left h' h1

/-- Forms orthogonal to the range are smooth off the ends. -/
private theorem exists_isSmooth_core [Nonempty M] {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hbδ : b < δ) (h1 : ∀ t < a, η t = 1) (h2 : ∀ t, b < t → η t = 0) :
    ∃ w : M → ImaginaryForm 4, F.imaginaryValues.IsSmooth w ∧
      ∀ᵐ x ∂T.volume, w x = η (W.time x) • p x := by
  set θ : M → ℝ := fun x => η (W.time x)
  have ht := W.isEndSystem.contMDiff
  have hθ : IsSmoothFunction I θ := hη.contMDiff.comp ht
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, b / 2, by linarith, by linarith⟩
  obtain ⟨w, hw, hwp⟩ := exists_isSmooth_time hP hδ hA hb hC hp χ.contDiff χ.hasCompactSupport
    fun t ht => by
      rw [χ.tsupport_eq, Real.closedBall_eq_Icc] at ht
      exact (show 0 < (a + b) / 2 - b / 2 by linarith).trans_le ht.1
  have hd (x : M) : χ (W.time x) = 1 ∨ ∀ i, T.frameDeriv i θ x = 0 := by
    rcases lt_or_ge (W.time x) a with h | h
    · exact .inr fun i => (T.frameDeriv_congr i ((ht.continuous.continuousAt.eventually_lt_const
        h).mono fun y hy => h1 _ hy)).trans (T.frameDeriv_fun_const i 1 x)
    rcases lt_or_ge b (W.time x) with h' | h'
    · exact .inr fun i => (T.frameDeriv_congr i ((ht.continuous.continuousAt.eventually_const_lt
        h').mono fun y hy => h2 _ hy)).trans (T.frameDeriv_fun_const i 0 x)
    · refine .inl (χ.one_of_mem_closedBall ?_)
      rw [Real.closedBall_eq_Icc]
      exact ⟨(by linarith : (a + b) / 2 - (b - a) / 2 = a).trans_le h,
        h'.trans_eq (by linarith : b = (a + b) / 2 + (b - a) / 2)⟩
  have (k : κ) : PreconnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (PreconnectedSpace (N k).Slice)
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨g, hg⟩ := (hP.isSliced.dependsOn (W.isEndSystem.isProductSystem
    (Φ := fun k => (W.toEnd k).toEnd) hδ)).exists_isSolutionAlong hA hC W.isEndSystem.isExhaustion
      hR hb hp
  obtain ⟨Y, hY, hYe⟩ := hg.exists_field
  have hUe := hYe {x | W.time x < δ} (isOpen_lt ht.continuous continuous_const) fun x =>
    disjoint_left.2 fun y hy => hy.1
  set γ : Fin 4 → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 := fun i =>
    -ContinuousLinearMap.adjoint (imaginarySymbol i)
  have hγ : IsParallelSymbol F.imaginaryValues F.imaginaryForms γ :=
    QuaternionBundle.isParallelSymbol_imaginarySymbol.adjoint
  have hD {u : M → ImaginaryForm 4} (hu : F.imaginaryValues.IsSmooth u) :
      F.imaginaryForms.IsSmooth fun x => ∑ i, γ i (F.imaginaryValues.deriv i u x) := by
    simpa [MetricBundle.gradient_apply] using
      (isParallelSymbol_iff.1 hγ).isSmooth (MetricBundle.isSmooth_gradient hu)
  have hκ : F.imaginaryForms.IsSmooth fun x => ∑ i, T.frameDeriv i θ x • γ i (w x) :=
    (congrArg F.imaginaryForms.IsSmooth (funext fun x => by
      simp [MetricBundle.deriv_smul (hθ.isDiffFunctionAt x) (hw.isDiffAt x),
        Finset.sum_add_distrib, Finset.smul_sum])).mp ((hD (hw.smul hθ)).sub ((hD hw).smul hθ))
  have hYs (y) (u : Cover I M → ImaginaryForm 4) (hu : F.imaginaryValues.cover.IsSmoothAt u y) :
      F.imaginaryForms.cover.IsSmoothAt (fun z => Y (proj z) (u z)) y := by
    set k := T.cover.index y
    have hk : y ∈ T.cover.source k := T.cover.mem_source_index y
    let L (z : Cover I M) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
      ((F.imaginaryForms.cover.turn k z).toLinearEquiv.toLinearMap ∘ₗ (Y (proj z)).toLinearMap ∘ₗ
        (F.imaginaryValues.cover.turn k z).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
    have hL : ContMDiffAt I 𝓘(ℝ, ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) ∞ L y :=
      InstantonKnot.contMDiffAt_clm_of_apply fun v =>
        (hY k v).contMDiffAt ((T.cover.isOpen_source k).mem_nhds hk)
    exact (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 ((hL.clm_apply
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 hu)).congr_of_eventuallyEq
        (.of_forall fun z => congrArg (fun v => F.imaginaryForms.cover.turn k z (Y (proj z) v))
          ((F.imaginaryValues.cover.turn k z).symm_apply_apply _).symm))
  obtain ⟨v, hv, hpv⟩ := (hg.isLocalJet.smul hθ).exists_isSmooth T.finrank_eq hγ
    isDiracSymbol_imaginarySymbol.adjoint hYs (q := 0)
    ⟨fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩ (κ := fun x =>
      ∑ i, T.frameDeriv i θ x • γ i (w x)) (by
        filter_upwards [hUe, hwp] with x h3 h4
        have h5 (i : Fin 4) : T.frameDeriv i θ x • w x = T.frameDeriv i θ x • p x := by
          rcases hd x with h | h
          · rw [h4, h, one_smul]
          · rw [h, zero_smul, zero_smul]
        have h6 : θ x • (∑ i, γ i (g x i) + Y x (p x)) = 0 := by
          rcases lt_or_ge (W.time x) δ with h | h
          · rw [h3 h, smul_zero]
          · rw [show θ x = 0 from h2 _ (hbδ.trans_le h), zero_smul]
        simp only [← map_smul, h5]
        simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, add_assoc,
          ← smul_add, LinearMap.zero_apply, smul_zero, add_zero, h6]) fun m _ => hκ.memLoc _
  exact ⟨v, hv, hpv.symm⟩

/-- **The cokernel consists of obstructions.** -/
theorem exists_isObstruction [Nonempty M] :
    ∃ ψ, P.IsObstruction A ψ ∧ ∀ᵐ x ∂T.volume, toForm (p x) = ψ x := by
  refine Perturbation.exists_isObstruction hA hb hC hp fun K hK => ?_
  obtain ⟨r, hr⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  let η : ℝ → ℝ := fun t => Real.smoothTransition (2 - 4 * t / δ)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 (t : ℝ) (ht : t < δ / 4) : η t = 1 := Real.smoothTransition.one_of_one_le (by
    have := (div_le_iff₀ hδ).2 (show 4 * t ≤ 1 * δ by linarith)
    linarith)
  have h2 (t : ℝ) (ht : δ / 2 < t) : η t = 0 := Real.smoothTransition.zero_of_nonpos (by
    have := (le_div_iff₀ hδ).2 (show 2 * δ ≤ 4 * t by linarith)
    linarith)
  let ζ : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  obtain ⟨v, hv, hvp⟩ := exists_isSmooth_core hP hδ hA hb hC hp hη (a := δ / 4) (b := δ / 2)
    (by linarith) (by linarith) (by linarith) h1 h2
  have h3 : tsupport (fun t => (1 - η t) * ζ t) ⊆ Ioi 0 :=
    (closure_minimal (Function.support_subset_iff'.2 fun t ht => by
      rw [h1 t (not_le.1 ht), sub_self, zero_mul]) isClosed_Ici).trans
        (Ici_subset_Ioi.2 (by linarith : 0 < δ / 4))
  obtain ⟨w, hw, hwp⟩ := exists_isSmooth_time hP hδ hA hb hC hp
    ((contDiff_const.sub hη).mul ζ.contDiff) ζ.hasCompactSupport.mul_left h3
  refine ⟨_, hv.add hw, ?_⟩
  filter_upwards [hvp, hwp] with x h4 h5 hx
  have h6 : (1 - η (W.time x)) * ζ (W.time x) = 1 - η (W.time x) := by
    rcases lt_or_ge (W.time x) (δ / 4) with h | h
    · rw [h1 _ h, sub_self, zero_mul]
    · rw [ζ.one_of_mem_closedBall, mul_one]
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact (hr (mem_image_of_mem _ hx)).trans ((le_abs_self r).trans (by simp [ζ]))
  rw [h4, h5, h6, ← add_smul, add_sub_cancel, one_smul]

end Cokernel

/-- **The linearised equation is onto** together with some terms if no obstruction is orthogonal to
them. -/
theorem isOntoWith {𝓢 : Set (Perturbation F)} {A : M → FormSpace}
    (h : ∀ ψ, P.IsObstruction A ψ → (∀ R ∈ 𝓢, ∫ x, ⟪ψ x, R.toFun A x⟫ ∂T.volume = 0) → ψ = 0) :
    P.IsOntoWith 𝓢 A := by
  intro hA hb C hC p hp hp𝓢
  refine Lp.ext ?_
  rcases isEmpty_or_nonempty M
  · exact .of_forall isEmptyElim
  obtain ⟨ψ, hψ, hpψ⟩ := hP.exists_isObstruction hδ hA hb hC hp
  obtain rfl := h ψ hψ fun R hR => (integral_congr_ae (hpψ.mono fun x hx => by
    rw [hx])).symm.trans (hp𝓢 R hR)
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
  rw [h2]
  exact toForm.injective (h1.trans (map_zero toForm).symm)

end IsSymmetricAfter

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
