/-
The derivative of the weighted equation with varying ends is onto.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.EndFamily
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.FiniteExtension
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.SliceWeight
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SliceSolution

/-!
# The total derivative of the weighted equation

Let a connection have a limit on the slices of a product end, and let `a k` be finitely many forms
which do not decay on some of the ends.  The deformation operator on forms which decay on all ends,
together with these forms, has at least the index of the deformation operator on forms which may
grow on the ends in question.  So if the latter is onto, the former is onto, too.

## Main results

* `FurtherProofs.PropertyP.IsEndFamily.surjective_total`: the total derivative is onto.
* `FurtherProofs.PropertyP.IsProductEnd.isFredholm_weightedDeformation`: the indices.
-/

open Set MeasureTheory Manifold Filter Function Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open SeibergWitten (jetValue coeFn_jetValue)
open FarTopology.InstantonClosed SpectralFlow

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {τ ρ : M → ℝ} {δ : ℝ} {A : Fin 4 → M → ℍ[ℝ]}

variable (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hρ : IsWeightFunction e G ρ) (hρ0 : ∀ x, 0 ≤ ρ x)

/-- **The deformation operators with two weights** are conjugate by the quotient of the weights. -/
theorem weightedDeformation_twistedJetSmul (J : TwistedJets (twistForm q) imaginaryForms he) :
    weightedDeformation ht hA hm hτ hτG δ (twistedJetSmul ht ht.isIsometricAction_twistForm he
        (hρ.isBoundedCutoff_exp hρ0) (fun g x => by rw [hρ.smul]) J) +
      gradientTerm ht he hρ (twistedValue (twistForm q) imaginaryForms he (twistedJetSmul ht
        ht.isIsometricAction_twistForm he (hρ.isBoundedCutoff_exp hρ0)
          (fun g x => by rw [hρ.smul]) J)) =
      twistedSmul (hρ.isBoundedCutoff_exp hρ0) (fun g x => by rw [hρ.smul])
        (weightedDeformation ht hA hm hτ hτG δ J) := by
  have hθ := hρ.isBoundedCutoff_exp hρ0
  have hθG : ∀ (g : G) (x : M), Real.exp (-ρ (g • x)) = Real.exp (-ρ x) := fun g x => by
    rw [hρ.smul]
  set f := twistedValue (twistForm q) imaginaryForms he J
  have h1 : twistedValue (twistForm q) imaginaryForms he (twistedJetSmul ht
      ht.isIsometricAction_twistForm he hθ hθG J) = twistedSmul hθ hθG f :=
    Subtype.ext (jetValue_jetSmul hθ J.1)
  have h2 : twistedSymbol ht ht.isTwistedSymbol_deformationSymbol he hθ hθG f =
      -twistedSmul hθ hθG (gradientTerm ht he hρ f) := Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_twistedField (memLp_top_symbolAt he hθ deformationSymbol)
        (isTwistedField_symbolAt ht ht.isTwistedSymbol_deformationSymbol hθ.contMDiff hθG) f,
      coeFn_lpSmul hθ (gradientTerm ht he hρ f).1, coeFn_twistedField (hρ.memLp_top he)
        (hρ.isTwistedField ht) f, Lp.coeFn_neg (lpSmul FormSpace hθ (gradientTerm ht he hρ f).1)]
      with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h4.symm)
    have h5 : (gradientTerm ht he hρ f).1 x = symbolAt e deformationSymbol ρ x (f.1 x) := h3
    rw [Pi.neg_apply, h2, h5]
    simp only [symbolAt, hρ.frameDeriv_exp, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib]))
  have h3 := deformationOperator_twistedJetSmul ht hA hm hθ hθG J
  have h4 : weightTerm ht he hτ hτG (-δ) (twistedSmul hθ hθG f) =
      twistedSmul hθ hθG (weightTerm ht he hτ hτG (-δ) f) :=
    twistedField_twistedSmul hθ hθG _ _ f
  have h5 : gradientTerm ht he hρ (twistedSmul hθ hθG f) =
      twistedSmul hθ hθG (gradientTerm ht he hρ f) := twistedField_twistedSmul hθ hθG _ _ f
  have h6 : ∀ K, weightedDeformation ht hA hm hτ hτG δ K = deformationOperator ht hA hm K +
      weightTerm ht he hτ hτG (-δ) (twistedValue (twistForm q) imaginaryForms he K) := fun K => rfl
  rw [h6, h6, h1, h3, h2, h4, h5, map_add]
  abel

/-- Forms which grow less than the quotient of the weights have a twisted jet. -/
theorem exists_twistedValue_eq {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {b : M → FormSpace} (hb : ContMDiff I 𝓘(ℝ, FormSpace) ∞ b)
    (hbc : IsCarried (twistForm q) imaginaryForms b)
    (hb2 : MemLp (fun x => Real.exp (-(ρ x - δ * τ x)) • b x) 2 (frameVolume e))
    {d : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hd : d.1 =ᵐ[frameVolume e] fun x => Real.exp (δ * τ x) • deformationAt he A b x) :
    ∃ K : TwistedJets (twistForm q) imaginaryForms he,
      (fun x => (K.1.1 x).1) =ᵐ[frameVolume e]
        (fun x => Real.exp (-(ρ x - δ * τ x)) • b x) ∧
      weightedDeformation ht hA hm hτ hτG δ K +
        gradientTerm ht he hρ (twistedValue (twistForm q) imaginaryForms he K) =
          twistedSmul (hρ.isBoundedCutoff_exp hρ0) (fun g x => by rw [hρ.smul]) d := by
  have hθ := hρ.isBoundedCutoff_exp hρ0
  have hψ := hρ.sub_mul hτ hτG δ
  set θ : M → ℝ := fun x => Real.exp (-(ρ x - δ * τ x))
  have hθs : ContMDiff I 𝓘(ℝ) ∞ θ := Real.contDiff_exp.comp_contMDiff hψ.contMDiff.neg
  have hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => θ x • b x := hθs.smul hb
  have hwc : IsCarried (twistForm q) imaginaryForms fun x => θ x • b x :=
    ⟨fun x => imaginaryForms.smul_mem _ (hbc.mem x), fun g x => by
      simp only [θ, hτG, hρ.smul, hbc.smul, map_smul]⟩
  set W := (hρ.memLp_top he).sub (hτ.memLp_top_weight he deformationSymbol δ)
  have hg : ∀ x, deformationAt he A (fun x => θ x • b x) x =
      Real.exp (-ρ x) • Real.exp (δ * τ x) • deformationAt he A b x -
        (symbolAt e deformationSymbol ρ x (θ x • b x) -
          δ • symbolAt e deformationSymbol τ x (θ x • b x)) := fun x => by
    have h1 : Real.exp (-ρ x) * Real.exp (δ * τ x) = θ x := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h2 : ∀ k, frameDeriv e k θ x = -(θ x * (frameDeriv e k ρ x - δ * frameDeriv e k τ x)) :=
      fun k => (hψ.frameDeriv_exp k x).trans (by rw [hρ.frameDeriv_sub_mul hτ])
    have h3 : ∑ k, deformationSymbol k (frameDeriv e k θ x • b x) =
        -(symbolAt e deformationSymbol ρ x (θ x • b x) -
          δ • symbolAt e deformationSymbol τ x (θ x • b x)) := by
      simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, Finset.smul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, h2, map_smul]
      exact Finset.sum_congr rfl fun k _ => by module
    rw [smul_smul, h1, sub_eq_add_neg, ← h3]
    simp only [deformationAt, frameDeriv_fun_smul e _ (hθs.mdifferentiableAt (x := x) (by simp))
      (hb.mdifferentiableAt (by simp)), map_add, map_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum]
    abel
  set F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
    ⟨hb2.toLp _, _, hb2.coeFn_toLp, hwc.mem, hwc.smul⟩
  set D := twistedSmul hθ (fun g x => by rw [hρ.smul]) d - (gradientTerm ht he hρ F +
    weightTerm ht he hτ hτG (-δ) F) with hD
  have hg2 : D.1 =ᵐ[frameVolume e] deformationAt he A fun x => θ x • b x := by
    have h1 : D.1 = lpSmul FormSpace hθ d.1 - ((gradientTerm ht he hρ F).1 +
      (weightTerm ht he hτ hτG (-δ) F).1) := rfl
    rw [h1]
    filter_upwards [Lp.coeFn_sub (lpSmul FormSpace hθ d.1) _, coeFn_lpSmul hθ d.1, hd,
      Lp.coeFn_add (gradientTerm ht he hρ F).1 (weightTerm ht he hτ hτG (-δ) F).1,
      coeFn_twistedField (hρ.memLp_top he) (hρ.isTwistedField ht) F,
      coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
        (hτ.isTwistedField_weight ht hτG (-δ)) F, hb2.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, hg]
    have h8 : F.1 x = θ x • b x := h7
    rw [h8] at h5 h6
    refine congrArg _ ((congrArg₂ _ h5 h6).trans ?_)
    rw [_root_.smul_apply, neg_smul, sub_eq_add_neg]
  obtain ⟨K, hK, hDK⟩ := exists_deformationOperator_eq ht hτ hN hA hm hb2 hwc
    ((Lp.memLp D.1).ae_eq hg2) ((isWeakSolution_of_contMDiff he deformationSymbol hw).congr
      (ae_eq_refl _) (ae_of_all _ fun x => (add_sub_cancel_right _ _).symm))
  refine ⟨K, hK, ?_⟩
  have h1 : deformationOperator ht hA hm K = D := Subtype.ext (Lp.ext (hDK.trans hg2.symm))
  have h2 : twistedValue (twistForm q) imaginaryForms he K = F := Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_jetValue he K.1, hK, hb2.coeFn_toLp] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)))
  have h3 : weightedDeformation ht hA hm hτ hτG δ K = deformationOperator ht hA hm K +
    weightTerm ht he hτ hτG (-δ) (twistedValue (twistForm q) imaginaryForms he K) := rfl
  rw [h3, h1, h2, hD]
  abel

include hρ0 in
/-- **The total derivative is onto**, if the operator for the larger weight is onto and its index is
at most that of the other operator plus the number of the further forms. -/
theorem IsEndFamily.surjective_total {κ : Type*} [Fintype κ] {a : κ → M → FormSpace}
    (hfam : IsEndFamily he q τ δ A a) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hF : (weightedDeformation ht hA hm hτ hτG δ).IsFredholm)
    (hF' : (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
        twistedValue (twistForm q) imaginaryForms he).IsFredholm)
    (hi : (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
        twistedValue (twistForm q) imaginaryForms he).toLinearMap.index ≤
      (weightedDeformation ht hA hm hτ hτG δ).toLinearMap.index + Fintype.card κ)
    (hD : Surjective (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
      twistedValue (twistForm q) imaginaryForms he))
    (had : ∀ k, MemLp (fun x => Real.exp (δ * τ x) • deformationAt he A (a k) x) 2 (frameVolume e))
    (ha : ∀ k, MemLp (fun x => Real.exp (-(ρ x - δ * τ x)) • a k x) 2 (frameVolume e))
    (hnd : ∀ y : κ → ℝ, MemLp (fun x => Real.exp (δ * τ x) • ∑ k, y k • a k x) 2 (frameVolume e) →
      y = 0)
    (hv : ∀ v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      (∀ K, ⟪v, weightedDeformation ht hA hm hτ hτG δ K⟫ = 0) → ∀ᵐ x ∂frameVolume e, v.1 x 0 = 0) :
    Surjective fun p : TwistedJets (twistForm q) imaginaryForms he × (κ → ℝ) =>
      weightedDeformation ht hA hm hτ hτG δ p.1 + ∑ k, p.2 k • hfam.derivTerm ht hA hτG k := by
  have hθ := hρ.isBoundedCutoff_exp hρ0
  have hθG : ∀ (g : G) (x : M), Real.exp (-ρ (g • x)) = Real.exp (-ρ x) := fun g x => by
    rw [hρ.smul]
  set V := twistedValue (twistForm q) imaginaryForms he
  set Dm := weightedDeformation ht hA hm hτ hτG δ with hDm
  -- the full derivatives
  have hd : ∀ k, ∃ d : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      d.1 =ᵐ[frameVolume e] fun x => Real.exp (δ * τ x) • deformationAt he A (a k) x := fun k =>
    have hc := isCarried_deformationAt (he := he) ht hA (hfam.contMDiff k) (hfam.isCarried k)
    ⟨⟨(had k).toLp _, _, (had k).coeFn_toLp, fun x => imaginaryForms.smul_mem _ (hc.mem x),
      fun g x => by rw [hτG, hc.smul, map_smul]⟩, (had k).coeFn_toLp⟩
  choose d hd using hd
  choose K hK hDK using fun k => exists_twistedValue_eq ht hA hm hτ hτG hρ hρ0 hN
    (hfam.contMDiff k) (hfam.isCarried k) (ha k) (hd k)
  have hsum : Surjective (Dm.toLinearMap.coprod (∑ k, (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ)
      k).smulRight (d k))) := by
    have := hF.finite_ker
    have := hF.finite_coker
    have := hF'.finite_ker
    have hc : ∀ (F : κ → TwistedJets (twistForm q) imaginaryForms he) (y : κ → ℝ),
        (∑ k, (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).smulRight (F k)) y =
          ∑ k, y k • F k := fun F y => by simp
    refine surjective_coprod_of_index_le _ hD (by simpa using hi)
      ((twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG).toLinearMap.coprod
        (∑ k, (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).smulRight (K k))) ?_ ?_
    · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [LinearMap.coprod_apply, hc] at hp
      set S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := ∑ k, p.2 k • V (K k)
      have h1 : lpSmul FormSpace hθ (V p.1).1 + S.1 = 0 := by
        have h1 := congrArg V hp
        rw [map_add, map_sum, map_zero] at h1
        simp only [map_smul] at h1
        exact (congrArg (· + S.1) (jetValue_jetSmul hθ p.1.1).symm).trans (congrArg Subtype.val h1)
      have h2 : ∀ᵐ x ∂frameVolume e, (V p.1).1 x = -(Real.exp (δ * τ x) • ∑ k, p.2 k • a k x) := by
        filter_upwards [Lp.coeFn_add (lpSmul FormSpace hθ (V p.1).1) S.1,
          coeFn_lpSmul hθ (V p.1).1, coeFn_sum_smul p.2 fun k => V (K k), Lp.ext_iff.1 h1,
          Lp.coeFn_zero FormSpace 2 (frameVolume e), ae_all_iff.2 hK,
          ae_all_iff.2 fun k => coeFn_jetValue he (K k).1] with x h1 h2 h3 h4 h5 h6 h7
        rw [h1, h5, Pi.add_apply, h2] at h4
        have h8 : S.1 x = Real.exp (-ρ x) • Real.exp (δ * τ x) • ∑ k, p.2 k • a k x := by
          refine h3.trans ?_
          rw [smul_smul, ← Real.exp_add, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_comm]
          refine congrArg (p.2 k • ·) ((h7 k).trans ((h6 k).trans ?_))
          congr 2
          ring
        rw [h8, ← smul_add] at h4
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h4).resolve_left (Real.exp_pos _).ne')
      have hy : p.2 = 0 := hnd p.2 ((Lp.memLp (V p.1).1).neg.ae_eq (h2.mono fun x hx => by
        rw [Pi.neg_apply, hx, neg_neg]))
      have h3 : (V p.1).1 = 0 := Lp.ext (by
        filter_upwards [h2, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h2 h3
        refine (h2.trans ?_).trans h3.symm
        simp [hy])
      exact Prod.ext (Subtype.ext (injective_jetValue he
        (h3.trans (map_zero (jetValue he FormSpace)).symm))) hy
    · intro p hp
      have h1 : ∀ J, (Dm + gradientTerm ht he hρ ∘L V) (twistedJetSmul ht
          ht.isIsometricAction_twistForm he hθ hθG J) = twistedSmul hθ hθG (Dm J) :=
        weightedDeformation_twistedJetSmul ht hA hm hτ hτG hρ hρ0
      have h2 : ∀ k, (Dm + gradientTerm ht he hρ ∘L V) (K k) = twistedSmul hθ hθG (d k) := hDK
      have h3 : Dm p.1 + ∑ k, p.2 k • d k = 0 := by simpa using hp
      rw [LinearMap.coprod_apply, hc]
      refine (map_add (Dm + gradientTerm ht he hρ ∘L V) _ _).trans ?_
      rw [map_sum]
      simp only [map_smul]
      refine (congrArg₂ (· + ·) (h1 p.1) (Finset.sum_congr rfl fun k _ =>
        congrArg (p.2 k • ·) (h2 k))).trans ?_
      have h4 := congrArg (twistedSmul hθ hθG) h3
      rw [map_add, map_sum, map_zero] at h4
      simpa only [map_smul] using h4
  have hr : ∀ k, ∃ J, Dm J = hfam.derivTerm ht hA hτG k - d k := fun k => by
    have h1 : hfam.derivTerm ht hA hτG k - d k ∈ (Dm.range : Submodule ℝ _)ᗮᗮ := by
      refine (Submodule.mem_orthogonal _ _).2 fun v hv' => ?_
      refine (L2.inner_def v.1 ((hfam.derivTerm ht hA hτG k).1 - (d k).1)).trans
        (integral_eq_zero_of_ae ?_)
      filter_upwards [hv v fun J => (real_inner_comm _ _).trans (hv' _ ⟨J, rfl⟩), hd k,
        (hfam.memLp_deriv k).coeFn_toLp, Lp.coeFn_sub (hfam.derivTerm ht hA hτG k).1 (d k).1]
        with x h1 h2 h3 h4
      have h5 : (hfam.derivTerm ht hA hτG k).1 x = _ := h3
      rw [h4, Pi.sub_apply, h5, h2, ← smul_sub, Pi.zero_apply, PiLp.inner_apply, Fin.sum_univ_succ,
        h1, inner_zero_left, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [selfDualPart_apply_succ]
    rw [Submodule.orthogonal_orthogonal_eq_closure,
      hF.isClosed_range.submodule_topologicalClosure_eq] at h1
    exact h1
  choose L hL using hr
  intro t
  obtain ⟨p, hp⟩ := hsum t
  refine ⟨(p.1 - ∑ k, p.2 k • L k, p.2), ?_⟩
  have h3 : Dm p.1 + ∑ k, p.2 k • d k = t := by simpa using hp
  simp only [map_sub, map_sum, map_smul, hL, smul_sub, Finset.sum_sub_distrib]
  rw [← h3]
  abel

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {β : Fin 3 → N → ℍ[ℝ]} {p : N → ℝ}
  {κ : Type*} [Fintype κ] {a : κ → M → FormSpace}

/-- **The two operators with weights are Fredholm**, and their indices differ by the flow. -/
theorem IsProductEnd.isFredholm_weightedDeformation (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht' : IsTwist f q) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) (hβ : IsConnection J q β)
    (hlim : HasFormLimit τ R j A β) (hp : Continuous p) (hpG : ∀ (g : G) (y : N), p (g • y) = p y)
    {T : ℝ} (hρp : ∀ x, T < τ x → ∀ k, frameDeriv e k ρ x =
      p (j.symm x).2 * frameDeriv e k τ x)
    (hinj : Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hβ + -δ • ContinuousLinearMap.id ℝ _)))
    (hinj' : Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hβ + -δ • ContinuousLinearMap.id ℝ _ +
        sliceMultiple q hf hp hpG))) :
    (weightedDeformation ht hA hm hτ hτG δ).IsFredholm ∧
      (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
        twistedValue (twistForm q) imaginaryForms he).IsFredholm ∧
      (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
        twistedValue (twistForm q) imaginaryForms he).toLinearMap.index -
        (weightedDeformation ht hA hm hτ hτG δ).toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
        (connectionTerm ht' hf hβ + -δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht' hf hβ + -δ • ContinuousLinearMap.id ℝ _ +
          sliceMultiple q hf hp hpG) := by
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) :=
    fun _ => ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  have hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (K := 0) (fun i => (h0 i).1.continuous) hC
      fun i x => by simp
  obtain ⟨B, hB, hAB⟩ := h.exists_hasSliceLimit hf he ht ht' (h0 := h0) (hm0 := hm0) (hA := hA)
    (hm := hm) hβ hlim
  have hBm := IsProductEnd.HasSliceLimit.add h hf he ht ht' hB
    (h.hasSliceLimit_weightTerm hf he ht ht' hτ hτG (-δ))
  have hBp := IsProductEnd.HasSliceLimit.add h hf he ht ht' hBm
    (h.hasSliceLimit_gradientTerm hf he ht ht' hρ hp hpG hρp)
  have h1 : weightedDeformation ht hA hm hτ hτG δ = deformationOperator ht h0 hm0 +
      (B + weightTerm ht he hτ hτG (-δ)) ∘L twistedValue (twistForm q) imaginaryForms he :=
    (congrArg (· + weightTerm ht he hτ hτG (-δ) ∘L _) hAB).trans (add_assoc _ _ _)
  have h2 : weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
      twistedValue (twistForm q) imaginaryForms he = deformationOperator ht h0 hm0 +
        (B + weightTerm ht he hτ hτG (-δ) + gradientTerm ht he hρ) ∘L
          twistedValue (twistForm q) imaginaryForms he :=
    (congrArg (· + gradientTerm ht he hρ ∘L _) h1).trans (add_assoc _ _ _)
  rw [h2, h1]
  exact ⟨h.isFredholm_of_hasSliceLimit hf he ht ht' hτ hτG hC hBm hinj,
    h.isFredholm_of_hasSliceLimit hf he ht ht' hτ hτG hC hBp hinj',
    h.index_sub_index_eq_boundedFlow hf he ht ht' hτ hτG hC hBm hBp hinj hinj'⟩

end FurtherProofs.PropertyP
