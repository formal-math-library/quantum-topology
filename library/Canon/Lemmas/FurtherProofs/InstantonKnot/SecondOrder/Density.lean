/-
Sections whose derivatives are of class `L²_1` are of class `L²_2`.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Exhaustion
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Piece

/-!
# Smooth sections are dense

A section of class `L²_1` whose covariant derivative is a form of class `L²_1` is of class `L²_2`: a
limit of smooth sections with compact support.  The manifold has to have an exhaustion with bounded
first and second derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.secondPairs F`: the sections of class `L²_1` whose
  covariant derivatives are of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.secondJets_eq_secondPairs`: these sections are of
  class `L²_2`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function Module

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {a : M → V}

/-- The pairs of a section of class `L²_1` and its covariant derivative, if this is of class
`L²_1`. -/
def secondPairs (F : MetricBundle T V) : Submodule ℝ (SecondJetSpace T V) where
  carrier := {J | J.fst ∈ F.jets ∧ J.snd ∈ F.forms.jets ∧ J.snd.fst = J.fst.snd}
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
    ⟨F.jets.add_mem h1 h1', F.forms.jets.add_mem h2 h2', congrArg₂ (· + ·) h3 h3'⟩
  zero_mem' := ⟨F.jets.zero_mem, F.forms.jets.zero_mem, rfl⟩
  smul_mem' := fun c _ ⟨h1, h2, h3⟩ =>
    ⟨F.jets.smul_mem c h1, F.forms.jets.smul_mem c h2, congrArg (c • ·) h3⟩

theorem secondJets_le_secondPairs (F : MetricBundle T V) : F.secondJets ≤ F.secondPairs :=
  fun J hJ => ⟨(F.toJet ⟨J, hJ⟩).2, (F.gradientJet ⟨J, hJ⟩).2, jetValue_gradientJet ⟨J, hJ⟩⟩

theorem pairSecondJet_mem_secondPairs (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a)) {J : SecondJetSpace T V'} (hJ : J ∈ F'.secondPairs) :
    pairSecondJet B ha ha' J ∈ F''.secondPairs := by
  refine ⟨(pairJets hB ha ⟨_, hJ.1⟩).2, F''.forms.jets.add_mem (pairJets hB.forms ha ⟨_, hJ.2.1⟩).2
    (pairJets hB.flip.forms.flip ha' ⟨_, hJ.1⟩).2, Lp.ext ?_⟩
  have h := Lp.coeFn_add (pairJet (mapForm n ∘ₗ B) ha J.snd).fst
    (pairJet (mapForm n ∘ₗ B.flip).flip ha' J.fst).fst
  have h3 : J.snd.fst = J.fst.snd := hJ.2.2
  filter_upwards [h, coeFn_pairJet_fst (mapForm n ∘ₗ B) ha J.snd,
    coeFn_pairJet_fst (mapForm n ∘ₗ B.flip).flip ha' J.fst, coeFn_pairJet_snd B ha J.fst]
    with x h0 h1 h2 h4
  refine h0.trans ?_
  rw [Pi.add_apply, h1, h2, h3]
  exact h4.symm

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- A pair is determined by its section. -/
theorem secondPairs_ext {J K : SecondJetSpace T V} (hJ : J ∈ F.secondPairs) (hK : K ∈ F.secondPairs)
    (h : J.fst.fst = K.fst.fst) : J = K := by
  have h1 : J.fst = K.fst :=
    congrArg Subtype.val (F.injective_jetValue (a₁ := ⟨_, hJ.1⟩) (a₂ := ⟨_, hK.1⟩) h)
  have h2 : J.snd = K.snd := congrArg Subtype.val (F.forms.injective_jetValue
    (a₁ := ⟨_, hJ.2.1⟩) (a₂ := ⟨_, hK.2.1⟩) (hJ.2.2.trans ((congrArg _ h1).trans hK.2.2.symm)))
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

section Local

variable {C : Set M}

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] in
/-- Products of a section with compact support in the domain of a gauge and a smooth field. -/
private theorem exists_field_ae_eq (hC : IsCompact C) (hCk : C ⊆ T.source k) {f : T.piece k → V}
    (hf : ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), (x : M) ∉ C → f x = 0)
    {A : T.piece k → V →L[ℝ] V} (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ A) :
    ∃ A' : T.piece k → V →L[ℝ] V, ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ A' ∧ HasCompactSupport A' ∧
      (fun x => A' x (f x)) =ᵐ[frameVolume (T.gaugeFrame k)] fun x => A x (f x) := by
  have := T.sigmaCompactSpace_piece k
  have hL : IsCompact (Subtype.val ⁻¹' C : Set (T.piece k)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (hCk.trans_eq Subtype.range_val.symm)).2
      hC
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff (T.gaugeFrame k) hL
  refine ⟨fun x => θ x • A x, hθ.smul hA, hθc.smul_right, ?_⟩
  filter_upwards [hf] with x hx
  by_cases h : (x : M) ∈ C
  · rw [(hθ1 x h).1, one_smul]
  · simp [hx h]

/-- Sections with compact support in the domain of a gauge, in this gauge. -/
private theorem memFrameL2Sobolev_one_read (hC : IsCompact C) (hCk : C ⊆ T.source k) (J : F.jets)
    (hJ : ∀ᵐ x ∂T.volume, x ∉ C → F.jetValue J x = 0) :
    MemFrameL2Sobolev (T.isLocalFrameOn_gaugeFrame k) 1 fun x => F.read k (F.jetValue J) x := by
  have hf := F.memLp_read k (Lp.memLp (F.jetValue J))
  refine ⟨hf, _, fun i => ⟨F.isWeakFrameDeriv_read J k i, ?_⟩⟩
  have h0 : ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), (x : M) ∉ C →
      F.read k (F.jetValue J) x = 0 := (T.ae_gaugeFrame_iff k
    (p := fun x => x ∉ C → F.read k (F.jetValue J) x = 0)).2 (hJ.mono fun x hx _ h => by
      rw [read, hx h, map_zero])
  obtain ⟨A, hA, hAc, hAf⟩ := exists_field_ae_eq hC hCk h0 (F.contMDiff_piecePotential k i)
  exact ((PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).comp_memLp'
    (F.forms.memLp_read k (Lp.memLp (F.jetGradient J)))).sub
      ((memLp_clm_field_of_hasCompactSupport hA.continuous hAc hf).ae_eq hAf)

/-- Pairs with compact support in the domain of a gauge. -/
private theorem mem_secondJets_of_subset (hC : IsCompact C) (hCk : C ⊆ T.source k)
    {J : SecondJetSpace T V} (hJ : J ∈ F.secondPairs)
    (hJ0 : ∀ᵐ x ∂T.volume, x ∉ C → J.fst.fst x = 0 ∧ J.fst.snd x = 0) : J ∈ F.secondJets := by
  have he := T.isLocalFrameOn_gaugeFrame k
  have := T.sigmaCompactSpace_piece k
  have hL : IsCompact (Subtype.val ⁻¹' C : Set (T.piece k)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (hCk.trans_eq Subtype.range_val.symm)).2
      hC
  set f : T.piece k → V := fun x => F.read k J.fst.fst x
  have hf : MemFrameL2Sobolev he 1 f :=
    F.memFrameL2Sobolev_one_read hC hCk ⟨_, hJ.1⟩ (hJ0.mono fun x hx h => (hx h).1)
  have hg : MemFrameL2Sobolev he 1 fun x => F.forms.read k J.fst.snd x := by
    have e : F.forms.jetValue ⟨_, hJ.2.1⟩ = J.fst.snd := hJ.2.2
    have h := F.forms.memFrameL2Sobolev_one_read hC hCk ⟨_, hJ.2.1⟩
      (hJ0.mono fun x hx h => by rw [e]; exact (hx h).2)
    rwa [e] at h
  have h0 : ∀ᵐ x : T.piece k ∂frameVolume (T.gaugeFrame k), (x : M) ∉ C → f x = 0 :=
    (T.ae_gaugeFrame_iff k (p := fun x => x ∉ C → F.read k J.fst.fst x = 0)).2
      (hJ0.mono fun x hx _ h => by rw [read, (hx h).1, map_zero])
  have hf2 : MemFrameL2Sobolev he 2 f := by
    refine ⟨hf.memLp, _, fun i => ⟨F.isWeakFrameDeriv_read ⟨_, hJ.1⟩ k i, ?_⟩⟩
    obtain ⟨A, hA, hAc, hAf⟩ := exists_field_ae_eq hC hCk h0 (F.contMDiff_piecePotential k i)
    refine ((hg.clm_comp (PiLp.proj 2 (fun _ : Fin n => V) i)).add
      (((hf.clm_field_of_hasCompactSupport hA hAc).congr_ae hAf).const_smul (-1))).congr_ae
        (ae_of_all _ fun x => ?_)
    exact (congrArg (_ + ·) (neg_one_smul ℝ _)).trans (sub_eq_add_neg _ _).symm
  have hf1 : f =ᵐ[frameVolume (T.gaugeFrame k)] (Subtype.val ⁻¹' C).indicator f := by
    filter_upwards [h0] with x hx
    by_cases h : (x : M) ∈ C
    · rw [indicator_of_mem (show x ∈ Subtype.val ⁻¹' C from h)]
    · rw [indicator_of_notMem (show x ∉ Subtype.val ⁻¹' C from h), hx h]
  have hf3 := hf2.congr_ae hf1
  obtain ⟨w, hw⟩ := PropertyP.exists_isApproximation hL hf3 fun x hx => indicator_of_notMem hx _
  obtain ⟨K, hK⟩ := F.exists_secondJets_ofPiece hf3.memLp hw
  have h1 : K.1.fst.fst = J.fst.fst := by
    refine Lp.ext (hK.trans ?_)
    filter_upwards [(T.ae_gaugeFrame_iff k (p := fun x => F.ofPiece k
      ((Subtype.val ⁻¹' C).indicator f) x = J.fst.fst x)).1 (hf1.mono fun x hx => by
        rw [ofPiece_apply, ← hx]
        exact (F.turn k x).symm_apply_apply _), hJ0] with x h2 h3
    by_cases hx : x ∈ T.source k
    · exact h2 hx
    · rw [F.ofPiece_eq_zero _ hx, (h3 fun h => hx (hCk h)).1]
  exact secondPairs_ext (F.secondJets_le_secondPairs K.2) hJ h1 ▸ K.2

end Local

/-- Pairs are of class `L²_2` after multiplication with functions of compact support. -/
theorem pairSecondJet_mem_secondJets {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hc : HasCompactSupport θ) (ha : (trivial T ℝ).IsBounded θ)
    (ha' : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient θ)) {J : SecondJetSpace T V}
    (hJ : J ∈ F.secondPairs) : pairSecondJet (LinearMap.lsmul ℝ V) ha ha' J ∈ F.secondJets := by
  obtain ⟨s, χ, hχ, hχc, hχk, hsum⟩ := T.exists_sum_eq hθ hc
  have hb (k : T.Index) : (trivial T ℝ).IsBounded (χ k) :=
    (isSmooth_trivial.2 (hχ k)).isBounded (hχc k)
  have hb' (k : T.Index) : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient (χ k)) :=
    (isSmooth_gradient (isSmooth_trivial.2 (hχ k))).isBounded (hasCompactSupport_gradient (hχc k))
  have h1 (k : T.Index) : pairSecondJet (LinearMap.lsmul ℝ V) (hb k) (hb' k) J ∈ F.secondPairs :=
    pairSecondJet_mem_secondPairs F.isParallelPairing_smul (hb k) (hb' k) hJ
  have h2 (k : T.Index) : pairSecondJet (LinearMap.lsmul ℝ V) (hb k) (hb' k) J ∈ F.secondJets := by
    refine mem_secondJets_of_subset (hχc k) (hχk k) (h1 k) ?_
    filter_upwards [coeFn_pairJet_fst (LinearMap.lsmul ℝ V) (hb k) J.fst,
      coeFn_pairJet_snd (LinearMap.lsmul ℝ V) (hb k) J.fst] with x h3 h4 hx
    refine ⟨h3.trans (by rw [image_eq_zero_of_notMem_tsupport hx, map_zero]; rfl), h4.trans ?_⟩
    rw [image_eq_zero_of_notMem_tsupport hx, gradient_eq_zero_of_notMem_tsupport hx]
    simp
  have h3 : pairSecondJet (LinearMap.lsmul ℝ V) ha ha' J =
      ∑ k ∈ s, pairSecondJet (LinearMap.lsmul ℝ V) (hb k) (hb' k) J := by
    refine secondPairs_ext (F := F)
      (pairSecondJet_mem_secondPairs F.isParallelPairing_smul ha ha' hJ)
      (F.secondPairs.sum_mem fun k _ => h1 k) (Lp.ext ?_)
    have h4 : (∑ k ∈ s, pairSecondJet (LinearMap.lsmul ℝ V) (hb k) (hb' k) J).fst.fst =
        ∑ k ∈ s, (pairJet (LinearMap.lsmul ℝ V) (hb k) J.fst).fst :=
      map_sum (WithLp.fstL 2 ℝ _ _ ∘L WithLp.fstL 2 ℝ _ _) _ s
    have := T.countable_index
    rw [h4]
    filter_upwards [coeFn_pairJet_fst (LinearMap.lsmul ℝ V) ha J.fst,
      ae_all_iff.2 fun k => coeFn_pairJet_fst (LinearMap.lsmul ℝ V) (hb k) J.fst,
      Lp.coeFn_finsetSum s fun k => (pairJet (LinearMap.lsmul ℝ V) (hb k) J.fst).fst]
      with x h5 h6 h7
    refine h5.trans (Eq.trans ?_ h7.symm)
    rw [Finset.sum_apply, ← hsum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (h6 k).symm
  rw [h3]
  exact F.secondJets.sum_mem fun k _ => h2 k

/-- **Smooth sections are dense**: a section of class `L²_1` whose covariant derivative is of class
`L²_1` is of class `L²_2`. -/
theorem secondJets_eq_secondPairs {τ : M → ℝ} (hτ : IsSecondExhaustion T τ) (F : MetricBundle T V) :
    F.secondJets = F.secondPairs := by
  refine le_antisymm F.secondJets_le_secondPairs fun J hJ => ?_
  obtain ⟨θ, C, hθ, hc, hb, h1⟩ := hτ.exists_cutoffs
  have ha (m : ℕ) : (trivial T ℝ).IsBounded (θ m) := (isSmooth_trivial.2 (hθ m)).isBounded (hc m)
  have ha' (m : ℕ) : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient (θ m)) :=
    (isSmooth_gradient (isSmooth_trivial.2 (hθ m))).isBounded (hasCompactSupport_gradient (hc m))
  have h0 : (trivial T ℝ).gradient (fun _ => (1 : ℝ)) = 0 := funext fun x => by
    ext i
    exact (deriv_trivial i _ x).trans (frameDeriv_fun_const _ _ _ _)
  have hone : (trivial T ℝ).IsBounded fun _ => (1 : ℝ) :=
    ⟨isSmooth_trivial.2 contMDiff_const, 1, fun x => ⟨by simp, by simp [h0]⟩⟩
  have hone' : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient fun _ => (1 : ℝ)) := by
    rw [h0]
    exact isSmooth_zero.isBounded HasCompactSupport.zero
  have h2 : pairSecondJet (LinearMap.lsmul ℝ V) hone hone' J = J := by
    refine secondPairs_ext (pairSecondJet_mem_secondPairs F.isParallelPairing_smul hone hone' hJ) hJ
      (Lp.ext ((coeFn_pairJet_fst (LinearMap.lsmul ℝ V) hone J.fst).trans
        (ae_of_all _ fun x => one_smul ℝ _)))
  exact F.compactSecondJets.isClosed_topologicalClosure.mem_of_tendsto
    (h2 ▸ tendsto_pairSecondJet (LinearMap.lsmul ℝ V) ha ha' hone hone' hb
      (fun x => (h1 _ isCompact_singleton).mono fun m hm => hm x rfl) J)
    (Eventually.of_forall fun m => pairSecondJet_mem_secondJets (hθ m) (hc m) (ha m) (ha' m) hJ)

end FurtherProofs.InstantonKnot.MetricBundle
