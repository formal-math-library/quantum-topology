/-
Sections whose derivatives are of class `L²_1` are of class `L²_2`, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeFixing
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Exhaustion
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.JetSize
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel

/-!
# Smooth sections over orbifolds are dense

A section of class `L²_1` whose covariant derivative is a form of class `L²_1` is of class `L²_2`: a
limit of smooth sections with compact support.  The orbifold has to have an exhaustion with bounded
first and second derivatives.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.secondPairs F`: the sections of class `L²_1` whose
  covariant derivatives are of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.secondJets_eq_secondPairs`: these sections are of
  class `L²_2`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (ae_eq_of_convergesInMean mapForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}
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

variable [I.Boundaryless]

/-- A pair is determined by its section. -/
theorem secondPairs_ext {J K : SecondJetSpace T V} (hJ : J ∈ F.secondPairs) (hK : K ∈ F.secondPairs)
    (h : J.fst.fst = K.fst.fst) : J = K := by
  have h1 : J.fst = K.fst :=
    congrArg Subtype.val (F.injective_jetValue (a₁ := ⟨_, hJ.1⟩) (a₂ := ⟨_, hK.1⟩) h)
  have h2 : J.snd = K.snd := congrArg Subtype.val (F.forms.injective_jetValue
    (a₁ := ⟨_, hJ.2.1⟩) (a₂ := ⟨_, hK.2.1⟩) (hJ.2.2.trans ((congrArg _ h1).trans hK.2.2.symm)))
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- A section of class `L²_1` whose covariant derivative is of class `L²_1` is of class `L²_2` on
compact sets. -/
private theorem memLoc_two {J : SecondJetSpace T V} (hJ : J ∈ F.secondPairs) :
    F.MemLoc 2 J.fst.fst := by
  have h1 : F.IsLocalJet J.fst.fst J.fst.snd := isLocalJet_jet ⟨_, hJ.1⟩
  have h2 : F.forms.IsLocalJet J.snd.fst J.snd.snd := isLocalJet_jet ⟨_, hJ.2.1⟩
  have h3 : F.forms.MemLoc 1 J.fst.snd := by
    have h4 := h2.memLoc
    rwa [hJ.2.2] at h4
  have h5 : F.cover.MemLoc 1 (J.fst.fst ∘ OrbifoldSpace.proj) := h1.memLoc
  have h6 : F.cover.MemLoc (1 + 1) (J.fst.fst ∘ OrbifoldSpace.proj) :=
    InstantonKnot.MetricBundle.IsLocalJet.memLoc_succ_of_deriv h1.comp_proj h5 h3
  exact h6

/-- Pairs are of class `L²_2` after multiplication with functions of compact support. -/
theorem pairSecondJet_mem_secondJets [T2Space M] {θ : M → ℝ} (hc : HasCompactSupport θ)
    (ha : (trivial T ℝ).IsBounded θ)
    (ha' : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient θ)) {J : SecondJetSpace T V}
    (hJ : J ∈ F.secondPairs) : pairSecondJet (LinearMap.lsmul ℝ V) ha ha' J ∈ F.secondJets := by
  obtain ⟨S, w, hS, hw, hwS, -, hcau, hlim⟩ := (memLoc_two hJ).exists_seq_cauchy hc.isCompact
  choose K hK using fun a =>
    (hw a).exists_isSecondJet (hS.of_isClosed_subset (isClosed_tsupport _) (hwS a))
  have h1 : CauchySeq K := by
    have h2 := ENNReal.Tendsto.const_mul hcau (Or.inr (ENNReal.ofNat_ne_top (n := 4)))
    rw [mul_zero] at h2
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (h2.eventually (gt_mem_nhds hε))
    refine ⟨N, fun a ha b hb => lt_of_le_of_lt ?_ (hN a b ha hb)⟩
    have h3 := (hK a).add ((hK b).smul (-1))
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h3
    exact (edist_eq_enorm_sub _ _).trans_le h3.enorm_le_orderSize
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : ∀ᵐ x ∂T.volume, x ∈ tsupport θ → L.1.fst.fst x = J.fst.fst x := by
    have h3 : Tendsto (fun a => F.jetValue (F.toJet (K a))) atTop (𝓝 (F.jetValue (F.toJet L))) :=
      ((F.jetValue ∘L F.toJet).continuous.tendsto L).comp hL
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h3
    have h4 : ConvergesInMean 2 T.volume w (F.jetValue (F.toJet L)) :=
      ConvergesInMean.congr ⟨fun a => Lp.memLp _, Lp.memLp _, h3⟩ (fun a => (hK a).fst.fst_ae_eq)
        (ae_eq_refl _)
    have h5 := h4.convergesLocally _ hc.isCompact
    exact (ae_restrict_iff' (isClosed_tsupport θ).measurableSet).1
      (ae_eq_of_convergesInMean two_ne_zero two_ne_zero h5 ⟨h5.1, (Lp.memLp J.fst.fst).restrict _,
        hlim⟩)
  have h3 : pairSecondJet (LinearMap.lsmul ℝ V) ha ha' J =
      pairSecondJet (LinearMap.lsmul ℝ V) ha ha' L.1 := by
    refine secondPairs_ext (F := F)
      (pairSecondJet_mem_secondPairs F.isParallelPairing_smul ha ha' hJ)
      (pairSecondJet_mem_secondPairs F.isParallelPairing_smul ha ha'
        (F.secondJets_le_secondPairs L.2)) (Lp.ext ?_)
    filter_upwards [coeFn_pairJet_fst (LinearMap.lsmul ℝ V) ha J.fst,
      coeFn_pairJet_fst (LinearMap.lsmul ℝ V) ha L.1.fst, h2] with x h3 h4 h5
    refine h3.trans (Eq.trans ?_ h4.symm)
    by_cases hx : x ∈ tsupport θ
    · rw [h5 hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
      rfl
  exact h3 ▸ (pairSecondJets F.isParallelPairing_smul ha ha' L).2

/-- **Smooth sections are dense**: a section of class `L²_1` whose covariant derivative is of class
`L²_1` is of class `L²_2`. -/
theorem secondJets_eq_secondPairs [T2Space M] {τ : M → ℝ} (hτ : IsSecondExhaustion T τ)
    (F : MetricBundle T V) : F.secondJets = F.secondPairs := by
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
    (Eventually.of_forall fun m => pairSecondJet_mem_secondJets (hc m) (ha m) (ha' m) hJ)

end FurtherProofs.Orbifold.MetricBundle
