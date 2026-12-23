/-
Sections of class `L²_1` of metric bundles.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Sections of class `L²_1`

A section of class `L²_1` is recorded together with its covariant derivative.  The pairs form the
closure, in `L²`, of those of smooth sections with compact support.  So a closed property which
holds for these holds for all, and no weak derivatives are needed.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsJet F J w`: the pair `J` is the smooth section `w`
  with its covariant derivative.
* `FurtherProofs.InstantonKnot.MetricBundle.jets F`: the Hilbert space of sections of class
  `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.jetSmul F hθ`: products with functions.
* `FurtherProofs.InstantonKnot.MetricBundle.supportedJets F S`: the sections which vanish outside
  the set `S`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.jets_induction`: induction on smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.tendsto_jetSmul`: sections are limits of their
  cut-offs.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isJet_of_memLp`: smooth sections of class
  `L²_1` on a manifold with an exhaustion.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {w v : M → V} {θ : M → ℝ}

variable (T V) in
/-- Pairs of a square integrable section and a square integrable form. -/
abbrev JetSpace : Type _ := WithLp 2 (Lp V 2 T.volume × Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume)

/-! Named instances keep the terms small in which these spaces occur. -/

instance normedAddCommGroup_jetSpace : NormedAddCommGroup (JetSpace T V) := inferInstance

instance seminormedAddCommGroup_jetSpace : SeminormedAddCommGroup (JetSpace T V) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance innerProductSpace_jetSpace : InnerProductSpace ℝ (JetSpace T V) := inferInstance

instance normedSpace_jetSpace : NormedSpace ℝ (JetSpace T V) := InnerProductSpace.toNormedSpace

instance addCommGroup_jetSpace : AddCommGroup (JetSpace T V) := NormedAddCommGroup.toAddCommGroup

instance addCommMonoid_jetSpace : AddCommMonoid (JetSpace T V) := AddCommGroup.toAddCommMonoid

instance topologicalSpace_jetSpace : TopologicalSpace (JetSpace T V) :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

instance module_jetSpace : Module ℝ (JetSpace T V) := NormedSpace.toModule

variable {J K : JetSpace T V}

/-- The pair `J` is the smooth section `w` with its covariant derivative. -/
structure IsJet (F : MetricBundle T V) (J : JetSpace T V) (w : M → V) : Prop where
  isSmooth : F.IsSmooth w
  fst_ae_eq : J.fst =ᵐ[T.volume] w
  snd_ae_eq : J.snd =ᵐ[T.volume] F.gradient w

omit [InnerProductSpace ℝ V] in
/-- Pairs are equal if their parts are so almost everywhere. -/
theorem jetSpace_ext (h1 : J.fst =ᵐ[T.volume] K.fst) (h2 : J.snd =ᵐ[T.volume] K.snd) : J = K :=
  WithLp.ofLp_injective 2 (Prod.ext (Lp.ext h1) (Lp.ext h2))

namespace IsJet

theorem zero : F.IsJet 0 0 where
  isSmooth := isSmooth_zero
  fst_ae_eq := Lp.coeFn_zero _ _ _
  snd_ae_eq := by
    filter_upwards [Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume] with x hx
    refine hx.trans (gradient_eq_zero_of_notMem_tsupport ?_).symm
    simp [tsupport]

theorem add (hJ : F.IsJet J w) (hK : F.IsJet K v) : F.IsJet (J + K) fun x => w x + v x where
  isSmooth := hJ.isSmooth.add hK.isSmooth
  fst_ae_eq := by
    filter_upwards [hJ.fst_ae_eq, hK.fst_ae_eq, Lp.coeFn_add J.fst K.fst] with x h1 h2 h3
    rw [WithLp.add_fst, h3, Pi.add_apply, h1, h2]
  snd_ae_eq := by
    filter_upwards [hJ.snd_ae_eq, hK.snd_ae_eq, Lp.coeFn_add J.snd K.snd] with x h1 h2 h3
    rw [WithLp.add_snd, h3, Pi.add_apply, h1, h2,
      gradient_add (hJ.isSmooth.isDiffAt x) (hK.isSmooth.isDiffAt x)]

/-- The pair is determined by the section. -/
theorem eq (hJ : F.IsJet J w) (hK : F.IsJet K w) : J = K :=
  jetSpace_ext (hJ.fst_ae_eq.trans hK.fst_ae_eq.symm) (hJ.snd_ae_eq.trans hK.snd_ae_eq.symm)

variable [FiniteDimensional ℝ V]

theorem smul (hJ : F.IsJet J w) (c : ℝ) : F.IsJet (c • J) fun x => c • w x where
  isSmooth := hJ.isSmooth.const_smul c
  fst_ae_eq := by
    filter_upwards [hJ.fst_ae_eq, Lp.coeFn_smul c J.fst] with x h1 h2
    rw [WithLp.smul_fst, h2, Pi.smul_apply, h1]
  snd_ae_eq := by
    filter_upwards [hJ.snd_ae_eq, Lp.coeFn_smul c J.snd] with x h1 h2
    rw [WithLp.smul_snd, h2, Pi.smul_apply, h1, gradient_const_smul (hJ.isSmooth.isDiffAt x)]

theorem sub (hJ : F.IsJet J w) (hK : F.IsJet K v) : F.IsJet (J - K) fun x => w x - v x := by
  simpa [sub_eq_add_neg] using hJ.add (hK.smul (-1))

/-- **The section is determined by the pair.** -/
theorem section_eq [BoundarylessManifold I M] (hJ : F.IsJet J w) (hK : F.IsJet J v) : w = v := by
  have h1 : (fun x => ‖w x - v x‖) =ᵐ[T.volume] fun _ => (0 : ℝ) := by
    filter_upwards [hJ.fst_ae_eq, hK.fst_ae_eq] with x h1 h2
    rw [← h1, ← h2, sub_self, norm_zero]
  have h2 := ((hJ.isSmooth.sub hK.isSmooth).continuous_norm.ae_eq_iff_eq T.volume
    continuous_const).1 h1
  exact funext fun x => sub_eq_zero.1 (norm_eq_zero.1 (congrFun h2 x))

end IsJet

section Product

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem memLp_top_smul_id (hθ : IsBoundedCutoff T.frame θ) :
    MemLp (fun x => θ x • ContinuousLinearMap.id ℝ W) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  refine memLp_top_of_bound (hθ.contMDiff.continuous.aestronglyMeasurable.smul_const _) C
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC x).1

private theorem memLp_top_tensorDeriv (hθ : IsBoundedCutoff T.frame θ) :
    MemLp (T.tensorDeriv V θ) ∞ T.volume := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd (i : Fin n) : StronglyMeasurable (frameDeriv T.frame i θ) :=
    (funext (deriv_trivial (T := T) i θ)) ▸
      (isSmooth_trivial.2 hθ.contMDiff).stronglyMeasurable_deriv i
  have hm : StronglyMeasurable (T.tensorDeriv V θ) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hd i).smul stronglyMeasurable_const
  exact memLp_top_of_bound (E := V →L[ℝ] PiLp 2 fun _ : Fin n => V) hm.aestronglyMeasurable (√n * C)
    (ae_of_all _ fun x => T.norm_tensorDeriv_le ((abs_nonneg _).trans (hC x).1) (hC x).2)

/-- The product of a pair with a bounded function with bounded derivatives. -/
def smulJet (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hθ : IsBoundedCutoff T.frame θ) : JetSpace T V →L[ℝ] JetSpace T V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (fieldMulL T.volume _ (memLp_top_smul_id hθ) ∘L WithLp.fstL 2 ℝ _ _).prod
      (fieldMulL T.volume _ (memLp_top_smul_id hθ) ∘L WithLp.sndL 2 ℝ _ _ +
        fieldMulL T.volume _ (memLp_top_tensorDeriv hθ) ∘L WithLp.fstL 2 ℝ _ _)

theorem coeFn_smulJet_fst (hθ : IsBoundedCutoff T.frame θ) (J : JetSpace T V) :
    (smulJet V hθ J).fst =ᵐ[T.volume] fun x => θ x • J.fst x :=
  coeFn_fieldMulL (memLp_top_smul_id hθ) J.fst

/-- **The rule of Leibniz.** -/
theorem coeFn_smulJet_snd (hθ : IsBoundedCutoff T.frame θ) (J : JetSpace T V) :
    (smulJet V hθ J).snd =ᵐ[T.volume] fun x => θ x • J.snd x + T.tensorDeriv V θ x (J.fst x) := by
  filter_upwards [coeFn_fieldMulL (memLp_top_smul_id hθ) J.snd,
    coeFn_fieldMulL (memLp_top_tensorDeriv hθ) J.fst,
    Lp.coeFn_add (fieldMulL T.volume _ (memLp_top_smul_id hθ) J.snd)
      (fieldMulL T.volume _ (memLp_top_tensorDeriv hθ) J.fst)] with x h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply, h1, h2]
  rfl

theorem IsJet.smulJet [FiniteDimensional ℝ V] (hθ : IsBoundedCutoff T.frame θ)
    (hJ : F.IsJet J w) : F.IsJet (smulJet V hθ J) fun x => θ x • w x where
  isSmooth := hJ.isSmooth.smul hθ.contMDiff
  fst_ae_eq := by
    filter_upwards [coeFn_smulJet_fst hθ J, hJ.fst_ae_eq] with x h1 h2
    rw [h1, h2]
  snd_ae_eq := by
    filter_upwards [coeFn_smulJet_snd hθ J, hJ.fst_ae_eq, hJ.snd_ae_eq] with x h1 h2 h3
    rw [h1, h2, h3, gradient_smul (hθ.contMDiff.mdifferentiableAt (by simp))
      (hJ.isSmooth.isDiffAt x)]

end Product

omit [TopologicalSpace M] [BorelSpace M] in
private theorem tendsto_of_dominated {W : Type*} [NormedAddCommGroup W] {μ : Measure M}
    {f : ℕ → Lp W 2 μ} {g : Lp W 2 μ} {b : M → ℝ} (hb : MemLp b 2 μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x - g x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, f k x = g x) : Tendsto f atTop (𝓝 g) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top hb
    (Eventually.of_forall fun k => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    (Eventually.of_forall hle) (hlim.mono fun x hx => tendsto_const_nhds.congr' ?_)
  filter_upwards [hx] with k hk
  rw [Pi.sub_apply, hk, sub_self]

omit [InnerProductSpace ℝ V] in
/-- Pairs converge if their parts do. -/
theorem tendsto_jetSpace {α : Type*} {l : Filter α} {K : α → JetSpace T V}
    (h1 : Tendsto (fun a => (K a).fst) l (𝓝 J.fst))
    (h2 : Tendsto (fun a => (K a).snd) l (𝓝 J.snd)) : Tendsto K l (𝓝 J) :=
  ((WithLp.prod_continuous_toLp 2 _ _).tendsto (J.fst, J.snd)).comp (h1.prodMk_nhds h2)

/-- **Pairs are limits of their cut-offs.** -/
theorem tendsto_smulJet {θ : ℕ → M → ℝ} {C : ℝ} (hθ : ∀ k, IsBoundedCutoff T.frame (θ k))
    (hb : ∀ k x, |θ k x| ≤ 1 ∧ ∀ i, |frameDeriv T.frame i (θ k) x| ≤ C)
    (h1 : ∀ x, ∀ᶠ k in atTop, θ k =ᶠ[𝓝 x] fun _ => 1) (J : JetSpace T V) :
    Tendsto (fun k => smulJet V (hθ k) J) atTop (𝓝 J) := by
  have hs {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (x : M) (p : W) :
      ‖θ k x • p - p‖ ≤ 2 * ‖p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, two_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb k x).1) le_rfl
  refine tendsto_jetSpace ?_ ?_
  · refine tendsto_of_dominated (b := fun x => 2 * ‖J.fst x‖) ((Lp.memLp J.fst).norm.const_mul 2)
      (fun k => ?_) ?_
    · filter_upwards [coeFn_smulJet_fst (hθ k) J] with x hx
      exact (congrArg (fun p => ‖p - _‖) hx).trans_le (hs k x _)
    · filter_upwards [ae_all_iff.2 fun k => coeFn_smulJet_fst (hθ k) J] with x hx
      filter_upwards [h1 x] with k hk
      exact (hx k).trans (by rw [hk.self_of_nhds, one_smul])
  · refine tendsto_of_dominated (b := fun x => 2 * ‖J.snd x‖ + √n * max C 0 * ‖J.fst x‖)
      (((Lp.memLp J.snd).norm.const_mul 2).add ((Lp.memLp J.fst).norm.const_mul _))
      (fun k => ?_) ?_
    · filter_upwards [coeFn_smulJet_snd (hθ k) J] with x hx
      refine (congrArg (fun p => ‖p - _‖) hx).trans_le ?_
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add (hs k x _)
        ((T.tensorDeriv V (θ k) x).le_of_opNorm_le (T.norm_tensorDeriv_le (le_max_right _ _)
          fun i => ((hb k x).2 i).trans (le_max_left _ _)) _))
    · filter_upwards [ae_all_iff.2 fun k => coeFn_smulJet_snd (hθ k) J] with x hx
      filter_upwards [h1 x] with k hk
      exact (hx k).trans (by
        rw [hk.self_of_nhds, one_smul, T.tensorDeriv_eq_zero hk, zero_apply, add_zero])

variable [FiniteDimensional ℝ V]

variable (F) in
/-- The pairs of smooth sections with compact support. -/
def compactJets : Submodule ℝ (JetSpace T V) where
  carrier := {J | ∃ w, HasCompactSupport w ∧ F.IsJet J w}
  add_mem' := fun ⟨_, hw, hJ⟩ ⟨_, hv, hK⟩ => ⟨_, hw.add hv, hJ.add hK⟩
  zero_mem' := ⟨0, HasCompactSupport.zero, .zero⟩
  smul_mem' := fun c _ ⟨_, hw, hJ⟩ => ⟨_, hw.smul_left (f := fun _ => c), hJ.smul c⟩

variable (F) in
/-- **The sections of class `L²_1`**, with their covariant derivatives. -/
def jets : Submodule ℝ (JetSpace T V) := F.compactJets.topologicalClosure

instance normedAddCommGroup_jets : NormedAddCommGroup F.jets := inferInstance

instance seminormedAddCommGroup_jets : SeminormedAddCommGroup F.jets :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance innerProductSpace_jets : InnerProductSpace ℝ F.jets := inferInstance

instance normedSpace_jets : NormedSpace ℝ F.jets := InnerProductSpace.toNormedSpace

instance isTorsionFree_jets : Module.IsTorsionFree ℝ F.jets := inferInstance

instance completeSpace_jets : CompleteSpace F.jets :=
  have := FiniteDimensional.complete ℝ V
  (F.compactJets.isClosed_topologicalClosure).completeSpace_coe

theorem mem_jets (hc : HasCompactSupport w) (hJ : F.IsJet J w) : J ∈ F.jets :=
  F.compactJets.le_topologicalClosure ⟨w, hc, hJ⟩

/-- **Induction on smooth sections**: a closed property of the sections of class `L²_1` which holds
for smooth sections with compact support holds for all. -/
theorem jets_induction {P : F.jets → Prop} (hP : IsClosed {J | P J})
    (h : ∀ (J : F.jets) w, HasCompactSupport w → F.IsJet J.1 w → P J) (J : F.jets) : P J := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  refine hP.mem_of_tendsto
    (f := fun k => (⟨K k, F.compactJets.le_topologicalClosure (hK k)⟩ : F.jets))
    (tendsto_subtype_rng.2 hlim) (Eventually.of_forall fun k => ?_)
  obtain ⟨w, hw, hKw⟩ := hK k
  exact h _ w hw hKw

/-- A smooth section with compact support is of class `L²_1`. -/
theorem IsSmooth.exists_isJet [BoundarylessManifold I M] [T2Space M] (hw : F.IsSmooth w)
    (hc : HasCompactSupport w) : ∃ J : F.jets, F.IsJet J.1 w :=
  have h : F.IsJet (WithLp.toLp 2 ((hw.memLp 2 hc).toLp w, (hw.memLp_gradient hc 2).toLp _)) w :=
    ⟨hw, (hw.memLp 2 hc).coeFn_toLp, (hw.memLp_gradient hc 2).coeFn_toLp⟩
  ⟨⟨_, mem_jets hc h⟩, h⟩

variable (F) in
/-- The section of a pair. -/
def jetValue : F.jets →L[ℝ] Lp V 2 T.volume := WithLp.fstL 2 ℝ _ _ ∘L F.jets.subtypeL

variable (F) in
/-- The covariant derivative of a pair. -/
def jetGradient : F.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume :=
  WithLp.sndL 2 ℝ _ _ ∘L F.jets.subtypeL

variable (F) in
/-- The product of a section of class `L²_1` with a bounded function with bounded derivatives. -/
def jetSmul (hθ : IsBoundedCutoff T.frame θ) : F.jets →L[ℝ] F.jets :=
  (smulJet V hθ).restrict fun _ hJ => map_mem_closure (smulJet V hθ).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, hw.smul_left (f := θ), hK.smulJet hθ⟩

theorem coeFn_jetValue_jetSmul (hθ : IsBoundedCutoff T.frame θ) (J : F.jets) :
    F.jetValue (F.jetSmul hθ J) =ᵐ[T.volume] fun x => θ x • F.jetValue J x :=
  coeFn_smulJet_fst hθ J.1

/-- **The rule of Leibniz** for sections of class `L²_1`. -/
theorem coeFn_jetGradient_jetSmul (hθ : IsBoundedCutoff T.frame θ) (J : F.jets) :
    F.jetGradient (F.jetSmul hθ J) =ᵐ[T.volume] fun x =>
      θ x • F.jetGradient J x + T.tensorDeriv V θ x (F.jetValue J x) :=
  coeFn_smulJet_snd hθ J.1

/-- **Sections of class `L²_1` are limits of their cut-offs.** -/
theorem tendsto_jetSmul {θ : ℕ → M → ℝ} {C : ℝ} (hθ : ∀ k, IsBoundedCutoff T.frame (θ k))
    (hb : ∀ k x, |θ k x| ≤ 1 ∧ ∀ i, |frameDeriv T.frame i (θ k) x| ≤ C)
    (h1 : ∀ x, ∀ᶠ k in atTop, θ k =ᶠ[𝓝 x] fun _ => 1) (J : F.jets) :
    Tendsto (fun k => F.jetSmul (hθ k) J) atTop (𝓝 J) :=
  tendsto_subtype_rng.2 (tendsto_smulJet hθ hb h1 J.1)

variable (F) in
/-- The sections of class `L²_1` which vanish outside a set. -/
def supportedJets (S : Set M) : Submodule ℝ F.jets where
  carrier := {J | ∀ᵐ x ∂T.volume, x ∉ S → F.jetValue J x = 0 ∧ F.jetGradient J x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero V 2 T.volume,
      Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume] with x h1 h2 _
    exact ⟨by rw [map_zero, h1]; rfl, by rw [map_zero, h2]; rfl⟩
  add_mem' := fun {J K} hJ hK => by
    filter_upwards [hJ, hK, Lp.coeFn_add (F.jetValue J) (F.jetValue K),
      Lp.coeFn_add (F.jetGradient J) (F.jetGradient K)] with x h1 h2 h3 h4 hx
    rw [map_add, map_add, h3, h4, Pi.add_apply, Pi.add_apply, (h1 hx).1, (h1 hx).2, (h2 hx).1,
      (h2 hx).2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' := fun c J hJ => by
    filter_upwards [hJ, Lp.coeFn_smul c (F.jetValue J), Lp.coeFn_smul c (F.jetGradient J)]
      with x h1 h2 h3 hx
    rw [map_smul, map_smul, h2, h3, Pi.smul_apply, Pi.smul_apply, (h1 hx).1, (h1 hx).2, smul_zero,
      smul_zero]
    exact ⟨rfl, rfl⟩

theorem mem_supportedJets {S : Set M} {J : F.jets} : J ∈ F.supportedJets S ↔
    ∀ᵐ x ∂T.volume, x ∉ S → F.jetValue J x = 0 ∧ F.jetGradient J x = 0 := Iff.rfl

theorem supportedJets_mono {S S' : Set M} (h : S ⊆ S') : F.supportedJets S ≤ F.supportedJets S' :=
  fun _ hJ => (mem_supportedJets.1 hJ).mono fun _ hx hxS => hx fun hx' => hxS (h hx')

theorem IsJet.mem_supportedJets {J : F.jets} (hJ : F.IsJet J.1 w) {S : Set M}
    (h : tsupport w ⊆ S) : J ∈ F.supportedJets S := by
  filter_upwards [hJ.fst_ae_eq, hJ.snd_ae_eq] with x h1 h2 hx
  have h3 : x ∉ tsupport w := fun hx' => hx (h hx')
  exact ⟨h1.trans (image_eq_zero_of_notMem_tsupport h3),
    h2.trans (gradient_eq_zero_of_notMem_tsupport h3)⟩

/-- The product with a function that vanishes near the complement of a set. -/
theorem jetSmul_mem_supportedJets (hθ : IsBoundedCutoff T.frame θ) {S : Set M}
    (h : ∀ x ∉ S, θ =ᶠ[𝓝 x] fun _ => 0) (J : F.jets) : F.jetSmul hθ J ∈ F.supportedJets S := by
  filter_upwards [coeFn_jetValue_jetSmul hθ J, coeFn_jetGradient_jetSmul hθ J] with x h1 h2 hx
  rw [h1, h2, (h x hx).self_of_nhds, T.tensorDeriv_eq_zero (h x hx), zero_smul, zero_smul,
      zero_apply, add_zero]
  exact ⟨rfl, rfl⟩

/-- The product with a function that is one near the support. -/
theorem jetSmul_eq_self (hθ : IsBoundedCutoff T.frame θ) {S : Set M}
    (h : ∀ x ∈ S, θ =ᶠ[𝓝 x] fun _ => 1) {J : F.jets} (hJ : J ∈ F.supportedJets S) :
    F.jetSmul hθ J = J := by
  refine Subtype.ext (jetSpace_ext ?_ ?_)
  · filter_upwards [coeFn_jetValue_jetSmul hθ J, hJ] with x h1 h2
    refine h1.trans ?_
    by_cases hx : x ∈ S
    · rw [(h x hx).self_of_nhds, one_smul]
      rfl
    · exact (by rw [(h2 hx).1, smul_zero] : θ x • F.jetValue J x = 0).trans (h2 hx).1.symm
  · filter_upwards [coeFn_jetGradient_jetSmul hθ J, hJ] with x h1 h2
    refine h1.trans ?_
    by_cases hx : x ∈ S
    · rw [(h x hx).self_of_nhds, one_smul, T.tensorDeriv_eq_zero (h x hx), zero_apply, add_zero]
      rfl
    · refine Eq.trans ?_ (h2 hx).2.symm
      rw [(h2 hx).1, (h2 hx).2, smul_zero, map_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Smooth functions with compact support are bounded with their derivatives. -/
theorem isBoundedCutoff_of_hasCompactSupport [FiniteDimensional ℝ E] (T : MetricFrame I M n)
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) : IsBoundedCutoff T.frame θ := by
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C, hC⟩ := ((isSmooth_trivial (T := T)).2 hθ).exists_norm_deriv_le hc
  refine ⟨hθ, max B (max C 0), fun x => ⟨(hB x).trans (le_max_left _ _), fun i => ?_⟩⟩
  refine le_trans ?_ (le_max_right _ _)
  have h (j : Fin n) : (trivial T ℝ).deriv j θ x = frameDeriv T.frame j θ x := deriv_trivial j θ x
  by_cases hx : x ∈ tsupport θ
  · exact (by simpa [h] using hC x hx i : |frameDeriv T.frame i θ x| ≤ C).trans (le_max_left _ _)
  · rw [← h, deriv_eq_zero_of_notMem_tsupport i hx, abs_zero]
    exact le_max_right _ _

/-- **Approximation**: a section with compact support in an open set is a limit of smooth sections
with compact support there. -/
theorem exists_seq_isJet_tendsto [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {J : F.jets}
    (hJ : J ∈ F.supportedJets K) : ∃ (L : ℕ → F.jets) (w : ℕ → M → V),
      (∀ k, F.IsJet (L k).1 (w k)) ∧ (∀ k, HasCompactSupport (w k)) ∧ (∀ k, tsupport (w k) ⊆ U) ∧
        Tendsto L atTop (𝓝 J) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hθL : tsupport θ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun hxL => hx (hθ0 x hxL)) hL.isClosed
  have hθ := isBoundedCutoff_of_hasCompactSupport T θ.contMDiff (HasCompactSupport.intro hL hθ0)
  obtain ⟨K', hK', hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  choose w hw hKw using hK'
  refine ⟨fun k => F.jetSmul hθ ⟨K' k, mem_jets (hw k) (hKw k)⟩, fun k x => θ x • w k x,
    fun k => (hKw k).smulJet hθ, fun k => (hw k).smul_left (f := θ),
    fun k => (tsupport_smul_subset_left θ (w k)).trans (hθL.trans hLU), ?_⟩
  have h := ((F.jetSmul hθ).continuous.tendsto J).comp (tendsto_subtype_rng.2 hlim :
    Tendsto (fun k => (⟨K' k, mem_jets (hw k) (hKw k)⟩ : F.jets)) atTop (𝓝 J))
  rwa [jetSmul_eq_self hθ (fun x hx => hθ1.filter_mono (nhds_le_nhdsSet hx)) hJ] at h

/-- **Smooth sections of class `L²_1`** on a manifold with an exhaustion. -/
theorem exists_isJet_of_memLp [T2Space M] {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hw : F.IsSmooth w) (h0 : MemLp w 2 T.volume) (h1 : MemLp (F.gradient w) 2 T.volume) :
    ∃ J : F.jets, F.IsJet J.1 w := by
  have hJ : F.IsJet (WithLp.toLp 2 (h0.toLp w, h1.toLp _)) w := ⟨hw, h0.coeFn_toLp, h1.coeFn_toLp⟩
  obtain ⟨ψ, C, hC, -, -, hc, hb, hψ0, hψ1⟩ := hτ.exists_cutoffs
  have hlim := tendsto_smulJet hc (C := C) (fun k x => ⟨(hb k x).1, fun i => ((hb k x).2 i).trans
    (div_le_self hC (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩) (fun x => by
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hτ.comp_eventuallyEq_one (hψ1 k)
        (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk))) (WithLp.toLp 2 (h0.toLp w, h1.toLp _))
  exact ⟨⟨_, F.compactJets.isClosed_topologicalClosure.mem_of_tendsto hlim (Eventually.of_forall
    fun k => mem_jets ((hτ.hasCompactSupport_comp (hψ0 k)).smul_right (f' := w))
      (hJ.smulJet (hc k)))⟩, hJ⟩

end FurtherProofs.InstantonKnot.MetricBundle
