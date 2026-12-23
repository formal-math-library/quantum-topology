/-
Sections of class `L²_2` of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Sections of class `L²_2`

A section of class `L²_2` is recorded together with its first and second covariant derivatives: by
the pair of a section of class `L²_1` and a form of class `L²_1`, its derivative.  These pairs are
the limits of those of smooth sections with compact support.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJet F J w`: the pair `J` belongs to the smooth
  section `w`.
* `FurtherProofs.InstantonKnot.MetricBundle.secondJets F`: the Hilbert space of sections of class
  `L²_2`.
* `FurtherProofs.InstantonKnot.MetricBundle.toJet F`,
  `FurtherProofs.InstantonKnot.MetricBundle.gradientJet F`: the section and its derivative, of
  class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.pairSecondJets`: the product with a smooth section
  which is bounded with its first and second derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.secondJets_induction`: induction on smooth sections.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

/-- The norm of a pair is at most the sum of those of its parts. -/
theorem FurtherProofs.InstantonKnot.norm_le_norm_fst_add_norm_snd {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] (x : WithLp 2 (X × Y)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  have h := norm_add_le (WithLp.toLp 2 (x.fst, (0 : Y))) (WithLp.toLp 2 ((0 : X), x.snd))
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
    zero_add] at h
  exact h

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {a : M → V} {w v : M → V}

variable (T V) in
/-- Pairs of a pair of a section and a form and of a pair of a form and a form with two indices. -/
abbrev SecondJetSpace : Type _ := WithLp 2 (JetSpace T V × JetSpace T (PiLp 2 fun _ : Fin n => V))

/-! Named instances keep the terms small in which these spaces occur. -/

instance normedAddCommGroup_secondJetSpace : NormedAddCommGroup (SecondJetSpace T V) :=
  inferInstance

instance seminormedAddCommGroup_secondJetSpace : SeminormedAddCommGroup (SecondJetSpace T V) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance innerProductSpace_secondJetSpace : InnerProductSpace ℝ (SecondJetSpace T V) :=
  inferInstance

instance normedSpace_secondJetSpace : NormedSpace ℝ (SecondJetSpace T V) :=
  InnerProductSpace.toNormedSpace

instance addCommGroup_secondJetSpace : AddCommGroup (SecondJetSpace T V) :=
  NormedAddCommGroup.toAddCommGroup

instance addCommMonoid_secondJetSpace : AddCommMonoid (SecondJetSpace T V) :=
  AddCommGroup.toAddCommMonoid

instance topologicalSpace_secondJetSpace : TopologicalSpace (SecondJetSpace T V) :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

instance module_secondJetSpace : Module ℝ (SecondJetSpace T V) := NormedSpace.toModule

variable {J K : SecondJetSpace T V}

/-- The pair `J` is the smooth section `w` with its first and second covariant derivatives. -/
structure IsSecondJet (F : MetricBundle T V) (J : SecondJetSpace T V) (w : M → V) : Prop where
  fst : F.IsJet J.fst w
  snd : F.forms.IsJet J.snd (F.gradient w)

namespace IsSecondJet

theorem zero : F.IsSecondJet 0 0 where
  fst := .zero
  snd := by
    have h : F.gradient 0 = 0 :=
      funext fun x => gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])
    rw [h]
    exact .zero

theorem add (hJ : F.IsSecondJet J w) (hK : F.IsSecondJet K v) :
    F.IsSecondJet (J + K) fun x => w x + v x where
  fst := hJ.fst.add hK.fst
  snd := by
    have h : F.gradient (fun x => w x + v x) = fun x => F.gradient w x + F.gradient v x :=
      funext fun x => gradient_add (hJ.fst.isSmooth.isDiffAt x) (hK.fst.isSmooth.isDiffAt x)
    rw [h]
    exact hJ.snd.add hK.snd

theorem smul (hJ : F.IsSecondJet J w) (c : ℝ) : F.IsSecondJet (c • J) fun x => c • w x where
  fst := hJ.fst.smul c
  snd := by
    have h : F.gradient (fun x => c • w x) = fun x => c • F.gradient w x :=
      funext fun x => gradient_const_smul (hJ.fst.isSmooth.isDiffAt x) c
    rw [h]
    exact hJ.snd.smul c

end IsSecondJet

variable (F) in
/-- The pairs of smooth sections with compact support. -/
def compactSecondJets : Submodule ℝ (SecondJetSpace T V) where
  carrier := {J | ∃ w, HasCompactSupport w ∧ F.IsSecondJet J w}
  add_mem' := fun ⟨_, hw, hJ⟩ ⟨_, hv, hK⟩ => ⟨_, hw.add hv, hJ.add hK⟩
  zero_mem' := ⟨0, HasCompactSupport.zero, .zero⟩
  smul_mem' := fun c _ ⟨_, hw, hJ⟩ => ⟨_, hw.smul_left (f := fun _ => c), hJ.smul c⟩

variable (F) in
/-- **The sections of class `L²_2`**, with their first and second covariant derivatives. -/
def secondJets : Submodule ℝ (SecondJetSpace T V) := F.compactSecondJets.topologicalClosure

instance normedAddCommGroup_secondJets : NormedAddCommGroup F.secondJets := inferInstance

instance seminormedAddCommGroup_secondJets : SeminormedAddCommGroup F.secondJets :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance innerProductSpace_secondJets : InnerProductSpace ℝ F.secondJets := inferInstance

instance normedSpace_secondJets : NormedSpace ℝ F.secondJets := InnerProductSpace.toNormedSpace

instance completeSpace_secondJets : CompleteSpace F.secondJets :=
  have := FiniteDimensional.complete ℝ V
  (F.compactSecondJets.isClosed_topologicalClosure).completeSpace_coe

theorem mem_secondJets (hc : HasCompactSupport w) (hJ : F.IsSecondJet J w) : J ∈ F.secondJets :=
  F.compactSecondJets.le_topologicalClosure ⟨w, hc, hJ⟩

/-- **Induction on smooth sections**: a closed property of the sections of class `L²_2` which holds
for smooth sections with compact support holds for all. -/
theorem secondJets_induction {P : F.secondJets → Prop} (hP : IsClosed {J | P J})
    (h : ∀ (J : F.secondJets) w, HasCompactSupport w → F.IsSecondJet J.1 w → P J)
    (J : F.secondJets) : P J := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  refine hP.mem_of_tendsto
    (f := fun k => (⟨K k, F.compactSecondJets.le_topologicalClosure (hK k)⟩ : F.secondJets))
    (tendsto_subtype_rng.2 hlim) (Eventually.of_forall fun k => ?_)
  obtain ⟨w, hw, hKw⟩ := hK k
  exact h _ w hw hKw

/-- A smooth section with compact support is of class `L²_2`. -/
theorem IsSmooth.exists_isSecondJet [BoundarylessManifold I M] [T2Space M] (hw : F.IsSmooth w)
    (hc : HasCompactSupport w) : ∃ J : F.secondJets, F.IsSecondJet J.1 w := by
  obtain ⟨J, hJ⟩ := hw.exists_isJet hc
  obtain ⟨K, hK⟩ := (isSmooth_gradient hw).exists_isJet (hasCompactSupport_gradient hc)
  have h : F.IsSecondJet (WithLp.toLp 2 (J.1, K.1)) w := ⟨hJ, hK⟩
  exact ⟨⟨_, mem_secondJets hc h⟩, h⟩

variable (F) in
/-- A section of class `L²_2` is of class `L²_1`. -/
def toJet : F.secondJets →L[ℝ] F.jets :=
  (WithLp.fstL 2 ℝ _ _).restrict fun _ hJ => map_mem_closure (WithLp.fstL 2 ℝ _ _).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, hw, hK.fst⟩

variable (F) in
/-- The covariant derivative of a section of class `L²_2` is of class `L²_1`. -/
def gradientJet : F.secondJets →L[ℝ] F.forms.jets :=
  (WithLp.sndL 2 ℝ _ _).restrict fun _ hJ => map_mem_closure (WithLp.sndL 2 ℝ _ _).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, hasCompactSupport_gradient hw, hK.snd⟩

theorem jetValue_gradientJet (J : F.secondJets) :
    F.forms.jetValue (F.gradientJet J) = F.jetGradient (F.toJet J) :=
  secondJets_induction
    (P := fun J => F.forms.jetValue (F.gradientJet J) = F.jetGradient (F.toJet J))
    (isClosed_eq (by fun_prop) (by fun_prop))
    (fun J w _ hJ => Lp.ext (hJ.snd.fst_ae_eq.trans hJ.fst.snd_ae_eq.symm)) J

section Product

variable {J : SecondJetSpace T V'} {w : M → V'}

/-- The product of a pair with a section which is bounded with its derivatives. -/
def pairSecondJet (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a)) : SecondJetSpace T V' →L[ℝ] SecondJetSpace T V'' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (pairJet B ha ∘L WithLp.fstL 2 ℝ _ _).prod
      (pairJet (mapForm n ∘ₗ B) ha ∘L WithLp.sndL 2 ℝ _ _ +
        pairJet (mapForm n ∘ₗ B.flip).flip ha' ∘L WithLp.fstL 2 ℝ _ _)

omit [FiniteDimensional ℝ V''] in
/-- Products with sections which are equal to a given one near each point from some index on. -/
theorem tendsto_pairSecondJet (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {a : ℕ → M → V} {b : M → V}
    (ha : ∀ m, F.IsBounded (a m)) (ha' : ∀ m, F.forms.IsBounded (F.gradient (a m)))
    (hb : F.IsBounded b) (hb' : F.forms.IsBounded (F.gradient b)) {C : ℝ}
    (hC : ∀ m x, ‖a m x‖ ≤ C ∧ ‖F.gradient (a m) x‖ ≤ C ∧
      ‖F.forms.gradient (F.gradient (a m)) x‖ ≤ C)
    (h : ∀ x, ∀ᶠ m in atTop, a m =ᶠ[𝓝 x] b) (J : SecondJetSpace T V') :
    Tendsto (fun m => pairSecondJet B (ha m) (ha' m) J) atTop (𝓝 (pairSecondJet B hb hb' J)) := by
  have h1 := tendsto_pairJet B ha hb (fun m x => ⟨(hC m x).1, (hC m x).2.1⟩) h J.fst
  have h2 := tendsto_pairJet (mapForm n ∘ₗ B) ha hb (fun m x => ⟨(hC m x).1, (hC m x).2.1⟩) h J.snd
  have h3 := tendsto_pairJet (mapForm n ∘ₗ B.flip).flip ha' hb' (fun m x => (hC m x).2)
    (fun x => (h x).mono fun m hm => hm.eventuallyEq_nhds.mono fun y hy => gradient_congr hy) J.fst
  exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (h1.prodMk_nhds (h2.add h3))

theorem IsSecondJet.pairSecondJet (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a)) (hJ : F'.IsSecondJet J w) :
    F''.IsSecondJet (pairSecondJet B ha ha' J) fun x => B (a x) (w x) where
  fst := hJ.fst.pairJet hB ha
  snd := by
    have h : F''.gradient (fun x => B (a x) (w x)) = fun x => (mapForm n ∘ₗ B) (a x)
        (F'.gradient w x) + (mapForm n ∘ₗ B.flip).flip (F.gradient a x) (w x) :=
      funext fun x => hB.gradient (ha.isSmooth.isDiffAt x) (hJ.fst.isSmooth.isDiffAt x)
    rw [h]
    exact (hJ.snd.pairJet hB.forms ha).add (hJ.fst.pairJet hB.flip.forms.flip ha')

/-- **The product of a section of class `L²_2` with a bounded section.** -/
def pairSecondJets (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a)) : F'.secondJets →L[ℝ] F''.secondJets :=
  (pairSecondJet B ha ha').restrict fun _ hJ =>
    map_mem_closure (pairSecondJet B ha ha').continuous hJ fun _ ⟨_, hw, hK⟩ =>
      ⟨_, hw.mono fun x hx h0 => hx (by rw [h0, map_zero]), hK.pairSecondJet hB ha ha'⟩

theorem toJet_pairSecondJets (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a)) (J : F'.secondJets) :
    F''.toJet (pairSecondJets hB ha ha' J) = pairJets hB ha (F'.toJet J) := rfl

end Product

end FurtherProofs.InstantonKnot.MetricBundle
