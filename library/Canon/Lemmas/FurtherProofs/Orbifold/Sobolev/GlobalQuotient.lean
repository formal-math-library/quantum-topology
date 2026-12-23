/-
Sections of class `L²_1` over quotients by finitely many moves.
-/
import Canon.Lemmas.MeasureTheory.LpComp
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Descent

/-!
# Sections of class `L²_1` over global quotients

Let finitely many moves act on the whole manifold over an orbifold, so that the orbifold is the
quotient.  The sections of class `L²_1` over the quotient are those over the manifold which the
moves keep.

## Main definitions

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.pullJets`: sections over the quotient as
  sections over the manifold.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.moveJets`: the action of the moves.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.pushJets`: the averages over the moves.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.t2Space`: the quotient is a Hausdorff space.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.compLp_proj_compLp_lift`,
  `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.pullJets_pushJets`: functions and sections
  which the moves keep.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot.MetricBundle (JetSpace)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X}

namespace OrbifoldSpace.IsUniformized

variable (hs : IsUniformized (univ : Set (Cover I X)) s)
include hs

theorem continuous_move (hm : m ∈ s) : Continuous (move m) :=
  continuousOn_univ.1 ((move m).continuousOn.mono (hs.subset_source hm))

/-- **Quotients by finitely many moves** are Hausdorff spaces. -/
theorem t2Space : T2Space X := by
  refine (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_proj I X)).2 ?_
  have h1 : {q : Cover I X × Cover I X | proj q.1 = proj q.2} =
      ⋃ m ∈ s, {q | move m q.1 = q.2} := by
    ext ⟨u, v⟩
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun h => hs.surjOn (mem_univ u) ⟨mem_univ v, h.symm⟩, ?_⟩
    rintro ⟨m, hm, rfl⟩
    exact (proj_move m (hs.subset_source hm (mem_univ u))).symm
  rw [h1]
  exact s.finite_toSet.isClosed_biUnion fun m hm =>
    isClosed_eq ((hs.continuous_move hm).comp continuous_fst) continuous_snd

theorem hasCompactSupport_comp_proj [T2Space X] {V : Type*} [AddGroup V] {w : X → V}
    (hw : HasCompactSupport w) : HasCompactSupport (w ∘ (proj : Cover I X → X)) := by
  have h := hs.hasCompactSupport_indicator_comp_proj hw
    (by rw [image_univ, (isOpenQuotientMap_proj I X).surjective.range_eq]; exact subset_univ _)
  rwa [indicator_univ] at h

theorem hasCompactSupport_along [T2Space X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : MetricBundle T V) (hm : m ∈ s)
    {w : Cover I X → V} (hw : HasCompactSupport w) : HasCompactSupport (F.along m w) := by
  have hK := hs.isCompact_inter_preimage (hw.isCompact.image continuous_proj)
    (image_mono (subset_univ _))
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy => ⟨mem_univ y,
    move m y, subset_tsupport w fun h => hy ?_, proj_move m (hs.subset_source hm (mem_univ y))⟩)
      hK.isClosed)
  rw [MetricBundle.along, h, map_zero, map_zero]

end OrbifoldSpace.IsUniformized

variable [MeasurableSpace E] [BorelSpace E] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}

/-- Sums of smooth sections with their covariant derivatives. -/
private theorem isJet_sum {ι : Type*} (a : Finset ι) {J : ι → JetSpace T.cover V}
    {w : ι → Cover I X → V} (h : ∀ j ∈ a, F.cover.IsJet (J j) (w j)) :
    F.cover.IsJet (∑ j ∈ a, J j) fun y => ∑ j ∈ a, w j y := by
  classical
  induction a using Finset.induction_on with
  | empty => exact .zero
  | insert j a hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j a)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

section Lift

variable [MeasurableSpace X] [BorelSpace X]

variable (T) in
/-- Points may be chosen over those of the orbifold without an increase of the volume. -/
theorem MetricFrame.increasesAtMost_lift :
    IncreasesAtMost (lift : X → Cover I X) T.volume T.cover.volume 1 := by
  refine ⟨measurable_lift, ?_⟩
  rw [T.map_lift_volume, ENNReal.coe_one, one_smul]
  exact Measure.restrict_le_self

/-- A smooth section on the manifold which is constant on the fibres. -/
private theorem isJet_lift {J : JetSpace T.cover V} {w : X → V} (hJ : F.cover.IsJet J (w ∘ proj)) :
    F.IsJet (T.increasesAtMost_lift.compPair V (PiLp 2 fun _ : Fin n => V) J) w where
  isSmooth := hJ.isSmooth
  fst_ae_eq := ((T.increasesAtMost_lift.coeFn_compLp J.fst).trans
    (T.increasesAtMost_lift.quasiMeasurePreserving.ae_eq_comp hJ.fst_ae_eq)).trans
      (.of_eq (funext fun x => congrArg w (proj_lift x)))
  snd_ae_eq := (T.increasesAtMost_lift.coeFn_compLp J.snd).trans
    (T.increasesAtMost_lift.quasiMeasurePreserving.ae_eq_comp hJ.snd_ae_eq)

end Lift

namespace OrbifoldSpace.IsUniformized

variable [I.Boundaryless] (hs : IsUniformized (univ : Set (Cover I X)) s)
include hs

variable (T) in
theorem increasesAtMost_move (hm : m ∈ s) :
    IncreasesAtMost (move m) T.cover.volume T.cover.volume 1 := by
  refine ⟨(hs.continuous_move hm).measurable, ?_⟩
  have h := T.map_move_restrict hs hm
  rw [Measure.restrict_univ] at h
  rw [h, ENNReal.coe_one, one_smul]

variable (V) in
/-- The average over the moves. -/
private def average : JetSpace T.cover V →L[ℝ] JetSpace T.cover V :=
  (s.card : ℝ)⁻¹ • ∑ m : s, (hs.increasesAtMost_move T m.2).compPair V (PiLp 2 fun _ : Fin n => V)

private theorem average_eq_self {J : JetSpace T.cover V} (h : ∀ m (hm : m ∈ s),
    (hs.increasesAtMost_move T hm).compPair V (PiLp 2 fun _ : Fin n => V) J = J) :
    hs.average V J = J := by
  rw [average, smul_apply, sum_apply, Finset.sum_congr rfl fun m _ => h m.1 m.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℝ]
  rcases isEmpty_or_nonempty (Cover I X) with h0 | ⟨⟨y⟩⟩
  · exact InstantonKnot.MetricBundle.jetSpace_ext (ae_of_all _ h0.elim) (ae_of_all _ h0.elim)
  · obtain ⟨m, hm, -⟩ := hs.surjOn (mem_univ y) ⟨mem_univ y, rfl⟩
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)) _

section Move

variable [FiniteDimensional ℝ V]

/-- A smooth section which is carried by a move. -/
private theorem isJet_move (hm : m ∈ s) {J : JetSpace T.cover V} {w : Cover I X → V}
    (hJ : F.cover.IsJet J w) :
    F.cover.IsJet ((hs.increasesAtMost_move T hm).compPair V (PiLp 2 fun _ : Fin n => V) J)
      (F.along m w) := by
  have h1 : ∀ᵐ y ∂T.cover.volume, IsMatched m y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with y hy
      using ⟨hs.subset_source hm (mem_univ y), .inl (not_not.1 hy)⟩
  have h2 := hs.increasesAtMost_move T hm
  refine ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => F.isSmoothAt_along
    (hJ.isSmooth.isSmoothAt _) (hs.subset_source hm (mem_univ y)), ?_, ?_⟩
  · filter_upwards [h2.coeFn_compLp J.fst, h2.quasiMeasurePreserving.ae hJ.fst_ae_eq, h1]
      with y h3 h4 h5 using h3.trans (h4.trans (F.along_eq h5).symm)
  · filter_upwards [h2.coeFn_compLp J.snd, h2.quasiMeasurePreserving.ae hJ.snd_ae_eq, h1]
      with y h3 h4 h5 using h3.trans (h4.trans (PiLp.ext fun i =>
        (F.deriv_along h5 (hJ.isSmooth.isDiffAt _) i).symm))

variable [T2Space X]

private theorem exists_isJet_average {J : JetSpace T.cover V} {w : Cover I X → V}
    (hJ : F.cover.IsJet J w) (hw : HasCompactSupport w) :
    ∃ v : X → V, HasCompactSupport v ∧ F.cover.IsJet (hs.average V J) (v ∘ proj) := by
  obtain ⟨f, hf, hfw, h⟩ := F.exists_push hs hJ.isSmooth hw (subset_univ _)
  have h1 := isJet_sum Finset.univ fun (m : s) _ => hs.isJet_move m.2 hJ
  have h2 : (fun y => ∑ m : s, F.along m w y) = f ∘ proj := by
    refine h1.isSmooth.eq_of_dense hf dense_regular fun y hy => ?_
    rw [Function.comp_apply, (h y (mem_univ y) hy).1, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun m _ =>
      F.along_eq ⟨hs.subset_source m.2 (mem_univ y), .inl hy⟩
  refine ⟨fun x => (s.card : ℝ)⁻¹ • f x, ?_, ?_⟩
  · exact (HasCompactSupport.of_support_subset_isCompact (hw.isCompact.image continuous_proj)
      (hfw.trans (image_mono (subset_tsupport w)))).smul_left (f := fun _ => (s.card : ℝ)⁻¹)
  · have h3 := h1.smul (s.card : ℝ)⁻¹
    simp only [congrFun h2] at h3
    rw [average, smul_apply, sum_apply]
    exact h3

variable (F) in
/-- The action of a move on the sections of class `L²_1`. -/
def moveJets (hm : m ∈ s) : F.cover.jets →L[ℝ] F.cover.jets :=
  ((hs.increasesAtMost_move T hm).compPair V (PiLp 2 fun _ : Fin n => V)).restrict fun _ hJ =>
    map_mem_closure (ContinuousLinearMap.continuous _) hJ fun _ ⟨_, hw, hK⟩ =>
      ⟨_, hs.hasCompactSupport_along F hm hw, hs.isJet_move hm hK⟩

theorem isJet_moveJets (hm : m ∈ s) {J : F.cover.jets} {w : Cover I X → V}
    (hJ : F.cover.IsJet J.1 w) : F.cover.IsJet (hs.moveJets F hm J).1 (F.along m w) :=
  hs.isJet_move hm hJ

end Move

variable [MeasurableSpace X] [BorelSpace X]

variable (T) in
theorem increasesAtMost_proj :
    IncreasesAtMost (proj : Cover I X → X) T.cover.volume T.volume s.card := by
  refine ⟨continuous_proj.measurable, ?_⟩
  have h := T.map_restrict_of_isUniformized hs
  rw [Measure.restrict_univ, image_univ, (isOpenQuotientMap_proj I X).surjective.range_eq,
    Measure.restrict_univ] at h
  rw [h]
  rfl

section Lp

variable (T) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem compLp_lift_compLp_proj (g : Lp V 2 T.volume) :
    T.increasesAtMost_lift.compLp V ((hs.increasesAtMost_proj T).compLp V g) = g := by
  refine Lp.ext ((T.increasesAtMost_lift.coeFn_compLp_compLp _ g).trans (.of_eq ?_))
  exact funext fun x => congrArg g (proj_lift x)

theorem compLp_move_compLp_proj (hm : m ∈ s) (g : Lp V 2 T.volume) :
    (hs.increasesAtMost_move T hm).compLp V ((hs.increasesAtMost_proj T).compLp V g) =
      (hs.increasesAtMost_proj T).compLp V g := by
  refine Lp.ext (((hs.increasesAtMost_move T hm).coeFn_compLp_compLp _ g).trans
    (.trans (.of_eq ?_) ((hs.increasesAtMost_proj T).coeFn_compLp g).symm))
  exact funext fun y => congrArg g (proj_move m (hs.subset_source hm (mem_univ y)))

/-- **Functions which the moves keep** are functions on the quotient. -/
theorem compLp_proj_compLp_lift {g : Lp V 2 T.cover.volume}
    (h : ∀ m (hm : m ∈ s), (hs.increasesAtMost_move T hm).compLp V g = g) :
    (hs.increasesAtMost_proj T).compLp V (T.increasesAtMost_lift.compLp V g) = g := by
  refine Lp.ext (((hs.increasesAtMost_proj T).coeFn_compLp_compLp _ g).trans ?_)
  have h1 : ∀ᵐ y ∂T.cover.volume, ∀ m ∈ s, g (move m y) = g y := by
    refine (Finset.eventually_all s).2 fun m hm => ?_
    have h2 := (hs.increasesAtMost_move T hm).coeFn_compLp g
    rw [h m hm] at h2
    exact h2.symm
  filter_upwards [h1] with y hy
  obtain ⟨m, hm, h2⟩ := hs.surjOn (mem_univ y) ⟨mem_univ (lift (proj y)), proj_lift _⟩
  exact (congrArg g h2).symm.trans (hy m hm)

end Lp

variable [FiniteDimensional ℝ V]

/-- A smooth section over the quotient, on the manifold. -/
private theorem isJet_proj {J : MetricBundle.JetSpace T V} {w : X → V} (hJ : F.IsJet J w) :
    F.cover.IsJet ((hs.increasesAtMost_proj T).compPair V (PiLp 2 fun _ : Fin n => V) J)
      (w ∘ proj) where
  isSmooth := hJ.isSmooth
  fst_ae_eq := ((hs.increasesAtMost_proj T).coeFn_compLp J.fst).trans
    ((hs.increasesAtMost_proj T).quasiMeasurePreserving.ae_eq_comp hJ.fst_ae_eq)
  snd_ae_eq := by
    rw [← hJ.isSmooth.gradient_comp_proj]
    exact ((hs.increasesAtMost_proj T).coeFn_compLp J.snd).trans
      ((hs.increasesAtMost_proj T).quasiMeasurePreserving.ae_eq_comp hJ.snd_ae_eq)

variable [T2Space X] (F)

/-- **The sections over the quotient** as sections over the manifold, of class `L²_1`. -/
def pullJets : F.jets →L[ℝ] F.cover.jets :=
  ((hs.increasesAtMost_proj T).compPair V (PiLp 2 fun _ : Fin n => V)).restrict fun _ hJ =>
    map_mem_closure (ContinuousLinearMap.continuous _) hJ fun _ ⟨_, hw, hK⟩ =>
      ⟨_, hs.hasCompactSupport_comp_proj hw, hs.isJet_proj hK⟩

/-- The averages over the moves of sections of class `L²_1`. -/
def pushJets : F.cover.jets →L[ℝ] F.jets :=
  (T.increasesAtMost_lift.compPair V (PiLp 2 fun _ : Fin n => V) ∘L hs.average V).restrict
    fun _ hJ => map_mem_closure (ContinuousLinearMap.continuous _) hJ fun _ ⟨_, hw, hK⟩ => by
      obtain ⟨v, hv, h⟩ := hs.exists_isJet_average hK hw
      exact ⟨v, hv, isJet_lift h⟩

variable {F}

theorem isJet_pullJets {J : F.jets} {w : X → V} (hJ : F.IsJet J.1 w) :
    F.cover.IsJet (hs.pullJets F J).1 (w ∘ proj) := hs.isJet_proj hJ

/-- The moves keep the sections over the quotient. -/
theorem moveJets_pullJets (hm : m ∈ s) (J : F.jets) :
    hs.moveJets F hm (hs.pullJets F J) = hs.pullJets F J :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (hs.compLp_move_compLp_proj T hm J.1.fst)
    (hs.compLp_move_compLp_proj T hm J.1.snd)))

/-- The average of a section over the quotient is the section. -/
theorem pushJets_pullJets (J : F.jets) : hs.pushJets F (hs.pullJets F J) = J := by
  have h : hs.average V (hs.pullJets F J).1 = (hs.pullJets F J).1 :=
    hs.average_eq_self fun m hm => congrArg Subtype.val (hs.moveJets_pullJets hm J)
  refine Subtype.ext ((congrArg
    (T.increasesAtMost_lift.compPair V (PiLp 2 fun _ : Fin n => V)) h).trans ?_)
  exact WithLp.ofLp_injective 2 (Prod.ext (hs.compLp_lift_compLp_proj T J.1.fst)
    (hs.compLp_lift_compLp_proj T J.1.snd))

/-- **Sections which the moves keep** are sections over the quotient. -/
theorem pullJets_pushJets {J : F.cover.jets} (h : ∀ m (hm : m ∈ s), hs.moveJets F hm J = J) :
    hs.pullJets F (hs.pushJets F J) = J := by
  have h1 : hs.average V J.1 = J.1 :=
    hs.average_eq_self fun m hm => congrArg Subtype.val (h m hm)
  refine Subtype.ext ((congrArg (fun K => (hs.increasesAtMost_proj T).compPair V
    (PiLp 2 fun _ : Fin n => V) (T.increasesAtMost_lift.compPair V
      (PiLp 2 fun _ : Fin n => V) K)) h1).trans ?_)
  exact WithLp.ofLp_injective 2 (Prod.ext
    (hs.compLp_proj_compLp_lift T fun m hm => congrArg (fun K : F.cover.jets => K.1.fst) (h m hm))
    (hs.compLp_proj_compLp_lift T fun m hm => congrArg (fun K : F.cover.jets => K.1.snd) (h m hm)))

end OrbifoldSpace.IsUniformized

end FurtherProofs.Orbifold
