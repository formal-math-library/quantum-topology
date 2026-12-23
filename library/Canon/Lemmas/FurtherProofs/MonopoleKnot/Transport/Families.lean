/-
Families of monopole equations on four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.EndLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Transfer

/-!
# Families which correspond to each other

Equations whose only perturbations are those of the ends and a self-dual form are carried along an
isomorphism of spin-c structures to equations of the same kind.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_carries`: these equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_carries_left`: the same in the
  other direction.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold WithLp MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {F : S'.Transport S}

/-- Smooth values do not depend on the metric. -/
private theorem isSmooth_targets_stretch {G : T.Stretch} {f : M → PairSpace} :
    (S.stretch G).targets.IsSmooth f ↔ S.targets.IsSmooth f := by
  have h1 (k : T.Index) : (S.stretch G).targets.turn k = S.targets.turn k := rfl
  have h2 (k : T.Index) : (S.stretch G).targets.read k f = S.targets.read k f := by
    unfold MetricBundle.read
    rw [h1]
  exact forall_congr' fun k => iff_of_eq
    (congrArg (ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ · (T.source k)) (h2 k))

/-- The forms of a family are smooth and have compact support. -/
theorem Family.isForm_form [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : S.Family Λ) (l : Λ) : S.IsForm (P.form l) := by
  have h1 : S.targets.IsSmooth (P.form l) := fun k =>
    (P.contMDiffOn_form k).comp (f := fun x => (l, x))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ l, hx⟩
  have h2 : HasCompactSupport (P.form l) := .intro P.isCompact_core fun x hx => P.form_eq_zero l hx
  exact ⟨h1, h2, P.isForm l⟩

namespace Transport

/-- **Smooth values** correspond to each other. -/
theorem isSmooth_value_iff (F : S'.Transport S) {w : M → PairSpace} :
    S'.targets.IsSmooth (fun x => F.value x (w (F.map x))) ↔ S.targets.IsSmooth w := by
  have h1 := F.isGlobalIso.isSmooth_targets_iff (w := fun y => F.rotation.target y (w y))
  have h2 := (S.stretch F.metric).isSmooth_targets_regauge F.rotation (u := w)
  exact h1.trans (h2.trans isSmooth_targets_stretch)

/-- **Self-dual forms** correspond to each other. -/
theorem isForm_value_iff [T2Space M] [T2Space M'] (F : S'.Transport S) {φ : M → PairSpace} :
    S'.IsForm (fun x => F.value x (φ (F.map x))) ↔ S.IsForm φ := by
  let e := F.map.toHomeomorphOfSourceEqUnivTargetEqUniv F.isGlobalIso.source_eq
    F.isGlobalIso.target_eq
  have h1 (x : M') (p : PairSpace) : (F.value x p).fst 0 = 0 ∧ (F.value x p).snd = 0 ↔
      p.fst 0 = 0 ∧ p.snd = 0 := by
    have h2 : (F.value x p).snd =
      MonopoleKnot.phase (F.phase x) ((F.rotation.right (F.map x) : ℍ[ℝ]) * p.snd) := rfl
    have h3 : ‖(F.value x p).snd‖ = ‖p.snd‖ := by
      rw [h2, norm_phase, (F.phase x).norm_coe, mul_one]
      exact (Unitary.mulLeft ℝ ℍ[ℝ] (F.rotation.right (F.map x))).norm_map p.snd
    rw [← norm_eq_zero (a := (F.value x p).snd), h3, norm_eq_zero]
    exact and_congr_left' (iff_of_eq (congrArg (· = 0) (F.rotation.target_fst_zero (F.map x) p)))
  refine ⟨fun h => ⟨F.isSmooth_value_iff.1 h.isSmooth, ?_, fun y => ?_⟩,
    fun h => ⟨F.isSmooth_value_iff.2 h.isSmooth, ?_, fun x => (h1 x _).2 (h.eq_zero _)⟩⟩
  · refine (h.hasCompactSupport.comp_homeomorph e.symm).mono fun y hy h2 => hy ?_
    exact (congrArg φ (e.apply_symm_apply y)).symm.trans ((F.value _).map_eq_zero_iff.1 h2)
  · exact e.apply_symm_apply y ▸ (h1 _ _).1 (h.eq_zero (e.symm y))
  · exact (h.hasCompactSupport.comp_homeomorph e).mono fun x hx h2 =>
      hx ((congrArg (F.value x) h2).trans (map_zero _))

/-- Every self-dual form comes from one on the other side. -/
private theorem exists_isForm [T2Space M] [T2Space M'] (F : S'.Transport S) {ζ : M' → PairSpace}
    (h : S'.IsForm ζ) : ∃ φ, S.IsForm φ ∧ ∀ x, F.value x (φ (F.map x)) = ζ x := by
  let φ (y : M) : PairSpace := (F.value (F.equiv.symm y)).symm (ζ (F.equiv.symm y))
  have h1 (x : M') : F.value x (φ (F.map x)) = ζ x := by
    have h2 : F.equiv.symm (F.map x) = x := F.equiv.symm_apply_apply x
    simp only [φ, h2, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨φ, F.isForm_value_iff.1 (funext h1 ▸ h), h1⟩

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W' : S'.Ends N ε} {W : S.Ends N ε}
  {η : ∀ k, (N k).Slice → Circle}

/-- **The equations without inner perturbations** correspond to such equations. -/
theorem IsFlat.exists_carries [Finite κ] [T2Space M] [T2Space M'] (h : F.IsFlat W' W η)
    {P' : S'.Family Unit} (hP : P'.IsOver W') (h1 : P'.metric () = 1)
    (h2 : ∀ m, ∃ k, P'.neckTerm m = W'.endTerm k) :
    ∃ P : S.Family Unit, P.IsOver W ∧ F.Carries P' P ∧ (∀ m, ∃ k, P.neckTerm m = W.endTerm k) ∧
      ∀ r > 0, (∀ x ∈ P'.core, W'.time x < r) → ∀ x ∈ P.core, W.time x < r := by
  obtain ⟨P, hP0, h3, h4, h5⟩ := W.exists_isOver Unit h.posDef fun x hx => by
    filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      (one_pos.trans_le hx : (0 : ℝ) < W.time x)] with y hy using (h.eq_one y hy).1
  obtain ⟨φ, hφ, h6⟩ := F.exists_isForm (P'.isForm_form ())
  have hF : Continuous F.map :=
    continuousOn_univ.1 (F.isGlobalIso.source_eq ▸ F.map.continuousOn)
  refine ⟨{ P.addForm (contDiff_const (c := 1)) hφ with
    core := {x | W.time x ≤ 0} ∪ F.map '' P'.core
    isCompact_core := (W.isEndSystem.isCompact_le 0).union (P'.isCompact_core.image hF)
    metric_eq_one := fun l x hx => (congrArg (fun G : T.Stretch => G.toFun x) (h3 l)).trans
      (h.eq_one x (not_le.1 fun h7 => hx (.inl h7))).1
    form_eq_zero := fun l x hx => by
      obtain ⟨y, rfl⟩ := F.equiv.surjective x
      have h7 : φ (F.map y) = 0 := (F.value y).map_eq_zero_iff.1
        ((h6 y).trans (P'.form_eq_zero () fun h7 => hx (.inr ⟨y, h7, rfl⟩)))
      exact (congrArg₂ (fun a b => a + (1 : ℝ) • b) (congrFun (h4 l) _) h7).trans (by simp)
    support_subset := fun m => .inr fun _ _ => rfl }, ⟨hP0.posDef, hP0.exists_endTerm, hP0.isInner,
    hP0.disjoint⟩, ⟨fun _ => h1, h3, fun _ u x hu => ?_⟩, h5, fun r hr hc x hx => ?_⟩
  · refine .trans ?_
      (congrArg (F.value x) (P.addForm_term (contDiff_const (c := 1)) hφ () u _)).symm
    rw [one_smul, map_add, h6, hP.term_eq fun m hm => absurd (h2 m) (not_exists.2 hm),
      hP0.term_eq fun m hm => absurd (h5 m) (not_exists.2 hm), h4, add_comm]
    refine congrArg (· + _) ?_
    simp only [h.term_carry hu, Pi.zero_apply, zero_add]
    exact (map_finsum (F.value x) (toFinite (Function.support fun k =>
      (W.endTerm k).term (W.endTerm k).weight u (F.map x)))).symm
  · rcases hx with hx | ⟨y, hy, rfl⟩
    · exact lt_of_le_of_lt hx hr
    refine lt_of_not_ge fun h7 => ?_
    obtain ⟨k, p, hp, h8⟩ := W.isEndSystem.exists_map_eq (hr.trans_le h7)
    have h9 := (W.mem_source_map k p).1 hp
    obtain rfl : W'.map k p = y := F.equiv.injective ((h.map_eq k p h9).trans h8)
    exact (hc _ hy).not_ge (h7.trans_eq ((congrArg W.time h8.symm).trans ((W.isEndSystem.apply_map
      k p hp).trans (W'.isEndSystem.apply_map k p ((W'.mem_source_map k p).2 h9)).symm)))

/-- **The equations on the other side** of an isomorphism. -/
theorem IsFlat.exists_carries_left [Finite κ] [T2Space M] [T2Space M'] (h : F.IsFlat W' W η)
    {P : S.Family Unit} (hP : P.IsOver W) (h1 : P.metric () = F.metric)
    (h2 : ∀ m, ∃ k, P.neckTerm m = W.endTerm k) :
    ∃ P' : S'.Family Unit, P'.IsOver W' ∧ F.Carries P' P ∧
      (∀ m, ∃ k, P'.neckTerm m = W'.endTerm k) ∧
      ∀ x, P'.form () x = F.value x (P.form () (F.map x)) := by
  obtain ⟨P', hP', h3, h4, h5⟩ := W'.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  have hφ := F.isForm_value_iff.2 (P.isForm_form ())
  refine ⟨P'.addForm (contDiff_const (c := 1)) hφ, ⟨hP'.posDef, hP'.exists_endTerm, hP'.isInner,
    hP'.disjoint⟩, ⟨h3, fun _ => h1, fun _ u x hu => ?_⟩, h5, fun x => ?_⟩
  · refine (P'.addForm_term (contDiff_const (c := 1)) hφ () _ x).trans ?_
    rw [one_smul, hP.term_eq fun m hm => absurd (h2 m) (not_exists.2 hm),
      hP'.term_eq fun m hm => absurd (h5 m) (not_exists.2 hm), h4, map_add, add_comm (F.value x _)]
    refine congrArg (· + _) ?_
    simp only [h.term_carry hu, Pi.zero_apply, zero_add]
    exact (map_finsum (F.value x) (toFinite (Function.support fun k =>
      (W.endTerm k).term (W.endTerm k).weight u (F.map x)))).symm
  · exact (congrArg₂ (· + ·) (congrFun (h4 ()) x) (one_smul ℝ _)).trans (zero_add _)

end Transport

end FurtherProofs.MonopoleKnot.SpincBundle
