/-
Cylindrical perturbations on both sides of a long neck, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RestrictedMajorant

/-!
# Perturbations of the slices of a neck over orbifolds

On a long neck the perturbations of cylindrical families on both sides are those of the slices.  So
they are the same there, and so are their derivatives.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isCarriedBy`: perturbations with the same values on a neck
  have the same derivatives there.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.isCarriedBy`: the perturbations of cylindrical
  families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open FurtherProofs.InstantonKnot (liftForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The time on the right half at a point of the neck. -/
private theorem time_right_symm (X : LongNeck T' s T'' s' T r) {y : L} (h0 : 0 < s y)
    (hy : s y < 2 * r) : s' (X.right.symm (X.left y)) = 2 * r - s y := by
  have h1 := X.isNeckHalf_left.apply_eq y hy
  linarith [(X.isNeckHalf_right.apply_symm (y := X.left y) (by linarith)).2]

variable [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {P' : Perturbation F'} {P'' : Perturbation F''}

omit [I.Boundaryless] in
/-- Perturbations with the same values on a neck have the same derivatives there. -/
theorem isCarriedBy (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hk : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (h' : P''.IsLocalOver fun x => max 0 (s' x))
    (h : ∀ {A : R → FormSpace} {B : L → FormSpace} {x : L}, F''.IsConnection A →
      F'.IsConnection B → 0 < s x → s x < 2 * r →
        (∀ y, s y = s x → A (X.right.symm (X.left y)) = B y) →
          P''.toFun A (X.right.symm (X.left x)) = P'.toFun B x) :
    P'.IsCarriedBy P'' (fun x => max 0 (s x)) (X.left.trans X.right.symm) where
  toFun_eq {A B x} hA hB hx hAB := by
    obtain ⟨h0, h1⟩ := X.mem_source_trans_iff.1 hx
    exact h hA hB h0 h1 fun y hy => hAB y (congrArg (max 0) hy)
  deriv_eq {A a B b x} hA ha hB hb hx hAB hab := by
    obtain ⟨h0, h1⟩ := X.mem_source_trans_iff.1 hx
    set j := X.left.trans X.right.symm
    have hj : F'.toMetricBundle.IsIdentification F''.toMetricBundle j := hl.trans hk.symm
    have hj1 {y : L} (hy : 0 < s y) (hy' : s y < 2 * r) : y ∈ j.source ∧ s' (j y) = 2 * r - s y :=
      ⟨X.mem_source_trans_iff.2 ⟨hy, hy'⟩, X.time_right_symm hy hy'⟩
    have hj2 {z : R} (hz : 0 < s' z) (hz' : s' z < 2 * r) :
        z ∈ j.target ∧ s (j.symm z) = 2 * r - s' z :=
      ⟨X.swap.mem_source_trans_iff.2 ⟨hz, hz'⟩, X.swap.time_right_symm hz hz'⟩
    have hC : IsClosed {z | s' z ∈ Icc ((2 * r - s x) / 2) (2 * r - s x / 2)} :=
      isClosed_Icc.preimage X.isNeckTime_right.contMDiff.continuous
    have hCj : {z | s' z ∈ Icc ((2 * r - s x) / 2) (2 * r - s x / 2)} ⊆ j.symm.source :=
      fun z hz => (hj2 (by linarith [hz.1]) (by linarith [hz.2])).1
    obtain ⟨A₁, hA₁, hBA⟩ := QuaternionBundle.exists_isConnection_comp hj.symm hB hC hCj
    obtain ⟨a₁, ha₁, hba⟩ := QuaternionBundle.exists_isConnection_comp hj.symm hb hC hCj
    -- the carried connections agree with the given ones on the slice
    have h2 {D D₁ : R → FormSpace} {G : L → FormSpace}
        (hDG : ∀ y, max 0 (s y) = max 0 (s x) → D (j y) = G y)
        (hG : ∀ z ∈ {z | s' z ∈ Icc ((2 * r - s x) / 2) (2 * r - s x / 2)},
          D₁ =ᶠ[𝓝 z] G ∘ j.symm) (z : R) (hz : max 0 (s' z) = max 0 (s' (j x))) : D z = D₁ z := by
      have h3 : s' z = 2 * r - s x := by
        rw [(hj1 h0 h1).2] at hz
        rcases max_cases 0 (s' z) with h3 | h3 <;>
          rcases max_cases 0 (2 * r - s x) with h4 | h4 <;> linarith
      obtain ⟨h4, h5⟩ := hj2 (z := z) (by linarith) (by linarith)
      rw [(hG z ⟨by linarith, by linarith⟩).eq_of_nhds, Function.comp_apply, ← hDG, j.right_inv h4]
      exact congrArg (max 0) (by linarith)
    rw [h'.deriv_eq hA hA₁ ha ha₁ (h2 hAB hBA) (h2 hab hba)]
    refine Perturbation.deriv_eq_of_forall hj (U := {y | s y ∈ Ioo (s x / 2) ((2 * r + s x) / 2)})
      (isOpen_Ioo.preimage X.isNeckTime_left.contMDiff.continuous)
      (fun y hy => (hj1 (by linarith [hy.1]) (by linarith [hy.2])).1) hA₁ ha₁ hB hb
      (fun t y hy => ?_) ⟨by linarith, by linarith⟩
    refine h (hA₁.add (ha₁.const_smul t)) (hB.add (hb.const_smul t)) (by linarith [hy.1])
      (by linarith [hy.2]) fun z hz => ?_
    obtain ⟨h3, h4⟩ := hj1 (y := z) (by linarith [hy.1]) (by linarith [hy.2])
    have h5 : j z ∈ {z | s' z ∈ Icc ((2 * r - s x) / 2) (2 * r - s x / 2)} :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h6 := (hBA _ h5).eq_of_nhds
    have h7 := (hba _ h5).eq_of_nhds
    rw [Function.comp_apply, j.left_inv h3] at h6 h7
    exact congrArg₂ (fun u v => u + t • v) h6 h7

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [J.Boundaryless] [I.Boundaryless] in
/-- **Perturbations of the slices on both sides of a neck** are the same there. -/
theorem JoinsEnds.isCarriedBy (hX : X.JoinsEnds F W' W'')
    (h' : ∀ k, (W'.toEnd (.inl k)).IsSliceTermAfter P'.toFun 0)
    (h'' : ∀ k, (W''.toEnd (.inl k)).IsSliceTermAfter P''.toFun 0)
    (h : P''.IsLocalOver fun x => max 0 (s' x)) :
    P'.IsCarriedBy P'' (fun x => max 0 (s x)) (X.left.trans X.right.symm) := by
  refine LongNeck.isCarriedBy hX.isIdentification_left hX.isIdentification_right h
    fun {A B x} hA hB h0 h1 hAB => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h => by linarith [hX.isEndTime_left.eq_neg_one x h])
  obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p : ℝ × (K k).Slice, 0 < (1 : ℝ) * p.1 ∧
      (W'.endAt (.inl k)).map p = x :=
    ⟨_, ((W'.endAt (.inl k)).mem_source_map _).1 ((W'.endAt (.inl k)).map.map_target hk),
      (W'.endAt (.inl k)).map.right_inv hk⟩
  have h2 (z : (K k).Slice) : s ((W'.endAt (.inl k)).map (t, z)) = lateTime (1 * t - 1) :=
    hX.isEndTime_left.apply_inl k hp
  have ht : 3 < t := by linarith [lateTime_pos_iff.1 (h0.trans_eq (h2 y))]
  have ht' := (h2 y).symm.trans_lt h1
  rw [lateTime_of_ge (by linarith)] at ht'
  have h3 : 0 < -1 * (t - (2 * r + 6)) := by linarith
  have h4 (z : (K k).Slice) : X.right.symm (X.left ((W'.endAt (.inl k)).map (t, z))) =
      (W''.endAt (.inl k)).map (t - (2 * r + 6), z) := by
    rw [hX.apply_neck k t z ⟨ht, by linarith⟩]
    refine X.right.left_inv (X.isNeckHalf_right.source_eq.ge ?_)
    refine (hX.isEndTime_right.apply_inl k h3).trans_lt ?_
    rw [lateTime_of_ge (by linarith)]
    linarith
  refine (congrArg (P''.toFun A) (h4 y)).trans ((h'' k A hA _ y h3).trans
    (Eq.trans ?_ (h' k B hB t y hp).symm))
  refine congrArg (fun a => liftForm ((K k).term.toFun a y)) (funext fun z => ?_)
  refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
  exact (congrArg A (h4 z)).symm.trans (hAB _ ((h2 z).trans (h2 y).symm))

end FurtherProofs.Orbifold.LongNeck
