/-
Necks which become longer in a hole of the perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.LinkedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Hole
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ChangedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Mul

/-!
# Longer necks and holes

The data on a manifold with a neck, for all lengths of the neck, have the same perturbation.  The
metric can only move where there is no perturbation.  So on the way from one length to another the
perturbation is switched off in a part of the neck, and then on again.

## Main definitions

* `FurtherProofs.InstantonKnot.Slab.IsHole`: the place and the depth of a hole.
* `FurtherProofs.InstantonKnot.LongNeck.IsLengthOf`: the data for one length of the neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsHoled`: paths with a hole in the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_isHoled`: such paths exist.
* `FurtherProofs.InstantonKnot.LongNeck.IsHoled.areLinked`: **two lengths of the neck are linked**
  by paths with the same hole.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A hole around the slab `S`.**  The function `ρ` describes its place, before the time `b`, and
`c` describes its depth.  While the depth is one, the slab may become longer by `ℓ`. -/
structure Slab.IsHole {r : ℝ} (S : Slab r) (b : ℝ) (ρ c ℓ : ℝ → ℝ) : Prop where
  contDiff_place : ContDiff ℝ ∞ ρ
  place_mem (t : ℝ) : ρ t ∈ Icc (0 : ℝ) 1
  exists_place_eq_zero : ∃ u > 0, ∀ t ∉ Icc u b, ρ t = 0
  eventually_place_eq {t : ℝ} : t ∈ Icc S.lower S.upper → ρ =ᶠ[𝓝 t] 1
  contDiff_depth : ContDiff ℝ ∞ c
  depth_mem (t : ℝ) : c t ∈ Icc (0 : ℝ) 1
  depth_zero : c 0 = 0
  contDiff_length : ContDiff ℝ ∞ ℓ
  length_nonneg (t : ℝ) : 0 ≤ ℓ t
  length_zero : ℓ 0 = 0
  eventually_eq (t : ℝ) : c =ᶠ[𝓝 t] 1 ∨ ℓ =ᶠ[𝓝 t] fun _ => ℓ t

namespace Slab.IsHole

variable {r : ℝ} {S : Slab r} {b : ℝ} {ρ c ℓ : ℝ → ℝ} (h : S.IsHole b ρ c ℓ)
include h

theorem place_of_nonpos {t : ℝ} (ht : t ≤ 0) : ρ t = 0 :=
  let ⟨_, hu, h0⟩ := h.exists_place_eq_zero
  h0 t fun h' => (hu.trans_le h'.1).not_ge ht

theorem place_of_gt {t : ℝ} (ht : b < t) : ρ t = 0 :=
  let ⟨_, _, h0⟩ := h.exists_place_eq_zero
  h0 t fun h' => h'.2.not_gt ht

/-- The slab is in the hole. -/
theorem upper_le : S.upper ≤ b := not_lt.1 fun h' => by
  have h1 := (h.eventually_place_eq (right_mem_Icc.2 S.lt.le)).self_of_nhds
  rw [h.place_of_gt h'] at h1
  exact zero_ne_one h1

theorem lengthened {a : ℝ} (ha : 0 ≤ a) : (S.lengthened ha).IsHole b ρ c ℓ where
  contDiff_place := h.contDiff_place
  place_mem := h.place_mem
  exists_place_eq_zero := h.exists_place_eq_zero
  eventually_place_eq := h.eventually_place_eq
  contDiff_depth := h.contDiff_depth
  depth_mem := h.depth_mem
  depth_zero := h.depth_zero
  contDiff_length := h.contDiff_length
  length_nonneg := h.length_nonneg
  length_zero := h.length_zero
  eventually_eq := h.eventually_eq

end Slab.IsHole

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r a : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''}

/-- The datum `p` for the length `a` of the neck.  The metric for the length zero is `G`, and the
perturbation is `τ` for all lengths. -/
structure IsLengthOf (X : LongNeck T' s T'' s' T r) (S : Slab r) (G : T.Stretch)
    (τ : (M → FormSpace) → M → FormSpace) (a : ℝ) (p : Family F Unit) : Prop where
  metric_eq : p.metric () = X.longer S a * G
  term_eq {A : M → FormSpace} : F.IsConnection A → p.term () A = τ A

/-- The path `P` begins with the length `a` of the neck.  At the time `t` the perturbation is
multiplied with `1 - c t * ρ` in the neck, and this is longer by `ℓ t`. -/
structure IsHoled (X : LongNeck T' s T'' s' T r) (S : Slab r) (G : T.Stretch)
    (τ : (M → FormSpace) → M → FormSpace) (a : ℝ) (ρ c ℓ : ℝ → ℝ) (P : Family F ℝ) : Prop where
  metric_eq (t : ℝ) : P.metric t = X.longer S (a + ℓ t) * G
  term_eq (t : ℝ) {A : M → FormSpace} (y : M) : F.IsConnection A →
    P.term t A y = (1 - c t * ρ (S.flow a (X.time y + r))) • τ A y

section Paths

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {X : LongNeck T' s T'' s' T r}
  (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
include hX hW

section Times

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- On the other ends of the left half the time on the neck is constant. -/
theorem JoinsEnds.time_of_mem_left {k : κ} {y : M} (hy : y ∈ (W.endAt (.inl k)).map.target) :
    X.time y + r = -1 := by
  obtain ⟨p, hp, rfl⟩ := (W.endAt (.inl k)).map.image_source_eq_target.superset hy
  have hp' := ((W.endAt (.inl k)).mem_source_map p).1 hp
  have h1 := hX.isEndTime_left.eq_neg_one _ (W'.map_inr_notMem k hp')
  have h2 := X.isNeckHalf_left.apply_eq _ (show s _ < 2 * r by rw [h1]; linarith [X.pos])
  rw [← hW.apply_left k p hp', h1] at h2
  rw [h2, sub_add_cancel]

/-- On the other ends of the right half the time on the neck is constant. -/
theorem JoinsEnds.time_of_mem_right {k : κ'} {y : M} (hy : y ∈ (W.endAt (.inr k)).map.target) :
    X.time y + r = 2 * r + 1 := by
  obtain ⟨p, hp, rfl⟩ := (W.endAt (.inr k)).map.image_source_eq_target.superset hy
  have hp' := ((W.endAt (.inr k)).mem_source_map p).1 hp
  have h1 := hX.isEndTime_right.eq_neg_one _ (W''.map_inr_notMem k hp')
  have h2 := X.isNeckHalf_right.apply_eq _ (show s' _ < 2 * r by rw [h1]; linarith [X.pos])
  rw [← hW.apply_right k p hp', h1] at h2
  linarith

end Times

variable [T2Space M] [SigmaCompactSpace M] {S : Slab r} {G : T.Stretch}
  {τ : (M → FormSpace) → M → FormSpace} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {p : ℝ → Family F Unit}

/-- **Paths with a hole in the neck.** -/
theorem JoinsEnds.exists_isHoled (hp : ∀ a ≥ 0, (p a).IsIn W Q 𝒟)
    (hpX : ∀ a ≥ 0, X.IsLengthOf S G τ a (p a)) (hQ : ∀ x ∈ Q.support, 0 < W.time x)
    (h𝒟 : ∀ {G τ τ'} {f : M → ℝ}, (G, τ) ∈ 𝒟 →
      (∀ A, F.IsConnection A → ∀ x, τ' A x = f x • τ A x) → (G, τ') ∈ 𝒟) (ha : 0 ≤ a) {b : ℝ}
    {ρ c ℓ : ℝ → ℝ} (h : S.IsHole b ρ c ℓ) (hb : b ≤ 2 * r) :
    ∃ P : Family F ℝ, P.IsIn W Q 𝒟 ∧ X.IsHoled S G τ a ρ c ℓ P := by
  obtain ⟨u, hu, hρ0⟩ := h.exists_place_eq_zero
  -- the time on the neck of the length `a`
  let σ (y : M) : ℝ := S.flow a (X.time y + r)
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := (S.left a).contDiff_toFun.contMDiff.comp
    (X.isNeckTime.contMDiff.add contMDiff_const)
  have h0 {y : M} {b d : ℝ} (hb : 0 ≤ b) (hd : d ≤ 2 * r) (hy : σ y ∈ Icc b d) : W.time y ≤ 0 := by
    refine not_lt.1 fun hy' => ?_
    have h2 : b ≤ S.flow a (X.time y + r) ∧ S.flow a (X.time y + r) ≤ d := hy
    obtain ⟨k | k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset hy')
    · rw [hX.time_of_mem_left hW hk, S.flow_of_le (by linarith [S.nonneg])] at h2
      linarith
    · rw [hX.time_of_mem_right hW hk, S.flow_of_ge ha (by linarith [S.le])] at h2
      linarith
  have h1 {b d : ℝ} (hb : 0 ≤ b) (hd : d ≤ 2 * r) : IsCompact {y | σ y ∈ Icc b d} :=
    (W.isEndSystem.isCompact_le 0).of_isClosed_subset (isClosed_Icc.preimage hσ.continuous)
      fun y => h0 hb hd
  have h2 : tsupport (ρ ∘ σ) ⊆ {y | σ y ∈ Icc u b} := closure_minimal
    (fun y hy => by_contra fun h => hy (hρ0 _ h)) (isClosed_Icc.preimage hσ.continuous)
  have h3 {b : ℝ} (hb : 0 ≤ b) {y : M} (hy : σ y ∉ Icc S.lower S.upper) :
      (X.longer S (a + b)).toFun y = (X.longer S a).toFun y := by
    rw [longer, longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
      S.slowness_add, S.slowness_eq_one hb fun h => hy ⟨h.1.le, h.2.le⟩, one_mul]
  obtain ⟨P, hP, hP'⟩ := (hp a ha).toIsOver.exists_hole (h1 S.nonneg S.le)
    (G := fun t => X.longer S (a + ℓ t) * G)
    (((X.isSmoothFamily_longer S).comp (contDiff_const.add h.contDiff_length)).mul
      (MetricFrame.isSmoothFamily_const G))
    (fun t => (hpX _ (add_nonneg ha (h.length_nonneg t))).metric_eq ▸
      (hp _ (add_nonneg ha (h.length_nonneg t))).posDef ())
    (fun t y hy => by
      rw [(hpX a ha).metric_eq, MetricFrame.Stretch.mul_toFun, MetricFrame.Stretch.mul_toFun,
        h3 (h.length_nonneg t) hy])
    (h.contDiff_place.contMDiff.comp hσ) ((h1 hu.le hb).of_isClosed_subset (isClosed_tsupport _) h2)
    (fun y hy => hσ.continuous.continuousAt.eventually (h.eventually_place_eq hy))
    (disjoint_left.2 fun y hy hyQ => (h0 hu.le hb (h2 hy)).not_gt (hQ y hyQ)) h.contDiff_depth
    fun t => (h.eventually_eq t).imp_right fun h => h.mono fun t' ht' => by rw [ht']
  have h4 (t : ℝ) {A : M → FormSpace} (y : M) (hA : F.IsConnection A) :
      P.term t A y = (1 - c t * ρ (σ y)) • τ A y := by
    rw [(hP' t).2, (hpX a ha).term_eq hA, sub_smul, one_smul, mul_smul]
    rfl
  refine ⟨P, ⟨hP, fun t => ?_⟩, fun t => (hP' t).1, h4⟩
  have h5 := hpX _ (add_nonneg ha (h.length_nonneg t))
  rw [(hP' t).1, ← h5.metric_eq]
  exact h𝒟 ((hp _ (add_nonneg ha (h.length_nonneg t))).mem ()) (f := fun y => 1 - c t * ρ (σ y))
    fun A hA y => by rw [h4 t y hA, h5.term_eq hA]

omit hW [T2Space M] [SigmaCompactSpace M] in
/-- **The data on a path with a hole** are changed in the neck only. -/
theorem IsHoled.isChangedAt {q : Family F Unit} {ρ c ℓ : ℝ → ℝ} {P : Family F ℝ}
    (hP : X.IsHoled S G τ a ρ c ℓ P) (hq : X.IsLengthOf S G τ a q) (ha : 0 ≤ a)
    (hℓ : ∀ t, 0 ≤ ℓ t) (t : ℝ) : P.IsChangedAt t q ()
      ((hX.lengthened S ha).longer (S.lengthened ha) (ℓ t)).toFun fun y =>
        1 - c t * ρ ((hX.lengthened S ha).time y + (r + a / 2)) where
  metric_eq y := by
    rw [hP.metric_eq, hq.metric_eq, MetricFrame.Stretch.mul_toFun, MetricFrame.Stretch.mul_toFun,
      ← mul_assoc, hX.longer_add S ha (hℓ t)]
  term_eq {A} y hA := by
    rw [hP.term_eq t y hA, hq.term_eq hA]
    exact congrArg (fun σ => (1 - c t * ρ σ) • τ A y) (sub_add_cancel _ _).symm

omit hX hW in
/-- **Two lengths of the neck** are linked by paths with the same hole: it is opened while the neck
has one of them, and closed again while it has the other one. -/
theorem IsHoled.areLinked [J.Boundaryless] [I.Boundaryless] [Finite κ] [Finite κ']
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hN : ∀ k, (Sum.elim N N' k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟) {b : ℝ}
    {ρ c ℓ : ℝ → ℝ} (hS : S.IsHole b ρ c ℓ) {P P' : Family F ℝ} (h : X.IsHoled S G τ a ρ c ℓ P)
    (h' : X.IsHoled S G τ (a + ℓ 1) (ρ ∘ S.flow (-ℓ 1)) c (fun _ => 0) P') (hP : P.IsIn W Q 𝒟)
    (hP' : P'.IsIn W Q 𝒟)
    (hd : P.HasDimensionsFrom W (Icc 0 1) 1) (hd' : P'.HasDimensionsFrom W (Icc 0 1) 1)
    {q q' : Family F Unit} (hq : X.IsLengthOf S G τ a q) (hq' : X.IsLengthOf S G τ (a + ℓ 1) q') :
    Family.AreLinked W Q 𝒟 q q' := by
  have h1 : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  have h2 : Family.AreLinked W Q 𝒟 q (P.comp h1) := by
    refine hP.areLinked hE hE' hN hM zero_le_one hd ⟨?_, fun A hA => funext fun y => ?_⟩
      (P.agreesAt_comp h1 ()).coincidesAt.symm
    · rw [h.metric_eq, hS.length_zero, add_zero, hq.metric_eq]
    · rw [h.term_eq 0 y hA, hS.depth_zero, zero_mul, sub_zero, one_smul, hq.term_eq hA]
  refine h2.trans hE hE' hN hM h𝒟 (.symm hE hE' hN hM ?_)
  refine hP'.areLinked hE hE' hN hM zero_le_one hd' ⟨?_, fun A hA => funext fun y => ?_⟩
    (.trans ⟨?_, fun A hA => funext fun y => ?_⟩ (P.agreesAt_comp h1 ()).coincidesAt.symm)
  · rw [h'.metric_eq, add_zero, hq'.metric_eq]
  · rw [h'.term_eq 0 y hA, hS.depth_zero, zero_mul, sub_zero, one_smul, hq'.term_eq hA]
  · rw [h'.metric_eq, add_zero, h.metric_eq]
  · rw [h'.term_eq 1 y hA, h.term_eq 1 y hA, Function.comp_apply, add_comm a, S.flow_add,
      S.flow_neg_flow]

end Paths

section Halves

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] {X : LongNeck T' s T'' s' T r} {S : Slab r} {d b t : ℝ} {ρ c ℓ : ℝ → ℝ}
  {p : Family F Unit} {P : Family F ℝ}

/-- **The left half of a neck with a hole.** -/
theorem IsHalfAt.hole {P' : Family F' Unit} (h : X.IsHalfAt d p () P' ()) (hd : d ≤ b) (hb : 0 ≤ b)
    (hP : P.IsChangedAt t p () (X.longer S (ℓ t)).toFun fun y => 1 - c t * ρ (X.time y + r))
    {Q : Family F' ℝ} (hQ : Q.IsChangedAt t P' () (X.isNeckTime_left.slowed
      (S.left (ℓ t)).contDiff_slowness (S.left (ℓ t)).slowness_pos).toFun
        fun x => 1 - c t * ρ (s x)) : X.IsHalfAt b P t Q t := by
  refine h.change hP hQ hd fun x hx => ?_
  have h1 : x ∈ X.left.source := X.isNeckHalf_left.source_eq.ge (hx.trans_le (by linarith))
  rw [X.longer_left S _ h1, X.isNeckHalf_left.apply_eq x (X.isNeckHalf_left.source_eq.le h1),
    sub_add_cancel]
  exact ⟨rfl, rfl⟩

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] in
/-- **The right half of a neck with a hole** near the left one. -/
theorem IsHalfAt.hole_swap [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] {P'' : Family F'' Unit} (h : X.swap.IsHalfAt d p () P'' ())
    (hd : d ≤ b) (hS : S.IsHole b ρ c ℓ)
    (hP : P.IsChangedAt t p () (X.longer S (ℓ t)).toFun fun y => 1 - c t * ρ (X.time y + r)) :
    X.swap.IsHalfAt b P t P'' () := by
  have hb : 0 ≤ b := S.nonneg.trans (S.lt.le.trans hS.upper_le)
  refine h.change hP (P''.isChangedAt_refl ()) hd fun x hx => ?_
  have h1 : X.time (X.right x) + r = 2 * r - s' x := by
    linarith [X.isNeckHalf_right.apply_eq x (show s' x < 2 * r by linarith)]
  refine ⟨X.longer_eq_one S (hS.length_nonneg t) fun h2 => ?_, ?_⟩
  · linarith [hS.upper_le, show X.time (X.right x) + r < S.upper from h2.2]
  · show 1 - c t * ρ (X.time (X.right x) + r) = 1
    rw [h1, hS.place_of_gt (by linarith), mul_zero, sub_zero]

end Halves

end LongNeck

end FurtherProofs.InstantonKnot
