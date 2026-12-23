/-
A cylinder attached to an end of a four-manifold with a spin-c structure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PushedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ShiftedEnds

/-!
# Attached cylinders

A far part of an end of a four-manifold is a long neck, whose halves are the manifold itself and the
cylinder over the end.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.attached`: the ends of the cylinder.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.split W k`: the ends, `k` first.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.endNeck W k`: the neck.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.hasRegularEnds_attached`: the ends of the
  cylinder are regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isNeckOf_endNeck`: the ends are joined.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime lateTime_of_nonpos)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable (D : SliceDatum) {δ : ℝ} (hδ : δ * δ = 1)

/-- The end of the cylinder over a datum whose times have the sign `a`, moved by the time `c`. -/
private def movedEnd {a : ℝ} (ha : a * a = 1) (c : ℝ) : D.metric.cylinder.End (𝓡 3) :=
  (D.metric.cylinderEnd a ha).push (D.metric.isIdentification_translate c) (subset_univ _)

private theorem isIdentification_movedEnd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle D.metric V) {a : ℝ} (ha : a * a = 1) (c : ℝ) :
    F.cylinder.IsIdentification F.cylinder (D.movedEnd ha c).map :=
  ((F.isIdentification_translate a).restrOpen
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))).trans
      (F.isIdentification_translate c)

/-- The ends of the cylinder over a datum, that with times of the sign `-δ` first. -/
def attached : D.spinc.Ends (Sum.elim (fun _ : Unit => D) fun _ : Unit => D)
    (Sum.elim (fun _ => -δ) fun _ => δ) where
  sign_mul_self
    | .inl _ => (neg_mul_neg δ δ).trans hδ
    | .inr _ => hδ
  map
    | .inl _ => (D.movedEnd ((neg_mul_neg δ δ).trans hδ) (4 * δ)).map
    | .inr _ => (D.movedEnd hδ (4 * δ)).map
  mem_source_map
    | .inl _ => (D.movedEnd ((neg_mul_neg δ δ).trans hδ) (4 * δ)).mem_source_map
    | .inr _ => (D.movedEnd hδ (4 * δ)).mem_source_map
  isIdentification
    | .inl _ => (D.movedEnd ((neg_mul_neg δ δ).trans hδ) (4 * δ)).isIdentification
    | .inr _ => (D.movedEnd hδ (4 * δ)).isIdentification
  time := D.metric.exists_isEndSystem_cylinder.choose ∘ (translate D.Slice (4 * δ)).symm
  isEndSystem := by
    have h1 {a b : ℝ} (ha : a * a = 1) (hb : b * b = 1) (hab : a = b) :
        D.movedEnd ha (4 * δ) = D.movedEnd hb (4 * δ) := by
      subst hab
      rfl
    obtain ⟨b, hb, hl, hr⟩ : ∃ b : Unit ⊕ Unit → Bool, Function.Bijective b ∧
        (-δ = bif b (.inl ()) then 1 else -1) ∧ δ = bif b (.inr ()) then 1 else -1 := by
      rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
      · exact ⟨Sum.isRight, by decide, rfl, rfl⟩
      · exact ⟨Sum.isLeft, by decide, neg_neg 1, rfl⟩
    convert (D.metric.exists_isEndSystem_cylinder.choose_spec.comp hb).push
      (D.metric.isIdentification_translate (4 * δ)) rfl rfl using 2 with k
    rcases k with k | k
    exacts [h1 _ _ hl, h1 _ _ hr]
  isIdentification_plus
    | .inl _ | .inr _ => D.isIdentification_movedEnd _ _ _
  isIdentification_minus
    | .inl _ | .inr _ => D.isIdentification_movedEnd _ _ _

/-- Fields at the ends of the cylinder. -/
private theorem slice_attached (v : ℝ × D.Slice → PairSpace) (t : ℝ) :
    ((D.attached hδ).toEnd (.inl ())).slice v t = D.neck.slice v (t + 3 * δ) ∧
      ((D.attached hδ).toEnd (.inr ())).slice v t = D.neck.slice v (t + 5 * δ) := by
  constructor
  · refine (((D.attached hδ).toEnd (.inl ())).time_slice_eq
      (c := fun s => D.neck.time v (s + 3 * δ)) (z := fun s => D.neck.slice v (s + 3 * δ))
        fun y => Eq.trans ?_ (D.neck.toPath_time_slice v (t + 3 * δ, y)).symm).2
    change v (t + -δ + 4 * δ, y) = v (t + 3 * δ, y)
    congr 2
    ring
  · refine (((D.attached hδ).toEnd (.inr ())).time_slice_eq
      (c := fun s => D.neck.time v (s + 5 * δ)) (z := fun s => D.neck.slice v (s + 5 * δ))
        fun y => Eq.trans ?_ (D.neck.toPath_time_slice v (t + 5 * δ, y)).symm).2
    change v (t + δ + 4 * δ, y) = v (t + 5 * δ, y)
    congr 2
    ring

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}

/-- The perturbations on the ends of the cylinder. -/
private theorem isAdapted_attached : (D.family Λ).IsAdapted (D.attached hδ).toEnd := by
  have h1 (l : Λ) (v : ℝ × D.Slice → PairSpace) : (D.family Λ).term l v = (D.family ℝ).term 0 v :=
    (D.family_term l v).trans (D.family_term 0 v).symm
  refine ⟨0, Sum.rec (fun _ l v t y ht => ?_) fun _ l v t y ht => ?_⟩
  · refine (congrFun (h1 l v) _).trans (Eq.trans ?_ (((D.attached hδ).toEnd (.inl ())).term_one_eq
      (v := v) (w := v) (a := -δ + 4 * δ) ht (fun y => ?_) y).symm)
    · exact congrArg (fun s => (D.family ℝ).term 0 v (s, y)) (add_assoc t (-δ) (4 * δ))
    · exact congrArg (fun s => v (s, y)) (add_assoc t (-δ) (4 * δ))
  · refine (congrFun (h1 l v) _).trans (Eq.trans ?_ (((D.attached hδ).toEnd (.inr ())).term_one_eq
      (v := v) (w := v) (a := δ + 4 * δ) ht (fun y => ?_) y).symm)
    · exact congrArg (fun s => (D.family ℝ).term 0 v (s, y)) (add_assoc t δ (4 * δ))
    · exact congrArg (fun s => v (s, y)) (add_assoc t δ (4 * δ))

/-- **The ends of the cylinder** over regular data are regular. -/
theorem IsRegular.hasRegularEnds_attached {D : SliceDatum} (hD : D.IsRegular) {δ : ℝ}
    (hδ : δ * δ = 1) {C : Λ → (ℝ × D.Slice → PairSpace) → Φ} (hC : D.spinc.theory.IsCondition C) :
    (D.family Λ).HasRegularEnds (D.attached hδ) C where
  posDef _ _ := Matrix.PosDef.one
  hasEnds := by
    refine ⟨D.isAdapted_attached hδ, fun {v a R} hv m => ?_⟩
    obtain ⟨x, -, hx⟩ := hv (.inl ())
    obtain ⟨x', -, hx'⟩ := hv (.inr ())
    have h1 {s : ℝ} (hs : R + 5 < -δ * s) : D.neck.slice v s = x := by
      have h2 := (D.slice_attached hδ v (s - 3 * δ)).1
      rw [sub_add_cancel] at h2
      refine h2.symm.trans (hx _ ?_).2
      change R < -δ * (s - 3 * δ)
      linarith
    have h2 {s : ℝ} (hs : R + 5 < δ * s) : D.neck.slice v s = x' := by
      have h2 := (D.slice_attached hδ v (s - 5 * δ)).2
      rw [sub_add_cancel] at h2
      refine h2.symm.trans (hx' _ ?_).2
      change R < δ * (s - 5 * δ)
      linarith
    refine ⟨R + 5, fun s _ t _ h => ⟨rfl, ?_⟩⟩
    rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
    · rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact (h2 (by linarith)).trans (h2 (by linarith)).symm
      · exact (h1 (by linarith)).trans (h1 (by linarith)).symm
    · rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact (h1 (by linarith)).trans (h1 (by linarith)).symm
      · exact (h2 (by linarith)).trans (h2 (by linarith)).symm
  isPerturbation_or_disjoint _ _ := .inl (SpincBundle.Neck.isPerturbation_refl _)
  isRegular k := by rcases k with k | k <;> exact hD
  keepsAllowed := hD.keepsAllowed_family hδ (fun p => Prod.ext (add_assoc p.1 (-δ) (4 * δ)) rfl)
    fun p => Prod.ext (add_assoc p.1 δ (4 * δ)) rfl
  exists_lt_time t U hU hne := by
    obtain ⟨y⟩ : Nonempty D.Slice := inferInstance
    have h1 : δ * (δ * (max t 0 + 1)) = max t 0 + 1 := by rw [← mul_assoc, hδ, one_mul]
    have hp : (δ * (max t 0 + 1), y) ∈ ((D.attached hδ).map (.inr ())).source :=
      ((D.attached hδ).mem_source_map (.inr ()) _).2 (lt_of_lt_of_eq (by positivity) h1.symm)
    refine ⟨(D.attached hδ).map (.inr ()) (δ * (max t 0 + 1), y), hU.eq_univ hne ▸ mem_univ _, ?_⟩
    exact ((le_max_left t 0).trans_lt (lt_add_one _)).trans_eq (h1.symm.trans
      ((D.attached hδ).isEndSystem.apply_map (.inr ()) _ hp).symm)
  isCondition := hC

end SliceDatum

/-- All indices, one of them first. -/
theorem bijective_sumElim {κ : Type*} (k : κ) : Function.Bijective
    (Sum.elim (fun _ => k) Subtype.val : Unit ⊕ {j // j ≠ k} → κ) := by
  refine ⟨?_, fun j => ?_⟩
  · rintro (i | i) (j | j) h
    · rfl
    · exact (j.2 h.symm).elim
    · exact (i.2 h).elim
    · exact congrArg _ (Subtype.ext h)
  · by_cases h : j = k
    · exact ⟨.inl (), h.symm⟩
    · exact ⟨.inr ⟨j, h⟩, rfl⟩

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) (k : κ) {r : ℝ} (hr : 0 < r)

/-- The ends of a four-manifold, the end `k` first. -/
def split : S.Ends (Sum.elim (fun _ : Unit => N k) fun j : {j // j ≠ k} => N j)
    (Sum.elim (fun _ => ε k) fun j => ε j) where
  sign_mul_self
    | .inl _ => W.sign_mul_self k
    | .inr j => W.sign_mul_self j
  map
    | .inl _ => W.map k
    | .inr j => W.map j
  mem_source_map
    | .inl _ => W.mem_source_map k
    | .inr j => W.mem_source_map j
  isIdentification
    | .inl _ => W.isIdentification k
    | .inr j => W.isIdentification j
  time := W.time
  isEndSystem := by
    convert W.isEndSystem.comp (bijective_sumElim k) using 2 with j
    rcases j with j | j <;> rfl
  isIdentification_plus
    | .inl _ => W.isIdentification_plus k
    | .inr j => W.isIdentification_plus j
  isIdentification_minus
    | .inl _ => W.isIdentification_minus k
    | .inr j => W.isIdentification_minus j

/-- A far part of the end `k` as a neck between the manifold and the cylinder. -/
def endNeck : LongNeck T (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k})
    (N k).metric.cylinder (fun p => lateTime (2 + -ε k * p.1)) T r :=
  (W.isEndSystem.neck k hr).late

/-- The time on the end `k`. -/
private theorem isEndTime_split : IsEndTime (fun i => ((W.split k).toEnd (.inl i)).toMetricEnd)
    (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k}) where
  toIsNeckTime := W.isEndSystem.isNeckTime_lateTimeOn {k}
  apply_map _ p hp := W.isEndSystem.lateTimeOn_map (mem_singleton k) hp
  eq_neg_one x hx := by
    rw [lateTimeOn, indicator_of_notMem, zero_sub]
    intro h
    obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 h
    exact hx (mem_iUnion.2 ⟨(), hj⟩)

/-- **The end `k` is joined to the cylinder.** -/
theorem isNeckOf_endNeck :
    IsNeckOf (W.endNeck k hr) S (W.split k) ((N k).attached (W.sign_mul_self k)) where
  isIdentification_plus_left := W.isEndSystem.isIdentification_neck_left k hr _
  isIdentification_minus_left := W.isEndSystem.isIdentification_neck_left k hr _
  isIdentification_plus_right := W.isEndSystem.isIdentification_neck_right k hr
    (fun c => (sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c) (W.isIdentification_plus k)
  isIdentification_minus_right := W.isEndSystem.isIdentification_neck_right k hr
    (fun c => (sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c) (W.isIdentification_minus k)
  isEndTime_left := W.isEndTime_split k
  isEndTime_right :=
    { toIsNeckTime := (W.endNeck k hr).isNeckTime_right
      apply_map := fun _ p _ => by
        change lateTime (2 + -ε k * (p.1 + -ε k + 4 * ε k)) = lateTime (-ε k * p.1 - 1)
        congr 1
        linear_combination (-3) * W.sign_mul_self k
      eq_neg_one := fun p hp => by
        refine lateTime_of_nonpos ?_
        by_contra h
        refine hp (mem_iUnion.2 ⟨(), trivial, ((N k).metric.mem_target_cylinderEnd
          ((neg_mul_neg _ _).trans (W.sign_mul_self k)) _).2 ?_⟩)
        change 1 < -ε k * (p.1 + -(4 * ε k))
        linarith [W.sign_mul_self k] }
  sign_eq _ := rfl
  apply_neck _ t y _ := by
    refine congrArg (fun t => (W.map k) (t, y)) ?_
    change ε k * t = ε k * (t - (2 * r + 6)) + -ε k + 4 * ε k + ε k * (2 * r + 3)
    ring

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
