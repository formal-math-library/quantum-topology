/-
The limits at the ends of a four-manifold with a spin-c structure, one end first.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.AttachedCylinder

/-!
# Limits at a neck in an end

The fields with given limits at the ends of a four-manifold do not depend on the order of the ends.
The outer ends of the neck in an end are those of the manifold, begun at other times, and an
attached cylinder has the ends of the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.near_split`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.withLimits_split`: one end first.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.near_swap`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.withLimits_swap`: the two kinds of ends in the
  other order.
* `FurtherProofs.MonopoleKnot.SliceDatum.attached_eq`: attached cylinders.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isShift_of_hasOuterEnds`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.withLimits_of_hasOuterEnds`: the outer ends.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **The outer ends of the neck in the end `k`** are the ends of the manifold, begun at other
times. -/
theorem isShift_of_hasOuterEnds {W : S.Ends N ε} {k : κ} {r : ℝ} {hr : 0 < r}
    {W₁ : S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)}
    (h : HasOuterEnds (W.endNeck k hr) (W.split k) ((N k).attached (W.sign_mul_self k)) W₁) :
    (W.split k).swap.IsShift W₁ := by
  refine ⟨Sum.elim (fun _ => 0) fun _ => 2 * r + 8, 0, ?_⟩
  refine Sum.rec (fun j p hp => (h.apply_left j p ((W₁.mem_source_map _ p).2 hp)).trans ?_)
    fun i p hp => (h.apply_right i p ((W₁.mem_source_map _ p).2 hp)).trans ?_
  · refine congrArg (fun t => W.map j (t, p.2)) ?_
    change p.1 = p.1 + ε j * 0
    rw [mul_zero, add_zero]
  · refine congrArg (fun t => W.map k (t, p.2)) ?_
    change p.1 + ε k + 4 * ε k + ε k * (2 * r + 3) = p.1 + ε k * (2 * r + 8)
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

section Split

variable (W : S.Ends N ε) {k : κ}

/-- The fields near given ones at the ends, the end `k` first. -/
theorem near_split (B : ∀ i, (Sum.elim (fun _ : Unit => N k)
    (fun j : {j // j ≠ k} => N j) i).Monopole) :
    (W.split k).near B = W.near (joinAt k (B (.inl ())) fun j => B (.inr j)) := by
  refine ext fun v => exists_congr fun v₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' (Iff.trans ?_ (forall_joinAt (X := fun k => (N k).Monopole)
      (p := fun k B => ∀ t, R < ε k * t → (W.toEnd k).time v₀ t = 0 ∧
        (W.toEnd k).slice v₀ t = B.1)).symm)
  rw [Sum.forall, Unique.forall_iff]
  rfl

/-- The fields with given limits at the ends, the end `k` first. -/
theorem withLimits_split (x : ∀ i, (Sum.elim (fun _ : Unit => N k)
    (fun j : {j // j ≠ k} => N j) i).CriticalClass) : withLimits (W.split k).toEnd x =
      withLimits W.toEnd (joinAt k (x (.inl ())) fun j => x (.inr j)) := by
  refine ext fun v => exists_congr fun v₀ => exists_congr fun w => exists_congr fun R =>
    and_congr_right' <| and_congr_right' <| and_congr_right' (Iff.trans ?_
      (forall_joinAt (X := fun k => (N k).CriticalClass)
        (p := fun k x => (W.toEnd k).IsConstantAfter v₀ x R)).symm)
  rw [Sum.forall, Unique.forall_iff]
  rfl

end Split

section Swap

variable {κ' : Type*} {N' : κ' → SliceDatum} {ε' : κ' → ℝ}
  (W : S.Ends (Sum.elim N N') (Sum.elim ε ε'))

/-- The fields near given ones, the ends in the other order. -/
theorem near_swap (B : ∀ k, (Sum.elim N' N k).Monopole) :
    W.swap.near B = W.near (Sum.rec (fun k => B (.inr k)) fun k => B (.inl k)) := by
  refine ext fun v => exists_congr fun v₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' ?_
  rw [Sum.forall, Sum.forall, and_comm]
  rfl

/-- The fields with given limits, the ends in the other order. -/
theorem withLimits_swap (x : ∀ k, (Sum.elim N' N k).CriticalClass) :
    withLimits W.swap.toEnd x =
      withLimits W.toEnd (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) := by
  refine ext fun v => exists_congr fun v₀ => exists_congr fun w => exists_congr fun R =>
    and_congr_right' <| and_congr_right' <| and_congr_right' ?_
  rw [Sum.forall, Sum.forall, and_comm]
  rfl

end Swap

/-- **The outer ends of the neck in the end `k`** have the same limits as those of the manifold. -/
theorem withLimits_of_hasOuterEnds [Finite κ] {W : S.Ends N ε} {k : κ} {r : ℝ} {hr : 0 < r}
    {W₁ : S.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Unit => N k)
      (Sum.elim (fun j => ε j) fun _ => ε k)}
    (h : HasOuterEnds (W.endNeck k hr) (W.split k) ((N k).attached (W.sign_mul_self k)) W₁)
    {x : ∀ k, (N k).CriticalClass} :
    withLimits W₁.toEnd (Sum.rec (fun j => x j) fun _ => x k) = withLimits W.toEnd x :=
  ((isShift_of_hasOuterEnds h).withLimits_eq _).trans ((withLimits_swap _ _).trans
    ((withLimits_split _ _).trans (congrArg (withLimits W.toEnd) (joinAt_eq_self x))))

end SpincBundle.Ends

/-- **An attached cylinder** has the ends of the cylinder, in the other order if `δ = -1`. -/
theorem SliceDatum.attached_eq (N : SliceDatum) {δ : ℝ} (hδ : δ * δ = 1) :
    (∀ B : ∀ i : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) i).Monopole,
      (N.attached hδ).near B = N.cylinder.near (if 0 < δ then B else
        Sum.rec (fun _ => B (.inr ())) fun _ => B (.inl ()))) ∧
    ∀ x : ∀ i : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) i).CriticalClass,
      withLimits (N.attached hδ).toEnd x = withLimits N.cylinder.toEnd (if 0 < δ then x else
        Sum.rec (fun _ => x (.inr ())) fun _ => x (.inl ())) := by
  have key {ε ε' : Unit ⊕ Unit → ℝ} (h : ε' = ε)
      (W : N.spinc.Ends (Sum.elim (fun _ : Unit => N) fun _ : Unit => N) ε)
      (W' : N.spinc.Ends (Sum.elim (fun _ : Unit => N) fun _ : Unit => N) ε')
      (hW : ∀ k p, W'.map k p = W.map k (p.1 + ε k * (Sum.elim (fun _ => -4) fun _ => 4) k, p.2)) :
      (∀ B, W'.near B = W.near B) ∧ ∀ x, withLimits W'.toEnd x = withLimits W.toEnd x := by
    subst h
    have h : W.IsShift W' := ⟨_, 0, fun k p _ => hW k p⟩
    exact ⟨h.near_eq, h.withLimits_eq⟩
  rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
  · obtain ⟨h1, h2⟩ := key rfl N.cylinder (N.attached hδ) (by
      rintro (k | k) p <;> refine Prod.ext ?_ rfl
      · change p.1 + -1 + 4 * 1 = p.1 + -1 * -4 + -1
        ring
      · change p.1 + 1 + 4 * 1 = p.1 + 1 * 4 + 1
        ring)
    exact ⟨fun B => (h1 B).trans (congrArg _ (if_pos one_pos).symm),
      fun x => (h2 x).trans (congrArg (withLimits N.cylinder.toEnd) (if_pos one_pos).symm)⟩
  · have h0 : ¬(0 : ℝ) < -1 := by norm_num
    obtain ⟨h1, h2⟩ := key (by rw [neg_neg]) N.cylinder.swap (N.attached hδ) (by
      rintro (k | k) p <;> refine Prod.ext ?_ rfl
      · change p.1 + - -1 + 4 * -1 = p.1 + 1 * -4 + 1
        ring
      · change p.1 + -1 + 4 * -1 = p.1 + -1 * 4 + -1
        ring)
    exact ⟨fun B => (h1 B).trans ((SpincBundle.Ends.near_swap N.cylinder B).trans
        (congrArg N.cylinder.near (if_neg h0).symm)),
      fun x => (h2 x).trans ((SpincBundle.Ends.withLimits_swap N.cylinder x).trans
        (congrArg (withLimits N.cylinder.toEnd) (if_neg h0).symm))⟩

end FurtherProofs.MonopoleKnot
