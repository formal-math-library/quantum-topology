import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Kontsevich.Bracketed.FallingStrands
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Pictures of strands that fall at constant speed

The picture of such strands is read off from their order at some times.  With the blackboard framing
they are presented by the picture.

## Main results

* `FurtherNotions.BracketedIntegral.Falls.draws`: the picture of falling strands.
* `FurtherNotions.BracketedIntegral.Falls.exists_isBlackboard`: they carry the blackboard framing.
* `FurtherNotions.BracketedIntegral.presents_of_isBlackboard`: the picture of a tangle with this framing
  presents it.
-/

open FiniteTypeFoundations Set TangleB

namespace FurtherNotions.BracketedIntegral

/-- **A tangle with the blackboard framing** is presented by its picture. -/
theorem presents_of_isBlackboard {X : Type} {a c : ℕ} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c} (hL : L.IsBlackboard)
    (hD : D.Draws e L.toTangleB) : D.Presents e L := by
  have h : IsNumberedReparam L L := ⟨fun _ t => t, fun _ t => t,
    IsReparamVia.of_forall rfl rfl (fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => rfl⟩)
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨L, L, hL, hD, .refl L, fun _ => L, FramedTangleB.isSmoothFamily_const L, h, h⟩

variable {m : ℕ} {T : TangleB m 0}

namespace Falls

/-- Falling strands carry the blackboard framing. -/
theorem exists_isBlackboard (hT : Falls T) :
    ∃ L : FramedTangleB m 0, L.toTangleB = T ∧ L.IsBlackboard :=
  ⟨.blackboard T (fun i t _ => .inr (by rw [hT.deriv_eq]; exact neg_ne_zero.2 T.height_pos.ne'))
    fun j => j.elim0, rfl, fun _ _ _ => rfl, fun j => j.elim0⟩

/-- **The picture of falling strands.**  The cuts of a diagram are the levels at the times `τ j`,
at which the strands are in the order `l j`; between two of them the strands read as the level. -/
theorem draws (hT : Falls T) {D : QTangleDecomposition (Fin m)}
    (hD : ∀ i, D.closed i = false) {τ : ℕ → ℝ} (hτ : StrictMono τ) (h0 : 0 < τ 0)
    (h1 : τ D.levels.length < 1)
    (htop : ∀ t ∈ Icc 0 (τ 0), ∃ l, InOrder T l t)
    (hbot : ∀ t ∈ Icc (τ D.levels.length) 1, ∃ l, InOrder T l t)
    (hlev : ∀ j : Fin D.levels.length, T.IsWordIn 0 T.width (T.height * (1 - τ (j + 1)))
      (T.height * (1 - τ j)) [] (levelSlab D.levels[j]).toList)
    {l : ℕ → List (Fin m)} (hl : ∀ j ≤ D.levels.length, InOrder T (l j) (τ j))
    (hd : ∀ j ≤ D.levels.length,
      ((QTangle.dirs D.top D.levels).getD j []).map not = List.replicate (l j).length true)
    (hw : ∀ x, ∀ q ∈ D.walk x, (l q.1)[q.2]? = some x) :
    D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm T := by
  have hh := T.height_pos
  have hmem : ∀ j ≤ D.levels.length, τ j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨h0.le.trans (hτ.monotone (Nat.zero_le j)), (hτ.monotone hj).trans h1.le⟩
  refine ⟨hD, fun j => T.height * (1 - τ j), fun j hj => ?_, mul_pos hh (sub_pos.2 h1), ?_, ?_, ?_,
    hlev, fun j => ?_⟩
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_left (hτ j.lt_succ_self) 1) hh
  · exact mul_lt_of_lt_one_right hh (sub_lt_self 1 h0)
  · have h := hT.isWordIn_nil le_rfl (hmem 0 (Nat.zero_le _)).2 htop
    rwa [sub_zero, mul_one] at h
  · have h := hT.isWordIn_nil (hmem _ le_rfl).1 le_rfl hbot
    rwa [sub_self, mul_zero] at h
  · have hj : (j : ℕ) ≤ D.levels.length := Nat.lt_succ_iff.1 j.2
    rw [hd j hj]
    refine ⟨hT.isLevelWord (hmem j hj) (hl j hj), fun x i hi => ?_⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 (hw x _ hi)
    exact ⟨τ j, hmem j hj, hT _ _, hT.ncard_left (hmem j hj) (hl j hj) hk⟩

end Falls

/-- Two strands turn around each other by the angle `a` while they fall, one way for `p = false` and
the other way for `p = true`. -/
def Turns (p : Bool) (a : ℝ) (T : TangleB 2 0) : Prop :=
  ∀ i t, T.arc i t = (1 / 2 + twoHelixRadius i * Real.cos (a * t),
    (if p then -1 else 1) * twoHelixRadius i * Real.sin (a * t), T.height * (1 - t))

/-- The strands of a twist turn around each other. -/
theorem turns_twoHelix {h a b : ℝ} (hh : 0 < h) (hb : Real.sin b = 0) {p : Bool}
    (hp : b = if p then -a else a) : Turns p a (twoHelix h hh b hb) := by
  subst hp
  intro i t
  rw [twoHelix_arc]
  cases p <;> simp

namespace Turns

variable {p : Bool} {a : ℝ} {T : TangleB 2 0} (hT : Turns p a T)
include hT

/-- Such strands fall at constant speed. -/
theorem falls : Falls T := fun i t =>
  congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hT i t)

/-- They are in the first order where the cosine is positive. -/
theorem inOrder {t : ℝ} (ht : 0 < Real.cos (a * t)) : InOrder T [0, 1] t :=
  ⟨by decide, by simp [hT _ _, twoHelixRadius]; linarith⟩

/-- They are in the other order where the cosine is negative. -/
theorem inOrder' {t : ℝ} (ht : Real.cos (a * t) < 0) : InOrder T [1, 0] t :=
  ⟨by decide, by simp [hT _ _, twoHelixRadius]; linarith⟩

/-- They cross where the cosine vanishes. -/
theorem isWordIn_crossing (ha : 0 < a) {s t₀ s' : ℝ} {u v : Fin 2} (hs : 0 ≤ s) (hs' : s' ≤ 1)
    (ht : t₀ ∈ Ioo s s') (huv : u ≠ v)
    (hc : ∀ t ∈ Icc s s', Real.cos (a * t) = 0 ↔ t = t₀)
    (h : twoHelixRadius v * Real.sin (a * t₀) < twoHelixRadius u * Real.sin (a * t₀)) :
    T.IsWordIn 0 T.width (T.height * (1 - s')) (T.height * (1 - s)) []
      [⟨[], .box (p, true, true), []⟩] := by
  have hd : ∀ i t, (deriv (T.arc i) t).1 =
      -(a * (twoHelixRadius i * Real.sin (a * t))) := fun i t => by
    rw [Curve.deriv_fst ((T.arc_contDiff i).differentiable (by simp) t)]
    simp_rw [hT _ _]
    refine ((((hasDerivAt_id t).const_mul a).cos.const_mul
      (twoHelixRadius i)).const_add (1 / 2)).deriv.trans ?_
    rw [id, mul_one]
    ring
  refine hT.falls.isWordIn_crossing hs hs' ht huv ?_ ?_ ?_ fun t ht hne e => hne ((hc t ht).1 ?_)
  · simp [hT _ _, (hc t₀ (Ioo_subset_Icc_self ht)).2 rfl]
  · rw [hd, hd]
    exact neg_lt_neg (mul_lt_mul_of_pos_left h ha)
  · cases p <;> simp [hT _ _, h, h.le]
  · simpa [hT _ _, twoHelixRadius_injective.eq_iff, huv] using e

end Turns

end FurtherNotions.BracketedIntegral
