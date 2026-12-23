/-
One step of a signed evaluation, and insertions as products at a level.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Schedules
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Product

/-!
# Steps of signed evaluations

At any good heights in the caps there is a schedule, in their order.  The signed composite starts
with any point that may come first, at the cost of the sign of its rank.  An insertion is the
product at a level, in any parametrisation and any concentric ball that splits it.

## Main results

* `CappedSystem.exists_isSchedule_of_heights`: schedules through given heights.
* `CappedSystem.fold_step`: the first step of a signed composite.
* `CappedSystem.ins_relabel`: an insertion as a product at the level.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The exponent of a list, split at its head. -/
theorem koszulExp_cons {ι : Type} [DecidableEq ι] (d : ι → ℤ) (r : ι → ℕ) {i : ι} {l : List ι}
    (hl : (i :: l).Nodup) :
    koszulExp d r (i :: l) = lowExp d r i (i :: l).toFinset + koszulExp d r l := by
  rw [lowExp_toFinset d r i hl]
  simp [koszulExp]

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {p : P} {a : ι → ℝ}

/-- **Schedules through given heights.**  The points come in the order of their heights. -/
theorem exists_isSchedule_of_heights [FiniteDimensional ℝ P]
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {τ : ℝ} (hτ : X.IsLevel ∅ (p, τ)) :
    ∀ (J : Finset ι) {t : ℝ}, X.IsLevel J (p, t) → t ≤ τ →
      (∀ i ∈ J, X.IsGood (p, a i) ∧ t ≤ a i ∧ a i ≤ τ) →
      ∃ l, X.IsSchedule p a J t l τ := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro t ht htτ hJ
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], rfl, htτ, ht, hτ⟩
    obtain ⟨m, hm, hmin⟩ := J.exists_min_image a hne
    have hlow := (X.dom_family' J _).1 ht.mem
    have hlev : X.IsLevel J (p, a m) := X.isLevel_of_isGood (hJ m hm).1 <| (X.dom_family' J _).2
      ⟨fun i hi => by
        have h := ha i
        rw [X.dom_sect'] at h
        exact (hmin i hi).trans_lt h.2,
      fun i hi => (hlow.2 i hi).trans_le (hJ m hm).2.1⟩
    obtain ⟨l, hl⟩ := ih _ (Finset.erase_ssubset hm) (hlev.erase hm (ha m)) (hJ m hm).2.2
      fun i hi => ⟨(hJ i (Finset.mem_of_mem_erase hi)).1, hmin i (Finset.mem_of_mem_erase hi),
        (hJ i (Finset.mem_of_mem_erase hi)).2.2⟩
    exact ⟨m :: l, hm, (hJ m hm).2.1, ht, hlev, ha m, hl⟩

variable [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- **The first step of a signed composite** may be at any point that can come first. -/
theorem fold_step {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t τ : ℝ} {l l' : List ι}
    (hs : X.IsSchedule p a J t l τ) {i : ι} (hi : i ∈ J) (hti : t ≤ a i)
    (hlev : X.IsLevel J (p, a i)) (hs' : X.IsSchedule p a (J.erase i) (a i) l' τ) {n c m : ℤ}
    (e : n + (l.map d).sum = m) (e₁ : n + d i = c) (e₂ : c + (l'.map d).sum = m) :
    ((-1 : k) ^ koszulExp d r l) • X.fold B ha v J t l τ hs e =
      ((-1 : k) ^ lowExp d r i J) •
        ((((-1 : k) ^ koszulExp d r l') • X.fold B ha v (J.erase i) (a i) l' τ hs' e₂) ∘ₗ
          X.ins B hi hlev (ha i) e₁ (v i) ∘ₗ X.slab A hti hs.start hlev n) := by
  have hc : X.IsSchedule p a J t (i :: l') τ := ⟨hi, hti, hs.start, hlev, ha i, hs'⟩
  have e' : n + ((i :: l').map d).sum = m := by
    rw [List.map_cons, List.sum_cons, ← e₂, ← e₁, add_assoc]
  rw [X.fold_independent B ha v ha v hr J hs hc (fun j _ => by rw [X.sectMove_self]; rfl) e e',
    X.fold_cons B ha v hc e' e₁ e₂, koszulExp_cons d r hc.nodup, hc.toFinset_eq.2,
    zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := k))), LinearMap.smul_comp, mul_smul]

/-- The first step of a signed composite, on a class. -/
theorem fold_step_apply {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t τ : ℝ}
    {l l' : List ι} (hs : X.IsSchedule p a J t l τ) {i : ι} (hi : i ∈ J) (hti : t ≤ a i)
    (hlev : X.IsLevel J (p, a i)) (hs' : X.IsSchedule p a (J.erase i) (a i) l' τ) {n c m : ℤ}
    (e : n + (l.map d).sum = m) (e₁ : n + d i = c) (e₂ : c + (l'.map d).sum = m)
    (x : A.space (X.link hs.start) n) :
    ((-1 : k) ^ koszulExp d r l) • X.fold B ha v J t l τ hs e x =
      ((-1 : k) ^ lowExp d r i J) •
        ((-1 : k) ^ koszulExp d r l') • X.fold B ha v (J.erase i) (a i) l' τ hs' e₂
          (X.ins B hi hlev (ha i) e₁ (v i) (X.slab A hti hs.start hlev n x)) :=
  LinearMap.congr_fun (X.fold_step B ha v hr hs hi hti hlev hs' e e₁ e₂) x

/-- A signed composite may start at a higher level. -/
theorem fold_start_apply {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t t' τ : ℝ}
    {l l' : List ι} (hs : X.IsSchedule p a J t l τ) (hs' : X.IsSchedule p a J t' l' τ)
    (ht : t ≤ t') {n m : ℤ} (e : n + (l.map d).sum = m) (e' : n + (l'.map d).sum = m)
    (x : A.space (X.link hs.start) n) :
    ((-1 : k) ^ koszulExp d r l) • X.fold B ha v J t l τ hs e x =
      ((-1 : k) ^ koszulExp d r l') • X.fold B ha v J t' l' τ hs' e'
        (X.slab A ht hs.start hs'.start n x) := by
  have h := LinearMap.congr_fun (X.fold_independent B ha v ha v hr J hs (hs'.of_le ht hs.start)
    (fun i _ => by rw [X.sectMove_self]; rfl) e e') x
  rw [X.fold_slab B ha v ht hs.start hs' (hs'.of_le ht hs.start) e'] at h
  exact h

/-- **An insertion is a product at the level**, in any parametrisation and any concentric ball
that splits it. -/
theorem ins_relabel {J : Finset ι} {q : P × ℝ} {i : ι} (hiJ : i ∈ J) (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) {L K M : SpaceLink} {ρ : ℝ}
    (hL : (X.family J).IsLevelLink q L) (hK : (X.sect i).IsLevelLink q K)
    (hM : (X.family (J.erase i)).IsLevelLink q M) (hs : IsBallSplit L K (X.centre i q.1) ρ)
    (hLK : (X.family (J.erase i)).IsLevelLink q (L.insert K hs)) {u w c : ℤ} (e : u + w = c)
    (x : A.space L u) (y : A.space K w) :
    A.relabel (h.erase hiJ hi).isRegular (X.isLevelLink_link (h.erase hiJ hi)) hM c
        (X.ins B hiJ h hi e
          (A.relabel (X.sect_regular' i q hi) hK (X.isLevelLink_sectLink hi) w y)
          (A.relabel h.isRegular hL (X.isLevelLink_link h) u x)) =
      B.levelMul hs (h.erase hiJ hi).isRegular hLK hM e x y := by
  rw [← B.levelMul_radius (X.isUnion' J i hiJ) ⟨h.mem, hi⟩ h.isRegular (X.sect_regular' i q hi)
    hL (X.isLevelLink_link h) hK (X.isLevelLink_sectLink hi) hs (X.isBallSplit hiJ h hi)
    (h.erase hiJ hi).isRegular hLK (X.isLevelLink_insert hiJ h hi) hM e x y]
  exact B.relabel_levelMul (X.isBallSplit hiJ h hi) (h.erase hiJ hi).isRegular
    (X.isLevelLink_insert hiJ h hi) (X.isLevelLink_link (h.erase hiJ hi)) hM e _ _

end CappedSystem

end Lasagna.GlTwo

end
