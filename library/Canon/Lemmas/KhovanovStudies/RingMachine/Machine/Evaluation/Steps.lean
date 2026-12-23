/-
The lasagna machine over a commutative ring: steps (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Steps
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Independence
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.LevelFamily.Product

/-!
# Over a commutative ring: steps

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Steps`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.fold_step`: **The first step of a signed composite** may be at any point that can
  come first.
* `CappedSystem.fold_step_apply`: the first step of a signed composite, on a class.
* `CappedSystem.fold_start_apply`: a signed composite may start at a higher level.
* `CappedSystem.ins_relabel`: **An insertion is a product at the level**, in any parametrisation
  and any concentric ball that splits it.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {p : P} {a : ι → ℝ}

variable [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
  (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- **The first step of a signed composite** may be at any point that can come first. -/
theorem fold_step {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t τ : ℝ} {l l' : List ι}
    (hs : X.IsSchedule p a J t l τ) {i : ι} (hi : i ∈ J) (hti : t ≤ a i)
    (hlev : X.IsLevel J (p, a i)) (hs' : X.IsSchedule p a (J.erase i) (a i) l' τ) {n c m : ℤ}
    (e : n + (l.map d).sum = m) (e₁ : n + d i = c) (e₂ : c + (l'.map d).sum = m) :
    (negOnePow k (koszulExp d r l)) • CappedSystem.fold X B ha v J t l τ hs e =
      (negOnePow k (lowExp d r i J)) •
        (((negOnePow k (koszulExp d r l')) • CappedSystem.fold X B ha v (J.erase i) (a i) l' τ hs'
            e₂)
            ∘ₗ
          CappedSystem.ins X B hi hlev (ha i) e₁ (v i) ∘ₗ CappedSystem.slab X A hti hs.start hlev n)
              := by
  have hc : X.IsSchedule p a J t (i :: l') τ := ⟨hi, hti, hs.start, hlev, ha i, hs'⟩
  have e' : n + ((i :: l').map d).sum = m := by
    rw [List.map_cons, List.sum_cons, ← e₂, ← e₁, add_assoc]
  rw [CappedSystem.fold_independent X B ha v ha v hr J hs hc (fun j _
      => by rw [(CappedSystem.sectMove_self X)]; rfl) e e',
    CappedSystem.fold_cons X B ha v hc e' e₁ e₂, koszulExp_cons d r hc.nodup, hc.toFinset_eq.2,
    negOnePow_add k, LinearMap.smul_comp, mul_smul]

/-- The first step of a signed composite, on a class. -/
theorem fold_step_apply {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t τ : ℝ}
    {l l' : List ι} (hs : X.IsSchedule p a J t l τ) {i : ι} (hi : i ∈ J) (hti : t ≤ a i)
    (hlev : X.IsLevel J (p, a i)) (hs' : X.IsSchedule p a (J.erase i) (a i) l' τ) {n c m : ℤ}
    (e : n + (l.map d).sum = m) (e₁ : n + d i = c) (e₂ : c + (l'.map d).sum = m)
    (x : A.space (X.link hs.start) n) :
    (negOnePow k (koszulExp d r l)) • CappedSystem.fold X B ha v J t l τ hs e x =
      (negOnePow k (lowExp d r i J)) •
        (negOnePow k (koszulExp d r l')) • CappedSystem.fold X B ha v (J.erase i) (a i) l' τ hs' e₂
          (CappedSystem.ins X B hi hlev (ha i) e₁ (v i)
              (CappedSystem.slab X A hti hs.start hlev n x)) :=
  LinearMap.congr_fun (CappedSystem.fold_step X B ha v hr hs hi hti hlev hs' e e₁ e₂) x

/-- A signed composite may start at a higher level. -/
theorem fold_start_apply {r : ι → ℕ} (hr : Function.Injective r) {J : Finset ι} {t t' τ : ℝ}
    {l l' : List ι} (hs : X.IsSchedule p a J t l τ) (hs' : X.IsSchedule p a J t' l' τ)
    (ht : t ≤ t') {n m : ℤ} (e : n + (l.map d).sum = m) (e' : n + (l'.map d).sum = m)
    (x : A.space (X.link hs.start) n) :
    (negOnePow k (koszulExp d r l)) • CappedSystem.fold X B ha v J t l τ hs e x =
      (negOnePow k (koszulExp d r l')) • CappedSystem.fold X B ha v J t' l' τ hs' e'
        (CappedSystem.slab X A ht hs.start hs'.start n x) := by
  have h := LinearMap.congr_fun (CappedSystem.fold_independent X B ha v ha v hr J hs (hs'.of_le ht
      hs.start)
    (fun i _ => by rw [(CappedSystem.sectMove_self X)]; rfl) e e') x
  rw [CappedSystem.fold_slab X B ha v ht hs.start hs' (hs'.of_le ht hs.start) e'] at h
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
        (CappedSystem.ins X B hiJ h hi e
          (A.relabel (X.sect_regular' i q hi) hK (X.isLevelLink_sectLink hi) w y)
          (A.relabel h.isRegular hL (X.isLevelLink_link h) u x)) =
      B.levelMul hs (h.erase hiJ hi).isRegular hLK hM e x y := by
  rw [← B.levelMul_radius (X.isUnion' J i hiJ) ⟨h.mem, hi⟩ h.isRegular (X.sect_regular' i q hi)
    hL (X.isLevelLink_link h) hK (X.isLevelLink_sectLink hi) hs (X.isBallSplit hiJ h hi)
    (h.erase hiJ hi).isRegular hLK (X.isLevelLink_insert hiJ h hi) hM e x y]
  exact B.relabel_levelMul (X.isBallSplit hiJ h hi) (h.erase hiJ hi).isRegular
    (X.isLevelLink_insert hiJ h hi) (X.isLevelLink_link (h.erase hiJ hi)) hM e _ _

end CappedSystem

end KhovanovStudies.RingMachine

end
