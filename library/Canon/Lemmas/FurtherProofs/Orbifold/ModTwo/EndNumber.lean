/-
The number of solutions which lose a trajectory at an end, without signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinAt
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OldInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OtherInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CylinderJumps
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SingleNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitLimits
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Trajectories

/-!
# Pairs of a solution and a trajectory modulo two

Solutions of dimension one which lose a trajectory at an end of the four-orbifold are glued from a
solution of dimension zero and a trajectory.  The far part of the end is a long neck between the
four-orbifold and a cylinder, so the sum formula for long necks gives the number of these solutions
modulo two.  If the numbers of solutions of dimension zero are divisible by `m`, it also gives this
number modulo `2 * m`.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lossResidue`: the number of the pairs modulo
  `2 * m`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lossParity`: the number of the pairs modulo two.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasLoss_lossResidue_of_hasInnerLimits`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasLoss_lossParity`: **lost trajectories**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (joinAt_eq_update)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {k : κ}

open Classical in
variable (ε) in
/-- The number modulo `2 * m` of pairs of a solution and a trajectory which is lost at the end `k`.
There are `f x` solutions with the limits `x`, a multiple of `m`.  Modulo two, there are `n k s t`
trajectories from `s` to `t`. -/
def lossResidue (m : ℕ) (n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ZMod 2)
    (f : (∀ k, (N k).CriticalClass) → ℤ) (x : ∀ k, (N k).CriticalClass) (k : κ) : ZMod (2 * m) :=
  ∑ᶠ s, ((if 0 < ε k then n k s (x k) else n k (x k) s).val : ZMod (2 * m)) * f (update x k s)

open Classical in
variable (ε) in
/-- The number of pairs of a solution and a trajectory which is lost at the end `k`, modulo two.
There are `m x` solutions with the limits `x`, and `n k s t` trajectories from `s` to `t`. -/
def lossParity (n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ZMod 2)
    (m : (∀ k, (N k).CriticalClass) → ZMod 2) (x : ∀ k, (N k).CriticalClass) (k : κ) : ZMod 2 :=
  ∑ᶠ s, (if 0 < ε k then n k s (x k) else n k (x k) s) * m (update x k s)

/-- Products with numbers which are divisible by `m`. -/
private theorem cast_finsum {X : Type*} [Finite X] {a b : X → ℤ} {n : X → ZMod 2} {m : ℕ}
    (ha : ∀ s, (a s : ZMod 2) = n s) (hb : ∀ s, (m : ℤ) ∣ b s) :
    ((∑ᶠ s, a s * b s : ℤ) : ZMod (2 * m)) = ∑ᶠ s, ((n s).val : ZMod (2 * m)) * b s := by
  have := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (2 : ℤ) ∣ a s - (n s).val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by
    rw [Int.cast_sub, ha, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
  have h2 : ((2 * m : ℕ) : ℤ) ∣ a s * b s - (n s).val * b s := by
    rw [← sub_mul]
    exact_mod_cast mul_dvd_mul h1 (hb s)
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h2
  rw [Int.cast_sub, sub_eq_zero] at h3
  rw [h3, Int.cast_mul, Int.cast_natCast]

/-- The numbers of solutions in other coordinates. -/
private theorem number_change [T2Space M] {Λ' Φ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')
    {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) {S S' : Set (M → FormSpace)}
    (hS : S' = S) {U : Set Λ} {U' : Set Λ'} (hU : U' = e ⁻¹' U) :
    ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number {z | z.2 ∈ S' ∧ z.1 ∈ U'} 1 =
      (P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ U} 1 := by
  subst hS hU
  have h1 : ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number
      {z | z.2 ∈ S' ∧ e z.1 ∈ U} 1 = 1 * (P.problem C).number {z | z.2 ∈ S' ∧ z.1 ∈ U} 1 := by
    refine Problem.number_change (P := P.problem C) e f (K := {z | z.2 ∈ S' ∧ z.1 ∈ U})
      (fun z hz w hw h h' hr => ⟨?_, rfl⟩) fun _ _ _ _ _ => rfl
    obtain ⟨l, A⟩ := z
    obtain ⟨l', B⟩ := w
    obtain rfl : l = l' := h
    exact hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem hC) hz.1.isField hw.1.isField h'
  exact h1.trans (one_mul _)

/-- The number of trajectories, for ends which begin at other times. -/
private theorem number_trajectories {N₀ : SliceDatum J}
    {W₁ : N₀.bundle.cylinder.Cobordism (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀}
    (h : N₀.cylinder.IsShift W₁) {s t : N₀.CriticalClass}
    {Q : Problem N₀.bundle.cylinder.theory Unit Φ} :
    Q.number {z | z.2 ∈ W₁.withLimits (Sum.rec (fun _ => s) fun _ => t) ∧ z.1 ∈ univ} 1 =
      Q.number {z | z.2 ∈ N₀.cylinder.withLimits (SliceDatum.limits s t)} 1 := by
  have h1 : SliceDatum.limits s t = Sum.rec (fun _ => s) fun _ => t := by
    funext i
    rcases i with i | i <;> rfl
  rw [h1, h.withLimits_eq]
  simp only [mem_univ, and_true]

/-- The number of trajectories, the two ends in the other order. -/
private theorem number_trajectories_swap {N₀ : SliceDatum J}
    {W₁ : N₀.bundle.cylinder.Cobordism (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀}
    (h : N₀.cylinder.IsShift W₁) {s t : N₀.CriticalClass}
    {Q : Problem N₀.bundle.cylinder.theory Unit Φ} :
    Q.number {z | z.2 ∈ W₁.swap.withLimits (Sum.rec (fun _ => s) fun _ => t) ∧ z.1 ∈ univ} 1 =
      Q.number {z | z.2 ∈ N₀.cylinder.withLimits (SliceDatum.limits t s)} 1 := by
  rw [withLimits_swap]
  exact number_trajectories h

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {C : Λ → (M → FormSpace) → Φ} {U : Set Λ}
  [T2Space M] [SigmaCompactSpace M] [Finite κ]

variable (hP : P.IsCylindricalAfter W 0) (hU : P.IsRegularOver W C U 0) (hN : ∀ k, (N k).IsMorse)
  {ν : ℕ} (hL : P.HasInnerLimits W (closure U) ν)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν)
  (S : SliceTerm (N k).bundle) {ρ R : ℝ} (hR : ρ < R) (a : ℝ)
  {n : (N k).CriticalClass → (N k).CriticalClass → ZMod 2} (x : ∀ k, (N k).CriticalClass)
include hP hU hN hL hW hΦ hR

open Classical in
/-- The solutions at which the clock of an outgoing end shows the time `a`, for windows far out. -/
private theorem eventually_outgoing (hk : ε k = 1) (hn : ∀ s t, SliceDatum.HasNumberModTwo s t
      (fun A => (N k).cylinder.clock (k := .inr 0) S ρ R A - a) (n s t)) {m : ℕ}
    (hm : ∀ y, (m : ℤ) ∣ (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1) :
    ∀ᶠ R' in atTop, ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0 ∧
      (((P.problem C).level (fun _ A => W.clock S ρ R' A) a).number
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 1 : ZMod (2 * m)) =
          ∑ᶠ s, ((n s (x k)).val : ZMod (2 * m)) *
            (P.problem C).number {z | z.2 ∈ W.withLimits (update x k s) ∧ z.1 ∈ U} 1 := by
  have := (hN k).finite
  obtain ⟨r₀, h₀, hr₀⟩ := hU.isCondition.exists_forall_eq W k
  choose W₁ hW₁ using fun r : Ioi r₀ =>
    (W.joinsEnds_endNeck k (h₀.trans_lt r.2) hk).exists_hasOuterEnds
  have hs := isStretching_endNeck hP hU.isCondition S hR a h₀ hr₀ hk hW₁
  have hsh (r) := isShift_of_hasOuterEnds _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder 4
  have hQ'' : ((N k).family Unit).IsRegularOver ((N k).laterCylinder 4)
      (fun _ A => (N k).cylinder.clock (k := .inr 0) S ρ R A - a) univ 0 :=
    (hN k).isRegularOver ((N k).isCylindrical_laterCylinder 4) (fun x => ⟨x (.inl 0), x (.inr 0), by
      rw [hcyl.withLimits_eq]
      refine congrArg _ (funext fun i => ?_)
      rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> rfl⟩) hs.isCondition_right
      fun s t => (hn s t).1
  have hcW := hcyl.exists_time_pos (N k).exists_time_pos
  have hsum := hs.eventually_number_one_eq_single (hN k) (fun j => hN j) (fun _ => hN k)
    (hL.split k hk) (hQ''.isRegularOn.hasInnerLimits (Sum.rec (fun _ => hN k) fun _ => hN k)
      (N k).hasIndexStep.prod hcW) hW (fun U hU => hcW U (isClopenOnStrata hU))
    (fun a b => canBeJoined_laterCylinder 4 a b _) hΦ (by rw [finrank_self]; norm_num)
    (hU.of_withLimits (hU.isCylindrical.split hk) fun x => ⟨_, W.withLimits_split hk x⟩) hQ''
    (fun j => x j) (fun _ => x k)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop (R + (2 * i₀ + 4))] with R' hR'
  obtain ⟨i, hi, rfl⟩ : ∃ i : Ioi r₀, i₀ ≤ i ∧ R + (2 * (i : ℝ) + 4) = R' := by
    have h1 : (i₀ : ℝ) ≤ (R' - R - 4) / 2 := by linarith
    exact ⟨⟨_, i₀.2.trans_le h1⟩, h1, by ring⟩
  obtain ⟨h1, h2⟩ := hi₀ i hi
  have h3 := ((hsh i).withLimits_eq (Sum.rec (fun j => x j) fun _ => x k)).trans
    ((withLimits_swap _ _).trans (W.withLimits_split_self hk x))
  constructor
  · exact Problem.IsRegularTo.of_change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))
      (h1.mono fun z hz => ⟨h3.symm.subset hz.1, subset_closure hz.2, subset_closure (mem_univ _)⟩)
  · refine (congrArg Int.cast (((number_change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))
      (C := fun l A => (C l A, W.clock S ρ (R + (2 * i + 4)) A - a)) (hU.isCondition.prodMk
        ((W.isCondition_clock S (by linarith [h₀.trans_lt i.2]) Λ).comp (f := fun y => y.2 - a)
          (by fun_prop))) h3 (U := U) (U' := U ×ˢ univ) (by ext; simp)).symm.trans h2).trans
            (finsum_congr fun s => (mul_comm _ _).trans (congrArg₂ (· * ·)
              (number_trajectories hcyl) ?_)))).trans
                (cast_finsum (fun s => (hn s (x k)).2) fun s => hm (update x k s))
    rw [W.withLimits_split hk]
    exact congrArg (fun y => (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1)
      (joinAt_eq_update (X := fun j => (N j).CriticalClass) s x)

open Classical in
/-- The solutions at which the clock of an incoming end shows the time `a`, for windows far out. -/
private theorem eventually_incoming (hk : ε k = -1) (hn : ∀ s t, SliceDatum.HasNumberModTwo s t
      (fun A => (N k).cylinder.clock (k := .inl 0) S ρ R A - a) (n s t)) {m : ℕ}
    (hm : ∀ y, (m : ℤ) ∣ (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1) :
    ∀ᶠ R' in atTop, ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0 ∧
      (((P.problem C).level (fun _ A => W.clock S ρ R' A) a).number
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 1 : ZMod (2 * m)) =
          ∑ᶠ s, ((n (x k) s).val : ZMod (2 * m)) *
            (P.problem C).number {z | z.2 ∈ W.withLimits (update x k s) ∧ z.1 ∈ U} 1 := by
  have := (hN k).finite
  obtain ⟨r₀, h₀, hr₀⟩ := hU.isCondition.exists_forall_eq W k
  choose W₁ hW₁ using fun r : Ioi r₀ =>
    (W.joinsEnds_swap_endNeck k (h₀.trans_lt r.2) hk).exists_hasOuterEnds
  have hs := isStretching_swap_endNeck hP hU.isCondition S hR a h₀ hr₀ hk hW₁
  have hsh (r) := isShift_of_hasOuterEnds_swap _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder (-4)
  have hQ'' : ((N k).family Unit).IsRegularOver ((N k).laterCylinder (-4)).swap
      (fun _ A => (N k).cylinder.clock (k := .inl 0) S ρ R A - a) univ 0 :=
    (hN k).isRegularOver ((N k).isCylindrical_laterCylinder (-4)).swap (fun x => ⟨x (.inr 0),
      x (.inl 0), by
        rw [withLimits_swap, hcyl.withLimits_eq]
        refine congrArg _ (funext fun i => ?_)
        rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> rfl⟩) hs.isCondition_left
      fun s t => (hn s t).1
  have hcW := hcyl.exists_time_pos (N k).exists_time_pos
  have hsum := hs.eventually_number_one_eq_single (hN k) (fun _ => hN k) (fun j => hN j)
    (hQ''.isRegularOn.hasInnerLimits (Sum.rec (fun _ => hN k) fun _ => hN k)
      (N k).hasIndexStep.prod hcW)
    (hL.split k hk) (fun U hU => hcW U (isClopenOnStrata hU)) hW
    (fun a b => canBeJoined_swap_laterCylinder (-4) b a _) (by rw [finrank_self]; norm_num) hΦ hQ''
    (hU.of_withLimits (hU.isCylindrical.split hk) fun x => ⟨_, W.withLimits_split hk x⟩)
    (fun _ => x k) (fun j => x j)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop (R + (2 * i₀ + 4))] with R' hR'
  obtain ⟨i, hi, rfl⟩ : ∃ i : Ioi r₀, i₀ ≤ i ∧ R + (2 * (i : ℝ) + 4) = R' := by
    have h1 : (i₀ : ℝ) ≤ (R' - R - 4) / 2 := by linarith
    exact ⟨⟨_, i₀.2.trans_le h1⟩, h1, by ring⟩
  obtain ⟨h1, h2⟩ := hi₀ i hi
  have h3 := ((hsh i).withLimits_eq (Sum.rec (fun _ => x k) fun j => x j)).trans
    (W.withLimits_split_self hk x)
  constructor
  · exact Problem.IsRegularTo.of_change (.uniqueProd ℝ Λ Unit) (.prodComm ℝ Φ ℝ)
      (h1.mono fun z hz => ⟨h3.symm.subset hz.1, subset_closure (mem_univ _), subset_closure hz.2⟩)
  · refine (congrArg Int.cast (((number_change (.uniqueProd ℝ Λ Unit) (.prodComm ℝ Φ ℝ)
      (C := fun l A => (C l A, W.clock S ρ (R + (2 * i + 4)) A - a)) (hU.isCondition.prodMk
        ((W.isCondition_clock S (by linarith [h₀.trans_lt i.2]) Λ).comp (f := fun y => y.2 - a)
          (by fun_prop))) h3 (U := U) (U' := univ ×ˢ U) (by ext; simp)).symm.trans h2).trans
            (finsum_congr fun s => congrArg₂ (· * ·) (number_trajectories_swap hcyl) ?_))).trans
              (cast_finsum (fun s => (hn (x k) s).2) fun s => hm (update x k s))
    rw [W.withLimits_split hk]
    exact congrArg (fun y => (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1)
      (joinAt_eq_update (X := fun j => (N j).CriticalClass) s x)

omit hP hR in
/-- **Lost trajectories** are pairs of a solution and a trajectory, if solutions have limits without
bubbles.  This gives their number modulo `2 * m` if the numbers of solutions are divisible by
`m`. -/
theorem hasLoss_lossResidue_of_hasInnerLimits
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ZMod 2}
    (hn : SliceDatum.IsCountModTwo (n k)) (hn₀ : ∀ s, n k s s = 0) {m : ℕ}
    (hm : ∀ y, (m : ℤ) ∣ (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1) :
    W.HasLoss x (P.problem C) U 1 k (lossResidue ε m n (fun y =>
      (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} 1) x k) := by
  classical
  obtain ⟨r, hP, hr⟩ := (hU.isCylindrical.eventually.and (eventually_ge_atTop 0)).exists
  have h1 := W.isShift_late hr
  have hP' := hP.late hr
  have hU' := hU.of_withLimits hP'.isCylindrical fun x => ⟨x, h1.withLimits_eq x⟩
  have hm' y : (m : ℤ) ∣ (P.problem C).number {z | z.2 ∈ (W.late hr).withLimits y ∧ z.1 ∈ U} 1 := by
    rw [h1.withLimits_eq]
    exact hm y
  have hW' (V : Set M) (hV : IsClopen V) (hne : V.Nonempty) : ∃ y ∈ V, 0 < (W.late hr).time y :=
    (W.isEndSystem.exists_lt_of_isClopenOnStrata (isClopenOnStrata hV) (hW V hV hne) r).imp
      fun y hy => ⟨hy.1, sub_pos.2 hy.2⟩
  have h0 {s t u : (N k).CriticalClass} (h : u = s ∨ u = t) :
      (({u}ᶜ : Set (N k).CriticalClass).indicator 1 s - ({u}ᶜ : Set _).indicator 1 t) * n k s t =
        n k s t := by
    rcases eq_or_ne s t with rfl | hs
    · rw [hn₀, mul_zero]
    · rcases h with rfl | rfl
      · rw [indicator_of_notMem (s := {u}ᶜ) (not_not.2 rfl), indicator_of_mem (s := {u}ᶜ) hs.symm,
          Pi.one_apply, CharTwo.sub_eq_add, zero_add, one_mul]
      · rw [indicator_of_mem (s := {u}ᶜ) hs, indicator_of_notMem (s := {u}ᶜ) (not_not.2 rfl),
          Pi.one_apply, sub_zero, one_mul]
  intro S hS
  have h2 : ∀ᶠ ρ : ℝ in atTop, ∀ᶠ R' : ℝ in atTop,
      ((P.problem C).level (fun _ A => (W.late hr).clock S ρ R' A) ρ).IsRegularTo
        {z | z.2 ∈ (W.late hr).withLimits x ∧ z.1 ∈ U} 0 ∧
      (((P.problem C).level (fun _ A => (W.late hr).clock S ρ R' A) ρ).number
        {z | z.2 ∈ (W.late hr).withLimits x ∧ z.1 ∈ U} 1 : ZMod (2 * m)) =
          lossResidue ε m n (fun y => (P.problem C).number
            {z | z.2 ∈ (W.late hr).withLimits y ∧ z.1 ∈ U} 1) x k := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
    · filter_upwards [hn.outgoing hS.isIndicator] with ρ h2
      refine (eventually_outgoing hP' hU' hN (hL.late hr) hW' hΦ S (lt_add_one ρ) ρ x hk
        (h2 ρ ⟨by linarith, by linarith⟩ _ (lt_add_one ρ)) hm').mono
          fun R' h3 => ⟨h3.1, h3.2.trans (finsum_congr fun s => ?_)⟩
      rw [if_pos (hk ▸ one_pos), h0 (.inr rfl)]
    · filter_upwards [hn.incoming hS.isIndicator] with ρ h2
      refine (eventually_incoming hP' hU' hN (hL.late hr) hW' hΦ S (lt_add_one ρ) ρ x hk
        (h2 ρ ⟨by linarith, by linarith⟩ _ (lt_add_one ρ)) hm').mono
          fun R' h3 => ⟨h3.1, h3.2.trans (finsum_congr fun s => ?_)⟩
      rw [if_neg (by norm_num [hk]), h0 (.inl rfl)]
  filter_upwards [h2] with ρ h3
  filter_upwards [(tendsto_atTop_add_const_right atTop (-r) tendsto_id).eventually h3] with R' h4
  simp only [clock_late, id, neg_add_cancel_right, h1.withLimits_eq] at h4
  exact h4

omit hP hL hW hΦ hR in
/-- **Lost trajectories** modulo two, if all strata reach the ends. -/
theorem hasLoss_lossParity (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hΦ : finrank ℝ Φ < ν) (x : ∀ k, (N k).CriticalClass)
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ZMod 2}
    (hn : SliceDatum.IsCountModTwo (n k)) (hn₀ : ∀ s, n k s s = 0) :
    W.HasLoss x (P.problem C) U 1 k (lossParity ε n (fun y =>
      (P.problem C).parity {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U}) x k) := by
  have h1 := hasLoss_lossResidue_of_hasInnerLimits hU hN (hU.isRegularOn.hasInnerLimits hN hM hW)
    (fun U hU => hW U (isClopenOnStrata hU)) hΦ x hn hn₀ (m := 1) fun _ => one_dvd _
  have h2 (f : (∀ k, (N k).CriticalClass) → ℤ) :
      lossResidue ε 1 n f x k = lossParity ε n (fun y => (f y : ZMod 2)) x k :=
    finsum_congr fun s => congrArg (· * _) (ZMod.natCast_zmod_val _)
  exact h2 _ ▸ h1

end FurtherProofs.Orbifold.QuaternionBundle.Ends
