/-
The number of solutions which lose a trajectory at an end, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Losses
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OtherInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CylinderJumps
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SingleNeck

/-!
# Pairs of a solution and a trajectory over orbifolds

Solutions of dimension one which lose a trajectory at an end of the four-orbifold are glued from a
solution of dimension zero and a trajectory.  The far part of the end is a long neck between the
four-orbifold and a cylinder, so the sum formula for long necks gives the number of these solutions.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lossSign`: the sign of the pairs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.hasLoss`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm basisSign basisSign_prodComm basisSign_prodUnique
  basisSign_refl basisSign_uniqueProd gluedSign joinAt joinAt_eq_self joinAt_eq_update productSign
  productSign_mul_self)
open FurtherProofs.Orbifold.SliceDatum (limits)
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

/-- Gauge transformations keep the signs for a part of the orientations. -/
private theorem isInvariant_mono [T2Space M] {S S' : Set (M → FormSpace)}
    {o : P.Signs S} (ho : o.IsInvariant)
    {h : {z : Λ × (M → FormSpace) | z.2 ∈ S'} ⊆ {z | z.2 ∈ S}} :
    Family.Signs.IsInvariant (P := P) (S := S') (Problem.Signs.mono o h) :=
  fun g z z' hz hz' => ho g ⟨z.1, h z.2⟩ ⟨z'.1, h z'.2⟩ hz hz'

/-- A term of the sum over the limits on a neck. -/
private theorem term_eq {p : ℕ} {β β₀ : ZMod 2} {c m m' n n' : ℤ} (hm : m' = m) (hn : n' = n)
    (h : m ≠ 0 → β = p) (h' : n ≠ 0 → β₀ = 1) :
    (-1) ^ (β₀ * β).val * c * (m' * n') = (-1) ^ p * (c * n * m) := by
  subst hm hn
  by_cases h1 : m' = 0
  · simp [h1]
  by_cases h2 : n' = 0
  · simp [h2]
  rw [h h1, h' h2, one_mul, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  ring

/-- A term of the sum, the factors in the other order. -/
private theorem term_eq_swap {p : ℕ} {β β₀ : ZMod 2} {c m m' n n' : ℤ} (hm : m' = m) (hn : n' = n)
    (h : m ≠ 0 → β = p) (h' : n ≠ 0 → β₀ = 1) :
    (-1) ^ (β * β₀).val * c * (n' * m') = (-1) ^ p * (c * n * m) := by
  rw [mul_comm β, mul_comm n']
  exact term_eq hm hn h h'

/-- Trajectories which leave all limits but `t` end at `t`. -/
private theorem indicator_sub_mul {X : Type*} {s t : X} {n : ℤ} (h : s = t → n = 0) :
    (({t}ᶜ : Set X).indicator 1 s - ({t}ᶜ : Set X).indicator 1 t) * n = n := by
  rcases eq_or_ne s t with hs | hs
  · rw [h hs, mul_zero]
  · rw [indicator_of_mem (s := {t}ᶜ) hs, indicator_of_notMem (s := {t}ᶜ) (not_not.2 rfl),
      Pi.one_apply, sub_zero, one_mul]

/-- An equation with signs, solved for the number of solutions. -/
private theorem eq_mul_finsum {X : Type*} [Finite X] {p q e w c : ℤ} {f g : X → ℤ}
    (h : p * w = q * ∑ᶠ s, e * f s) (hp : p * p = 1) (hc : p * q * e = c) (hg : ∀ s, f s = g s) :
    w = c * ∑ᶠ s, g s := by
  have := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum] at h
  rw [← funext hg, finsum_eq_sum_of_fintype]
  linear_combination p * h - w * hp + (∑ s, f s) * hc

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {C : Λ → (M → FormSpace) → Φ} {U : Set Λ}

/-- The number of solutions for a part of the orientations. -/
private theorem number_mono {S S' : Set (M → FormSpace)} (hS : S' = S) {o : P.Signs S}
    {h : {z : Λ × (M → FormSpace) | z.2 ∈ S'} ⊆ {z | z.2 ∈ S}} {Q : Problem F.theory Λ Φ} :
    Q.number {z | z.2 ∈ S' ∧ z.1 ∈ U} (Problem.Signs.mono o h).sgn =
      Q.number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn := by
  subst hS
  rfl

variable {σ : ℝ} {o : ∀ x, P.Signs (W.withLimits x)}

/-- The number of lost trajectories, for ends which begin later. -/
private theorem HasLoss.of_late [Finite κ] {R : ℝ} {hR : 0 ≤ R} {x : ∀ k, (N k).CriticalClass}
    {b : ℤ} {Q : Problem F.theory Λ Φ} (h : (W.late hR).HasLoss x Q U
      (((W.isShift_late hR).signs o) x).sgn k b) : W.HasLoss x Q U (o x).sgn k b := by
  intro S hS
  filter_upwards [h S hS] with ρ h1
  filter_upwards [(tendsto_atTop_add_const_right atTop (-R) tendsto_id).eventually h1] with R' h2
  have h3 : (fun (_ : Λ) A => (W.late hR).clock S ρ (R' + -R) A) = fun _ => W.clock S ρ R' := by
    simp only [clock_late, neg_add_cancel_right]
  have h4 := (W.isShift_late hR).withLimits_eq x
  dsimp only [id] at h2
  rw [h3] at h2
  refine ⟨h2.1.mono fun z hz => ⟨h4.symm.subset hz.1, hz.2⟩, ?_⟩
  rw [← h2.2]
  exact (number_mono h4).symm

/-- The number of solutions, the end `k` first. -/
private theorem number_splitSigns (hσ : ε k = σ) {x : ∀ i, (Sum.elim
    (fun _ : Fin 1 => N k) (fun j : {j // j ≠ k} => N j) i).CriticalClass}
    {y : ∀ k, (N k).CriticalClass} (h : joinAt k (x (.inl 0)) (fun j => x (.inr j)) = y)
    {Q : Problem F.theory Λ Φ} :
    Q.number {z | z.2 ∈ (W.split k hσ).withLimits x ∧ z.1 ∈ U} (W.splitSigns hσ o x).sgn =
      Q.number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} (o y).sgn := by
  subst h
  exact number_mono (W.withLimits_split hσ x)

/-- The number of trajectories, for ends which begin at other times. -/
private theorem number_signs {N₀ : SliceDatum J} {W₁ : N₀.bundle.cylinder.Cobordism
    (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀} (h : N₀.cylinder.IsShift W₁) {o₀ : N₀.Signs}
    {s t : N₀.CriticalClass} {Q : Problem N₀.bundle.cylinder.theory Unit Φ} :
    Q.number {z | z.2 ∈ W₁.withLimits (Sum.rec (fun _ => s) fun _ => t) ∧ z.1 ∈ univ}
      (h.signs o₀ (Sum.rec (fun _ => s) fun _ => t)).sgn =
        Q.number {z | z.2 ∈ N₀.cylinder.withLimits (limits s t)} (o₀ (limits s t)).sgn := by
  have h1 : (limits s t) = Sum.rec (fun _ => s) fun _ => t := by
    funext i
    rcases i with i | i <;> rfl
  rw [h1]
  refine (number_mono (h.withLimits_eq _)).trans ?_
  simp only [mem_univ, and_true]

/-- The number of trajectories, the two ends in the other order. -/
private theorem number_swapSigns {N₀ : SliceDatum J}
    {W₁ : N₀.bundle.cylinder.Cobordism (fun _ : Fin 1 => N₀) fun _ : Fin 1 => N₀}
    (h : N₀.cylinder.IsShift W₁) {o₀ : N₀.Signs} {s t : N₀.CriticalClass}
    {Q : Problem N₀.bundle.cylinder.theory Unit Φ} :
    Q.number {z | z.2 ∈ W₁.swap.withLimits (Sum.rec (fun _ => s) fun _ => t) ∧ z.1 ∈ univ}
      (swapSigns (h.signs o₀) (Sum.rec (fun _ => s) fun _ => t)).sgn =
        Q.number {z | z.2 ∈ N₀.cylinder.withLimits (limits t s)} (o₀ (limits t s)).sgn :=
  (number_mono (withLimits_swap _ _)).trans (number_signs h)

variable [T2Space M] [Finite κ] {Λ' Φ' : Type*} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Φ'] (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ') {hσ : ε k = σ}

/-- The number of solutions at the outer ends of the neck at an outgoing end. -/
private theorem number_outerSigns (ho : ∀ x, (o x).IsInvariant) (hC : F.theory.IsCondition C)
    {W₁ : F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => σ)} (h : (W.split k hσ).swap.IsShift W₁)
    (x : ∀ k, (N k).CriticalClass) {V : Set Λ'} (hV : V = e ⁻¹' U) :
    ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number
      {z | z.2 ∈ W₁.withLimits (Sum.rec (fun j => x j) fun _ => x k) ∧ z.1 ∈ V}
        (outerSigns e h o (Sum.rec (fun j => x j) fun _ => x k)).sgn = basisSign e * basisSign f *
          (P.problem C).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn := by
  subst hV
  rw [← number_splitSigns (o := o) hσ (x := Sum.rec (fun _ => x k) fun j => x j)
    (joinAt_eq_self x)]
  refine Eq.trans ?_ (Family.Signs.IsInvariant.number_change e f (o := W.splitSigns hσ o
    (Sum.rec (fun _ => x k) fun j => x j)) (isInvariant_mono (ho _)) hC U)
  exact number_mono (U := e ⁻¹' U) ((h.withLimits_eq _).trans (withLimits_swap _ _))

/-- The number of solutions at the outer ends of the neck at an incoming end. -/
private theorem number_outerSignsSwap (ho : ∀ x, (o x).IsInvariant) (hC : F.theory.IsCondition C)
    {W₁ : F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => σ) fun j => ε j)} (h : (W.split k hσ).IsShift W₁)
    (x : ∀ k, (N k).CriticalClass) {V : Set Λ'} (hV : V = e ⁻¹' U) :
    ((P.comp e.contDiff).problem fun l A => f (C (e l) A)).number
      {z | z.2 ∈ W₁.withLimits (Sum.rec (fun _ => x k) fun j => x j) ∧ z.1 ∈ V}
        (outerSignsSwap e h o (Sum.rec (fun _ => x k) fun j => x j)).sgn =
          basisSign e * basisSign f *
            (P.problem C).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn := by
  subst hV
  rw [← number_splitSigns (o := o) hσ (x := Sum.rec (fun _ => x k) fun j => x j)
    (joinAt_eq_self x)]
  refine Eq.trans ?_ (Family.Signs.IsInvariant.number_change e f (o := W.splitSigns hσ o
    (Sum.rec (fun _ => x k) fun j => x j)) (isInvariant_mono (ho _)) hC U)
  exact number_mono (U := e ⁻¹' U) (h.withLimits_eq _)

variable [SigmaCompactSpace M] {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} (hP : P.IsCylindricalAfter W 0)
  (hU : P.IsRegularOver W C U 0) (ho : W.IsCoherent r d o₀ P o) (hN : ∀ k, (N k).IsMorse)
  {ν : ℕ} (hL : P.HasInnerLimits W (closure U) ν)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν)
  (ho₀ : ∀ x, (o₀ k x).IsInvariant)

section Ends

variable (S : SliceTerm (N k).bundle) {ρ R : ℝ} (hR : ρ < R) (a : ℝ)
  {n : (N k).CriticalClass → (N k).CriticalClass → ℤ} (x : ∀ k, (N k).CriticalClass)
include hP hU ho hN hL hW hΦ ho₀ hR

open Classical in
/-- The solutions at which the clock of an outgoing end shows the time `a`, for windows far out. -/
private theorem eventually_outgoing (hk : ε k = 1) (hn : ∀ s t, SliceDatum.HasNumber (o₀ k) s t
      (fun A => (N k).cylinder.clock (k := .inr 0) S ρ R A - a) (n s t)) :
    ∀ᶠ R' in atTop, ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0 ∧
      ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).number
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn =
          productSign Φ ℝ * (-1) ^ finrank ℝ Φ * ∑ᶠ s, W.changeSign r d x k s * n s (x k) *
            (P.problem C).number {z | z.2 ∈ W.withLimits (update x k s) ∧ z.1 ∈ U}
              (o (update x k s)).sgn := by
  obtain ⟨r₀, h₀, hr₀⟩ := hU.isCondition.exists_forall_eq W k
  choose W₁ hW₁ using fun r : Ioi r₀ =>
    (W.joinsEnds_endNeck k (h₀.trans_lt r.2) hk).exists_hasOuterEnds
  have hs := isStretching_endNeck hP hU.isCondition S hR a h₀ hr₀ hk hW₁
  have hsh (r) := isShift_of_hasOuterEnds _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder 4
  obtain ⟨b, hb⟩ := W.exists_hasParity (fun k => (hN k).isRegular) hU.isCylindrical.isAdapted
    hU.isCylindrical.isStraight
  obtain ⟨b₀, hb₀⟩ := (N k).cylinder.exists_hasParity (Sum.rec (fun _ => (hN k).isRegular)
    fun _ => (hN k).isRegular) ((N k).isAdapted_family Unit) fun _ _ => .one
  have hQ'' : ((N k).family Unit).IsRegularOver ((N k).laterCylinder 4)
      (fun _ A => (N k).cylinder.clock (k := .inr 0) S ρ R A - a) univ 0 :=
    (hN k).isRegularOver ((N k).isCylindrical_laterCylinder 4) (fun x => ⟨x (.inl 0), x (.inr 0), by
      rw [hcyl.withLimits_eq]
      refine congrArg _ (funext fun i => ?_)
      rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> rfl⟩) hs.isCondition_right
      fun s t => (hn s t).1
  have hcW := hcyl.exists_time_pos (N k).exists_time_pos
  have hsum := hs.eventually_number_eq_single (hN k) (fun j => hN j) (fun _ => hN k) (hL.split k hk)
    (hQ''.isRegularOn.hasInnerLimits (Sum.rec (fun _ => hN k) fun _ => hN k)
      (N k).hasIndexStep.prod hcW) hW (fun U hU => hcW U (isClopenOnStrata hU))
    (fun a b => canBeJoined_laterCylinder 4 a b _) hΦ (by rw [finrank_self]; norm_num)
    (hU.of_withLimits (hU.isCylindrical.split hk) fun x => ⟨_, W.withLimits_split hk x⟩) hQ''
    (fun j => x j) (fun _ => x k) (o' := W.splitSigns hk o) (o'' := hcyl.signs (o₀ k))
    (o := fun r => outerSigns (.prodUnique ℝ Λ Unit) (hsh r) o)
    (fun _ => isInvariant_mono (ho.isInvariant _)) (fun _ => isInvariant_mono (ho₀ _))
    (fun _ _ => isInvariant_mono ((isInvariant_mono (ho.isInvariant _)).change _))
    (χ := fun _ s => (-1) ^ (b₀ (limits s (x k)) * b (update x k s)).val * W.changeSign r d x k s)
    fun l₁ l₂ B B' h hx hx' => by
      obtain ⟨V, hV, h1⟩ := ho.isGlued_endNeck hb hb₀ hk h₀ hsh
        (fun r => (hs.isGluedProblem r).left.isIdentification_imaginaryForms)
        (fun r => (hs.isGluedProblem r).right.isIdentification_imaginaryForms) x l₁ B B' h hx hx'
      exact ⟨V, hV, univ, univ_mem, h1⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop (R + (2 * i₀ + 4))] with R' hR'
  obtain ⟨i, hi, rfl⟩ : ∃ i : Ioi r₀, i₀ ≤ i ∧ R + (2 * (i : ℝ) + 4) = R' := by
    have h1 : (i₀ : ℝ) ≤ (R' - R - 4) / 2 := by linarith
    exact ⟨⟨_, i₀.2.trans_le h1⟩, h1, by ring⟩
  obtain ⟨h1, h2⟩ := hi₀ i hi
  constructor
  · refine Problem.IsRegularTo.of_change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))
      (h1.mono fun z hz => ⟨?_, subset_closure hz.2, subset_closure (mem_univ _)⟩)
    exact (((hsh i).withLimits_eq _).trans
      ((withLimits_swap _ _).trans (W.withLimits_split_self hk x))).symm.subset hz.1
  · have h3 := (number_outerSigns (U := U) (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ)) ho.isInvariant
      (C := fun l A => (C l A, W.clock S ρ (R + (2 * i + 4)) A - a)) (hU.isCondition.prodMk
        ((W.isCondition_clock S (by linarith [h₀.trans_lt i.2]) Λ).comp (f := fun y => y.2 - a)
          (by fun_prop))) (hsh i) x (V := U ×ˢ univ) (by ext; simp)).symm.trans h2
    rw [basisSign_prodUnique, basisSign_refl, mul_one] at h3
    have h4 := h3.trans (congrArg (gluedSign Λ Unit Φ ℝ * ·) (finsum_congr fun s => term_eq
      (number_splitSigns hk (joinAt_eq_update (X := fun j => (N j).CriticalClass) s x))
      (number_signs hcyl) (fun h => hb.eq_of_number_ne_zero (fun z hz => hz.1) h) fun h =>
        (hb₀.eq_of_number_ne_zero (fun z hz => hz) h).trans (by
          rw [finrank_zero_of_subsingleton, finrank_self, zero_add, Nat.cast_one])))
    have : Finite (N k).CriticalClass := (hN k).finite
    refine eq_mul_finsum h4 productSign_mul_self ?_ fun s => ?_
    · have h5 : (-1 : ℤ) ^ finrank ℝ Λ * (-1) ^ finrank ℝ Λ = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [gluedSign, finrank_zero_of_subsingleton (M := Unit), finrank_self, zero_add, mul_one,
        pow_add]
      linear_combination productSign Φ ℝ * (-1) ^ finrank ℝ Φ * ((-1) ^ finrank ℝ Λ *
        (-1) ^ finrank ℝ Λ * productSign_mul_self (V := Λ) (W := Unit) + h5)
    · exact congrArg (_ * · * _) (hn s (x k)).2

open Classical in
/-- The solutions at which the clock of an incoming end shows the time `a`, for windows far out. -/
private theorem eventually_incoming (hk : ε k = -1) (hn : ∀ s t, SliceDatum.HasNumber (o₀ k) s t
      (fun A => (N k).cylinder.clock (k := .inl 0) S ρ R A - a) (n s t)) :
    ∀ᶠ R' in atTop, ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 0 ∧
      ((P.problem C).level (fun _ A => W.clock S ρ R' A) a).number
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} (o x).sgn =
          productSign Φ ℝ * (-1) ^ finrank ℝ Λ * ∑ᶠ s, W.changeSign r d x k s * n (x k) s *
            (P.problem C).number {z | z.2 ∈ W.withLimits (update x k s) ∧ z.1 ∈ U}
              (o (update x k s)).sgn := by
  obtain ⟨r₀, h₀, hr₀⟩ := hU.isCondition.exists_forall_eq W k
  choose W₁ hW₁ using fun r : Ioi r₀ =>
    (W.joinsEnds_swap_endNeck k (h₀.trans_lt r.2) hk).exists_hasOuterEnds
  have hs := isStretching_swap_endNeck hP hU.isCondition S hR a h₀ hr₀ hk hW₁
  have hsh (r) := isShift_of_hasOuterEnds_swap _ hk (hW₁ r)
  have hcyl := (N k).isShift_laterCylinder (-4)
  obtain ⟨b, hb⟩ := W.exists_hasParity (fun k => (hN k).isRegular) hU.isCylindrical.isAdapted
    hU.isCylindrical.isStraight
  obtain ⟨b₀, hb₀⟩ := (N k).cylinder.exists_hasParity (Sum.rec (fun _ => (hN k).isRegular)
    fun _ => (hN k).isRegular) ((N k).isAdapted_family Unit) fun _ _ => .one
  have hQ'' : ((N k).family Unit).IsRegularOver ((N k).laterCylinder (-4)).swap
      (fun _ A => (N k).cylinder.clock (k := .inl 0) S ρ R A - a) univ 0 :=
    (hN k).isRegularOver ((N k).isCylindrical_laterCylinder (-4)).swap (fun x => ⟨x (.inr 0),
      x (.inl 0), by
        rw [withLimits_swap, hcyl.withLimits_eq]
        refine congrArg _ (funext fun i => ?_)
        rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0 <;> rfl⟩) hs.isCondition_left
      fun s t => (hn s t).1
  have hcW := hcyl.exists_time_pos (N k).exists_time_pos
  have hsum := hs.eventually_number_eq_single (hN k) (fun _ => hN k) (fun j => hN j)
    (hQ''.isRegularOn.hasInnerLimits (Sum.rec (fun _ => hN k) fun _ => hN k)
      (N k).hasIndexStep.prod hcW)
    (hL.split k hk) (fun U hU => hcW U (isClopenOnStrata hU)) hW
    (fun a b => canBeJoined_swap_laterCylinder (-4) b a _) (by rw [finrank_self]; norm_num) hΦ hQ''
    (hU.of_withLimits (hU.isCylindrical.split hk) fun x => ⟨_, W.withLimits_split hk x⟩)
    (fun _ => x k) (fun j => x j) (o' := swapSigns (hcyl.signs (o₀ k))) (o'' := W.splitSigns hk o)
    (o := fun r => outerSignsSwap (.uniqueProd ℝ Λ Unit) (hsh r) o)
    (fun _ => isInvariant_mono (isInvariant_mono (ho₀ _)))
    (fun _ => isInvariant_mono (ho.isInvariant _))
    (fun _ _ => isInvariant_mono ((isInvariant_mono (ho.isInvariant _)).change _))
    (χ := fun _ s => (-1) ^ (b (update x k s) * b₀ (limits (x k) s)).val * W.changeSign r d x k s)
    fun l₁ l₂ B B' h hx hx' => by
      obtain ⟨V, hV, h1⟩ := ho.isGlued_swap_endNeck hb hb₀ hk h₀ hsh
        (fun r => (hs.isGluedProblem r).left.isIdentification_imaginaryForms)
        (fun r => (hs.isGluedProblem r).right.isIdentification_imaginaryForms) x l₂ B B' h hx hx'
      exact ⟨univ, univ_mem, V, hV, h1⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsum
  filter_upwards [eventually_ge_atTop (R + (2 * i₀ + 4))] with R' hR'
  obtain ⟨i, hi, rfl⟩ : ∃ i : Ioi r₀, i₀ ≤ i ∧ R + (2 * (i : ℝ) + 4) = R' := by
    have h1 : (i₀ : ℝ) ≤ (R' - R - 4) / 2 := by linarith
    exact ⟨⟨_, i₀.2.trans_le h1⟩, h1, by ring⟩
  obtain ⟨h1, h2⟩ := hi₀ i hi
  constructor
  · refine Problem.IsRegularTo.of_change (.uniqueProd ℝ Λ Unit) (.prodComm ℝ Φ ℝ)
      (h1.mono fun z hz => ⟨?_, subset_closure (mem_univ _), subset_closure hz.2⟩)
    exact (((hsh i).withLimits_eq _).trans (W.withLimits_split_self hk x)).symm.subset hz.1
  · have h3 := (number_outerSignsSwap (U := U) (.uniqueProd ℝ Λ Unit) (.prodComm ℝ Φ ℝ)
      ho.isInvariant (C := fun l A => (C l A, W.clock S ρ (R + (2 * i + 4)) A - a))
        (hU.isCondition.prodMk ((W.isCondition_clock S (by linarith [h₀.trans_lt i.2]) Λ).comp
          (f := fun y => y.2 - a) (by fun_prop))) (hsh i) x (V := univ ×ˢ U)
            (by ext; simp)).symm.trans h2
    rw [basisSign_uniqueProd, basisSign_prodComm] at h3
    have h4 := h3.trans (congrArg (gluedSign Unit Λ ℝ Φ * ·) (finsum_congr fun s => term_eq_swap
      (number_splitSigns hk (joinAt_eq_update (X := fun j => (N j).CriticalClass) s x))
      (number_swapSigns hcyl) (fun h => hb.eq_of_number_ne_zero (fun z hz => hz.1) h) fun h =>
        (hb₀.eq_of_number_ne_zero (fun z hz => hz) h).trans (by
          rw [finrank_zero_of_subsingleton, finrank_self, zero_add, Nat.cast_one])))
    have : Finite (N k).CriticalClass := (hN k).finite
    have h5 : (-1 : ℤ) ^ finrank ℝ Φ * (-1) ^ finrank ℝ Φ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h6 := productSign_mul_self (V := Unit) (W := Λ)
    have h7 := productSign_mul_self (V := ℝ) (W := Φ)
    have h8 := productSign_mul_self (V := Φ) (W := ℝ)
    refine eq_mul_finsum h4 ?_ ?_ fun s => ?_
    · generalize productSign Unit Λ = u, (-1 : ℤ) ^ finrank ℝ Φ = v, productSign ℝ Φ = w,
        productSign Φ ℝ = z at *
      rw [mul_mul_mul_comm, h6, mul_mul_mul_comm, h5, mul_mul_mul_comm, h7, h8, one_mul, one_mul,
        one_mul]
    · rw [gluedSign, finrank_zero_of_subsingleton (M := Unit), zero_mul, pow_zero, mul_one, pow_add]
      generalize productSign Unit Λ = u, (-1 : ℤ) ^ finrank ℝ Φ = v, productSign ℝ Φ = w,
        productSign Φ ℝ = z at *
      linear_combination z * (-1) ^ finrank ℝ Λ * (v * v * (w * w) * h6 + w * w * h5 + h7)
    · exact congrArg (_ * · * _) (hn (x k) s).2

end Ends

variable (Λ Φ) in
/-- The sign of the pairs of a solution and a trajectory at an end with the sign `e`. -/
def lossSign (e : ℝ) : ℤ :=
  productSign Φ ℝ * if 0 < e then (-1) ^ finrank ℝ Φ else (-1) ^ (finrank ℝ Λ + 1)

include ho hU hN hL hW hΦ ho₀ in
/-- **Lost trajectories** are pairs of a solution and a trajectory, if solutions have limits without
bubbles. -/
theorem IsCoherent.hasLoss {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ}
    (hn : SliceDatum.IsCount (o₀ k) (n k)) (hn₀ : ∀ s, n k s s = 0)
    (x : ∀ k, (N k).CriticalClass) : W.HasLoss x (P.problem C) U (o x).sgn k
      (lossSign Λ Φ (ε k) * W.lossNumber r d n (fun y =>
        (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} (o y).sgn) x k) := by
  obtain ⟨R, hP, hR⟩ := (hU.isCylindrical.eventually.and (eventually_ge_atTop 0)).exists
  have h1 := W.isShift_late hR
  have hP' := hP.late hR
  have hU' := hU.of_withLimits hP'.isCylindrical fun x => ⟨x, h1.withLimits_eq x⟩
  have hW' (V : Set M) (hV : IsClopen V) (hne : V.Nonempty) : ∃ y ∈ V, 0 < (W.late hR).time y :=
    (W.isEndSystem.exists_lt_of_isClopenOnStrata (isClopenOnStrata hV) (hW V hV hne) R).imp
      fun y hy => ⟨hy.1, sub_pos.2 hy.2⟩
  refine HasLoss.of_late (hR := hR) fun S hS => ?_
  have h4 (y : ∀ k, (N k).CriticalClass) : (P.problem C).number
      {z | z.2 ∈ (W.late hR).withLimits y ∧ z.1 ∈ U} (h1.signs o y).sgn =
        (P.problem C).number {z | z.2 ∈ W.withLimits y ∧ z.1 ∈ U} (o y).sgn :=
    number_mono (h1.withLimits_eq _)
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · filter_upwards [hn.outgoing hS.isIndicator] with ρ h2
    refine (eventually_outgoing hP' hU' (ho.late hR) hN (hL.late hR) hW' hΦ ho₀ S
      (lt_add_one ρ) ρ x hk (h2 ρ ⟨by linarith, by linarith⟩ _ (lt_add_one ρ))).mono
        fun R' h3 => ⟨h3.1, h3.2.trans ?_⟩
    have h5 : 0 < ε k := hk ▸ one_pos
    rw [lossSign, lossNumber, if_pos h5]
    refine congrArg _ (finsum_congr fun s => ?_)
    rw [if_pos h5, h4, indicator_sub_mul fun h => h ▸ hn₀ s]
    rfl
  · filter_upwards [hn.incoming hS.isIndicator] with ρ h2
    refine (eventually_incoming hP' hU' (ho.late hR) hN (hL.late hR) hW' hΦ ho₀ S
      (lt_add_one ρ) ρ x hk (h2 ρ ⟨by linarith, by linarith⟩ _ (lt_add_one ρ))).mono
        fun R' h3 => ⟨h3.1, h3.2.trans ?_⟩
    have h5 : ¬0 < ε k := by norm_num [hk]
    rw [lossSign, lossNumber, if_neg h5, pow_succ, ← mul_assoc, mul_assoc _ (-1), neg_one_mul,
      ← finsum_neg_distrib]
    refine congrArg _ (finsum_congr fun s => ?_)
    rw [if_neg h5, h4, ← neg_sub, neg_mul, indicator_sub_mul fun h => h ▸ hn₀ s, mul_neg, neg_mul]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends
