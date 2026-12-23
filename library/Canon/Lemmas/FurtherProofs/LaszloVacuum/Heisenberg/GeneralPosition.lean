/-
Points in general position for the multiplicative functions of a closed surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GeneralPoint

/-!
# Points in general position for multiplicative functions

On a closed surface with `g` independent differentials there are `g - 1` points such that no
multiplicative function with given non-trivial phases has at most simple poles there and no others.

## Main definitions

* `LaszloVacuum.listDivisor`: the divisor of finitely many orbits.

## Main results

* `LaszloVacuum.exists_general_points`: points in general position.
-/

open Complex Set Filter Topology Module
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Γ →* Circle} {D : ℂ → ℤ} {f : ℂ → ℂ}
  {l : List ℂ} {x z : ℂ}

/-- The divisor of the orbits of the points in a list. -/
def listDivisor (ι : Γ →* SL(2, ℝ)) (l : List ℂ) (z : ℂ) : ℤ :=
  (l.map fun x => orbitDivisor ι x z).sum

/-- The divisor of no points. -/
@[simp]
theorem listDivisor_nil : listDivisor ι [] z = 0 :=
  rfl

/-- The divisor of one more point. -/
@[simp]
theorem listDivisor_cons : listDivisor ι (x :: l) z = orbitDivisor ι x z + listDivisor ι l z := by
  simp [listDivisor]

/-- The divisor is not negative. -/
theorem listDivisor_nonneg (l : List ℂ) (z : ℂ) : 0 ≤ listDivisor ι l z :=
  List.sum_nonneg fun n hn => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
    exact orbitDivisor_nonneg x z

/-- The divisor vanishes off the orbits. -/
theorem listDivisor_eq_zero (h : ∀ x ∈ l, ¬∃ γ, moebius (ι γ) x = z) : listDivisor ι l z = 0 :=
  List.sum_eq_zero fun n hn => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact orbitDivisor_of_notMem (h x hx)

/-- The divisor of an orbit is invariant. -/
theorem orbitDivisor_moebius (hx : x ∈ upperHalfPlaneSet) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    orbitDivisor ι x (moebius (ι γ) z) = orbitDivisor ι x z := by
  by_cases h : ∃ γ, moebius (ι γ) x = z
  · rw [orbitDivisor_of_mem h, orbitDivisor_of_mem (exists_moebius_trans hx h ⟨γ, rfl⟩)]
  · rw [orbitDivisor_of_notMem h, orbitDivisor_of_notMem fun h' =>
      h (exists_moebius_trans hx h' ⟨γ⁻¹, by rw [map_inv, moebius_inv_moebius _ hz]⟩)]

/-- The divisor of points is invariant. -/
theorem listDivisor_moebius (hl : ∀ x ∈ l, x ∈ upperHalfPlaneSet) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) : listDivisor ι l (moebius (ι γ) z) = listDivisor ι l z :=
  congrArg List.sum (List.map_congr_left fun x hx => orbitDivisor_moebius (hl x hx) γ hz)

/-- **The zeros of a multiplicative function** are not more than its poles. -/
theorem exists_listDivisor_eq (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    ∀ {l : List ℂ} {F : Γ →* Circle} {D : ℂ → ℤ} {f : ℂ → ℂ}, (∀ x ∈ l, x ∈ upperHalfPlaneSet) →
      IsMultiplicative ι F D f → (∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + listDivisor ι l z) →
      ∃ m : List ℂ, m.length ≤ l.length ∧ (∀ x ∈ m, x ∈ upperHalfPlaneSet) ∧
        ∀ z ∈ upperHalfPlaneSet, D z + listDivisor ι l z = listDivisor ι m z := by
  intro l
  induction l with
  | nil =>
    intro F D f _ hf hD
    refine ⟨[], le_rfl, by simp, fun z hz => ?_⟩
    rw [(hf.eq_zero_of_nonneg h fun z hz => by simpa using hD z hz).2 z hz, zero_add]
  | cons q l ih =>
    intro F D f hl hf hD
    by_cases hx : ∃ x ∈ upperHalfPlaneSet, 0 < D x + listDivisor ι (q :: l) x
    · obtain ⟨x, hx, hDx⟩ := hx
      have hq := hl q (by simp)
      obtain ⟨F', f', hf'⟩ := exists_hasMultiplier_sub hfree h hq hx
      have hl' : ∀ x ∈ l, x ∈ upperHalfPlaneSet := fun x hx => hl x (by simp [hx])
      obtain ⟨m, hm, hmU, hDm⟩ := ih hl' (hf.mul hf') fun z hz => by
        have h1 := hD z hz
        by_cases hxz : ∃ γ, moebius (ι γ) x = z
        · obtain ⟨γ, rfl⟩ := hxz
          rw [hf.divisor_moebius γ hx, listDivisor_moebius hl γ hx] at h1
          rw [Pi.add_apply, Pi.sub_apply, hf.divisor_moebius γ hx, listDivisor_moebius hl' γ hx,
            orbitDivisor_moebius hq γ hx, orbitDivisor_moebius hx γ hx, orbitDivisor_self hx]
          rw [listDivisor_cons] at hDx
          omega
        · rw [Pi.add_apply, Pi.sub_apply, orbitDivisor_of_notMem hxz]
          rw [listDivisor_cons] at h1
          omega
      refine ⟨x :: m, by simpa using hm, by simpa using ⟨hx, hmU⟩, fun z hz => ?_⟩
      have h2 := hDm z hz
      rw [Pi.add_apply, Pi.sub_apply] at h2
      rw [listDivisor_cons, listDivisor_cons]
      omega
    · push Not at hx
      exact ⟨[], by simp, by simp, fun z hz => le_antisymm (hx z hz) (hD z hz)⟩

/-- Finitely many linear conditions make a differential vanish at given points. -/
theorem exists_conditions : ∀ l : List ℂ, (∀ x ∈ l, x ∈ upperHalfPlaneSet) →
    ∃ c : List (Module.Dual ℂ (differentials ι)), c.length = l.length ∧
      ∀ ω, (∀ φ ∈ c, φ ω = 0) → ∀ z ∈ upperHalfPlaneSet,
        (listDivisor ι l z : WithTop ℤ) ≤ meromorphicOrderAt ω.1 z := by
  intro l
  induction l with
  | nil =>
    exact fun _ => ⟨[], rfl, fun ω _ z hz => by
      simpa using (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg⟩
  | cons x l ih =>
    intro hl
    have hx := hl x (by simp)
    have hl' : ∀ x ∈ l, x ∈ upperHalfPlaneSet := fun x hx => hl x (by simp [hx])
    obtain ⟨c, hc, hcω⟩ := ih hl'
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (listDivisor_nonneg (ι := ι) l x)
    have hd : ∀ ω : differentials ι, ContDiffAt ℂ n ω.1 x := fun ω =>
      (analyticAt_differentials ω hx).contDiffAt
    let φ : Module.Dual ℂ (differentials ι) :=
      { toFun := fun ω => iteratedDeriv n ω.1 x
        map_add' := fun ω ω' => iteratedDeriv_add (hd ω) (hd ω')
        map_smul' := fun a ω => iteratedDeriv_const_smul (hd ω) a }
    refine ⟨φ :: c, by simp [hc], fun ω hω z hz => ?_⟩
    have h1 := hcω ω fun φ hφ => hω φ (by simp [hφ])
    by_cases hxz : ∃ γ, moebius (ι γ) x = z
    · obtain ⟨γ, rfl⟩ := hxz
      have h2 : meromorphicOrderAt ω.1 (moebius (ι γ) x) = meromorphicOrderAt ω.1 x := by
        have h3 : AnalyticAt ℂ (fun w => automorphyFactor (ι γ) w ^ 2) x := by
          unfold automorphyFactor
          fun_prop
        rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius (ι γ) hx).1
          (analyticAt_moebius (ι γ) hx).2, ← meromorphicOrderAt_mul_of_ne_zero (f := ω.1) h3
            (pow_ne_zero 2 (automorphyFactor_ne_zero _ hx))]
        refine meromorphicOrderAt_congr ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with w hw
        exact ω.2.2.1 γ w hw
      have h4 := h1 x hx
      have h5 := analyticAt_differentials ω hx
      rw [h2, listDivisor_moebius hl γ hx, listDivisor_cons, orbitDivisor_self hx, hn]
      rw [hn, h5.meromorphicOrderAt_eq] at h4
      rw [h5.meromorphicOrderAt_eq]
      have h6 : ∀ k : ℕ, (((k : ℤ)) : WithTop ℤ) ≤ (analyticOrderAt ω.1 x).map Nat.cast ↔
          ∀ i < k, iteratedDeriv i ω.1 x = 0 := fun k => by
        rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h5]
        cases analyticOrderAt ω.1 x with
        | top => simp
        | coe o => simp
      have h7 : ((1 + (n : ℤ) : ℤ) : WithTop ℤ) = (((n + 1 : ℕ) : ℤ) : WithTop ℤ) := by
        rw [add_comm]
        rfl
      refine h7.trans_le ((h6 _).2 fun i hi => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [(h6 n).1 h4 i hi, hω φ (by simp)]
    · rw [listDivisor_cons, orbitDivisor_of_notMem hxz, zero_add]
      exact h1 z hz

/-- **A differential with given zeros**, fewer than the genus. -/
theorem exists_differential (hl : ∀ x ∈ l, x ∈ upperHalfPlaneSet)
    (hlen : l.length < finrank ℂ (differentials ι)) :
    ∃ ω : differentials ι, ω ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet,
      (listDivisor ι l z : WithTop ℤ) ≤ meromorphicOrderAt ω.1 z := by
  have := finite_of_finrank_pos (by omega : 0 < finrank ℂ (differentials ι))
  obtain ⟨c, hc, hcω⟩ := exists_conditions (ι := ι) l hl
  obtain ⟨ω, hω, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun i : Fin c.length => c.get i)
      (by simpa [hc] using hlen))
  refine ⟨ω, h0, hcω ω fun φ hφ => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hφ
  exact congrFun hω i

/-- No multiplicative function with the phases `F` has at most simple poles at the given points and
no others. -/
def IsGeneral (ι : Γ →* SL(2, ℝ)) (F : Γ →* Circle) (l : List ℂ) : Prop :=
  ∀ D f, IsMultiplicative ι F D f → ∃ z ∈ upperHalfPlaneSet, D z + listDivisor ι l z < 0

/-- A further point in general position can be chosen almost everywhere. -/
theorem IsGeneral.countable (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hgen : IsGeneral ι F l) (hl : ∀ x ∈ l, x ∈ upperHalfPlaneSet)
    (hlen : l.length + 1 < finrank ℂ (differentials ι)) :
    {q ∈ upperHalfPlaneSet | ¬IsGeneral ι F (q :: l)}.Countable := by
  have := h.countable
  by_cases hex : ∃ q' ∈ upperHalfPlaneSet, ¬IsGeneral ι F (q' :: l)
  swap
  · push Not at hex
    exact countable_empty.mono fun q hq => hq.2 (hex q hq.1)
  obtain ⟨q', hq', hbad⟩ := hex
  simp only [IsGeneral, not_forall, not_exists, not_and, not_lt] at hbad
  obtain ⟨D', f', hf', hD'⟩ := hbad
  have hl' : ∀ x ∈ q' :: l, x ∈ upperHalfPlaneSet := by simpa using ⟨hq', hl⟩
  obtain ⟨m, hm, hmU, hDm⟩ := exists_listDivisor_eq h hfree hl' hf' hD'
  obtain ⟨ω, hω0, hω⟩ := exists_differential (ι := ι) hmU (by simp at hm; omega)
  obtain ⟨x₀, hx₀, hωx₀⟩ := exists_differentials_ne_zero hω0
  have hS : ({z ∈ upperHalfPlaneSet | ω.1 z = 0} ∪
      ⋃ x ∈ {x | x ∈ m ++ q' :: l}, {z | ∃ γ, moebius (ι γ) x = z}).Countable :=
    (countable_setOf_eq_zero (fun z => analyticAt_differentials ω) hx₀ hωx₀).union
      ((List.finite_toSet _).countable.biUnion fun x _ => countable_setOf_exists_moebius ι x)
  refine hS.mono fun q hq => by_contra fun hn => ?_
  obtain ⟨hqU, hbad⟩ := hq
  simp only [IsGeneral, not_forall, not_exists, not_and, not_lt] at hbad
  obtain ⟨D, f, hf, hD⟩ := hbad
  simp only [mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_and, not_exists] at hn
  obtain ⟨hωq, hnq⟩ := hn
  have h0 : ∀ l' : List ℂ, (∀ x ∈ l', x ∈ m ++ q' :: l) → listDivisor ι l' q = 0 := fun l' hl' =>
    listDivisor_eq_zero fun x hx => not_exists.2 (hnq x (hl' x hx))
  have hlq := h0 l fun x hx => by simp [hx]
  have hD'q : D' q = 0 := by
    have h1 := hDm q hqU
    rwa [h0 m fun x hx => by simp [hx], h0 (q' :: l) fun x hx => by simp at hx ⊢; tauto,
      add_zero] at h1
  have hDq : D q = -1 := by
    have h1 := hD q hqU
    rw [listDivisor_cons, orbitDivisor_self hqU, hlq] at h1
    by_contra hne
    obtain ⟨z, hz, hlt⟩ := hgen D f hf
    refine hlt.not_ge ?_
    by_cases hqz : ∃ γ, moebius (ι γ) q = z
    · obtain ⟨γ, rfl⟩ := hqz
      rw [hf.divisor_moebius γ hqU, listDivisor_moebius hl γ hqU, hlq]
      omega
    · have h2 := hD z hz
      rwa [listDivisor_cons, orbitDivisor_of_notMem hqz, zero_add] at h2
  have hr := hf.mul hf'.inv
  refine meromorphicOrderAt_mul_differentials_ne h hr.meromorphicOn (fun γ z hz => ?_) ω hqU
    (fun γ => hfree γ q hqU) (fun z hz hqz => ?_) ?_
  · simpa using hr.apply_moebius γ z hz
  · have h1 := hD z hz
    have h2 := hDm z hz
    rw [listDivisor_cons, orbitDivisor_of_notMem hqz, zero_add] at h1
    rw [listDivisor_cons] at h2
    have h3 := orbitDivisor_nonneg (ι := ι) q' z
    rw [hr.order_eq z hz]
    refine le_trans ?_ (add_le_add_right (hω z hz) _)
    rw [← WithTop.coe_add]
    exact_mod_cast (by simp only [Pi.add_apply, Pi.neg_apply]; omega :
      0 ≤ (D + -D') z + listDivisor ι m z)
  · rw [hr.order_eq q hqU, Pi.add_apply, Pi.neg_apply, hD'q, hDq,
      (analyticAt_differentials ω hqU).meromorphicOrderAt_eq,
      (analyticAt_differentials ω hqU).analyticOrderAt_eq_zero.2 (hωq hqU)]
    rfl

/-- **Points in general position**: fewer points than the genus, off a countable set and on
different orbits, for countably many families of non-trivial phases. -/
theorem exists_general_points (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {X : Type*} [Countable X]
    {F : X → Γ →* Circle} (hF : ∀ x, F x ≠ 1) {B : Set ℂ} (hB : B.Countable) :
    ∀ k < finrank ℂ (differentials ι), ∃ l : List ℂ, l.length = k ∧
      (∀ q ∈ l, q ∈ upperHalfPlaneSet ∧ q ∉ B) ∧
      l.Pairwise (fun q q' => ¬∃ γ, moebius (ι γ) q' = q) ∧ ∀ x, IsGeneral ι (F x) l := by
  have := h.countable
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨[], rfl, by simp, by simp, fun x D f hf => by_contra fun hn => hF x ?_⟩
    push Not at hn
    exact (hf.eq_zero_of_nonneg h fun z hz => by simpa using hn z hz).1
  | succ k ih =>
    intro hk
    obtain ⟨l, hlk, hlU, hlp, hlg⟩ := ih (by omega)
    have hS : (B ∪ (⋃ x ∈ {x | x ∈ l}, {z | ∃ γ, moebius (ι γ) x = z}) ∪
        ⋃ x, {q ∈ upperHalfPlaneSet | ¬IsGeneral ι (F x) (q :: l)}).Countable :=
      (hB.union ((List.finite_toSet _).countable.biUnion fun x _ =>
        countable_setOf_exists_moebius ι x)).union (countable_iUnion fun x =>
          (hlg x).countable h hfree (fun q hq => (hlU q hq).1) (by omega))
    obtain ⟨q, hq, hqU⟩ := (hS.dense_compl ℝ).exists_mem_open isOpen_upperHalfPlaneSet
      ⟨I, by simp [upperHalfPlaneSet]⟩
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and,
      not_not] at hq
    obtain ⟨⟨hqB, hql⟩, hqg⟩ := hq
    refine ⟨q :: l, by simp [hlk], ?_, ?_, fun x => hqg x hqU⟩
    · simpa using ⟨⟨hqU, hqB⟩, hlU⟩
    · exact List.pairwise_cons.2 ⟨fun q' hq' => not_exists.2 (hql q' hq'), hlp⟩

end LaszloVacuum

end
