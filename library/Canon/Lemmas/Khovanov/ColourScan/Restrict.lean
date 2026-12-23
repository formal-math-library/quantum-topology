/-
Chains in colour coordinates with some points held at one colour.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Piece

/-!
# Colour coordinates with dead points

While a diagram is scanned one crossing at a time the arcs inside the scanned part become dead:
their colour is held at `false`.  A chain on the other points is read back on a point `x` by
multiplying it by `√2 / root (κ x)`.  A point that is fixed by the permutation of the circles
splits a space of chains in two, the delooping of a circle, and a point that is not is merged
with the next point of its circle by a saddle.

* `KhovanovB.ColourScan.RFil P e M`: the chains of degree at least `M` with the points of `P` dead.
* `KhovanovB.ColourScan.lift_mem`: reading back a point raises the degree by one.
* `KhovanovB.ColourScan.exists_merge`, `KhovanovB.ColourScan.eq_zero_of_merge`: a point on a
  circle with other points.
* `KhovanovB.ColourScan.exists_deloop`, `KhovanovB.ColourScan.eq_zero_of_deloop`: a point that is a
  circle of its own.
-/

namespace KhovanovB

namespace ColourScan

open Diagram ColourCycle Equiv LeeCube Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Hold the points of `P` at the colour `false`. -/
noncomputable def restrict (P : Finset α) :
    ((α → Bool) → ℂ) →ₗ[ℂ] ((α → Bool) → ℂ) where
  toFun f := fun κ : α → Bool => if ∀ x ∈ P, κ x = false then f κ else 0
  map_add' f g := by funext κ; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext κ; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- The value with dead points. -/
theorem restrict_apply (P : Finset α) (f : (α → Bool) → ℂ) (κ : α → Bool) :
    restrict P f κ = if ∀ x ∈ P, κ x = false then f κ else 0 := rfl

/-- The chains of degree at least `M` on the cycles of `e` with the points of `P` dead. -/
noncomputable def RFil (P : Finset α) (e : Perm α) (M : ℤ) : Submodule ℂ ((α → Bool) → ℂ) :=
  (Fil e (M + P.card)).map (restrict P)

/-- The degree can be lowered. -/
theorem rfil_antitone (P : Finset α) (e : Perm α) {M M' : ℤ} (h : M ≤ M') :
    RFil P e M' ≤ RFil P e M :=
  Submodule.map_mono (fil_antitone e (by omega))

/-- A chain vanishes where a dead point has the colour `true` and off the invariant colourings. -/
theorem eq_zero_of_mem_rfil {P : Finset α} {e : Perm α} {M : ℤ} {v : (α → Bool) → ℂ}
    (hv : v ∈ RFil P e M) {κ : α → Bool} (hκ : ¬ ((∀ x ∈ P, κ x = false) ∧ Invariant e κ)) :
    v κ = 0 := by
  obtain ⟨V, hV, rfl⟩ := Submodule.mem_map.1 hv
  rw [restrict_apply]
  split_ifs with h
  · exact eq_zero_of_mem_fil hV fun hi => hκ ⟨h, hi⟩
  · rfl

/-- A function that maps the chains of one degree to those of another does so with dead points. -/
theorem mul_mem_rfil {P : Finset α} {e e' : Perm α} {M M' : ℤ} {f : (α → Bool) → ℂ}
    (hf : ∀ v ∈ Fil e (M + P.card), (fun κ => f κ * v κ) ∈ Fil e' (M' + P.card))
    {v : (α → Bool) → ℂ} (hv : v ∈ RFil P e M) : (fun κ => f κ * v κ) ∈ RFil P e' M' := by
  obtain ⟨V, hV, rfl⟩ := Submodule.mem_map.1 hv
  refine ⟨_, hf V hV, funext fun κ => ?_⟩
  simp only [restrict_apply]
  split_ifs <;> simp

/-- Read a chain back on a dead point. -/
noncomputable def lift (x : α) : ((α → Bool) → ℂ) →ₗ[ℂ] ((α → Bool) → ℂ) where
  toFun v κ := root false / root (κ x) * v (Function.update κ x false)
  map_add' v w := by funext κ; simp only [Pi.add_apply, mul_add]
  map_smul' c v := by funext κ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype α] in
/-- The value of a chain read back. -/
theorem lift_apply (x : α) (v : (α → Bool) → ℂ) (κ : α → Bool) :
    lift x v κ = root false / root (κ x) * v (Function.update κ x false) := rfl

omit [Fintype α] in
/-- Invariance under a permutation that fixes `x` does not see the colour of `x`. -/
theorem invariant_update_iff {e : Perm α} {x : α} (he : e x = x) (κ : α → Bool) (b : Bool) :
    Invariant e (Function.update κ x b) ↔ Invariant e κ := by
  have hne : ∀ z, z ≠ x → e z ≠ x := fun z hz h => hz (e.injective (h.trans he.symm))
  constructor <;> intro h z <;> by_cases hz : z = x
  · rw [hz, he]
  · have := h z
    rwa [Function.update_of_ne (hne z hz), Function.update_of_ne hz] at this
  · rw [hz, he]
  · rw [Function.update_of_ne (hne z hz), Function.update_of_ne hz]
    exact h z

omit [DecidableEq α] in
/-- A fixed point is a cycle of its own. -/
theorem eq_of_sameCycle_fixed {e : Perm α} {x y : α} (he : e x = x) (h : e.SameCycle x y) :
    y = x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih ⟨n, by rw [zpow_natCast]⟩, he]

/-- The product of the roots with the colour of a fixed point changed. -/
theorem cycleRoot_update {e : Perm α} {x : α} (he : e x = x) {κ : α → Bool} (b : Bool) :
    cycleRoot e (Function.update κ x b) * root (κ x) = cycleRoot e κ * root b := by
  let _ : DecidableRel (Perm.SameCycle.setoid e).r := decidableRelSameCycleSetoid e
  unfold cycleRoot
  have hout : (Quotient.mk (Perm.SameCycle.setoid e) x).out = x :=
    eq_of_sameCycle_fixed he
      (Perm.SameCycle.symm (Quotient.mk_out (s := Perm.SameCycle.setoid e) x))
  have hmem := Finset.mem_univ (Quotient.mk (Perm.SameCycle.setoid e) x)
  rw [← Finset.mul_prod_erase Finset.univ (fun q => root (Function.update κ x b q.out)) hmem,
    ← Finset.mul_prod_erase Finset.univ (fun q => root (κ q.out)) hmem, hout,
    Function.update_self]
  have hrest : ∀ q ∈ (Finset.univ.erase (Quotient.mk (Perm.SameCycle.setoid e) x)),
      root (Function.update κ x b q.out) = root (κ q.out) := by
    intro q hq
    rw [Function.update_of_ne fun h => (Finset.mem_erase.1 hq).1 (by rw [← q.out_eq, h])]
  rw [Finset.prod_congr rfl hrest]
  ring

omit [Fintype α] in
/-- A monomial at a colouring with one colour put to `false`. -/
theorem mon_update (S : List α) (x : α) (κ : α → Bool) :
    mon S (Function.update κ x false) = mon (S.filter fun z => decide (z ≠ x)) κ := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [mon, List.map_cons, List.prod_cons] at ih ⊢
    by_cases ha : a = x
    · rw [List.filter_cons_of_neg (by simp [ha]), ha, Function.update_self, ← ih]
      simp [sg]
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.prod_cons,
        Function.update_of_ne ha, ← ih]

/-- A spanning chain with the points of `P` dead. -/
noncomputable def term (P : Finset α) (e : Perm α) (S : List α) : (α → Bool) → ℂ :=
  restrict P ({κ | Invariant e κ}.indicator fun κ => mon S κ / cycleRoot e κ)

/-- A spanning chain has its degree. -/
theorem term_mem {P : Finset α} {e : Perm α} {S : List α} {M : ℤ}
    (h : M + P.card + 2 * S.length ≤ numCycles e) : term P e S ∈ RFil P e M :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨S, h, rfl⟩)

/-- What holds of the spanning chains and is linear holds of all chains. -/
theorem rfil_induction {P : Finset α} {e : Perm α} {M : ℤ} {p : ((α → Bool) → ℂ) → Prop}
    (hterm : ∀ S : List α, M + P.card + 2 * S.length ≤ numCycles e → p (term P e S))
    (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v)) (hsmul : ∀ (c : ℂ) u, p u → p (c • u))
    {v : (α → Bool) → ℂ} (hv : v ∈ RFil P e M) : p v := by
  obtain ⟨V, hV, rfl⟩ := Submodule.mem_map.1 hv
  clear hv
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    exact hterm S hS
  | zero => rw [map_zero]; exact h0
  | add x y _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy
  | smul c x _ hx => rw [map_smul]; exact hsmul c _ hx

/-- A spanning chain read back on a fixed dead point. -/
theorem lift_term {P : Finset α} {e : Perm α} {x : α} (he : e x = x) (hx : x ∉ P) (S : List α) :
    lift x (term (insert x P) e S) = term P e (S.filter fun z => decide (z ≠ x)) := by
  funext κ
  have hP : (∀ z ∈ insert x P, Function.update κ x false z = false) ↔ ∀ z ∈ P, κ z = false := by
    rw [Finset.forall_mem_insert, Function.update_self]
    refine ⟨fun h z hz => ?_, fun h => ⟨rfl, fun z hz => ?_⟩⟩
    · rw [← h.2 z hz, Function.update_of_ne fun (h' : z = x) => hx (h' ▸ hz)]
    · rw [Function.update_of_ne fun (h' : z = x) => hx (h' ▸ hz), h z hz]
  rw [lift_apply]
  simp only [term, restrict_apply]
  by_cases hd : ∀ z ∈ P, κ z = false
  · rw [if_pos (hP.2 hd), if_pos hd]
    by_cases hi : Invariant e κ
    · rw [Set.indicator_of_mem (by exact (invariant_update_iff he κ false).2 hi),
        Set.indicator_of_mem (by exact hi), mon_update]
      have h1 := cycleRoot_update he (κ := κ) false
      have h2 := root_ne_zero (κ x)
      have h3 := cycleRoot_ne_zero e κ
      have h4 := cycleRoot_ne_zero e (Function.update κ x false)
      field_simp
      linear_combination (-(mon (S.filter fun z => decide (z ≠ x)) κ)) * h1
    · rw [Set.indicator_of_notMem (by exact mt (invariant_update_iff he κ false).1 hi),
        Set.indicator_of_notMem (by exact hi), mul_zero]
  · rw [if_neg (mt hP.1 hd), if_neg hd, mul_zero]

/-- **Reading back a fixed dead point raises the degree by one.** -/
theorem lift_mem {P : Finset α} {e : Perm α} {x : α} (he : e x = x) (hx : x ∉ P) {M : ℤ}
    {v : (α → Bool) → ℂ} (hv : v ∈ RFil (insert x P) e M) : lift x v ∈ RFil P e (M + 1) := by
  refine rfil_induction (p := fun v => lift x v ∈ RFil P e (M + 1)) (fun S hS => ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun u w hu hw => by rw [map_add]; exact Submodule.add_mem _ hu hw)
    (fun c u hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hv
  rw [lift_term he hx]
  refine term_mem ?_
  rw [Finset.card_insert_of_notMem hx] at hS
  have := List.length_filter_le (fun z => decide (z ≠ x)) S
  push_cast at hS
  omega

omit [Fintype α] in
/-- A monomial sees one point only by the parity of its occurrences. -/
theorem exists_mon_split (S : List α) (x : α) :
    ∃ δ : Bool, (S.filter fun z => decide (z ≠ x)).length + δ.toNat ≤ S.length ∧
      ∀ κ, mon S κ = (if δ then (sg (κ x) : ℂ) else 1) *
        mon (S.filter fun z => decide (z ≠ x)) κ := by
  induction S with
  | nil => exact ⟨false, by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨δ, hlen, hδ⟩ := ih
    by_cases ha : a = x
    · refine ⟨!δ, ?_, fun κ => ?_⟩
      · rw [List.filter_cons_of_neg (by simp [ha]), List.length_cons]
        cases δ
        · simp only [Bool.toNat_false, Bool.not_false, Bool.toNat_true] at hlen ⊢; omega
        · simp only [Bool.toNat_true, Bool.not_true, Bool.toNat_false] at hlen ⊢; omega
      · rw [List.filter_cons_of_neg (by simp [ha])]
        have h1 := hδ κ
        simp only [mon, List.map_cons, List.prod_cons] at h1 ⊢
        rw [h1, ha]
        cases δ <;> cases κ x <;> norm_num [sg]
    · refine ⟨δ, ?_, fun κ => ?_⟩
      · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons, List.length_cons]
        omega
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        have h1 := hδ κ
        simp only [mon, List.map_cons, List.prod_cons] at h1 ⊢
        rw [h1]
        ring

/-- **A fixed point can be delooped.** -/
theorem exists_deloop {P : Finset α} {e : Perm α} {x : α} (he : e x = x) (hx : x ∉ P) {M : ℤ}
    {u : (α → Bool) → ℂ} (hu : u ∈ RFil P e M) :
    ∃ v₀ ∈ RFil (insert x P) e (M - 1), ∃ v₁ ∈ RFil (insert x P) e (M + 1),
      u = lift x v₀ + fun κ => (sg (κ x) : ℂ) * lift x v₁ κ := by
  refine rfil_induction (p := fun u => ∃ v₀ ∈ RFil (insert x P) e (M - 1),
    ∃ v₁ ∈ RFil (insert x P) e (M + 1),
      u = lift x v₀ + fun κ => (sg (κ x) : ℂ) * lift x v₁ κ) (fun S hS => ?_) ?_ ?_ ?_ hu
  · obtain ⟨δ, hlen, hδ⟩ := exists_mon_split S x
    set T := S.filter fun z => decide (z ≠ x) with hT
    have hTT : (T.filter fun z => decide (z ≠ x)) = T := by
      rw [hT, List.filter_filter]; simp
    have key : lift x (term (insert x P) e T) = term P e T := by rw [lift_term he hx, hTT]
    have hS' : ∀ κ, term P e S κ = (if δ then (sg (κ x) : ℂ) else 1) * term P e T κ := by
      intro κ
      simp only [term, restrict_apply]
      split_ifs <;>
        · by_cases hi : Invariant e κ
          · simp [*]
            try ring
          · simp [Set.indicator_of_notMem (show κ ∉ {κ | Invariant e κ} from hi)]
    have hcard := Finset.card_insert_of_notMem hx
    cases δ
    · refine ⟨term (insert x P) e T, term_mem ?_, 0, Submodule.zero_mem _, funext fun κ => ?_⟩
      · rw [hcard]; simp only [Bool.toNat_false] at hlen; push_cast; omega
      · simp [hS', key, map_zero]
    · refine ⟨0, Submodule.zero_mem _, term (insert x P) e T, term_mem ?_, funext fun κ => ?_⟩
      · rw [hcard]; simp only [Bool.toNat_true] at hlen; push_cast; omega
      · simp [hS', key, map_zero]
  · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp; rfl⟩
  · rintro a b ⟨a₀, ha₀, a₁, ha₁, rfl⟩ ⟨b₀, hb₀, b₁, hb₁, rfl⟩
    refine ⟨_, Submodule.add_mem _ ha₀ hb₀, _, Submodule.add_mem _ ha₁ hb₁, funext fun κ => ?_⟩
    simp only [map_add, Pi.add_apply]
    ring
  · rintro c a ⟨a₀, ha₀, a₁, ha₁, rfl⟩
    refine ⟨_, Submodule.smul_mem _ c ha₀, _, Submodule.smul_mem _ c ha₁, funext fun κ => ?_⟩
    simp only [map_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The two parts of a deloop are determined by their sum. -/
theorem eq_zero_of_deloop {P : Finset α} {e : Perm α} {x : α} {M₀ M₁ : ℤ}
    {v₀ v₁ : (α → Bool) → ℂ} (h₀ : v₀ ∈ RFil (insert x P) e M₀)
    (h₁ : v₁ ∈ RFil (insert x P) e M₁)
    (h : (lift x v₀ + fun κ => (sg (κ x) : ℂ) * lift x v₁ κ) = 0) : v₀ = 0 ∧ v₁ = 0 := by
  have key : ∀ κ, v₀ (Function.update κ x false) = 0 ∧ v₁ (Function.update κ x false) = 0 := by
    intro κ
    have hf := congrFun h (Function.update κ x false)
    have ht := congrFun h (Function.update κ x true)
    simp only [Pi.add_apply, Pi.zero_apply, lift_apply, Function.update_idem,
      Function.update_self] at hf ht
    have hr : root false / root true ≠ 0 := div_ne_zero (root_ne_zero _) (root_ne_zero _)
    have hf' : v₀ (Function.update κ x false) + v₁ (Function.update κ x false) = 0 := by
      rw [div_self (root_ne_zero false)] at hf
      simpa [sg] using hf
    have ht' : v₀ (Function.update κ x false) - v₁ (Function.update κ x false) = 0 := by
      have : root false / root true *
          (v₀ (Function.update κ x false) - v₁ (Function.update κ x false)) = 0 := by
        rw [← ht]; simp [sg]; ring
      exact (mul_eq_zero.1 this).resolve_left hr
    constructor
    · linear_combination (hf' + ht') / 2
    · linear_combination (hf' - ht') / 2
  constructor <;> funext κ <;> by_cases hκ : κ x = false
  · rw [← Function.update_eq_self x κ, hκ]; exact (key κ).1
  · exact eq_zero_of_mem_rfil h₀ fun hh => hκ (hh.1 x (Finset.mem_insert_self x P))
  · rw [← Function.update_eq_self x κ, hκ]; exact (key κ).2
  · exact eq_zero_of_mem_rfil h₁ fun hh => hκ (hh.1 x (Finset.mem_insert_self x P))

/-- **A point that is not fixed is merged with the next one.** -/
theorem exists_merge {P : Finset α} {e : Perm α} {x y : α} (he : e x = x) (hx : x ∉ P)
    (hy : y ≠ x) {M : ℤ} {u : (α → Bool) → ℂ} (hu : u ∈ RFil P (e * swap x y) M) :
    ∃ v ∈ RFil (insert x P) e M, u = fun κ => ColourCycle.flip x y κ * lift x v κ := by
  refine rfil_induction (p := fun u => ∃ v ∈ RFil (insert x P) e M,
    u = fun κ => ColourCycle.flip x y κ * lift x v κ) (fun S hS => ?_) ?_ ?_ ?_ hu
  · set T := S.map fun z => if z = x then y else z with hT
    have hTT : (T.filter fun z => decide (z ≠ x)) = T := by
      rw [List.filter_eq_self]
      intro z hz
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      by_cases hw : w = x <;> simp [hw, hy]
    have hns : ¬ e.SameCycle x y := fun hs => hy (eq_of_sameCycle_fixed he hs)
    have hcard := Perm.card_cycles_mul_swap_of_not_sameCycle e hns
    refine ⟨term (insert x P) e T, term_mem ?_, funext fun κ => ?_⟩
    · rw [Finset.card_insert_of_notMem hx, hT, List.length_map]
      rw [numCycles_eq_natCard] at hS ⊢
      push_cast
      omega
    rw [lift_term he hx, hTT]
    simp only [term, restrict_apply]
    by_cases hd : ∀ z ∈ P, κ z = false
    · rw [if_pos hd, if_pos hd]
      by_cases hxy : κ x = κ y
      · have hmon : mon T κ = mon S κ := by
          simp only [mon, hT, List.map_map]
          refine congrArg List.prod (List.map_congr_left fun w _ => ?_)
          by_cases hw : w = x <;> simp [hw, hxy]
        have hiff := invariant_mul_swap (e := e) hxy
        by_cases hi : Invariant e κ
        · rw [Set.indicator_of_mem (by exact hiff.2 hi), Set.indicator_of_mem (by exact hi), hmon,
            cycleRoot_eq_mul_of_not_sameCycle e hns hi hxy, ColourCycle.flip, if_pos hxy]
          have h1 := root_ne_zero (κ x)
          field_simp
        · rw [Set.indicator_of_notMem (by exact mt hiff.1 hi),
            Set.indicator_of_notMem (by exact hi), mul_zero]
      · rw [ColourCycle.flip, if_neg hxy, zero_mul, Set.indicator_of_notMem]
        intro hi
        apply hxy
        have hh : (e * swap x y).SameCycle x y := by
          by_contra hh
          have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (e * swap x y) hh
          rw [mul_assoc, swap_mul_self, mul_one] at h2
          omega
        exact Invariant.eq_of_sameCycle hi hh
    · rw [if_neg hd, if_neg hd, mul_zero]
  · exact ⟨0, Submodule.zero_mem _, funext fun κ => by simp⟩
  · rintro a b ⟨a₀, ha₀, rfl⟩ ⟨b₀, hb₀, rfl⟩
    refine ⟨_, Submodule.add_mem _ ha₀ hb₀, funext fun κ => ?_⟩
    simp only [map_add, Pi.add_apply]
    ring
  · rintro c a ⟨a₀, ha₀, rfl⟩
    refine ⟨_, Submodule.smul_mem _ c ha₀, funext fun κ => ?_⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The part of a merge is determined by it. -/
theorem eq_zero_of_merge {P : Finset α} {e : Perm α} {x y : α} (hy : y ≠ x) {M : ℤ}
    {v : (α → Bool) → ℂ} (hv : v ∈ RFil (insert x P) e M)
    (h : (fun κ => ColourCycle.flip x y κ * lift x v κ) = 0) : v = 0 := by
  funext κ
  by_cases hκ : κ x = false
  · have h1 := congrFun h (Function.update κ x (κ y))
    simp only [Pi.zero_apply, lift_apply, Function.update_idem, Function.update_self,
      ColourCycle.flip,
      Function.update_of_ne hy, if_pos, mul_eq_zero, div_eq_zero_iff, root_ne_zero,
      false_or] at h1
    rwa [← hκ, Function.update_eq_self] at h1
  · exact eq_zero_of_mem_rfil hv fun hh => hκ (hh.1 x (Finset.mem_insert_self x P))

end ColourScan

end KhovanovB
