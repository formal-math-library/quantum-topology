/-
The slopes of a left order on the tori of a graph manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.DynamicalRealisation
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledBound
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderExtension

/-!
# The slopes of a left order

A left order on a group has a slope along each torus that is mapped to the group.  Round a pair of
pants times the circle these slopes fit together: either the fibre lies between the powers of the
boundary curves on two tori at least, or the boundary curves lie between powers of the fibre; then
they act on the line, with the translation by one for the fibre, and the slopes are the translation
numbers.

## Main results

* `exists_isConeSlope`: every left order has a slope along every torus.
* `isConeSlope_comp_gluing`: gluings carry slopes to slopes.
* `isCoherent_of_isConeSlope`: the slopes fit together round a pair of pants.
-/

open Function Group Set
open scoped OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

variable {G : Type*} [Group G] {P : Set G} {ψ : Lattice →* G} {s s' : OnePoint ℝ}

/-! ### Gluings -/

/-- The map of the groups of the tori in coordinates. -/
theorem Gluing.toAdd_hom (A : Gluing) (v : Lattice) :
    (A.hom v).toAdd = ![A.1 0 0 * v.toAdd 0 + A.1 0 1 * v.toAdd 1,
      A.1 1 0 * v.toAdd 0 + A.1 1 1 * v.toAdd 1] := by
  simp [Gluing.hom]

/-- The map of the groups of the tori is onto. -/
theorem Gluing.hom_surjective (A : Gluing) : Surjective A.hom := fun v => by
  refine ⟨A.symm.hom v, Multiplicative.toAdd.injective ?_⟩
  have h := A.2
  rw [Matrix.det_fin_two] at h
  ext i
  fin_cases i
  · simp [Gluing.toAdd_hom, Gluing.symm, Matrix.adjugate_fin_two]
    linear_combination (-v.toAdd 0) * h
  · simp [Gluing.toAdd_hom, Gluing.symm, Matrix.adjugate_fin_two]
    linear_combination (-v.toAdd 1) * h

/-- The sides of the line on which the functional with the values `x` and `y` at the basis
vanishes. -/
theorem side_ite {x y : ℝ} (h : y = 0 → x ≠ 0) :
    (∀ v, v ∈ side (if y = 0 then ∞ else (x / y : ℝ)) ↔ 0 < v.toAdd 0 * x + v.toAdd 1 * y) ∨
      ∀ v, v ∈ side (if y = 0 then ∞ else (x / y : ℝ)) ↔
        0 < -(v.toAdd 0 * x + v.toAdd 1 * y) := by
  split_ifs with hy
  · have h1 : ∀ v, v ∈ side ∞ ↔ (0 : ℝ) < v.toAdd 0 := fun v => Int.cast_pos.symm
    rcases (h hy).lt_or_gt with hx | hx
    · refine Or.inr fun v => ?_
      rw [h1, hy, mul_zero, add_zero, ← mul_neg, mul_pos_iff_of_pos_right (neg_pos.2 hx)]
    · refine Or.inl fun v => ?_
      rw [h1, hy, mul_zero, add_zero, mul_pos_iff_of_pos_right hx]
  · have h1 : ∀ v, v ∈ side ((x / y : ℝ) : OnePoint ℝ) ↔
        0 < (v.toAdd 0 * x + v.toAdd 1 * y) / y := fun v => by
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hy]
      rfl
    rcases lt_or_gt_of_ne hy with hy | hy
    · refine Or.inr fun v => ?_
      rw [h1, ← neg_div_neg_eq, div_pos_iff_of_pos_right (neg_pos.2 hy)]
    · exact Or.inl fun v => by rw [h1, div_pos_iff_of_pos_right hy]

/-- A gluing carries the sides of a line to the sides of its image. -/
theorem mem_side_smul (A : Gluing) (s : OnePoint ℝ) :
    (∀ v, v ∈ side (A.toGL • s) ↔ A.hom v ∈ side s) ∨
      ∀ v, v ∈ side (A.toGL • s) ↔ (A.hom v)⁻¹ ∈ side s := by
  have hA := A.2
  rw [Matrix.det_fin_two] at hA
  have hA' : (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 : ℝ) = -1 := by exact_mod_cast hA
  have hl : ∀ v, (((A.hom v).toAdd 0 : ℤ) : ℝ) = v.toAdd 0 * A.1 0 0 + v.toAdd 1 * A.1 0 1 ∧
      (((A.hom v).toAdd 1 : ℤ) : ℝ) = v.toAdd 0 * A.1 1 0 + v.toAdd 1 * A.1 1 1 := fun v => by
    rw [Gluing.toAdd_hom]
    constructor <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    refine (side_ite (x := A.1 0 0) (y := A.1 0 1) fun h h' => ?_).imp (fun h v => (h v).trans ?_)
      fun h v => (h v).trans ?_
    · simp [h, h'] at hA'
    · rw [← (hl v).1, Int.cast_pos]
      rfl
    · rw [← (hl v).1, ← Int.cast_neg, Int.cast_pos]
      rfl
  | coe t =>
    rw [OnePoint.smul_some_eq_ite]
    refine (side_ite (x := A.1 0 0 * t + A.1 1 0) (y := A.1 0 1 * t + A.1 1 1) fun h h' => ?_).imp
      (fun h v => (h v).trans ?_) fun h v => (h v).trans ?_
    · have : (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 : ℝ) = 0 := by
        linear_combination (A.1 0 0 : ℝ) * h - (A.1 0 1 : ℝ) * h'
      rw [hA'] at this
      norm_num at this
    · change _ ↔ (0 : ℝ) < (A.hom v).toAdd 0 * t + (A.hom v).toAdd 1
      rw [(hl v).1, (hl v).2]
      ring_nf
    · change _ ↔ (0 : ℝ) < ((-(A.hom v).toAdd 0 : ℤ) : ℝ) * t + (-(A.hom v).toAdd 1 : ℤ)
      push_cast
      rw [(hl v).1, (hl v).2]
      ring_nf

/-! ### Slopes of orders -/

/-- Every slope is one of the trivial map. -/
theorem isConeSlope_one (hP : IsPositiveCone P) (s : OnePoint ℝ) :
    IsConeSlope P (1 : Lattice →* G) s := Or.inl fun v _ => by simpa using hP.2.1

/-- The slope on the other torus of a gluing. -/
theorem isConeSlope_comp_gluing (A : Gluing) :
    IsConeSlope P (ψ.comp A.hom) (A.toGL • s) ↔ IsConeSlope P ψ s := by
  unfold IsConeSlope
  rcases mem_side_smul A s with h | h
  · simp only [h, MonoidHom.comp_apply]
    rw [A.hom_surjective.forall (p := fun v => v ∈ side s → (ψ v)⁻¹ ∉ P),
      A.hom_surjective.forall (p := fun v => v ∈ side s → ψ v ∉ P)]
  · have h1 : Surjective fun v => (A.hom v)⁻¹ := inv_surjective.comp A.hom_surjective
    simp only [h, MonoidHom.comp_apply]
    rw [h1.forall (p := fun v => v ∈ side s → (ψ v)⁻¹ ∉ P),
      h1.forall (p := fun v => v ∈ side s → ψ v ∉ P), or_comm]
    simp only [map_inv, inv_inv]

/-- The basis of the group of the torus. -/
theorem map_eq_zpow_mul_zpow (ψ : Lattice →* G) (v : Lattice) :
    ψ v = ψ (.ofAdd ![1, 0]) ^ v.toAdd 0 * ψ (.ofAdd ![0, 1]) ^ v.toAdd 1 := by
  have h : v = .ofAdd ![1, 0] ^ v.toAdd 0 * .ofAdd ![0, 1] ^ v.toAdd 1 :=
    Multiplicative.toAdd.injective (funext fun i => by fin_cases i <;> simp)
  conv_lhs => rw [h]
  rw [map_mul, map_zpow, map_zpow]

/-- The powers of an element have one sign. -/
theorem zpow_sign (hP : IsPositiveCone P) (g : G) :
    (∀ n : ℤ, 0 < n → (g ^ n)⁻¹ ∉ P) ∨ ∀ n : ℤ, 0 < n → g ^ n ∉ P := by
  have h1 : ∀ g ∈ P, ∀ n : ℤ, 0 < n → g ^ n ∈ P := fun g hg n hn => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    have h2 : ∀ k : ℕ, g ^ (k + 1) ∈ P := fun k => by
      induction k with
      | zero => simpa
      | succ k ih => exact pow_succ g (k + 1) ▸ hP.1 _ ih _ hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    exact_mod_cast h2 k
  rcases hP.2.2.2 g with rfl | h | h
  · exact Or.inl fun n _ => by simpa using hP.2.1
  · exact Or.inl fun n hn => hP.2.2.1 _ (h1 g h n hn)
  · refine Or.inr fun n hn h3 => hP.2.2.1 _ h3 ?_
    rw [← inv_zpow]
    exact h1 _ h n hn

/-- The slope of a solid torus. -/
theorem isConeSlope_zero (hP : IsPositiveCone P) (h : ψ (.ofAdd ![1, 0]) = 1) :
    IsConeSlope P ψ (0 : ℝ) := by
  have h1 : ∀ v, v ∈ side ((0 : ℝ) : OnePoint ℝ) ↔ 0 < v.toAdd 1 := fun v => by
    change (0 : ℝ) < v.toAdd 0 * 0 + v.toAdd 1 ↔ _
    rw [mul_zero, zero_add, Int.cast_pos]
  have h2 : ∀ v, ψ v = ψ (.ofAdd ![0, 1]) ^ v.toAdd 1 := fun v => by
    rw [map_eq_zpow_mul_zpow, h, one_zpow, one_mul]
  exact (zpow_sign hP (ψ (.ofAdd ![0, 1]))).imp (fun h3 v hv => h2 v ▸ h3 _ ((h1 v).1 hv))
    fun h3 v hv => h2 v ▸ h3 _ ((h1 v).1 hv)

/-- The opposite of a left order. -/
theorem isPositiveCone_inv (hP : IsPositiveCone P) : IsPositiveCone {g | g⁻¹ ∈ P} := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun a ha b hb => ?_, by simpa using h2, fun g hg => h3 _ hg, fun g => ?_⟩
  · rw [mem_ofPred_eq, mul_inv_rev]
    exact h1 _ hb _ ha
  · simpa [or_comm (a := g⁻¹ ∈ P)] using h4 g

/-- The elements that commute with a positive element `h` and lie between two powers of `h` form a
subgroup. -/
def hull (hP : IsPositiveCone P) {h : G} (hh : h ∈ P) : Subgroup G where
  carrier := {g | Commute g h ∧ ∃ n : ℕ, g⁻¹ * h ^ n ∈ P ∧ g * h ^ n ∈ P}
  one_mem' := ⟨Commute.one_left h, 1, by simpa using hh⟩
  mul_mem' := by
    rintro a b ⟨ha, m, ha1, ha2⟩ ⟨hb, n, hb1, hb2⟩
    refine ⟨ha.mul_left hb, n + m, ?_, ?_⟩
    · have h1 : (a * b)⁻¹ * h ^ (n + m) = b⁻¹ * h ^ n * (a⁻¹ * h ^ m) := by
        rw [pow_add, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc a⁻¹,
          (ha.inv_left.pow_right n).eq, mul_assoc]
      rw [h1]
      exact hP.1 _ hb1 _ ha1
    · have h1 : a * b * h ^ (n + m) = a * h ^ m * (b * h ^ n) := by
        rw [add_comm, pow_add, mul_assoc, mul_assoc, ← mul_assoc b, (hb.pow_right m).eq, mul_assoc]
      rw [h1]
      exact hP.1 _ ha2 _ hb2
  inv_mem' := by
    rintro a ⟨ha, m, ha1, ha2⟩
    exact ⟨ha.inv_left, m, by rwa [inv_inv], ha1⟩

/-- An element that commutes with `h` but does not lie between two powers of `h` is, up to its sign,
smaller than all powers of `h`. -/
theorem exists_zpow_mem (hP : IsPositiveCone P) {c h : G} (hc : Commute c h) (hh : h ∈ P)
    (hb : c ∉ hull hP hh) : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ ∀ b : ℤ, (c ^ a * h ^ b)⁻¹ ∈ P := by
  have hpow : ∀ n : ℕ, h ^ (n + 1) ∈ P := fun n => by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ]
      exact hP.1 _ ih _ hh
  -- if `g * h ^ n` is never positive, then it is always negative
  have key : ∀ g : G, (∀ n : ℕ, g * h ^ n ∉ P) → ∀ b : ℤ, (g * h ^ b)⁻¹ ∈ P := fun g hn b => by
    have h1 : g * h ^ (b.toNat + 1) = g * h ^ b * h ^ ((b.toNat - b).toNat + 1) := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 2
      omega
    have h2 := hn (b.toNat + 1)
    rw [h1] at h2
    rcases hP.2.2.2 (g * h ^ b) with h3 | h3 | h3
    · rw [h3, one_mul] at h2
      exact (h2 (hpow _)).elim
    · exact (h2 (hP.1 _ h3 _ (hpow _))).elim
    · exact h3
  by_cases h1 : ∀ n : ℕ, c * h ^ n ∉ P
  · exact ⟨1, Or.inl rfl, by simpa only [zpow_one] using key c h1⟩
  · push Not at h1
    obtain ⟨m, hm⟩ := h1
    have h2 : ∀ n : ℕ, c⁻¹ * h ^ n ∉ P := fun n hn => by
      refine hb ⟨hc, n + (m + 1), ?_, ?_⟩
      · rw [pow_add, ← mul_assoc]
        exact hP.1 _ hn _ (hpow _)
      · rw [show n + (m + 1) = m + (n + 1) by omega, pow_add, ← mul_assoc]
        exact hP.1 _ hm _ (hpow _)
    exact ⟨-1, Or.inr rfl, by simpa only [zpow_neg_one] using key c⁻¹ h2⟩

/-- Elements with product one that lie between powers of a central positive element `h` are
represented by homeomorphisms of the line, with the translation by one for `h`. -/
theorem exists_units (hP : IsPositiveCone P) {c : Fin 3 → G} {h : G} (hh : h ∈ P)
    (hc : ∀ j, c j ∈ hull hP hh) (hmul : c 0 * c 1 * c 2 = 1) :
    ∃ f : Fin 3 → CircleDeg1Liftˣ, f 0 * f 1 * f 2 = 1 ∧
      (∀ j, ∀ p q : ℤ, c j ^ p = h ^ q → f j ^ p = CircleDeg1Lift.translate (.ofAdd (q : ℝ))) ∧
        ∀ j, ∀ a b : ℤ, 0 < a * CircleDeg1Lift.translationNumber (f j) + b →
          c j ^ a * h ^ b ∈ P := by
  set f : Fin 4 → G := Fin.cons h c with hf
  set K : Subgroup G := (FreeGroup.lift f).range with hK
  have hKc : K ≤ hull hP hh := by
    rw [hK, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => hc j) i
    refine ⟨Commute.refl h, 2, ?_, ?_⟩
    · change h⁻¹ * h ^ 2 ∈ P
      rwa [pow_two, inv_mul_cancel_left]
    · change h * h ^ 2 ∈ P
      rw [pow_two]
      exact hP.1 _ hh _ (hP.1 _ hh _ hh)
  have : Countable (FreeGroup (Fin 4)) := inferInstanceAs (Countable (Quot _))
  have : Countable K := (Set.countable_range (FreeGroup.lift f)).to_subtype
  have hfK : ∀ i, f i ∈ K := fun i => ⟨.of i, by simp⟩
  set h' : K := ⟨h, hfK 0⟩ with hh'
  set c' : Fin 3 → K := fun j => ⟨c j, hfK j.succ⟩ with hc'
  have hP' : IsPositiveCone ((↑) ⁻¹' P : Set K) :=
    ⟨fun a ha b hb => hP.1 _ ha _ hb, hP.2.1, fun a ha => hP.2.2.1 _ ha, fun a =>
      (hP.2.2.2 (a : G)).imp_left Subtype.ext⟩
  obtain ⟨ρ, hρ, x, hx⟩ := exists_monoidHom_of_isPositiveCone hP' (h := h')
    (fun g => Subtype.ext (hKc g.2).1.eq) hh fun g => by
      obtain ⟨-, n, hn, -⟩ := hKc g.2
      exact ⟨n, hn⟩
  refine ⟨fun j => ρ (c' j), ?_, fun j p q hpq => ?_, fun j a b hab => ?_⟩
  · rw [← map_mul, ← map_mul, ← map_one ρ]
    exact congrArg ρ (Subtype.ext hmul)
  · have h1 : c' j ^ p = h' ^ q := Subtype.ext hpq
    rw [← map_zpow, h1, map_zpow, hρ, CircleDeg1Lift.translate_zpow]
    simp
  · have h1 : CircleDeg1Lift.translationNumber (ρ (c' j ^ a * h' ^ b)) =
        a * CircleDeg1Lift.translationNumber (ρ (c' j)) + b := by
      have h2 : Commute (ρ (c' j ^ a)) (ρ (h' ^ b)) :=
        (((show Commute (c' j) h' from Subtype.ext (hc j).1.eq).zpow_zpow a b)).map ρ
      rw [map_mul, Units.val_mul, CircleDeg1Lift.translationNumber_mul_of_commute h2.units_val,
        map_zpow, map_zpow, CircleDeg1Lift.translationNumber_zpow, hρ,
        CircleDeg1Lift.translationNumber_zpow, CircleDeg1Lift.translationNumber_translate, mul_one]
    rw [← h1] at hab
    have h2 := CircleDeg1Lift.lt_map_of_int_lt_translationNumber _ (Int.cast_zero.trans_lt hab) x
    rw [Int.cast_zero, add_zero] at h2
    rcases hP'.2.2.2 (c' j ^ a * h' ^ b) with h3 | h3 | h3
    · rw [h3, map_one] at h2
      exact h2.false.elim
    · exact h3
    · have h4 := (CircleDeg1Lift.toOrderIso (ρ (c' j ^ a * h' ^ b))).strictMono (hx _ h3)
      simp only [map_inv, CircleDeg1Lift.coe_toOrderIso, CircleDeg1Lift.units_apply_inv_apply] at h4
      exact (h4.trans h2).false.elim

/-- If all elements `c ^ a * h ^ b`, for some `a`, are negative, then the slope is the fibre. -/
theorem IsConeSlope.eq_infty (hs : IsConeSlope P ψ s) {a : ℤ}
    (ha : ∀ b : ℤ, (ψ (.ofAdd ![1, 0]) ^ a * ψ (.ofAdd ![0, 1]) ^ b)⁻¹ ∈ P) : s = ∞ := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe t =>
    have h1 : ∀ b : ℤ, (ψ (.ofAdd ![a, b]))⁻¹ ∈ P := fun b => by
      rw [map_eq_zpow_mul_zpow]
      exact ha b
    rcases hs with hs | hs
    · obtain ⟨b, hb⟩ := exists_int_gt (-(a * t))
      exact (hs (.ofAdd ![a, b]) (show (0 : ℝ) < a * t + b by linarith) (h1 b)).elim
    · obtain ⟨b, hb⟩ := exists_int_lt (-(a * t))
      refine (hs (.ofAdd ![a, b])⁻¹ ?_ (by simpa only [map_inv] using h1 b)).elim
      change (0 : ℝ) < ((-a : ℤ) : ℝ) * t + (-b : ℤ)
      push_cast
      linarith

/-- If the elements `c ^ a * h ^ b` with `0 < a * t + b` are positive, then the slope is `t`. -/
theorem IsConeSlope.eq_coe (hs : IsConeSlope P ψ s) {t : ℝ}
    (ht : ∀ a b : ℤ, 0 < a * t + b → ψ (.ofAdd ![1, 0]) ^ a * ψ (.ofAdd ![0, 1]) ^ b ∈ P) :
    s = (t : ℝ) := by
  have h1 : ∀ a b : ℤ, 0 < a * t + b → ψ (.ofAdd ![a, b]) ∈ P := fun a b hab => by
    rw [map_eq_zpow_mul_zpow]
    exact ht a b hab
  have h2 : ∀ a b : ℤ, a * t + b < 0 → (ψ (.ofAdd ![a, b]))⁻¹ ∈ P := fun a b hab => by
    have h3 := h1 (-a) (-b) (by push_cast; linarith)
    rwa [← map_inv, show (.ofAdd ![a, b] : Lattice)⁻¹ = .ofAdd ![-a, -b] from
      Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)]
  induction s using OnePoint.rec with
  | infty =>
    rcases hs with hs | hs
    · obtain ⟨b, hb⟩ := exists_int_lt (-t)
      exact (hs (.ofAdd ![1, b]) Int.one_pos (h2 1 b (by push_cast; linarith))).elim
    · obtain ⟨b, hb⟩ := exists_int_gt (-t)
      exact (hs (.ofAdd ![1, b]) Int.one_pos (h1 1 b (by push_cast; linarith))).elim
  | coe r =>
    rcases hs with hs | hs
    · by_contra hrt
      have hrt : r - t ≠ 0 := sub_ne_zero.2 fun h => hrt (h ▸ rfl)
      obtain ⟨a, ha⟩ : ∃ a : ℤ, 1 < a * (r - t) := by
        rcases hrt.lt_or_gt with h | h
        · obtain ⟨a, ha⟩ := exists_int_lt (1 / (r - t))
          exact ⟨a, by rwa [lt_div_iff_of_neg h] at ha⟩
        · obtain ⟨a, ha⟩ := exists_int_gt (1 / (r - t))
          exact ⟨a, by rwa [div_lt_iff₀ h] at ha⟩
      have h3 := Int.lt_floor_add_one (-(a * r))
      have h4 := Int.floor_le (-(a * r))
      refine hs (.ofAdd ![a, ⌊-(a * r)⌋ + 1]) ?_ (h2 _ _ ?_)
      · change (0 : ℝ) < a * r + (⌊-(a * r)⌋ + 1 : ℤ)
        push_cast
        linarith
      · push_cast
        linarith
    · exact (hs (.ofAdd ![0, 1]) (by change (0 : ℝ) < (0 : ℤ) * r + (1 : ℤ); simp)
        (h1 0 1 (by simp))).elim

/-- The order opposite to a left order has the same slopes. -/
theorem isConeSlope_inv : IsConeSlope {g | g⁻¹ ∈ P} ψ s ↔ IsConeSlope P ψ s := by
  unfold IsConeSlope
  simp only [mem_ofPred_eq, inv_inv]
  exact or_comm

/-- Every order has a slope along every torus. -/
theorem exists_isConeSlope (hP : IsPositiveCone P) (ψ : Lattice →* G) :
    ∃ s, IsConeSlope P ψ s := by
  set c := ψ (.ofAdd ![1, 0]) with hc
  set h := ψ (.ofAdd ![0, 1]) with hh
  wlog hP' : h ∈ P ∨ h = 1 generalizing P
  · obtain ⟨s, hs⟩ := this (isPositiveCone_inv hP) (by
      have := hP.2.2.2 h
      simp only [mem_ofPred_eq]
      tauto)
    exact ⟨s, isConeSlope_inv.1 hs⟩
  have hch : Commute c h := (Commute.all _ _).map ψ
  have hv : ∀ v, v ∈ side ∞ ↔ 0 < v.toAdd 0 := fun v => Iff.rfl
  rcases hP' with hP' | hP'
  · by_cases hc' : c ∈ hull hP hP'
    · obtain ⟨f, -, -, hf⟩ := exists_units hP (c := ![c, c⁻¹, 1]) hP' (fun j => by
        fin_cases j
        · exact hc'
        · exact inv_mem hc'
        · exact one_mem _) (by simp)
      refine ⟨(CircleDeg1Lift.translationNumber (f 0) : ℝ), Or.inl fun v h1 => hP.2.2.1 _ ?_⟩
      rw [map_eq_zpow_mul_zpow]
      exact hf 0 _ _ h1
    · obtain ⟨a, ha, h1⟩ := exists_zpow_mem hP hch hP' hc'
      have h2 : ∀ (n : ℕ) (b : ℤ), ((c ^ a) ^ (n + 1) * h ^ b)⁻¹ ∈ P := fun n => by
        induction n with
        | zero => simpa using h1
        | succ n ih =>
          intro b
          rw [pow_succ, mul_assoc, mul_inv_rev]
          exact hP.1 _ (h1 b) _ (by simpa using ih 0)
      refine ⟨∞, ha.symm.imp (fun ha v h3 => ?_) fun ha v h3 => ?_⟩
      all_goals
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg_of_le ((hv v).1 h3))
        have h4 : v.toAdd 0 = (n + 1 : ℕ) := by
          push_cast
          linarith
        rw [map_eq_zpow_mul_zpow, h4, zpow_natCast]
      · have h5 := h2 n (-v.toAdd 1)
        rw [ha, zpow_neg_one, inv_pow, zpow_neg, ← mul_inv_rev, inv_inv,
          ← (hch.pow_left _).zpow_right _ |>.eq] at h5
        exact hP.2.2.1 _ h5
      · have h5 := h2 n (v.toAdd 1)
        rw [ha, zpow_one] at h5
        exact fun h6 => hP.2.2.1 _ h6 h5
  · refine ⟨∞, (zpow_sign hP c).imp (fun h1 v h2 => ?_) fun h1 v h2 => ?_⟩ <;>
    · rw [map_eq_zpow_mul_zpow, ← hh, hP', one_zpow, mul_one]
      exact h1 _ h2

/-- **The slopes of a left order fit together round a pair of pants.** -/
theorem isCoherent_of_isConeSlope (hP : IsPositiveCone P) {p : PantsGroup →* G} (hp : p ≠ 1)
    {F : Set (Fin 3)} (hF : ∀ j ∈ F, ∃ v : Lattice, v.toAdd 0 ≠ 0 ∧ p (peripheral j v) = 1)
    {s : Fin 3 → OnePoint ℝ} (hs : ∀ j, IsConeSlope P (p.comp (peripheral j)) (s j)) :
    IsCoherent F s := by
  wlog hh : p (1, .ofAdd 1) ∈ P ∨ p (1, .ofAdd 1) = 1 generalizing P
  · refine this (isPositiveCone_inv hP) (fun j => isConeSlope_inv.2 (hs j)) ?_
    have := hP.2.2.2 (p (1, .ofAdd 1))
    simp only [mem_ofPred_eq]
    tauto
  set h := p (1, .ofAdd 1) with hhd
  set c : Fin 3 → G := fun j => p (boundaryWord j, 1) with hcd
  have hψ : ∀ j, ∀ v : Lattice, p.comp (peripheral j) v = c j ^ v.toAdd 0 * h ^ v.toAdd 1 :=
    fun j v => by
      rw [hcd, hhd, ← map_zpow, ← map_zpow, ← map_mul, MonoidHom.comp_apply]
      congr 1
      simp [peripheral, ← ofAdd_zsmul]
  have hcj : ∀ j, p.comp (peripheral j) (.ofAdd ![1, 0]) = c j := fun j => by simp [hψ]
  have hhj : ∀ j, p.comp (peripheral j) (.ofAdd ![0, 1]) = h := fun j => by simp [hψ]
  have hc : ∀ j, Commute (c j) h := fun j =>
    (show Commute (boundaryWord j, (1 : Multiplicative ℤ)) (1, .ofAdd 1) from
      Prod.ext (by simp) (by simp)).map p
  have hmul : c 0 * c 1 * c 2 = 1 := by
    rw [hcd, ← map_mul, ← map_mul, ← map_one p]
    congr 1
    simp [boundaryWord]
  -- a subgroup that contains two of the elements `c j` contains the third one
  have key : ∀ D : Subgroup G, (∃ j, c j ∉ D) → ∃ i j, i ≠ j ∧ c i ∉ D ∧ c j ∉ D := fun D hD => by
    by_contra! h2
    obtain ⟨i, hi⟩ := hD
    refine hi ?_
    have h3 : ∀ j, i ≠ j → c j ∈ D := fun j hij => h2 i j hij hi
    fin_cases i
    · have := D.inv_mem (D.mul_mem (h3 1 (by decide)) (h3 2 (by decide)))
      rwa [← eq_inv_of_mul_eq_one_left (by rwa [← mul_assoc])] at this
    · have := D.mul_mem (D.inv_mem (h3 0 (by decide))) (D.inv_mem (h3 2 (by decide)))
      rwa [← eq_mul_inv_of_mul_eq (eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc]))] at this
    · have := D.inv_mem (D.mul_mem (h3 0 (by decide)) (h3 1 (by decide)))
      rwa [← eq_inv_of_mul_eq_one_right hmul] at this
  -- two tori have the fibre as their slope
  have key2 : (∃ i j, i ≠ j ∧ (∃ a : ℤ, ∀ b : ℤ, (c i ^ a * h ^ b)⁻¹ ∈ P) ∧
      ∃ a : ℤ, ∀ b : ℤ, (c j ^ a * h ^ b)⁻¹ ∈ P) → IsCoherent F s := by
    rintro ⟨i, j, hij, ⟨a, ha⟩, b, hb⟩
    exact Or.inl ⟨i, j, hij, (hs i).eq_infty (by rwa [hcj, hhj]),
      (hs j).eq_infty (by rwa [hcj, hhj])⟩
  rcases hh with hh | hh
  · by_cases hD : ∀ j, c j ∈ hull hP hh
    · obtain ⟨f, hf, hfh, hft⟩ := exists_units hP hh hD hmul
      have hF' : ∀ j ∈ F, ∃ a b : ℤ, a ≠ 0 ∧ f j ^ a = CircleDeg1Lift.translate (.ofAdd (b : ℝ)) :=
        fun j hj => by
          obtain ⟨v, hv, h1⟩ := hF j hj
          refine ⟨v.toAdd 0, -v.toAdd 1, hv, hfh j _ _ ?_⟩
          rw [zpow_neg, eq_inv_iff_mul_eq_one, ← hψ]
          exact h1
      exact Or.inr ⟨fun j => CircleDeg1Lift.translationNumber (f j),
        fun j => (hs j).eq_coe (by rw [hcj, hhj]; exact hft j), hasUnitBound_of_mul_eq_one hf hF',
        hasUnitBound_neg_of_mul_eq_one hf hF'⟩
    · push Not at hD
      obtain ⟨i, j, hij, hi, hj⟩ := key _ hD
      exact key2 ⟨i, j, hij, (exists_zpow_mem hP (hc i) hh hi).imp fun _ h => h.2,
        (exists_zpow_mem hP (hc j) hh hj).imp fun _ h => h.2⟩
  · have h1 : ∃ j, c j ∉ (⊥ : Subgroup G) := by
      by_contra! h1
      simp only [Subgroup.mem_bot] at h1
      have h2 : p.comp (MonoidHom.inl _ _) = 1 := FreeGroup.ext_hom _ _ fun i => by
        fin_cases i
        · exact h1 1
        · exact h1 2
      have h3 : p.comp (MonoidHom.inr _ _) = 1 := MonoidHom.ext_mint hh
      refine hp (MonoidHom.ext fun x => ?_)
      rw [← Prod.fst_mul_snd x, map_mul]
      exact (congrArg₂ (· * ·) (DFunLike.congr_fun h2 x.1) (DFunLike.congr_fun h3 x.2)).trans
        (mul_one 1)
    obtain ⟨i, j, hij, hi, hj⟩ := key ⊥ h1
    have h2 : ∀ i, c i ∉ (⊥ : Subgroup G) → ∃ a : ℤ, ∀ b : ℤ, (c i ^ a * h ^ b)⁻¹ ∈ P :=
      fun i hi => by
        rcases hP.2.2.2 (c i) with h3 | h3 | h3
        · exact (hi h3).elim
        · exact ⟨-1, by simpa [hh] using h3⟩
        · exact ⟨1, by simpa [hh] using h3⟩
    exact key2 ⟨i, j, hij, h2 i hi, h2 j hj⟩

end FurtherProofs.GraphManifold
