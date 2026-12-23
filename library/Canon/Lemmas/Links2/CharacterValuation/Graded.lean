import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rings graded by a real character

Let `u` be a homomorphism from a group `G` to the multiplicative monoid of a division ring `D`, let
`E` be a division ring in `D` that is normalised by `G` and contains the kernel of a real character
`φ` of `G`. The finite sums of products `e * u g` with `e` in `E` form a ring, graded by the values
of `φ`. It satisfies the condition of Ore, because the dimension over `E` of the sums with degrees
in a finite set grows polynomially.
-/

namespace Published2.CharacterValuation

open scoped Pointwise

variable {G D : Type*} [Group G] [DivisionRing D]

/-- The division ring `E` is normalised by the elements of `G` and contains those of degree zero. -/
structure IsGraded (E : Subfield D) (u : G →* D) (φ : G →* Multiplicative ℝ) : Prop where
  conj_mem : ∀ g, ∀ e ∈ E, u g * e * u g⁻¹ ∈ E
  mem_of_ker : ∀ g ∈ φ.ker, u g ∈ E

/-- The finite sums of products `e * u g` with `e` in `E` and `φ g` in `S`. -/
def part (E : Subfield D) (u : G →* D) (φ : G →* Multiplicative ℝ) (S : Set ℝ) : Submodule E D :=
  Submodule.span E {a | ∃ g, (φ g).toAdd ∈ S ∧ a = u g}

variable {E : Subfield D} {u : G →* D} {φ : G →* Multiplicative ℝ}

theorem part_mono {S T : Set ℝ} (h : S ⊆ T) : part E u φ S ≤ part E u φ T :=
  Submodule.span_mono fun _ ⟨g, hg, ha⟩ => ⟨g, h hg, ha⟩

theorem mul_mem_part (h : IsGraded E u φ) {S T : Set ℝ} {a b : D} (ha : a ∈ part E u φ S)
    (hb : b ∈ part E u φ T) : a * b ∈ part E u φ (S + T) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g', hg', rfl⟩ := hb
      exact Submodule.subset_span ⟨g * g', ⟨_, hg, _, hg', by simp⟩, (map_mul u g g').symm⟩
    | zero => simp
    | add b b' _ _ hb hb' => simpa only [mul_add] using Submodule.add_mem _ hb hb'
    | smul e b _ hb =>
      have : u g * (e • b) = (⟨_, h.conj_mem g e e.2⟩ : E) • (u g * b) := by
        change u g * (e * b) = u g * e * u g⁻¹ * (u g * b)
        rw [mul_assoc, mul_assoc, ← mul_assoc (u g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hb
  | zero => simp
  | add a a' _ _ ha ha' => simpa only [add_mul] using Submodule.add_mem _ ha ha'
  | smul e a _ ha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ ha

/-- An element of the group of each degree that occurs. -/
noncomputable def representative (φ : G →* Multiplicative ℝ) : ℝ → G :=
  Function.invFun fun g => (φ g).toAdd

theorem representative_eq {t : ℝ} (ht : t ∈ Set.range fun g => (φ g).toAdd) :
    (φ (representative φ t)).toAdd = t :=
  Function.invFun_eq ht

/-- Elements of the same degree differ by a factor in `E`, so that the representatives of the
degrees generate. -/
theorem part_le_span (h : IsGraded E u φ) (S : Set ℝ) : part E u φ S ≤ Submodule.span E
    ((fun t => u (representative φ t)) '' (S ∩ Set.range fun g => (φ g).toAdd)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  set g' := representative φ (φ g).toAdd
  have hg' : φ g' = φ g := representative_eq (φ := φ) ⟨g, rfl⟩
  have hker : g * g'⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg', mul_inv_cancel]
  have e : u g = (⟨_, h.mem_of_ker _ hker⟩ : E) • u g' := by
    change u g = u (g * g'⁻¹) * u g'
    rw [← map_mul, inv_mul_cancel_right]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hg, g, rfl⟩, rfl⟩)

theorem part_finset_le_span (h : IsGraded E u φ) (S : Finset ℝ) :
    part E u φ S ≤ Submodule.span E ((fun t => u (representative φ t)) '' S) :=
  (part_le_span h S).trans (Submodule.span_mono (Set.image_mono Set.inter_subset_left))

theorem finite_part (h : IsGraded E u φ) (S : Finset ℝ) : Module.Finite E (part E u φ S) := by
  have := FiniteDimensional.span_of_finite E
    (S.finite_toSet.image fun t => u (representative φ t))
  exact Submodule.finiteDimensional_of_le (part_finset_le_span h S)

theorem finrank_part_le (h : IsGraded E u φ) (S : Finset ℝ) :
    Module.finrank E (part E u φ S) ≤ S.card := by
  classical
  have := FiniteDimensional.span_of_finite E
    (S.finite_toSet.image fun t => u (representative φ t))
  refine (Submodule.finrank_mono (part_finset_le_span h S)).trans ?_
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

/-- A finite sum has finitely many degrees. -/
theorem exists_finset_mem_part {a : D} (ha : a ∈ part E u φ Set.univ) :
    ∃ S : Finset ℝ, a ∈ part E u φ S := by
  classical
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, -, rfl⟩ := ha
    exact ⟨{(φ g).toAdd}, Submodule.subset_span ⟨g, by simp, rfl⟩⟩
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨S, hS⟩ := ha
    obtain ⟨T, hT⟩ := hb
    exact ⟨S ∪ T, Submodule.add_mem _ (part_mono (by simp) hS) (part_mono (by simp) hT)⟩
  | smul e a _ ha =>
    obtain ⟨S, hS⟩ := ha
    exact ⟨S, Submodule.smul_mem _ _ hS⟩

open Classical in
/-- The sums of `n` elements of a finite set of real numbers. -/
private noncomputable def sums (T : Finset ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n + 1 => sums T n + T

/-- The number of these sums grows polynomially. -/
private theorem card_sums_le (T : Finset ℝ) (n : ℕ) : (sums T n).card ≤ (n + 1) ^ T.card := by
  classical
  have key (a) (ha : a ∈ sums T n) : ∃ c : T → ℕ, (∀ t, c t ≤ n) ∧ a = ∑ t, (c t : ℝ) * t := by
    induction n generalizing a with
    | zero => exact ⟨0, by simp, by simpa [sums] using ha⟩
    | succ n ih =>
      obtain ⟨b, hb, t, ht, rfl⟩ := Finset.mem_add.1 ha
      obtain ⟨c, hc, rfl⟩ := ih b hb
      refine ⟨c + Pi.single ⟨t, ht⟩ 1, fun t' => Nat.add_le_add (hc t') ?_, ?_⟩
      · by_cases h : t' = ⟨t, ht⟩
        · subst h
          simp
        · simp [h]
      · simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hsub : sums T n ⊆ Finset.univ.image fun c : T → Fin (n + 1) => ∑ t, ((c t : ℕ) : ℝ) * t := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := key a ha
    exact Finset.mem_image.2 ⟨fun t => ⟨c t, Nat.lt_succ_of_le (hc t)⟩, Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- The condition of Ore: two nonzero finite sums have a nonzero common left multiple. -/
theorem exists_mul_eq_mul (h : IsGraded E u φ) {x y : D} (hx : x ∈ part E u φ Set.univ)
    (hy : y ∈ part E u φ Set.univ) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ p ∈ part E u φ Set.univ, ∃ q ∈ part E u φ Set.univ, p ≠ 0 ∧ p * x = q * y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS⟩ := exists_finset_mem_part hx
  obtain ⟨S', hS'⟩ := exists_finset_mem_part hy
  set T := S ∪ S'
  let V (n : ℕ) : Submodule E D := part E u φ (sums T n)
  have hV (n) (a) (ha : a ∈ part E u φ T) (b) (hb : b ∈ V n) : b * a ∈ V (n + 1) := by
    have := mul_mem_part h hb ha
    rwa [← Finset.coe_add] at this
  have hfin (n) : Module.Finite E (V n) := finite_part h _
  have step (n) : 2 * Module.finrank E (V n) ≤ Module.finrank E (V (n + 1)) := by
    have inj (a : D) (ha : a ≠ 0) : Function.Injective (LinearMap.mulRight E a) :=
      fun _ _ e => mul_right_cancel₀ ha e
    set A := (V n).map (LinearMap.mulRight E x)
    set B := (V n).map (LinearMap.mulRight E y)
    have hA : Module.finrank E A = Module.finrank E (V n) :=
      ((V n).equivMapOfInjective _ (inj x hx0)).finrank_eq.symm
    have hB : Module.finrank E B = Module.finrank E (V n) :=
      ((V n).equivMapOfInjective _ (inj y hy0)).finrank_eq.symm
    have hAB : A ⊓ B = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
      by_contra hne
      refine hcon p (part_mono (Set.subset_univ _) hp) q (part_mono (Set.subset_univ _) hq)
        (fun hp0 => hne ?_) hpq.symm
      rw [hp0, map_zero]
    have hle : A ⊔ B ≤ V (n + 1) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact hV n x (part_mono (by simp [T]) hS) p hp
      · rintro _ ⟨p, hp, rfl⟩
        exact hV n y (part_mono (by simp [T]) hS') p hp
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB, finrank_bot, add_zero, hA, hB, ← two_mul] at this
    exact this ▸ Submodule.finrank_mono hle
  have pow (n) : 2 ^ n ≤ Module.finrank E (V n) := by
    induction n with
    | zero =>
      refine Submodule.one_le_finrank_iff.2 fun h0 => one_ne_zero (α := D) ?_
      rw [← Submodule.mem_bot E, ← h0, ← map_one u]
      exact Submodule.subset_span ⟨1, by simp [sums], rfl⟩
    | succ n ih => exact (pow_succ' 2 n).trans_le ((Nat.mul_le_mul_left 2 ih).trans (step n))
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt T.card (one_lt_two (α := ℝ))).eventually
    (gt_mem_nhds (one_half_pos (α := ℝ)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlim
  have h₁ := hN (N + 1) (Nat.le_succ N)
  have h₂ : (2 : ℝ) ^ N ≤ ((N + 1 : ℕ) : ℝ) ^ T.card := by
    exact_mod_cast (pow N).trans ((finrank_part_le h _).trans (card_sums_le T N))
  rw [div_lt_iff₀ (by positivity), pow_succ] at h₁
  linarith

theorem one_mem_part : (1 : D) ∈ part E u φ Set.univ :=
  Submodule.subset_span ⟨1, trivial, (map_one u).symm⟩

theorem mul_mem_part_univ (h : IsGraded E u φ) {a b : D} (ha : a ∈ part E u φ Set.univ)
    (hb : b ∈ part E u φ Set.univ) : a * b ∈ part E u φ Set.univ :=
  part_mono (Set.subset_univ _) (mul_mem_part h ha hb)

/-- Every element of the division ring that finite sums generate is a left fraction of two of
them. -/
theorem exists_mul_mem_part (h : IsGraded E u φ) {s : Set D} (hs : s ⊆ part E u φ Set.univ) {x : D}
    (hx : x ∈ Subfield.closure s) :
    ∃ z ∈ part E u φ Set.univ, z ≠ 0 ∧ z * x ∈ part E u φ Set.univ := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact ⟨1, one_mem_part, one_ne_zero, by simpa using hs hx⟩
  | one => exact ⟨1, one_mem_part, one_ne_zero, by simpa using one_mem_part⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, hz0, hzx⟩ := hx
    obtain ⟨w, hw, hw0, hwy⟩ := hy
    obtain ⟨p, hp, q, hq, hp0, hpq⟩ := exists_mul_eq_mul h hz hw hz0 hw0
    refine ⟨p * z, mul_mem_part_univ h hp hz, mul_ne_zero hp0 hz0, ?_⟩
    rw [mul_add, mul_assoc, hpq, mul_assoc]
    exact Submodule.add_mem _ (mul_mem_part_univ h hp hzx) (mul_mem_part_univ h hq hwy)
  | neg x _ hx =>
    obtain ⟨z, hz, hz0, hzx⟩ := hx
    exact ⟨z, hz, hz0, by simpa using hzx⟩
  | inv x _ hx =>
    obtain ⟨z, hz, hz0, hzx⟩ := hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨z, hz, hz0, by simp⟩
    · exact ⟨z * x, hzx, mul_ne_zero hz0 hx0, by rwa [mul_inv_cancel_right₀ hx0]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz, hz0, hzx⟩ := hx
    obtain ⟨w, hw, hw0, hwy⟩ := hy
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨z, hz, hz0, by simp⟩
    obtain ⟨p, hp, q, hq, hp0, hpq⟩ := exists_mul_eq_mul h hzx hw (mul_ne_zero hz0 hx0) hw0
    refine ⟨p * z, mul_mem_part_univ h hp hz, mul_ne_zero hp0 hz0, ?_⟩
    rw [← mul_assoc, mul_assoc p, hpq, mul_assoc]
    exact mul_mem_part_univ h hq hwy

end Published2.CharacterValuation
