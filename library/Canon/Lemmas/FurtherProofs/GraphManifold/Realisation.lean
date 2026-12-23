/-
Homeomorphisms of the line with prescribed translation numbers and product one.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Triangle

/-!
# Homeomorphisms with prescribed translation numbers

Slopes that fit together round a pair of pants times a circle belong to an action on the line, where
the fibre is the translation by one.  The boundary curves of the pair of pants have the slopes as
translation numbers, and those that are filled are conjugate to translations.

## Main definition

* `GraphManifold.rescale`: the lift of a map of the circle to a finite cover.

## Main result

* `GraphManifold.IsCoherent.exists_mul_mul_eq_one`
-/

open CircleDeg1Lift Filter

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The lifts to the `m`-fold cover of the circle, which is given the length one. -/
def rescale {m : ℕ} (hm : 0 < m) : CircleDeg1Lift →* CircleDeg1Lift where
  toFun f := ⟨⟨fun x => f (m * x) / m, fun x y hxy => by
    have := f.monotone (mul_le_mul_of_nonneg_left hxy m.cast_nonneg)
    exact div_le_div_of_nonneg_right this m.cast_nonneg⟩, fun x => by
      have h0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      change f (m * (x + 1)) / m = f (m * x) / m + 1
      rw [mul_add, mul_one, map_add_nat, add_div, div_self h0]⟩
  map_one' := CircleDeg1Lift.ext fun x => mul_div_cancel_left₀ x (Nat.cast_ne_zero.2 hm.ne')
  map_mul' f g := CircleDeg1Lift.ext fun x => by
    change f (g (m * x)) / m = f (m * (g (m * x) / m)) / m
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')]

variable {F : Set (Fin 3)} {t : Fin 3 → ℝ} {m : ℕ}

theorem rescale_apply (hm : 0 < m) (f : CircleDeg1Lift) (x : ℝ) :
    rescale hm f x = f (m * x) / m :=
  rfl

theorem translationNumber_rescale (hm : 0 < m) (f : CircleDeg1Lift) :
    translationNumber (rescale hm f) = translationNumber f / m := by
  refine tendsto_nhds_unique (tendsto_translation_number₀ _)
    (((tendsto_translation_number₀ f).div_const (m : ℝ)).congr fun n => ?_)
  rw [← map_pow, rescale_apply, mul_zero, div_right_comm]

theorem map_rescale_translate (hm : 0 < m) (a : ℝ) :
    Units.map (rescale hm) (translate (.ofAdd a)) = translate (.ofAdd (a / m)) :=
  Units.ext <| CircleDeg1Lift.ext fun x => by
    change (a + m * x) / m = a / m + x
    rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne')]

theorem commute_translate_intCast (n : ℤ) (h : CircleDeg1Liftˣ) :
    Commute (translate (.ofAdd (n : ℝ))) h :=
  Units.ext <| CircleDeg1Lift.ext fun x => ((h : CircleDeg1Lift).map_int_add n x).symm

/-- The case of numbers with negative sum. -/
theorem exists_mul_mul_eq_one_of_sum_neg (ht : ∑ j, t j < 0) (h : HasUnitBound F (-t)) :
    ∃ f : Fin 3 → CircleDeg1Liftˣ, f 0 * f 1 * f 2 = 1 ∧
      (∀ j, translationNumber (f j) = t j) ∧
        ∀ j ∈ F, ∃ h : CircleDeg1Liftˣ, f j = h * translate (.ofAdd (t j)) * h⁻¹ := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have ha' : (a 0 + a 1 + a 2 : ℝ) = 1 := by
    rw [Fin.sum_univ_three] at ha
    exact_mod_cast ha
  rw [Fin.sum_univ_three] at ht
  have hs : ∀ j, 0 ≤ a j + m * t j ∧ (j ∈ F → 0 < a j + m * t j) := fun j => by
    have h1 := hle j
    rw [Pi.neg_apply, mul_neg] at h1
    exact ⟨by linarith [h1.1], fun hj => by linarith [h1.2 hj]⟩
  obtain ⟨e₀, e₁, e₂, he, h₀, h₁, h₂⟩ := exists_mul_mul_eq_translate (hs 0).1 (hs 1).1 (hs 2).1 (by
    nlinarith [mul_pos hm0 (neg_pos.2 ht)])
  let e : Fin 3 → CircleDeg1Liftˣ := ![e₀, e₁, e₂]
  have hr : ∀ j, IsRotationAbout (e j) (a j + m * t j) := by
    simp [Fin.forall_fin_succ, e, h₀, h₁, h₂]
  have hsub : ∀ j, translate (.ofAdd (a j + m * t j)) * translate (.ofAdd (-a j : ℝ)) =
      translate (.ofAdd (m * t j)) := fun j => by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel_comm]
  have hc : ∀ j (x : CircleDeg1Liftˣ), Commute (translate (.ofAdd (-a j : ℝ))) x := fun j x => by
    exact_mod_cast commute_translate_intCast (-a j) x
  refine ⟨fun j => Units.map (rescale hm) (e j * translate (.ofAdd (-a j : ℝ))), ?_, fun j => ?_,
    fun j hj => ?_⟩
  · have h1 : e 0 * e 1 * e 2 = translate (.ofAdd 1) := he
    rw [← map_mul, ← map_mul, (hc 0 _).mul_mul_mul_comm,
      ((hc 0 _).mul_left (hc 1 _)).mul_mul_mul_comm, h1, ← map_mul, ← map_mul, ← map_mul,
      ← ofAdd_add, ← ofAdd_add, ← ofAdd_add, ← ha']
    ring_nf
    simp
  · have h1 : translationNumber (e j * translate (.ofAdd (-a j : ℝ)) : CircleDeg1Liftˣ) =
        m * t j := by
      rw [Units.val_mul, translationNumber_mul_of_commute, (hr j).1, translationNumber_translate]
      · ring
      · exact congrArg Units.val (hc j (e j)).symm
    exact (translationNumber_rescale hm _).trans (by rw [h1, mul_div_cancel_left₀ _ hm0.ne'])
  · obtain ⟨h, hh⟩ := (hr j).2 ((hs j).2 hj).ne'
    refine ⟨Units.map (rescale hm) h, ?_⟩
    have h1 : e j * translate (.ofAdd (-a j : ℝ)) = h * translate (.ofAdd (m * t j)) * h⁻¹ := by
      rw [hh, mul_assoc, ← (hc j _).eq, ← hsub, ← mul_assoc, ← mul_assoc]
    beta_reduce
    rw [h1, map_mul, map_mul, map_rescale_translate, map_inv, mul_div_cancel_left₀ _ hm0.ne']

/-- **Coherent slopes belong to an action on the line.** -/
theorem IsCoherent.exists_mul_mul_eq_one (h : IsCoherent F fun j => (t j : OnePoint ℝ)) :
    ∃ f : Fin 3 → CircleDeg1Liftˣ, f 0 * f 1 * f 2 = 1 ∧
      (∀ j, translationNumber (f j) = t j) ∧
        ∀ j ∈ F, ∃ h : CircleDeg1Liftˣ, f j = h * translate (.ofAdd (t j)) * h⁻¹ := by
  rw [isCoherent_coe_iff] at h
  rcases lt_trichotomy (∑ j, t j) 0 with h0 | h0 | h0
  · exact exists_mul_mul_eq_one_of_sum_neg h0 (h.2 h0)
  · refine ⟨fun j => translate (.ofAdd (t j)), ?_, fun j => translationNumber_translate _,
      fun j _ => ⟨1, by simp⟩⟩
    rw [← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add, ← Fin.sum_univ_three, h0, ofAdd_zero,
      map_one]
  · obtain ⟨f, hf, h1, h2⟩ := exists_mul_mul_eq_one_of_sum_neg (t := -(t ∘ Fin.rev))
      (F := Fin.rev ⁻¹' F) (by
        have h1 := Equiv.sum_comp Fin.revPerm t
        simp only [Fin.revPerm_apply] at h1
        simp [h1, h0]) (by
        rw [neg_neg]
        exact (h.1 h0).comp_perm Fin.revPerm)
    refine ⟨fun j => (f j.rev)⁻¹, ?_, fun j => ?_, fun j hj => ?_⟩
    · have h3 := congrArg (·⁻¹) hf
      simpa [mul_assoc] using h3
    · rw [translationNumber_units_inv, h1]
      simp
    · obtain ⟨h, hh⟩ := h2 j.rev (by simpa using hj)
      refine ⟨h, ?_⟩
      beta_reduce
      rw [hh]
      simp [mul_assoc, ← map_inv, ← ofAdd_neg]

end FurtherProofs.GraphManifold
