/-
The congruence of the bundles of a configuration all whose classes are marked.
-/
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Configuration.LevelOne

/-!
# All classes marked

A word on `k` positions with all bundles of `n` strands and the decoration on each class is a
configuration with all classes marked; the congruence of its cumulant with that of single strands
at the powers reads, for the bundles, with the weights and the factors `z` split off.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.exists_cumulant_eq_levelOne_of_khat`.
-/

noncomputable section

namespace LMOV.Configuration

open Finset Congruence Cumulant

variable {R K : Type*} [CommRing R] [Field K] {P : Setting R} (f : R →+* K) {k : ℕ}
  {word : List (ℕ × Bool)} {lab : ℕ → ℕ}

/-- The weight of all classes marked. -/
theorem classWeight_allMarked (c : ℕ) :
    (Config.mk k word lab fun _ => true).classWeight P c =
      P.weight ^ ((((Finset.range k).filter fun p => lab p = c).card) - 1) := by
  rw [Config.classWeight, if_pos rfl]
  rfl

/-- **The congruence for the bundles** from that of the configuration with all classes marked. -/
theorem exists_cumulant_eq_levelOne_of_khat {N : ℕ}
    (hB : (Bundled.mk k word lab fun _ => 1).IsValid)
    (hN : (Bundled.mk k word lab fun _ => 1).strands ((range k).image lab) ≤ N)
    (h : ∃ y r : R,
      (Config.mk k word lab fun _ => true).khat (P.levelOne f) N ((range k).image lab) =
          f (skeinE P.s P.n ^ (2 * (((range k).image lab).card - 1)) * y) ∧
        (Config.mk k word lab fun _ => true).khat P N ((range k).image lab) =
          skeinE P.s P.n ^ (2 * (((range k).image lab).card - 1)) *
            ((P.n : R) ^ (((range k).image lab).card - 1) * y + skeinE P.s P.n ^ 2 * r))
    (hne : ((range k).image lab).Nonempty) :
    ∃ r : R, f ((∏ c ∈ (range k).image lab,
          P.weight ^ ((((Finset.range k).filter fun p => lab p = c).card) - 1)) *
        cumulant ((Bundled.mk k word lab fun _ => P.n).value P.s P.circle P.param N
          fun _ => P.deco) ((range k).image lab)) =
      (P.n : K) ^ (((range k).image lab).card - 1) *
          (f (skeinE P.s P.n) ^ ((range k).image lab).card *
            cumulant ((Bundled.mk k word lab fun _ => 1).value (P.levelOne f).s
              (P.levelOne f).circle (P.levelOne f).param N fun _ => 1) ((range k).image lab)) +
        f (skeinE P.s P.n ^ (2 * ((range k).image lab).card) * r) := by
  set C := Config.mk k word lab fun _ => true
  have hA : (range k).image lab ⊆ C.classes := subset_rfl
  obtain ⟨y, r, h1, hP⟩ := h
  rw [Config.khat_eq_mul_cumulant C _ hA] at h1 hP
  simp only [C, classWeight_allMarked] at h1 hP
  have hw : (P.levelOne f).weight = 1 := rfl
  simp only [hw, one_pow, prod_const_one, one_mul] at h1
  have hsmul := (Bundled.isMultilinearMoments_value (P.levelOne f).s (P.levelOne f).circle
    (P.levelOne f).param hB hN).cumulant_smul subset_rfl
    (fun _ => skeinZ (P.levelOne f).s)
    (fun _ => skeinZ (P.levelOne f).s • 1) (fun _ => 1) fun _ _ => rfl
  have hd1 : C.bundledDeco (P.levelOne f) = fun _ => skeinZ (P.levelOne f).s • 1 :=
    funext fun c => dif_pos rfl
  have hdP : C.bundledDeco P = fun _ => P.deco := funext fun c => dif_pos rfl
  have e1 : f (skeinE P.s P.n) ^ ((range k).image lab).card *
      cumulant ((Bundled.mk k word lab fun _ => 1).value (P.levelOne f).s (P.levelOne f).circle
        (P.levelOne f).param N fun _ => 1) ((range k).image lab) =
      f (skeinE P.s P.n ^ (2 * (((range k).image lab).card - 1)) * y) := by
    rw [← h1, hd1, ← Setting.skeinZ_levelOne P f, ← prod_const]
    exact hsmul.symm
  refine ⟨r, ?_⟩
  rw [e1]
  have hl : 2 * ((range k).image lab).card = 2 * (((range k).image lab).card - 1) + 2 := by
    have := hne.card_pos
    omega
  rw [hdP] at hP
  refine (congrArg f hP).trans ?_
  rw [mul_add, map_add, hl, pow_add, mul_assoc (skeinE P.s P.n ^ _) (skeinE P.s P.n ^ 2)]
  congr 1
  simp only [map_mul, map_pow, map_natCast]
  ring

end LMOV.Configuration

end
