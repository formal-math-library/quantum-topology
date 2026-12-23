/-
Coefficients of longitude words depend only on the term that goes with their length.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.Comparison
import Canon.Lemmas.GroupTheory.MilnorCongruence.Deletion

/-!
# Coefficients at short words

The coefficient of a longitude word at a word `J` without repeated letters is already determined
modulo the term of the lower central series that goes with the length of `J`: delete every strand
that does not occur.

## Main results

* `FreeGroup.magnusSubwordCoeff_deleteWord`: coefficients after deleting a letter.
* `LinkHomotopy.magnusSubwordCoeff_eq_of_homotopic`.
-/

open Set Metric
open scoped unitInterval
open DiscStringLink (puncturedDisc IsArcSystem IsMeridianHom)

namespace FreeGroup

/-- A substitution that renames letters at the generators does so for every coefficient. -/
theorem magnusSubwordCoeff_rename {X Y : Type*} {φ : FreeGroup X →* FreeGroup Y} {f : Y → X}
    (h : ∀ x v, magnusSubwordCoeff v (φ (of x)) = magnusSubwordCoeff (v.map f) (of x))
    (g : FreeGroup X) (v : List Y) :
    magnusSubwordCoeff v (φ g) = magnusSubwordCoeff (v.map f) g := by
  induction g using FreeGroup.induction_on generalizing v with
  | C1 =>
    rw [_root_.map_one]
    rcases eq_or_ne v [] with rfl | hv
    · rw [List.map_nil, magnusCoeff_nil, magnusCoeff_nil]
    · rw [magnusCoeff_one hv, magnusCoeff_one (by simpa using hv)]
  | of x => exact h x v
  | inv_of x hx =>
    induction hl : v.length using Nat.strong_induction_on generalizing v with
    | _ l ih =>
      rcases eq_or_ne v [] with rfl | hv
      · rw [List.map_nil, magnusCoeff_nil, magnusCoeff_nil]
      rw [_root_.map_inv, magnusCoeff_inv hv, magnusCoeff_inv (by simpa using hv),
        List.length_map]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [← List.map_take, ← List.map_drop, ← _root_.map_inv, hx,
        ih _ (by
          have := List.length_pos_of_ne_nil hv
          rw [List.length_drop]; omega) _ rfl]
  | mul a b ha hb =>
    rw [_root_.map_mul, magnusCoeff_mul, magnusCoeff_mul, List.length_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.map_take, ← List.map_drop, ha, hb]

/-- The coefficients after deleting a letter are those at the words without that letter. -/
theorem magnusSubwordCoeff_deleteWord {n : ℕ} (k : Fin (n + 1)) (g : FreeGroup (Fin (n + 1)))
    (v : List (Fin n)) :
    magnusSubwordCoeff v (ReducedFreeGroup.deleteWord k g) =
      magnusSubwordCoeff (v.map k.succAbove) g := by
  refine magnusSubwordCoeff_rename (fun x v => ?_) g v
  rcases eq_or_ne v [] with rfl | hv
  · rw [List.map_nil, magnusCoeff_nil, magnusCoeff_nil]
  have hv' : v.map k.succAbove ≠ [] := by simpa using hv
  induction x using Fin.succAboveCases k with
  | x =>
    rw [ReducedFreeGroup.deleteWord_self, magnusCoeff_one hv, magnusCoeff_of, if_neg hv', if_neg]
    intro h
    obtain ⟨a, -, ha⟩ := List.mem_map.1 (h ▸ List.mem_singleton_self k)
    exact Fin.succAbove_ne k a ha
  | p i =>
    rw [ReducedFreeGroup.deleteWord_succAbove, magnusCoeff_of, magnusCoeff_of, if_neg hv,
      if_neg hv']
    exact if_congr ((List.map_injective_iff.2 Fin.succAbove_right_injective).eq_iff
      (b := [i])).symm rfl rfl

end FreeGroup

noncomputable section

namespace LinkHomotopy

/-- **Longitude words modulo the term that goes with the length of a word have the same
coefficient at it.** -/
theorem magnusSubwordCoeff_eq_of_homotopic : ∀ {n : ℕ} {p : Fin n → ℂ} (_ : ∀ i, ‖p i‖ < 1)
    {b : puncturedDisc p} (_ : ‖(b : ℂ)‖ = 1) {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (_ : IsMeridianHom a e)
    {c c' : Config p} (_ : ∀ i t, ‖(c.path i t).1‖ < 1) (_ : ∀ i t, ‖(c'.path i t).1‖ < 1)
    (_ : c.Homotopic c') {J : List (Fin n)} {j : Fin n} (_ : (J ++ [j]).Nodup) {N : ℕ}
    (_ : J.length ≤ N) {w w' : FreeGroup (Fin n)} {δ δ' : Path (b : ℂ) b}
    (hδ : ∀ t, δ t ∈ puncturedDisc p) (hδ' : ∀ t, δ' t ∈ puncturedDisc p)
    (_ : e w = Plane.loopClass δ hδ) (_ : e w' = Plane.loopClass δ' hδ')
    (_ : c.IsLongitudeWord j (Plane.arcPath ha j) δ N)
    (_ : c'.IsLongitudeWord j (Plane.arcPath ha j) δ' N),
    FreeGroup.magnusSubwordCoeff J w = FreeGroup.magnusSubwordCoeff J w'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    j.elim0
  | m + 1, p, hp, b, hb, a, ha, e, he, c, c', hc, hc', h, J, j, hnd, N, hN, w, w', δ, δ', hδ, hδ',
      hw, hw', hlong, hlong' => by
    by_cases hall : ∀ i, i ∈ J ++ [j]
    · have hlen : m ≤ J.length := by
        have := (List.toFinset_card_of_nodup hnd).symm.trans
          (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hall i)))
        simp only [List.length_append, List.length_singleton, Finset.card_univ,
          Fintype.card_fin] at this
        omega
      have hd := mk_deleteWord_eq_of_homotopic hp hb ha he hc hc' h j hδ hδ' hw hw'
        (hlong.anti (hlen.trans hN)) (hlong'.anti (hlen.trans hN))
      rw [List.nodup_append] at hnd
      exact (ReducedFreeGroup.mk_deleteWord_eq_iff j).1 hd J hnd.1
        fun hj => hnd.2.2 j hj j (by simp) rfl
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := k) fun e => hk (e ▸ by simp)
    obtain ⟨J', rfl⟩ : J ∈ range (List.map k.succAbove) := by
      rw [Set.range_list_map]
      exact fun i hi => Fin.exists_succAbove_eq fun e => hk (List.mem_append_left _ (e ▸ hi))
    have hnd' : (J' ++ [j']).Nodup := by
      refine List.Nodup.of_map k.succAbove ?_
      simpa [List.map_append] using hnd
    obtain ⟨e', he', hdel⟩ := Plane.exists_isMeridianHom_delete ha he k
      (bq := ⟨b, Plane.puncturedDisc_subset p _ b.2⟩) rfl
    rw [← FreeGroup.magnusSubwordCoeff_deleteWord, ← FreeGroup.magnusSubwordCoeff_deleteWord]
    exact magnusSubwordCoeff_eq_of_homotopic (n := m) (p := fun i => p (k.succAbove i))
      (fun _ => hp _)
      (b := ⟨b, Plane.puncturedDisc_subset p _ b.2⟩) hb
      (Plane.isArcSystem_comp ha Fin.succAbove_right_injective) he'
      (c := c.restrict k.succAbove Fin.succAbove_right_injective)
      (c' := c'.restrict k.succAbove Fin.succAbove_right_injective)
      (fun i t => hc _ t) (fun i t => hc' _ t) (h.restrict _ _) hnd'
      (by simpa using hN) _ _ (hdel w δ hδ hw) (hdel w' δ' hδ' hw')
      (hlong.restrict Fin.succAbove_right_injective rfl fun t => rfl)
      (hlong'.restrict Fin.succAbove_right_injective rfl fun t => rfl)

end LinkHomotopy

end
