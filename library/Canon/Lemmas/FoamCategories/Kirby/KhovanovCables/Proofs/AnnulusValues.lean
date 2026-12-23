/-
Annuli of cables and the maps of their towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.AnnulusStages
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableEmbeddings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CoreDistance
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerStages
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PlaceMotions
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PlaceNames

/-!
# Annuli on towers and on drawn cables

The map of an annulus on the towers of a cable and its cobordism are proportional on labelled
states.

## Main results

* `FoamCat.KirbyColour.eventually_exists_arePlaces`: places for a new pair of parallels.
* `FoamCat.CableComparison.exists_common_birth`, `FoamCat.CableComparison.exists_common_death`.
-/

open CategoryTheory Filter
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold Topology

noncomputable section

namespace FoamCat

variable {r : ℕ} {m : Fin r → ℕ} {i : Fin r}

/-- **A new pair of parallels close to the core** finds places between the old ones. -/
theorem KirbyColour.eventually_exists_arePlaces {j : ℕ} (hj : j ≤ m i) {y : Parallel m → ℝ}
    (hy : ArePlaces y)
    (hside : ∀ l : Fin (m i), if (l : ℕ) < j then y ⟨i, l⟩ < 0 else 0 < y ⟨i, l⟩) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x : Parallel (addPair m i) → ℝ, ArePlaces x ∧
      (∀ a, x (newParallel i j a) = y a) ∧
        ∀ b, x (pairParallel hj b) = if b then Real.tan s else -Real.tan s := by
  have htan : Tendsto Real.tan (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt Real.tan 0 := Real.continuousAt_tan.2 (by simp)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < Real.tan s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with s hs
    exact Real.tan_pos_of_pos_of_lt_pi_div_two hs.1 hs.2
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l : Fin (m i), Real.tan s < |y ⟨i, l⟩| :=
    eventually_all.2 fun l => htan.eventually_lt_const (abs_pos.2 fun h => by
      have := hside l
      rw [h] at this
      split_ifs at this <;> exact lt_irrefl _ this)
  filter_upwards [hpos, hsmall] with s h0 hs
  refine ⟨fun b => (splitParallel hj b).elim y fun b => if b then Real.tan s else -Real.tan s,
    fun a b hab hlt => ?_, fun a => by simp [splitParallel_new], fun b => by
      simp [splitParallel_pair]⟩
  rcases exists_old_or_pair hj a with ⟨a, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases exists_old_or_pair hj b with ⟨b, rfl⟩ | ⟨v, rfl⟩ <;>
    simp only [splitParallel_new, splitParallel_pair, Sum.elim_inl, Sum.elim_inr]
  · refine hy a b hab (not_le.1 fun h => ?_)
    rcases h.lt_or_eq with h | h
    · exact lt_asymm hlt (newNumber_lt j (Eq.symm hab) h)
    · obtain rfl : b = a := parallel_ext (Eq.symm hab) h
      exact lt_irrefl _ hlt
  · obtain ⟨c, l⟩ := a
    obtain rfl : c = i := hab
    have h1 : newNumber c j ⟨c, l⟩ < if v then j + 1 else j := hlt
    have h2 := hside l
    have h3 := hs l
    rw [newNumber, if_pos rfl, skipPair] at h1
    have h4 : (l : ℕ) < j := by split_ifs at h1 <;> omega
    rw [if_pos h4] at h2
    rw [abs_of_neg h2] at h3
    split_ifs <;> linarith
  · obtain ⟨c, l⟩ := b
    obtain rfl : i = c := hab
    have h1 : (if u then j + 1 else j) < newNumber i j ⟨i, l⟩ := hlt
    have h2 := hside l
    have h3 := hs l
    rw [newNumber, if_pos rfl, skipPair] at h1
    have h4 : ¬(l : ℕ) < j := by split_ifs at h1 <;> omega
    rw [if_neg h4] at h2
    rw [abs_of_pos h2] at h3
    split_ifs <;> linarith
  · have h1 : (if u then j + 1 else j) < if v then j + 1 else j := hlt
    cases u <;> cases v <;> simp at h1 ⊢
    linarith
/-- There are places with the core between the parallels `j - 1` and `j` of each component. -/
theorem KirbyColour.exists_arePlaces_side (m : Fin r → ℕ) (i : Fin r) (j : ℕ) :
    ∃ y : Parallel m → ℝ, ArePlaces y ∧
      ∀ l : Fin (m i), if (l : ℕ) < j then y ⟨i, l⟩ < 0 else 0 < y ⟨i, l⟩ := by
  refine ⟨fun a => (a.2 : ℕ) - j + 1 / 2, fun a b _ h => ?_, fun l => ?_⟩
  · have : ((a.2 : ℕ) : ℝ) < (b.2 : ℕ) := Nat.cast_lt.2 h
    simpa using this
  · split_ifs with h
    · have : ((l : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) ≤ (l : ℕ) := by exact_mod_cast not_lt.1 h
      linarith

variable {k : Type} [Field k] [CharZero k] {T : FramedTangle r [] []} {S : CableSetting T}
  (C : FramedComparison k S m) (C' : FramedComparison k S (addPair m i))
  (t : Fin r → ℤ) {j : ℕ} (hj : j ≤ m i)
include hj

/-- **Annuli that are born**: the cobordism and a map of the towers are proportional. -/
theorem CableComparison.exists_common_birth
    {P : Knot.LinkCobordism (alternatingCable S.tube m) (alternatingCable S.tube (addPair m i))}
    (hP : IsPairBirth S.tube m i j P) :
    ∃ G : (S.tower t m k).1 ⟶ (S.tower t (addPair m i) k).1,
      S.marking.IsGeneratorMap .cup t t m (addPair m i) i j (S.towerAfter_stages t m)
          (S.towerAfter_stages t (addPair m i)) ((tangleClass k 0).map G) ∧
        HasCommonValue (X := S.cable (arePlaces_copyRadius (m := m)))
          (Y := S.cable (arePlaces_copyRadius (m := addPair m i))) P (C.isStateComparison t)
          (C'.states t) G := by
  obtain ⟨y, hy, hside⟩ := exists_arePlaces_side m i j
  obtain ⟨ρ, hρ, Ω, hcore, hΩ, hΩ'⟩ := S.exists_clear hy (i := i) fun l h => by
    have := hside l
    rw [h] at this
    split_ifs at this <;> exact lt_irrefl _ this
  obtain ⟨s, ⟨x, hx, hxy, hxs⟩, hs⟩ := ((eventually_exists_arePlaces hj hy hside).and
    (S.exists_birth_stages hj hy hside hρ hcore)).exists
  obtain ⟨V, W, B, G, E, hgap, ⟨M, hM, hB⟩, ⟨⟨F, F', hG, hF⟩, hcol⟩,
    ⟨Q, b, L, L', D, D', pre, post, hp, hE⟩, hiso⟩ := hs hx hxy hxs
  obtain ⟨C₁⟩ := S.nonempty_comparison k hy
  obtain ⟨C₂⟩ := S.nonempty_comparison k hx
  obtain ⟨R, hR⟩ := exists_isPlaceMotion S.tube (arePlaces_copyRadius (m := m)) hy
  obtain ⟨R', hR'⟩ := exists_isPlaceMotion S.tube hx (arePlaces_copyRadius (m := addPair m i))
  obtain ⟨Z, hZ, hv⟩ := exists_birth_value hj hxy C₁ C₂ t hM hF hcol hΩ
    (fun j s l up b hs _ => hΩ' j s l up b hs) hgap D D' hB hG hp hE
  have hv := ((C.hasCommonValue_placeMotion C₁ hR t).stack
    (hv.of_isotopicB (Knot.LinkCobordism.isotopic_stack_assoc B G E).symm)
    (C₂.isStateComparison t)).stack (C₂.hasCommonValue_placeMotion C' hR' t)
    (C'.isStateComparison t)
  rw [Category.id_comp, Category.comp_id] at hv
  exact ⟨Z, hZ, hv.of_isotopicB (hiso P R R' hP hR hR')⟩

/-- **Annuli that die**: the cobordism and a map of the towers are proportional. -/
theorem CableComparison.exists_common_death
    {P : Knot.LinkCobordism (alternatingCable S.tube (addPair m i)) (alternatingCable S.tube m)}
    (hP : IsPairDeath S.tube m i j P) :
    ∃ G : (S.tower t (addPair m i) k).1 ⟶ (S.tower t m k).1,
      S.marking.IsGeneratorMap .cap t t (addPair m i) m i j (S.towerAfter_stages t (addPair m i))
          (S.towerAfter_stages t m) ((tangleClass k 0).map G) ∧
        HasCommonValue (X := S.cable (arePlaces_copyRadius (m := addPair m i)))
          (Y := S.cable (arePlaces_copyRadius (m := m))) P (C'.isStateComparison t)
          (C.states t) G := by
  obtain ⟨y, hy, hside⟩ := exists_arePlaces_side m i j
  obtain ⟨ρ, hρ, Ω, hcore, hΩ, hΩ'⟩ := S.exists_clear hy (i := i) fun l h => by
    have := hside l
    rw [h] at this
    split_ifs at this <;> exact lt_irrefl _ this
  obtain ⟨s, ⟨x, hx, hxy, hxs⟩, hs⟩ := ((eventually_exists_arePlaces hj hy hside).and
    (S.exists_death_stages hj hy hside hρ hcore)).exists
  obtain ⟨V, W, E, G, B, hgap, ⟨M, hM, hB⟩, ⟨⟨F, F', hG, hF⟩, hcol⟩,
    ⟨Q, b, L, L', D, D', pre, post, hp, hE⟩, hiso⟩ := hs hx hxy hxs
  obtain ⟨C₁⟩ := S.nonempty_comparison k hy
  obtain ⟨C₂⟩ := S.nonempty_comparison k hx
  obtain ⟨R, hR⟩ := exists_isPlaceMotion S.tube (arePlaces_copyRadius (m := addPair m i)) hx
  obtain ⟨R', hR'⟩ := exists_isPlaceMotion S.tube hy (arePlaces_copyRadius (m := m))
  have hF := hF.symm
  rw [Equiv.coe_refl, Set.image_id] at hF
  obtain ⟨Z, hZ, hv⟩ := exists_death_value hj hxy C₁ C₂ t hM hF
    (fun y hy q q' hq hq' => (hcol y hy q' q hq' hq).symm) hΩ
    (fun j s l up b hs _ => hΩ' j s l up b hs) hgap D D' hB hG hp hE
  have hv := ((C'.hasCommonValue_placeMotion C₂ hR t).stack hv
    (C₁.isStateComparison t)).stack (C₁.hasCommonValue_placeMotion C hR' t)
    (C.isStateComparison t)
  rw [Category.id_comp, Category.comp_id] at hv
  exact ⟨Z, hZ, hv.of_isotopicB (hiso P R R' hP hR hR')⟩

end FoamCat

end
