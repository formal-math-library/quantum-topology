/-
The transitive factorisations of a permutation into transpositions.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Connected
import Canon.Lemmas.Perm.CycleWeight

/-!
# Transitive factorisations into transpositions

Let `σ` be a permutation whose cycles are labelled by `0, …, n` and have the lengths `w 0, …, w n`.
The words of transpositions with product `σ` have the series of factorisations of `w` as their
exponential series, and those whose letters generate a transitive group have its cumulant.

## Main definitions

* `GromovWitten.transitiveFactorizations`: the words of `r` transpositions with product `σ` whose
  letters generate a transitive group.

## Main results

* `GromovWitten.factorizationSeries_toList`: all words.
* `GromovWitten.coeff_cumulant_factorizationSeries_eq_ncard`: the transitive ones.
-/

open Equiv Finset Function Homfly.TorusKnot InvariantTheory
open scoped Nat

namespace GromovWitten

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] {σ : Perm α} {c : α → ι}

omit [DecidableEq α] in
/-- The length of a cycle is the number of its points. -/
theorem minimalPeriod_eq_card (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) (x : α) :
    minimalPeriod σ x = #{y | c y = c x} := by
  classical
  have hx : x ∈ periodicPts σ := mk_mem_periodicPts (minimalPeriod_perm_pos σ x)
    (isPeriodicPt_minimalPeriod σ x)
  have h : ({y | c y = c x} : Finset α) = (range (minimalPeriod σ x)).image fun n => σ^[n] x := by
    ext y
    rw [mem_filter_univ, eq_comm, hσ, sameCycle_iff_exists_iterate, ← mem_periodicOrbit_iff hx,
      periodicOrbit_def]
    simp [eq_comm (a := y)]
  rw [h, card_image_of_injOn (by simpa using iterate_injOn_Iio_minimalPeriod), card_range]

omit [DecidableEq α] in
/-- The weight of a permutation whose cycles are the fibres of a map. -/
theorem cycleWeight_eq_prod_labels {A : Type*} [CommMonoid A] (p : ℕ → A)
    (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {w : ι → ℕ} (hw : ∀ x, minimalPeriod σ x = w (c x)) :
    σ.cycleWeight p = ∏ i ∈ univ.image c, p (w i) := by
  let C : Cycles σ → ι := Quotient.lift c fun x y h => (hσ x y).2 h
  have hC : Injective C := fun q r h => by
    induction q using Quotient.inductionOn with | h x => ?_
    induction r using Quotient.inductionOn with | h y => ?_
    exact Quotient.sound ((hσ x y).1 h)
  have h1 : univ.image c = univ.image C := by
    ext i
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => ⟨⟦x⟧, hx⟩, fun ⟨q, hq⟩ => by
      induction q using Quotient.inductionOn with | h x => exact ⟨x, hq⟩⟩
  rw [h1, prod_image hC.injOn, Perm.cycleWeight, permTrace]
  refine prod_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with | h x => ?_
  show cycleTrace _ σ _ x = p (w (c x))
  rw [cycleTrace, Perm.orbitProd_ofAdd_one, hw]
  rfl

variable {U : Finset ι}

/-- The transpositions over `U` are those of the points with labels in `U`. -/
theorem map_transpositions_subtype :
    (transpositions {x // c x ∈ U}).map ⟨Perm.ofSubtype, Perm.ofSubtype_injective⟩ =
      transpositionsOver c U := by
  ext τ
  rw [mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_transpositions.1 hτ
    rw [Embedding.coeFn_mk, Perm.ofSubtype_swap_eq]
    exact (swap_mem_transpositionsOver (Subtype.coe_injective.ne hxy)).2 ⟨x.2, y.2⟩
  · intro hτ
    obtain ⟨x, y, hxy, rfl⟩ := (mem_transpositionsOver.1 hτ).1
    obtain ⟨hx, hy⟩ := (swap_mem_transpositionsOver hxy).1 hτ
    exact ⟨swap ⟨x, hx⟩ ⟨y, hy⟩, mem_transpositions.2 ⟨_, _, Subtype.coe_ne_coe.1 hxy, rfl⟩,
      Perm.ofSubtype_swap_eq _ _⟩

/-- The words over `U` are those of the points with labels in `U`. -/
theorem seriesOver_eq (hσ : ∀ x, c (σ x) ∈ U ↔ c x ∈ U) :
    seriesOver σ c U = wordSeries (transpositions {x // c x ∈ U}) fun v =>
      if v.prod = σ.subtypePerm hσ then 1 else 0 := by
  ext r
  rw [seriesOver, wordSeries, wordSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← map_transpositions_subtype, sum_words_map]
  refine congrArg (· / _) (sum_congr rfl fun v _ => if_congr ?_ rfl rfl)
  have h : (v.map (⟨Perm.ofSubtype, Perm.ofSubtype_injective⟩ : _ ↪ Perm α)).prod =
      Perm.ofSubtype v.prod := (map_list_prod Perm.ofSubtype v).symm
  rw [h, Perm.ext_iff, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  rw [Perm.ofSubtype_apply_of_mem (p := fun x => c x ∈ U) _ hx, Subtype.ext_iff]
  rfl

omit [DecidableEq α] in
/-- A labelling is surjective when no label is used zero times. -/
theorem surjective_of_card {w : ι → ℕ+} (hw : ∀ i, (w i : ℕ) = #{x | c x = i}) :
    Surjective c := fun i => by
  obtain ⟨x, hx⟩ := card_pos.1 ((w i).pos.trans_eq (hw i))
  exact ⟨x, (mem_filter.1 hx).2⟩

/-- The series of all factorisations with cycles labelled by a finite set. -/
theorem factorizationSeries_toList (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {w : ι → ℕ+}
    (hw : ∀ i, (w i : ℕ) = #{x | c x = i}) :
    factorizationSeries (U.toList.map w) = HahnSeries.ofPowerSeries ℤ ℂ (seriesOver σ c U) := by
  have h (x : α) : c (σ x) = c x := ((hσ x (σ x)).2 (Perm.sameCycle_apply_right.2 (.refl _ _))).symm
  have hU (x : α) : c (σ x) ∈ U ↔ c x ∈ U := by rw [h]
  rw [seriesOver_eq hU]
  refine factorizationSeries_eq ?_
  rw [cycleWeight_eq_prod_labels (c := fun x : {x // c x ∈ U} => c x) (w := fun i => w i) _
    (fun x y => (hσ x y).trans Perm.sameCycle_subtypePerm.symm) fun x => ?_]
  · have himg : univ.image (fun x : {x // c x ∈ U} => c x) = U := by
      ext i
      simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
      refine ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hi => ?_⟩
      obtain ⟨x, rfl⟩ := surjective_of_card hw i
      exact ⟨x, hi, rfl⟩
    rw [himg, List.map_map]
    exact (prod_map_toList U _).symm
  · rw [hw, ← minimalPeriod_eq_card hσ, minimalPeriod_eq_minimalPeriod_iff]
    intro n
    have hn : Semiconj Subtype.val (σ.subtypePerm (p := fun x => c x ∈ U) hU)^[n] σ^[n] :=
      Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n
    rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, ← hn x, Subtype.coe_inj]

/-- The cumulants of the series of factorisations belong to the words which reach all points. -/
theorem cumulant_eq_connectedSeriesOver (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {w : ι → ℕ+}
    (hw : ∀ i, (w i : ℕ) = #{x | c x = i}) {x₀ : α} {K : List ι} (hK : (c x₀ :: K).Nodup) :
    cumulant factorizationSeries (w (c x₀)) (K.map w) =
      HahnSeries.ofPowerSeries ℤ ℂ (connectedSeriesOver σ c x₀ (c x₀ :: K).toFinset) := by
  have hG1 : factorizationSeries [] = 1 := by rw [factorizationSeries, gPos_nil, map_one]
  have hperm : ∀ L L' : List ι, L.Perm L' →
      factorizationSeries (L.map w) = factorizationSeries (L'.map w) := fun L L' h =>
    congrArg (evalFirst _) (gPos_perm one_ne_zero (h.map w))
  rw [cumulant_map w factorizationSeries hG1, List.toFinset_cons]
  refine cumulant_eq_of_powerset (G := fun S => factorizationSeries (S.map w))
    (T := fun J => HahnSeries.ofPowerSeries ℤ ℂ (connectedSeriesOver σ c x₀ (insert (c x₀) J)))
    hG1 hperm (fun W hW => ?_) hK
  rw [hperm _ _ (toList_insert hW).symm, factorizationSeries_toList hσ hw,
    ← sum_connectedSeriesOver_mul hσ (surjective_of_card hw) hW, map_sum]
  exact sum_congr rfl fun J _ => by rw [map_mul, factorizationSeries_toList hσ hw]

/-- The words of `r` transpositions with product `σ` whose letters generate a transitive group. -/
def transitiveFactorizations (r : ℕ) (σ : Perm α) : Set (List (Perm α)) :=
  {v | v.length = r ∧ (∀ τ ∈ v, τ.IsSwap) ∧ v.prod = σ ∧
    MulAction.IsPretransitive (Subgroup.closure {τ | τ ∈ v}) α}

/-- **The transitive factorisations** are counted by the cumulants of the series of
factorisations. -/
theorem coeff_cumulant_factorizationSeries_eq_ncard {n : ℕ} {c : α → Fin (n + 1)}
    (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {w : Fin (n + 1) → ℕ+}
    (hw : ∀ i, (w i : ℕ) = #{x | c x = i}) (r : ℕ) :
    (cumulant factorizationSeries (w 0) (List.ofFn (Fin.tail w))).coeff r =
      (transitiveFactorizations r σ).ncard / (r ! : ℂ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := surjective_of_card hw 0
  have h1 : List.ofFn (Fin.tail w) = ((List.finRange n).map Fin.succ).map w := by
    rw [List.ofFn_eq_map, List.map_map]
    rfl
  have huniv : (0 :: (List.finRange n).map Fin.succ).toFinset = univ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h1, ← hx₀, cumulant_eq_connectedSeriesOver hσ hw
    (hx₀.symm ▸ List.finRange_succ ▸ List.nodup_finRange (n + 1)), hx₀, huniv,
    HahnSeries.ofPowerSeries_apply_coeff, connectedSeriesOver, wordSeries, PowerSeries.coeff_mk,
    sum_boole, ← Set.ncard_coe_finset]
  congr 3
  ext v
  rw [mem_coe, mem_filter, mem_words, transitiveFactorizations, Set.mem_ofPred_eq,
    MulAction.isPretransitive_iff_orbit_eq_univ x₀, Perm.ext_iff]
  simp [reached, transpositionsOver, mem_transpositions, and_assoc]

end GromovWitten
