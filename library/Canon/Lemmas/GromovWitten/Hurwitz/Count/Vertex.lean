/-
The words of transpositions over some of the cycles of a permutation.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Genus
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Numberings
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Orbits
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Rotation

/-!
# Words over some cycles

The words of transpositions that reach all points of some cycles of a permutation are as many as the
transitive factorisations of a rotation with cycles of the same lengths.  So the words with given
orbits are counted by a product of numbers of factorisations.

## Main definitions

* `GromovWitten.transitiveSeries`: the exponential series of the transitive factorisations of a
  rotation.

## Main results

* `GromovWitten.card_words_of_orbits`: the words with given orbits.
* `GromovWitten.exists_genus_of_coeff_ne_zero`: the genus of a factorisation.
-/

open Equiv Finset Function Homfly.TorusKnot
open scoped Nat

noncomputable section

namespace GromovWitten

/-- The exponential series of the transitive factorisations into transpositions of a rotation with
cycles of the lengths `μ`. -/
def transitiveSeries (μ : List ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun r => (factorisations (fun i : Fin μ.length => μ[i]) r).ncard / r !

section Series

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] {σ : Perm α} {c : α → ι}

/-- **The words over some cycles** are the factorisations of a rotation. -/
theorem connectedSeriesOver_eq (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {D : ι → ℕ}
    (hD : ∀ i, #{x | c x = i} = D i) (h0 : ∀ i, 0 < D i) {L : List ι} (hL : L.Nodup) {x₀ : α}
    (hx : L.head? = some (c x₀)) :
    connectedSeriesOver σ c x₀ L.toFinset = transitiveSeries (L.map D) := by
  obtain ⟨K, rfl⟩ := List.head?_eq_some_iff.1 hx
  ext r
  let w : ι → ℕ+ := fun i => ⟨D i, h0 i⟩
  have h1 := cumulant_eq_connectedSeriesOver hσ (w := w) (fun i => (hD i).symm) hL
  let m : Fin ((K.map D).length + 1) → ℕ+ := fun i => ⟨((c x₀ :: K).map D)[i],
    List.forall_mem_map.2 (fun i _ => h0 i) _ (List.getElem_mem _)⟩
  have h2 := coeff_cumulant_factorizationSeries_eq_factorisations m r
  have h3 : List.ofFn (Fin.tail m) = K.map w :=
    List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_map])
      fun i _ _ => PNat.eq (by rw [List.getElem_ofFn, List.getElem_map]; exact List.getElem_map _)
  rw [h3] at h2
  rw [transitiveSeries, PowerSeries.coeff_mk]
  refine Eq.trans ?_ h2
  refine Eq.trans ?_ (congrArg (HahnSeries.coeff · (r : ℤ)) h1.symm)
  exact (HahnSeries.ofPowerSeries_apply_coeff _ _).symm

end Series

/-- **The words with given orbits.** -/
theorem card_words_of_orbits {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {e : ℕ}
    {c : α → Fin e} (hσ : ∀ x y, c x = c y ↔ σ.SameCycle x y) {D : Fin e → ℕ}
    (hD : ∀ i, #{x | c x = i} = D i) (h0 : ∀ i, 0 < D i) {a : ℕ} {p : Fin e → Fin a}
    (hp : Surjective p) (j : ℕ) :
    (#{v ∈ words (transpositions α) j | v.prod = σ ∧ p ∘ c ∈ numberings (wordSetoid v) a} : ℂ) =
      j ! * PowerSeries.coeff j
        (∏ u, transitiveSeries (((List.finRange e).filter (p · = u)).map D)) := by
  have hc : Surjective c := fun i => by
    obtain ⟨x, hx⟩ := card_pos.1 ((h0 i).trans_eq (hD i).symm)
    exact ⟨x, (mem_filter.1 hx).2⟩
  have hL (u) : ∃ x, ((List.finRange e).filter (p · = u)).head? = some (c x) := by
    obtain ⟨i, rfl⟩ := hp u
    have hne : (List.finRange e).filter (p · = p i) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_finRange i, by simp⟩)
    obtain ⟨x, hx⟩ := hc (List.head _ hne)
    exact ⟨x, hx ▸ List.head?_eq_some_head hne⟩
  choose x hx using hL
  have hpx (u) : p (c (x u)) = u := by
    simpa using (List.mem_filter.1 (List.mem_of_mem_head? (hx u))).2
  have h1 (u) : transitiveSeries (((List.finRange e).filter (p · = u)).map D) =
      connectedSeriesOver σ c (x u) {i | p i = u} := by
    rw [← connectedSeriesOver_eq hσ hD h0 ((List.nodup_finRange e).filter _) (hx u)]
    congr 1
    ext i
    simp
  rw [prod_congr rfl fun u _ => h1 u, prod_connectedSeriesOver p hpx, wordSeries,
    PowerSeries.coeff_mk, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 j.factorial_ne_zero)]
  refine (sum_boole _ _).symm.trans (sum_congr rfl fun v _ => ?_)
  congr 1
  refine propext (and_congr_right fun _ => ?_)
  rw [mem_numberings, and_iff_right (hp.comp hc)]
  refine ⟨fun h u => Set.ext fun y => ?_, fun h y z => ?_⟩
  · exact (h y (x u)).symm.trans (by simp [hpx])
  · have hz : wordSetoid v z (x (p (c z))) := (Set.ext_iff.1 (h _) z).2 rfl
    exact (Set.ext_iff.1 (h (p (c z))) y).symm.trans
      ⟨fun h => (wordSetoid v).trans h ((wordSetoid v).symm hz), fun h => (wordSetoid v).trans h hz⟩

/-- **The genus of a factorisation**, by the formula of Riemann and Hurwitz. -/
theorem exists_genus_of_coeff_ne_zero {μ : List ℕ} (hμ : ∀ k ∈ μ, 0 < k) (h0 : μ ≠ []) {r : ℕ}
    (h : PowerSeries.coeff r (transitiveSeries μ) ≠ 0) :
    ∃ h, r + 2 = 2 * h + μ.sum + μ.length := by
  rw [transitiveSeries, PowerSeries.coeff_mk] at h
  obtain ⟨τ, h1, h2, h3⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.cast_ne_zero.1 (div_ne_zero_iff.1 h).1)
  obtain ⟨h, hh⟩ := exists_genus_of_word (List.ofFn τ) fun σ hσ => by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hσ
    exact h1 j
  have hr : {σ | σ ∈ List.ofFn τ} = Set.range τ := Set.ext fun σ => List.mem_ofFn' _ _
  rw [← hr] at h3
  have hw (i : Fin μ.length) : 0 < μ[i] := hμ _ (List.getElem_mem _)
  rw [h2, List.length_ofFn, card_quotient_of_surjective (s := wordSetoid _) (γ := Unit)
      (f := fun _ => ()) (fun _ => ⟨⟨⟨0, List.length_pos_of_ne_nil h0⟩, 0, hw _⟩, rfl⟩)
      fun x y => iff_of_true rfl (MulAction.exists_smul_eq _ y x),
    card_quotient_of_surjective (f := Sigma.fst) (fun i => ⟨⟨i, 0, hw i⟩, rfl⟩)
      fun x y => (sameCycle_rotation_iff _ x y).symm] at hh
  exact ⟨h, by simpa using hh⟩

end GromovWitten
