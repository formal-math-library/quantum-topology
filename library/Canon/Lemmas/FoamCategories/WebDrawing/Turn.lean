import Canon.Lemmas.FoamCategories.WebDrawing.Ends
import Mathlib.GroupTheory.Perm.List

/-!
# The turn of a web

The lists of the ends at the vertices of a web make up a permutation, which turns anticlockwise
around every vertex. In a web without boundary its cycles are the vertices.

## Main results

* `FoamCat.MarkedWeb.exists_map_star_eq_rotate`, `FoamCat.MarkedWeb.natCard_quot_turn`
-/

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

/-- **The turn of a web.** A permutation of the ends of the segments turns anticlockwise around
every vertex. -/
theorem exists_map_star_eq_rotate :
    ∃ σ : Equiv.Perm W.End, ∀ v, (W.star v).map σ = (W.star v).rotate 1 := by
  classical
  let f : W.End → W.End := fun e =>
    if h : ∃ v, e ∈ W.star v then (W.star h.choose).formPerm e else e
  have hf : ∀ v, ∀ e ∈ W.star v, f e = (W.star v).formPerm e := fun v e he => by
    have h : ∃ v, e ∈ W.star v := ⟨v, he⟩
    simp only [f, dif_pos h]
    rw [W.eq_of_mem_star h.choose_spec he]
  have hf' : ∀ e, (∀ v, e ∉ W.star v) → f e = e := fun e he => dif_neg fun ⟨v, hv⟩ => he v hv
  have hmem : ∀ v e, f e ∈ W.star v ↔ e ∈ W.star v := by
    intro v e
    by_cases he : ∃ u, e ∈ W.star u
    · obtain ⟨u, hu⟩ := he
      have h1 : f e ∈ W.star u := hf u e hu ▸ List.formPerm_apply_mem_of_mem hu
      exact ⟨fun h => W.eq_of_mem_star h1 h ▸ hu, fun h => W.eq_of_mem_star hu h ▸ h1⟩
    · rw [hf' e (not_exists.1 he)]
  have hinj : Function.Injective f := by
    intro e e' h
    by_cases he : ∃ v, e ∈ W.star v
    · obtain ⟨v, hv⟩ := he
      have hv' : e' ∈ W.star v := (hmem v e').1 (h ▸ (hmem v e).2 hv)
      rw [hf v e hv, hf v e' hv'] at h
      exact Equiv.injective _ h
    · have he' : ∀ v, e' ∉ W.star v := fun v hv => he ⟨v, (hmem v e).1 (h ▸ (hmem v e').2 hv)⟩
      rwa [hf' e (not_exists.1 he), hf' e' he'] at h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun v => ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.length_map] at hi
  rw [List.getElem_map, List.getElem_rotate, Equiv.ofBijective_apply,
    hf v _ (List.getElem_mem hi), List.formPerm_apply_getElem _ (W.nodup_star v)]

variable {W}

/-- In a web without boundary the cycles of the turn are the vertices. -/
theorem natCard_quot_turn {σ : Equiv.Perm W.End}
    (hσ : ∀ v, (W.star v).map σ = (W.star v).rotate 1) (h : ∀ e, ∃ v, e ∈ W.star v) :
    Nat.card (Quot fun x y => σ x = y) = W.numVertices := by
  choose v hv using h
  have hmk : ∀ n : ℤ, ∀ x, (Quot.mk _ ((σ ^ n) x) : Quot fun x y => σ x = y) = Quot.mk _ x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← ih]
      exact (Quot.sound (r := fun x y => σ x = y) rfl).symm
    | pred n ih =>
      rw [← ih]
      refine Quot.sound ?_
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  refine (Nat.card_congr (Equiv.ofBijective (Quot.lift v fun x y hxy => ?_)
    ⟨?_, fun u => ?_⟩)).trans (Nat.card_fin _)
  · exact W.eq_of_mem_star (hv x) ((W.apply_mem_star hσ).1 (hxy ▸ hv y))
  · rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨n, rfl⟩ := (W.sameCycle_iff_mem_star hσ (hv x)).2 ((show v x = v y from hxy) ▸ hv y)
    exact (hmk n x).symm
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (W.outs_ne_nil u)
    exact ⟨Quot.mk _ (s, true), W.eq_of_mem_star (hv _) (W.mem_star.2 (.inl ⟨rfl, hs⟩))⟩

end FoamCat.MarkedWeb
