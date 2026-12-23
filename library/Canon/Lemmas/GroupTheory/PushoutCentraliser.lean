/-
Centralisers of elements of the factors of an amalgamated product.
-/
import Canon.Lemmas.GroupTheory.PushoutCentre

/-!
# Centralisers in an amalgamated product

An element of a factor none of whose conjugates in the factor lies in the amalgamated group
commutes, in the amalgamated product, with elements of that factor only.

## Main results

* `Monoid.PushoutI.mem_range_of_commute`.
-/

open Function

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- Conjugating a letter by a reduced word that begins in another factor does not give a letter
of the same factor. -/
theorem conj_ne_of (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)} (hne : L ≠ [])
    (hout : ∀ l ∈ L, l.2 ∉ (φ l.1).range) (hchain : L.IsChain fun l l' => l.1 ≠ l'.1)
    {i : ι} (hhead : ∀ x ∈ L.head?, x.1 ≠ i) {a a' : G i}
    (ha : ∀ g : G i, g * a * g⁻¹ ∉ (φ i).range) (ha' : a' ∉ (φ i).range) :
    (L.map fun l => of (φ := φ) l.1 l.2).prod * of i a *
      ((L.map fun l => of (φ := φ) l.1 l.2).prod)⁻¹ ≠ of i a' := by
  intro h
  obtain ⟨init, ⟨j, g⟩, rfl⟩ : ∃ init last, L = init ++ [last] :=
    ⟨L.dropLast, L.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hinit : ∀ l ∈ init, l.2 ∉ (φ l.1).range := fun l hl => hout l (List.mem_append_left _ hl)
  have hc := List.isChain_append.1 hchain
  by_cases e : j = i
  · subst e
    by_cases hMne : init = []
    · subst hMne
      exact hhead ⟨j, g⟩ (by simp) rfl
    · have hx : ∀ x ∈ init.head?, x.1 ≠ j := fun x hx =>
        hhead x (by rw [List.head?_append_of_ne_nil _ hMne]; exact hx)
      have hlast : ∀ x ∈ init.getLast?, x.1 ≠ j := fun x hx => hc.2.2 x hx ⟨j, g⟩ (by simp)
      refine listProd_ne_one hφ (L := init ++ (⟨j, g * a * g⁻¹⟩ ::
        (init.reverse.map (fun l => (⟨l.1, l.2⁻¹⟩ : Σ i, G i)) ++ [⟨j, a'⁻¹⟩])))
        (by simp) ?_ ?_ ?_
      · intro l hl
        simp only [List.mem_append, List.mem_cons,
          List.mem_map, List.mem_reverse, List.not_mem_nil, or_false] at hl
        rcases hl with hl | rfl | ⟨m, hm, rfl⟩ | rfl
        · exact hinit l hl
        · exact ha g
        · exact fun h' => hinit m hm (inv_mem_iff.1 h')
        · exact fun h' => ha' (inv_mem_iff.1 h')
      · refine List.isChain_append.2 ⟨hc.1, List.isChain_cons.2 ⟨fun y hy => ?_,
          List.isChain_append.2 ⟨?_, List.isChain_singleton _, fun y hy z hz => ?_⟩⟩,
          fun y hy z hz => ?_⟩
        · rw [List.head?_append_of_ne_nil _ (by simpa using hMne), List.head?_map, List.head?_reverse,
            Option.mem_map] at hy
          obtain ⟨m, hm, rfl⟩ := hy
          exact (hlast m hm).symm
        · rw [List.isChain_map, List.isChain_reverse]
          exact hc.1.imp fun _ _ h => Ne.symm h
        · rw [List.getLast?_map, List.getLast?_reverse, Option.mem_map] at hy
          obtain ⟨m, hm, rfl⟩ := hy
          rw [List.head?_cons, Option.mem_some] at hz
          exact hz ▸ hx m hm
        · rw [List.head?_cons, Option.mem_some] at hz
          exact hz ▸ hlast y hy
      · rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_append,
          List.prod_append, prod_map_reverse_inv, List.map_singleton, List.prod_singleton, map_inv]
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h
        dsimp only at h ⊢
        refine Eq.trans ?_ (mul_inv_eq_one.2 h)
        simp [mul_assoc]
  · refine listProd_ne_one hφ (L := (init ++ [⟨j, g⟩] : List (Σ i, G i)) ++ (⟨i, a⟩ ::
      ((init ++ [⟨j, g⟩] : List (Σ i, G i)).reverse.map (fun l => (⟨l.1, l.2⁻¹⟩ : Σ i, G i)) ++ [⟨i, a'⁻¹⟩])))
      (by simp) ?_ ?_ ?_
    · intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hout l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · simpa using ha 1
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        exact fun h' => hout m (List.mem_reverse.1 hm) (inv_mem_iff.1 h')
      · obtain rfl := List.mem_singleton.1 hl
        exact fun h' => ha' (inv_mem_iff.1 h')
    · refine List.isChain_append.2 ⟨hchain, List.isChain_cons.2 ⟨fun y hy => ?_,
        List.isChain_append.2 ⟨?_, List.isChain_singleton _, fun y hy z hz => ?_⟩⟩,
        fun y hy z hz => ?_⟩
      · rw [List.head?_append_of_ne_nil _ (by simp), List.head?_map, List.head?_reverse,
          List.getLast?_concat, Option.map_some, Option.mem_some] at hy
        exact hy ▸ Ne.symm e
      · rw [List.isChain_map, List.isChain_reverse]
        exact hchain.imp fun _ _ h => Ne.symm h
      · rw [List.getLast?_map, List.getLast?_reverse, Option.mem_map] at hy
        obtain ⟨m, hm, rfl⟩ := hy
        rw [List.head?_cons, Option.mem_some] at hz
        exact hz ▸ hhead m hm
      · rw [List.getLast?_concat, Option.mem_some] at hy
        rw [List.head?_cons, Option.mem_some] at hz
        exact hy ▸ hz ▸ e
    · generalize (init ++ [⟨j, g⟩] : List (Σ i, G i)) = M at h ⊢
      rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_append,
        List.prod_append, prod_map_reverse_inv, List.map_singleton, List.prod_singleton, map_inv]
      refine Eq.trans ?_ (mul_inv_eq_one.2 h)
      simp [mul_assoc]

/-- **The centraliser of an element of a factor.**  If no conjugate of `a` in its factor lies in
the amalgamated group, every element that commutes with `a` lies in the factor. -/
theorem mem_range_of_commute (hφ : ∀ i, Injective (φ i)) {i : ι} {a : G i}
    (ha : ∀ g : G i, g * a * g⁻¹ ∉ (φ i).range) {z : PushoutI φ} (hz : Commute z (of i a)) :
    z ∈ (of (φ := φ) i).range := by
  by_cases hzB : z ∈ (base φ).range
  · obtain ⟨b, rfl⟩ := hzB
    exact ⟨φ i b, of_apply_eq_base φ i b⟩
  obtain ⟨L, hne, hout, hchain, rfl⟩ := exists_list_of_notMem_range hφ hzB
  set f : (Σ i, G i) → PushoutI φ := fun l => of (φ := φ) l.1 l.2 with hf
  have hz' : (L.map f).prod * of i a * ((L.map f).prod)⁻¹ = of i a :=
    mul_inv_eq_iff_eq_mul.2 hz
  have ha0 : a ∉ (φ i).range := by simpa using ha 1
  obtain ⟨⟨j, g⟩, L, rfl⟩ : ∃ l L', L = l :: L' := List.exists_cons_of_ne_nil hne
  by_cases e : j = i
  · subst e
    cases L with
    | nil => exact ⟨g, by simp [hf]⟩
    | cons y L =>
      have hc := List.isChain_cons_cons.1 hchain
      refine absurd ?_ (conj_ne_of hφ (L := y :: L) (by simp)
        (fun l hl => hout l (List.mem_cons_of_mem _ hl)) hc.2
        (fun x hx => by
          rw [List.head?_cons, Option.mem_some] at hx
          exact hx ▸ hc.1.symm)
        ha (a' := g⁻¹ * a * g) (by simpa [mul_assoc] using ha g⁻¹))
      rw [List.map_cons, List.prod_cons] at hz'
      rw [map_mul, map_mul, map_inv]
      calc ((y :: L).map f).prod * of j a * (((y :: L).map f).prod)⁻¹
          = (of j g)⁻¹ * (f ⟨j, g⟩ * ((y :: L).map f).prod * of j a *
              (f ⟨j, g⟩ * ((y :: L).map f).prod)⁻¹) * of j g := by simp [hf, mul_assoc]
        _ = (of j g)⁻¹ * of j a * of j g := by rw [hz']
  · exact absurd hz' (conj_ne_of hφ hne hout hchain (fun x hx => by
      rw [List.head?_cons, Option.mem_some] at hx
      exact hx ▸ e) ha ha0)

end Monoid.PushoutI
