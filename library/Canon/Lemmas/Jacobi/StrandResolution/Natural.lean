/-
Naturality of the values on strands.
-/
import Canon.Lemmas.Jacobi.Resolution.Natural
import Canon.Lemmas.Jacobi.StrandResolution.Independence

/-!
# Values on strands and maps of graphs

An injective map of half-edges that commutes with the edges, keeps the strands of the ends and
carries the slots of each vertex left to resolve to the slots of one vertex, up to a permutation,
multiplies the value of a state by the product of the signs of these permutations.

## Main results

* `Jacobi.StrandResolution.value_map`: naturality of the values.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord Diagram

variable {V L V' L' X : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq V'] [DecidableEq L']
  [DecidableEq X]
variable {k : Type*} [CommRing k] {G : Diagram V L} {G' : Diagram V' L'}

/-- **Naturality of the values on strands.** -/
theorem value_map {φ : HalfEdge V L → HalfEdge V' L'} {f : V → V'}
    (π : V → Equiv.Perm (Fin 3)) {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) (hφ : Function.Injective φ) (hf : Set.InjOn f R)
    (hpair : ∀ x, G'.pair (φ x) = φ (G.pair x))
    (hslot : ∀ u ∈ R, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i))
    {col : HalfEdge V L → X} {col' : HalfEdge V' L' → X} (hcol : ∀ x ∈ ls, col' (φ x) = col x) :
    value G' k col' (R.image f) (ls.map φ) =
      ((∏ u ∈ R, Equiv.Perm.sign (π u) : ℤˣ) : ℤ) • value G k col R ls := by
  induction R using Finset.strongInduction generalizing ls col col' with
  | _ R ih =>
    by_cases h : ∃ s, G.IsSite R ls s
    swap
    · by_cases h0 : R = ∅
      · subst h0
        rw [Finset.image_empty, value_empty, value_empty, Finset.prod_empty, Units.val_one,
          one_smul]
        exact word_map hS.nodup (pairs_of_isState hS) (fun x _ y _ e => hφ e) (fun x _ => hpair x)
          hcol
      · rw [value_eq_zero G k h0 (not_exists.mp h), smul_zero]
        refine value_eq_zero G' k (fun e => h0 (Finset.image_eq_empty.mp e)) ?_
        rintro ⟨w, j⟩ ⟨hw, hm⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rw [← (π u).apply_symm_apply j, ← hslot u hu, hpair, List.mem_map_of_injective hφ] at hm
        exact h ⟨_, hu, hm⟩
    obtain ⟨⟨v, i⟩, hs⟩ := h
    have hv : v ∈ R := hs.1
    have hpv : G'.pair (Sum.inl (f v, π v i)) = φ (G.pair (Sum.inl (v, i))) := by
      rw [← hslot v hv, hpair]
    have hS' := hS.map hφ hpair hslot
    have hs' : G'.IsSite (R.image f) (ls.map φ) (f v, π v i) :=
      ⟨Finset.mem_image_of_mem f hv, by rw [hpv]; exact List.mem_map_of_mem hs.2⟩
    have herase : (R.image f).erase (f v) = (R.erase v).image f := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, u, hu, rfl⟩
        exact ⟨u, ⟨fun e => hne (e ▸ rfl), hu⟩, rfl⟩
      · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
        exact ⟨fun e => hne (hf hu hv e), u, hu, rfl⟩
    have hsub : R.erase v ⊂ R := Finset.erase_ssubset hv
    have hf' : Set.InjOn f (R.erase v : Finset V) :=
      hf.mono (Finset.coe_subset.mpr (Finset.erase_subset v R))
    have hslot' : ∀ u ∈ R.erase v, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i) :=
      fun u hu => hslot u (Finset.mem_of_mem_erase hu)
    have hcolStep : ∀ l : List (HalfEdge V L), l.Perm (newEnds (v, i)) →
        ∀ x ∈ replaceEnd (G.pair (Sum.inl (v, i))) l ls,
          stepCol G' col' (f v, π v i) (φ x) = stepCol G col (v, i) x := by
      intro l hl x hx
      rcases mem_replaceEnd.mp hx with ⟨hx, -⟩ | ⟨hh, hx⟩
      · rw [stepCol, stepCol, vertexCol_of_mem hS hv _ _ hx,
          vertexCol_of_mem hS' hs'.1 _ _ (List.mem_map_of_mem hx), hcol x hx]
      · obtain ⟨j, -, rfl⟩ := mem_newEnds.mp (hl.mem_iff.mp hx)
        rw [stepCol, stepCol, hslot v hv, vertexCol_slot, vertexCol_slot, hpv, hcol _ hh]
    rw [value_eq_valueAt hS' hs', value_eq_valueAt hS hs,
      ← Finset.mul_prod_erase R (fun u => Equiv.Perm.sign (π u)) hv]
    have h1 := ih _ hsub (hS.resolve hs) hf' hslot' (hcolStep _ (List.Perm.refl _))
    have h2 := ih _ hsub (hS.resolve_reverse hs) hf' hslot' (hcolStep _ (List.reverse_perm _))
    rw [map_replaceEnd hφ] at h1 h2
    simp only [valueAt, newEnds, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, herase, hpv, hslot v hv] at h1 h2 ⊢
    rcases perm_fin_three_add (π v) i with ⟨hsg, e1, e2⟩ | ⟨hsg, e1, e2⟩
    · rw [e1, e2] at h1 h2
      rw [h1, h2, hsg, one_mul, smul_sub]
    · rw [e1, e2] at h1 h2
      rw [h1, h2, hsg, neg_mul, one_mul, Units.val_neg, neg_smul, smul_sub]
      abel

end Jacobi.StrandResolution

end
