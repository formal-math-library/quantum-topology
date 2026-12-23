/-
Collapses from toggles of a vertex.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching

/-!
# Toggles

A rule which gives each removed face a vertex, in such a way that adding or dropping this vertex
keeps the face removed and the rule the same, pairs the removed faces.  If a level grows with the
faces and the vertex is constant on the comparable faces of one level, the pairing is a collapse.

* `HandleCalculus.reflTransGen_collapse_of_toggle`: the collapse.
-/

open Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Collapse along toggles.** Let every face of the finite complex `S` outside its subcomplex `L`
have a vertex `e v` and a level `ℓ v`, both unchanged when the vertex is put in or taken out,
which leaves the face outside `L`.  If the level is monotone and the vertex is the same on nested
faces of one level, then `S` collapses onto `L`. -/
theorem reflTransGen_collapse_of_toggle [DecidableEq E] (S L : SimplicialComplex ℝ E)
    (hS : S.faces.Finite) (hLS : L.faces ⊆ S.faces) (e : Finset E → E) (ℓ : Finset E → ℕ)
    (hins : ∀ v ∈ S.faces, v ∉ L.faces → insert (e v) v ∈ S.faces ∧
      e (insert (e v) v) = e v ∧ ℓ (insert (e v) v) = ℓ v)
    (hdel : ∀ v ∈ S.faces, v ∉ L.faces → e v ∈ v → v.erase (e v) ∈ S.faces ∧
      v.erase (e v) ∉ L.faces ∧ e (v.erase (e v)) = e v ∧ ℓ (v.erase (e v)) = ℓ v)
    (hmono : ∀ v ∈ S.faces, ∀ w ∈ S.faces, v ∉ L.faces → w ∉ L.faces → v ⊆ w →
      ℓ v ≤ ℓ w ∧ (ℓ v = ℓ w → e v = e w)) :
    Relation.ReflTransGen IsElementaryCollapse S L := by
  classical
  let D : Finset (Finset E) := hS.toFinset.filter fun v => v ∉ L.faces ∧ e v ∉ v
  have hD : ∀ v, v ∈ D ↔ v ∈ S.faces ∧ v ∉ L.faces ∧ e v ∉ v := fun v => by simp [D]
  have htop : ∀ v ∈ D, insert (e v) v ∈ S.faces ∧ insert (e v) v ∉ L.faces ∧
      e (insert (e v) v) = e v ∧ ℓ (insert (e v) v) = ℓ v := fun v hv => by
    obtain ⟨hvS, hvL, -⟩ := (hD v).1 hv
    obtain ⟨h₁, h₂, h₃⟩ := hins v hvS hvL
    exact ⟨h₁, fun h => hvL
      (L.down_closed h (Finset.subset_insert _ _) (S.nonempty_of_mem_faces hvS)), h₂, h₃⟩
  have hpair : ∀ v ∈ S.faces, v ∉ L.faces →
      ∃ t ∈ D, (v = t ∨ v = insert (e t) t) ∧ e t = e v ∧ ℓ t = ℓ v ∧ v.erase (e v) = t := by
    intro v hv hvL
    by_cases he : e v ∈ v
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hdel v hv hvL he
      refine ⟨_, (hD _).2 ⟨h₁, h₂, by rw [h₃]; exact Finset.notMem_erase _ _⟩, Or.inr ?_, h₃, h₄,
        rfl⟩
      rw [h₃, Finset.insert_erase he]
    · exact ⟨v, (hD v).2 ⟨hv, hvL, he⟩, Or.inl rfl, rfl, rfl, Finset.erase_eq_of_notMem he⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ v ∈ D, v.card < B :=
    ⟨D.sup Finset.card + 1, fun v hv => Nat.lt_succ_of_le (Finset.le_sup hv)⟩
  refine reflTransGen_collapse_of_matching S L D (fun v => insert (e v) v)
    (fun v => ℓ v * B + v.card) (fun v => ?_) (fun v hv => ((hD v).1 hv).2.1)
    (fun v _ => Finset.subset_insert _ _)
    (fun v hv => Finset.card_insert_of_notMem ((hD v).1 hv).2.2) (fun v hv w hw h => ?_)
    (fun v hv w hw h => ?_) fun t ht v hv htv => ?_
  · constructor
    · intro hv
      by_cases hvL : v ∈ L.faces
      · exact Or.inl hvL
      · obtain ⟨t, ht, h, -⟩ := hpair v hv hvL
        exact Or.inr ⟨t, ht, h⟩
    · rintro (h | ⟨t, ht, rfl | rfl⟩)
      · exact hLS h
      · exact ((hD v).1 ht).1
      · exact (htop t ht).1
  · apply ((hD w).1 hw).2.2
    rw [← h, (htop v hv).2.2.1]
    exact Finset.mem_insert_self _ _
  · have he : e v = e w := by rw [← (htop v hv).2.2.1, h, (htop w hw).2.2.1]
    rw [← Finset.erase_insert ((hD v).1 hv).2.2, ← Finset.erase_insert ((hD w).1 hw).2.2, h, he]
  · obtain ⟨htS, htL, het⟩ := (hD t).1 ht
    have hvL : v ∉ L.faces := fun h => htL (L.down_closed h htv (S.nonempty_of_mem_faces htS))
    obtain ⟨t', ht', hvt', het', hℓ', herase⟩ := hpair v hv hvL
    obtain ⟨hle, heq⟩ := hmono t htS v hv htL hvL htv
    rcases hle.lt_or_eq with hlt | hl
    · refine Or.inr (Or.inr ⟨t', ht', ?_, hvt'⟩)
      calc ℓ t * B + t.card < ℓ t * B + B := Nat.add_lt_add_left (hB t ht) _
        _ = (ℓ t + 1) * B := by ring
        _ ≤ ℓ t' * B := Nat.mul_le_mul_right _ (hℓ' ▸ hlt)
        _ ≤ ℓ t' * B + t'.card := Nat.le_add_right _ _
    · have hsub : t ⊆ t' := fun x hx => by
        rw [← herase]
        exact Finset.mem_erase.2 ⟨fun h => het (heq hl ▸ h ▸ hx), htv hx⟩
      rcases hsub.eq_or_ssubset with rfl | hss
      · exact hvt'.imp id Or.inl
      · exact Or.inr (Or.inr ⟨t', ht', by
          rw [hℓ', hl]; exact Nat.add_lt_add_left (Finset.card_lt_card hss) _, hvt'⟩)

end HandleCalculus
