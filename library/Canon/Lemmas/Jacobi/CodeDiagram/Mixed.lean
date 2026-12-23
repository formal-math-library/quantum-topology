import Canon.Lemmas.Jacobi.CodeDiagram.Class

/-!
# Diagrams all of whose chords join two different components

A linear functional on the space of Jacobi diagrams on a 1-manifold: it is `1` on the class of a
diagram without trivalent vertices in which every chord joins two different components, and `0`
on the class of every other diagram (`Jacobi.SupportSpace.mixedIndicator`). It vanishes on the
diagrams in which an edge joins two univalent vertices of one component, in particular on the
diagrams with an isolated chord, and is `1` on the class of a chord diagram on circles in whose
Gauss code no word repeats a letter.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace ListedDiagram

variable {X : Type}

/-- No edge of the dashed graph joins two univalent vertices that lie on the same component of
the support. -/
def IsMixed (D : ListedDiagram X) : Prop :=
  ∀ (x : X) (p q : D.L), p ∈ D.legs x → q ∈ D.legs x → D.graph.pair (Sum.inr p) ≠ Sum.inr q

theorem IsMixed.of_iso {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E)
    (hD : D.IsMixed) : E.IsMixed := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hmem : ∀ x (a : E.L), a ∈ E.legs x → a ∈ (D.legs x).map g := by
    intro x a ha
    have hx := hl x
    split_ifs at hx
    · exact hx.mem_iff.mp ha
    · rwa [hx] at ha
  intro x p' q' hp' hq' hpq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hmem x p' hp')
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hmem x q' hq')
  refine hD x p q hp hq ?_
  have h1 : E.graph.pair (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (Sum.inr p))
      = Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (D.graph.pair (Sum.inr p)) := by
    rw [hG, Diagram.map_pair_apply]
  have h2 : Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (D.graph.pair (Sum.inr p))
      = Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (Sum.inr q) :=
    h1.symm.trans hpq
  exact (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).injective h2

/-- Exchanging two univalent vertices of one component does not change the set of the univalent
vertices of any component. -/
theorem mem_map_swap_legs_iff (D : ListedDiagram X) {x : X} {p q : D.L} (hp : p ∈ D.legs x)
    (hq : q ∈ D.legs x) (y : X) (a : D.L) :
    a ∈ (D.legs y).map (Equiv.swap p q) ↔ a ∈ D.legs y := by
  have key : ∀ b, b ∈ D.legs y → Equiv.swap p q b ∈ D.legs y := by
    intro b hb
    by_cases hbp : b = p
    · subst hbp
      have hyx : y = x := by
        by_contra hne
        exact D.legs_disjoint y x hne hb hp
      rw [Equiv.swap_apply_left, hyx]
      exact hq
    · by_cases hbq : b = q
      · subst hbq
        have hyx : y = x := by
          by_contra hne
          exact D.legs_disjoint y x hne hb hq
        rw [Equiv.swap_apply_right, hyx]
        exact hp
      · rwa [Equiv.swap_apply_of_ne_of_ne hbp hbq]
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact key b hb
  · intro ha
    exact List.mem_map.mpr ⟨Equiv.swap p q a, key a ha, Equiv.swap_apply_self p q a⟩

theorem isMixed_permLegs_swap_iff (D : ListedDiagram X) {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    D.IsMixed ↔ (D.permLegs (Equiv.swap p q)).IsMixed := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  constructor
  · intro hD y a b ha hb
    exact hD y a b ((D.mem_map_swap_legs_iff hp hq y a).mp ha)
      ((D.mem_map_swap_legs_iff hp hq y b).mp hb)
  · intro hD y a b ha hb
    exact hD y a b ((D.mem_map_swap_legs_iff hp hq y a).mpr ha)
      ((D.mem_map_swap_legs_iff hp hq y b).mpr hb)

/-- In the diagram of a Gauss code in which no word repeats a letter, every chord joins two
different circles. -/
theorem isMixed_ofCode {n : ℕ} {w : Fin n → List ℕ} (hw : IsCode w) (hnd : ∀ c, (w c).Nodup) :
    (ofCode w hw).IsMixed := by
  intro x p q hp hq hpq
  have h1 : codePartner w p = q := Sum.inr_injective hpq
  obtain ⟨hne, hlet⟩ := (codePartner_spec hw p q).mp h1
  have hpx : p.1 = x := mem_codePlaces.mp hp
  have hqx : q.1 = x := mem_codePlaces.mp hq
  obtain ⟨c, i⟩ := p
  obtain ⟨c', j⟩ := q
  simp only at hpx hqx
  subst hpx
  subst hqx
  have : j = i := (hnd _).get_inj_iff.mp hlet
  exact hne (by rw [this])

end ListedDiagram

namespace SupportSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-- The linear functional on the space of Jacobi diagrams that is `1` on the class of a diagram
without trivalent vertices all of whose chords join two different components of the support, and
`0` on the class of every other diagram. -/
def mixedIndicator : SupportSpace k closed →ₗ[k] k :=
  chordIndicator ListedDiagram.IsMixed
    (fun _ _ h => ⟨ListedDiagram.IsMixed.of_iso h, ListedDiagram.IsMixed.of_iso h.symm⟩)
    (fun D _ _ _ _ _ hl => D.isMixed_permLegs_swap_iff hl)

open Classical in
theorem mixedIndicator_of (D : ListedDiagram X) :
    mixedIndicator k closed (of k closed D) = if IsEmpty D.V ∧ D.IsMixed then 1 else 0 :=
  chordIndicator_of _ _ _ D

/-- The functional vanishes on a diagram in which an edge joins two univalent vertices that are
neighbours on a component. -/
theorem mixedIndicator_of_eq_zero (D : ListedDiagram X) {x : X} {p q : D.L} {l : List D.L}
    (hl : (D.legs x).IsRotated (p :: q :: l)) (hpq : D.graph.pair (Sum.inr p) = Sum.inr q) :
    mixedIndicator k closed (of k closed D) = 0 := by
  rw [mixedIndicator_of, if_neg]
  rintro ⟨-, hD⟩
  exact hD x p q (hl.mem_iff.mpr (by simp)) (hl.mem_iff.mpr (by simp)) hpq

/-- The functional is `1` on the class of a chord diagram on circles in whose Gauss code no word
repeats a letter. -/
theorem mixedIndicator_chordClass {n : ℕ} {w : Fin n → List ℕ} (hw : IsCode w)
    (hnd : ∀ c, (w c).Nodup) :
    mixedIndicator k (fun _ : Fin n => true) (chordClass k (OnCircles.mk w hw)) = 1 := by
  rw [chordClass_mk, mixedIndicator_of, if_pos]
  exact ⟨inferInstanceAs (IsEmpty (Fin 0)), ListedDiagram.isMixed_ofCode hw hnd⟩

end SupportSpace

end Jacobi

end
