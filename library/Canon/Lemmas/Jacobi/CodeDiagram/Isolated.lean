import Canon.Lemmas.Jacobi.CodeDiagram.ChordSpace
import Canon.Lemmas.ChordDiagram.RationalDescent
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Chord diagrams with an isolated chord among Jacobi diagrams

A chord diagram with an isolated chord is, modulo the four-term relations, a chord diagram in
which the two feet of a chord are neighbours on a circle, and its Jacobi diagram then has an edge
joining two univalent vertices that are neighbours. Hence a subspace of the space of Jacobi
diagrams on `n` circles that contains the classes of the diagrams of the latter kind contains
the class of every chord diagram with an isolated chord
(`Jacobi.SupportSpace.chordClass_mem_of_hasIsolatedChord`), and two rational combinations of
chord diagrams that agree among unframed chord diagrams with complex coefficients have classes
that differ by an element of the subspace (`Jacobi.SupportSpace.sum_chordClass_sub_mem`).
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {n : ℕ}

/-- In the diagram of a Gauss code in which the word of a circle begins with the same letter
twice, an edge joins the first two univalent vertices of that circle. -/
theorem ListedDiagram.exists_isRotated_pair_ofCode {w : Fin n → List ℕ} (hw : IsCode w)
    {c : Fin n} {a : ℕ} {v : List ℕ} (hc : w c = a :: a :: v) :
    ∃ (p q : (ListedDiagram.ofCode w hw).L) (l : List (ListedDiagram.ofCode w hw).L),
      ((ListedDiagram.ofCode w hw).legs c).IsRotated (p :: q :: l) ∧
        (ListedDiagram.ofCode w hw).graph.pair (Sum.inr p) = Sum.inr q := by
  have h0 : 0 < (w c).length := by rw [hc]; simp
  have h1 : 1 < (w c).length := by rw [hc]; simp
  refine ⟨⟨c, ⟨0, h0⟩⟩, ⟨c, ⟨1, h1⟩⟩, (codePlaces w c).drop 2, ?_, ?_⟩
  · have hl : (ListedDiagram.ofCode w hw).legs c
        = ⟨c, ⟨0, h0⟩⟩ :: ⟨c, ⟨1, h1⟩⟩ :: (codePlaces w c).drop 2 :=
      codePlaces_eq_cons_cons w c h0 h1
    rw [hl]
    exact List.IsRotated.refl _
  · change Sum.inr (codePartner w ⟨c, ⟨0, h0⟩⟩) = Sum.inr _
    congr 1
    refine (codePartner_spec hw _ _).mpr ⟨?_, ?_⟩
    · intro h
      have := congrArg (fun p : Σ c : Fin n, Fin (w c).length => (p.2 : ℕ)) h
      simp at this
    · unfold placeLetter
      simp only [List.get_eq_getElem]
      rw [List.getElem_of_eq hc, List.getElem_of_eq hc]
      rfl

namespace SupportSpace

/-- A subspace of the space of Jacobi diagrams on `n` circles that contains the class of every
diagram in which an edge joins two univalent vertices that are neighbours on a circle contains
the class of every chord diagram with an isolated chord: modulo the four-term relations the
chord diagram is one in which the two feet of a chord are neighbours. -/
theorem chordClass_mem_of_hasIsolatedChord
    {N : Submodule ℚ (SupportSpace ℚ fun _ : Fin n => true)}
    (hN : ∀ (D : ListedDiagram (Fin n)) (x : Fin n) (p q : D.L) (l : List D.L),
      (D.legs x).IsRotated (p :: q :: l) → D.graph.pair (Sum.inr p) = Sum.inr q →
        of ℚ _ D ∈ N)
    {D : OnCircles n} (hD : D.HasIsolatedChord) : chordClass ℚ D ∈ N := by
  obtain ⟨w, hwD, c, a, -, u, -, v, -, hwc, hu⟩ := hD
  obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hwD
  -- the code with the second foot of the chord removed
  set w₀ : Fin n → List ℕ := Function.update w c (a :: (u ++ v)) with hw₀
  have hw₀c : w₀ c = [a] ++ u ++ v := by rw [hw₀, Function.update_self]; rfl
  have e : insertAt w₀ c (([a] : List ℕ).length + u.length) a = w := by
    unfold insertAt
    rw [hw₀, Function.update_idem, Function.update_self]
    have : (a :: (u ++ v)).insertIdx (([a] : List ℕ).length + u.length) a = a :: (u ++ a :: v) := by
      have := insertIdx_append_length (a :: u) v a
      simpa [Nat.add_comm] using this
    rw [this, ← hwc, Function.update_eq_self]
  have hlen : ([a] : List ℕ).length + u.length ≤ (w₀ c).length := by
    rw [hw₀c]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hmiss : IsCodeMissing w₀ a := IsCodeMissing.of_isCode_insertAt hlen (e ▸ hw)
  have hw' : IsCode (insertAt w₀ c ([a] : List ℕ).length a) :=
    hmiss.isCode_insertAt c (by rw [hw₀c]; simp)
  have hst := Space.ofWords_insertAt_stretch (R := ℚ) hmiss c [a] u v hw₀c
    (fun x hx _ => hu x hx)
  rw [Space.ofWords_of_isCode ℚ hw', Space.ofWords_of_isCode ℚ (e ▸ hw)] at hst
  have h1 := congrArg (ofChordSpace ℚ n) hst
  rw [ofChordSpace_of, ofChordSpace_of] at h1
  have h2 : chordClass ℚ (OnCircles.mk w hw) = chordClass ℚ (OnCircles.mk _ hw') := by
    rw [← h1]
    exact congrArg _ (Subtype.ext (congrArg codes e.symm))
  rw [h2, chordClass_mk]
  obtain ⟨p, q, l, hl, hpq⟩ := ListedDiagram.exists_isRotated_pair_ofCode hw' (c := c) (a := a)
    (v := u ++ v) (by
      unfold insertAt
      rw [Function.update_self, hw₀c]
      rfl)
  exact hN _ c p q l hl hpq

/-- Two combinations of chord diagrams with rational coefficients that agree among unframed
chord diagrams over the complex numbers have classes of Jacobi diagrams whose difference lies in
every subspace that contains the classes of the diagrams in which an edge joins two univalent
vertices that are neighbours on a circle. -/
theorem sum_chordClass_sub_mem {N : Submodule ℚ (SupportSpace ℚ fun _ : Fin n => true)}
    (hN : ∀ (D : ListedDiagram (Fin n)) (x : Fin n) (p q : D.L) (l : List D.L),
      (D.legs x).IsRotated (p :: q :: l) → D.graph.pair (Sum.inr p) = Sum.inr q →
        of ℚ _ D ∈ N)
    {c c' : OnCircles n →₀ ℚ}
    (h : (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D)
      = c'.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) :
    (c.sum fun D q => q • chordClass ℚ D) - (c'.sum fun D q => q • chordClass ℚ D) ∈ N := by
  have hsub : ((c - c').sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D) = 0 := by
    rw [Finsupp.sum_sub_index (fun D q q' => by rw [map_sub, sub_smul]), h, sub_self]
  have key := sum_smul_mem_of_reducedSpace_eq_zero (chordClass ℚ) N
    (fun w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne => by
      rw [chordClass_fourTerm ℚ w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne]
      exact Submodule.zero_mem _)
    (fun D hD => chordClass_mem_of_hasIsolatedChord hN hD) (c - c') hsub
  rwa [Finsupp.sum_sub_index (fun D q q' => by rw [sub_smul])] at key

end SupportSpace

end Jacobi

end
