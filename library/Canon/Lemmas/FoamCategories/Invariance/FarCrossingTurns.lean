/-
A crossing and a cup or a cap to its right are met in either order.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarTurns
import Canon.Lemmas.FoamCategories.Invariance.KilledLayers

/-!
# The interchange of a crossing and a turn to its right

The word of a cup or a cap lives at the nodes from its place on, so the complex of a crossing to
the left passes it.

* `FoamCat.le_of_mem_cupWord`, `FoamCat.le_of_mem_capWord`: the nodes of the words of turns.
* `FoamCat.nonempty_pathComplex_crossing_turn`: the interchange.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex Diagram.Layered

namespace FoamCat

variable {n : ℕ}

/-- The letters of the word of a cup stand from its place on. -/
theorem le_of_mem_cupWord {s : ℕ} {p q : List (Strand n)} {z : Strand n} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ cupWord s p z q) : p.length ≤ e.2.1 := by
  rcases List.mem_cons.1 h with rfl | h
  exacts [le_rfl, le_of_mem_cupTail h]

/-- The letters of the word of a cap stand from its place on. -/
theorem le_of_mem_capWord {s : ℕ} {p q : List (Strand n)} {z : Strand n} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ capWord s p z q) : p.length ≤ e.2.1 := by
  rcases List.mem_append.1 h with h | h
  · exact le_of_mem_capTail h
  · obtain rfl := List.mem_singleton.1 h
    exact le_rfl

/-- A word read at the nodes of `gl_m` is not empty if its first letter is at one of them. -/
theorem nodeWord_ne_nil {m : ℕ} {w : List (ℤˣ × ℕ × ℕ)} {e : ℤˣ × ℕ × ℕ} (he : e ∈ w)
    (h : e.2.1 < m - 1) : nodeWord m w ≠ [] := fun hw => by
  have : (e.1, (⟨e.2.1, h⟩ : Fin (m - 1)), e.2.2) ∈ nodeWord m w :=
    List.mem_filterMap.2 ⟨e, he, by rw [dif_pos h]⟩
  simp [hw] at this

variable {k : Type u} [Field k] {s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The letters of a word from `c` on are distant from the node `i` if `i + 2 ≤ c`. -/
theorem isDistant_of_le {w : List (ℤˣ × ℕ × ℕ)} {c : ℕ} (hw : ∀ e ∈ w, c ≤ e.2.1)
    {i : Fin (2 * s - 1)} (hi : (i : ℕ) + 2 ≤ c) :
    ∀ t ∈ nodeWord (2 * s) w,
      IsDistant (glQ k (2 * s)) (QuantumGroup.glCartan (2 * s)) i t.2.1 := by
  intro t ht
  obtain ⟨e, he, ht⟩ := List.mem_filterMap.1 ht
  split at ht <;> cases ht
  have := hw e he
  exact isDistant_gl (.inl (by simp; omega))

/-- **A crossing and a turn to its right are met in either order.** -/
theorem nonempty_pathComplex_crossing_turn (hΦ : IsFoamation n Φ) (x y : Strand n) (over : Bool)
    {g : Piece (Strand n) PEmpty.{1}} (hg : ∃ z, g = Piece.cup z ∨ g = Piece.cap z)
    (mid p q w w' : List (Strand n))
    (hw : IsTanglePath w ([(([], Piece.cross x y over,
        mid ++ g.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      ([y, x] ++ mid, g, [])].map (Layer.whisker p q)) w')
    (hw' : IsTanglePath w ([(([x, y] ++ mid, g, []) : LinkLayer n),
      ([], Piece.cross x y over, mid ++ g.cod Strand.reverse PEmpty.elim)].map
        (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage s ([(([], Piece.cross x y over,
        mid ++ g.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      ([y, x] ++ mid, g, [])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw').1) := by
  obtain rfl := hw.1
  obtain rfl := hw.2.2
  obtain ⟨ha₁, ha₂⟩ := hfit _ (List.mem_map_of_mem (List.mem_cons_of_mem _
    (List.mem_singleton_self _)))
  obtain ⟨z, rfl | rfl⟩ := hg
  all_goals
    simp [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
      Piece.cod, Nat.even_add_one, ← add_assoc] at ha₁ ha₂ he
    have hpar := Nat.even_iff.1 he
    have hp : p.length < 2 * s - 1 := by omega
  · set W := nodeWord (2 * s) (cupWord s (p ++ ([y, x] ++ mid)) z q) with hW
    have hWeq : nodeWord (2 * s) (cupWord s (p ++ ([x, y] ++ mid)) z q) = W := by
      simp [W, cupWord]
    have h₁ := stageWeight_cup (s := s) (p ++ ([y, x] ++ mid)) z q
      (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    have h₁' := stageWeight_cup (s := s) (p ++ ([x, y] ++ mid)) z q
      (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    rw [hWeq] at h₁'
    have hne : W ≠ [] := nodeWord_ne_nil (e := (-1, (p ++ ([y, x] ++ mid)).length, n - z.label))
      (List.mem_cons_self ..) (by simp; omega)
    have hd := isDistant_of_le (k := k) (fun e he => le_of_mem_cupWord (s := s) he)
      (i := ⟨p.length, hp⟩) (w := cupWord s (p ++ ([y, x] ++ mid)) z q) (by simp)
    refine hΦ.nonempty_pathComplex_of_killed hw hw' rfl rfl hw.2.1.symm hw.2.2 hw'.1.symm rfl
      hw'.2.1.symm hw'.2.2
      ((hΦ.nonempty_layerComplex_killedCrossing rfl rfl (i := ⟨p.length, hp⟩) (by simp) ?_).map
        HomotopyEquiv.ofIso)
      (hΦ.nonempty_layerComplex_killedWord hw.2.1.symm hw.2.2 (word := W) ?_ ?_)
      (hΦ.nonempty_layerComplex_killedWord hw'.1.symm rfl (word := W) ?_ ?_)
      ((hΦ.nonempty_layerComplex_killedCrossing hw'.2.1.symm hw'.2.2 (i := ⟨p.length, hp⟩)
        (by simp) ?_).map HomotopyEquiv.ofIso)
      ((nonempty_killedCrossing_word_exchange (k := k) x y over W hne hd _ _ _ _).map
        HomotopyEquiv.symm)
    · simpa [glReflect, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod]
        using stageWeight_cross p x y (mid ++ ([] : List (Strand n)) ++ q) hp
    · simp only [W, Layer.whisker, List.nil_append]
      rfl
    · simpa [W, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod] using h₁
    · simp only [← hWeq, Layer.whisker, List.nil_append]
      rfl
    · simpa [W, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod] using h₁'
    · simpa [glReflect, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod]
        using stageWeight_cross p x y (mid ++ [z, z.reverse] ++ q) hp
  · set W := nodeWord (2 * s) (capWord s (p ++ ([y, x] ++ mid)) z q) with hW
    have hWeq : nodeWord (2 * s) (capWord s (p ++ ([x, y] ++ mid)) z q) = W := by
      simp [W, capWord]
    have h₁ := stageWeight_cap (s := s) (p ++ ([y, x] ++ mid)) z q
      (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    have h₁' := stageWeight_cap (s := s) (p ++ ([x, y] ++ mid)) z q
      (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    rw [hWeq] at h₁'
    have hne : W ≠ [] := nodeWord_ne_nil (e := (1, (p ++ ([y, x] ++ mid)).length, z.label))
      (List.mem_append_right _ (List.mem_singleton_self _)) (by simp; omega)
    have hd := isDistant_of_le (k := k) (fun e he => le_of_mem_capWord (s := s) he)
      (i := ⟨p.length, hp⟩) (w := capWord s (p ++ ([y, x] ++ mid)) z q) (by simp)
    refine hΦ.nonempty_pathComplex_of_killed hw hw' rfl rfl hw.2.1.symm hw.2.2 hw'.1.symm rfl
      hw'.2.1.symm hw'.2.2
      ((hΦ.nonempty_layerComplex_killedCrossing rfl rfl (i := ⟨p.length, hp⟩) (by simp) ?_).map
        HomotopyEquiv.ofIso)
      (hΦ.nonempty_layerComplex_killedWord hw.2.1.symm hw.2.2 (word := W) ?_ ?_)
      (hΦ.nonempty_layerComplex_killedWord hw'.1.symm rfl (word := W) ?_ ?_)
      ((hΦ.nonempty_layerComplex_killedCrossing hw'.2.1.symm hw'.2.2 (i := ⟨p.length, hp⟩)
        (by simp) ?_).map HomotopyEquiv.ofIso)
      ((nonempty_killedCrossing_word_exchange (k := k) x y over W hne hd _ _ _ _).map
        HomotopyEquiv.symm)
    · simpa [glReflect, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod]
        using stageWeight_cross p x y (mid ++ [z.reverse, z] ++ q) hp
    · simp only [W, Layer.whisker, List.nil_append]
      rfl
    · simpa [W, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod] using h₁
    · simp only [← hWeq, Layer.whisker, List.nil_append]
      rfl
    · simpa [W, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod] using h₁'
    · simpa [glReflect, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross,
      Piece.dom, Piece.cod]
        using stageWeight_cross p x y (mid ++ ([] : List (Strand n)) ++ q) hp

end FoamCat

end
