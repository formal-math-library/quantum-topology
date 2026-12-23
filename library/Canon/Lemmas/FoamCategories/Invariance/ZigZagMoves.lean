/-
The zig-zag moves keep the complexes of their layers.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FoamCategories.Invariance.Passages
import Canon.Lemmas.FoamCategories.Invariance.SingleTerms

/-!
# The zig-zag moves

* `FoamCat.nonempty_pathComplex_zigzag`: a cup before a strand and a cap after it.
* `FoamCat.nonempty_pathComplex_zagzig`: a cup after a strand and a cap before it.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody Diagram.Layered HomologicalComplex

namespace FoamCat

variable {k : Type u} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- Two word layers whose word has the factorial multiplicity have the complex of no layers. -/
theorem nonempty_pathComplex_of_multiplicity (hΦ : IsFoamation n Φ) {l₁ l₂ : LinkLayer n}
    {u w : List (Strand n)} (h : IsTanglePath u [l₁, l₂] u)
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = w)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = w) (h₄ : l₂.cod Strand.reverse PEmpty.elim = u)
    {w₁ w₂ : List (ℤˣ × ℕ × ℕ)}
    (hl₁ : glLayerComplex (k := k) s l₁ = glWordComplex (nodeWord (2 * s) w₁) _ _)
    (hl₂ : glLayerComplex (k := k) s l₂ = glWordComplex (nodeWord (2 * s) w₂) _ _)
    (hw₁ : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) w₁) =
      stageWeight s w)
    (hw₂ : stageWeight s w + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) w₂) =
      stageWeight s u)
    (hm : UnitSurvives k n (stageWeight s u) →
      HasFactorialMultiplicity k n (stageWeight s u) (w₂ ++ w₁)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun x => completedObj Φ (stageWeight s x))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) [l₁, l₂] u u h).1
      (pathComplex (fun x => completedObj Φ (stageWeight s x))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) [] u u rfl).1) := by
  have : ∀ a b : LocalIdempotentCompletion (NFoam k n), HasZeroObject (a ⟶ b) :=
    fun _ _ => hasZeroObject_of_hasFiniteBiproducts _
  have hw : stageWeight s u +
      QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (w₂ ++ w₁)) =
        stageWeight s u := by
    rw [nodeWord_append]
    conv_rhs => rw [← hw₂, ← hw₁]
    simp [QuantumGroup.Udot.wtDiv]
    abel
  refine nonempty_pathComplex_pair _ _ h₁ h₂ h₃ h₄ h
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₁ h₂ hl₁ hw₁)
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₃ h₄ hl₂ hw₂) ?_
  obtain ⟨e⟩ := nonempty_completedFunctor_iso_unit hΦ (w₂ ++ w₁) hw hm
  obtain ⟨f⟩ := nonempty_completedFunctor_glDividedPower_comp Φ (nodeWord (2 * s) w₂)
    (nodeWord (2 * s) w₁) hw₁ hw₂ (by rwa [nodeWord_append] at hw)
  have heq : glDividedPower (k := k) (nodeWord (2 * s) w₂ ++ nodeWord (2 * s) w₁) _ _
      (by rwa [nodeWord_append] at hw) = glDividedPower (nodeWord (2 * s) (w₂ ++ w₁)) _ _ hw := by
    simp only [nodeWord_append]
  exact ⟨f ≪≫ (completedFunctor Φ _ _).mapIso (eqToIso heq) ≪≫ e⟩

/-- **A zig-zag.**  A cup before a strand followed by a cap after it has the complex of the straight
strand. -/
theorem nonempty_pathComplex_zigzag (hΦ : IsFoamation n Φ) (x : Strand n) (p q : List (Strand n))
    (w w' : List (Strand n))
    (h : IsTanglePath w ([(([], Piece.cup x, [x]) : LinkLayer n), ([x], Piece.cap x, [])].map
      (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([] : List (LinkLayer n)) w') (he : Even w.length)
    (hfit : FitsStage s ([(([], Piece.cup x, [x]) : LinkLayer n), ([x], Piece.cap x, [])].map
      (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  obtain rfl : w = w' := h'
  have hl := hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))
  obtain rfl : w = p ++ [x] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom]
  simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod, Piece.dom, Layer.dom] at hl
  have he' : Even (p.length + q.length + 1) := by simpa [add_assoc] using he
  refine nonempty_pathComplex_of_multiplicity hΦ h (w := p ++ [x, x.reverse, x] ++ q)
    (by simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod])
    (by simp [Layer.whisker, Layer.dom, Piece.cap, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cap, Piece.cod]) (w₁ := cupWord s p x (x :: q))
    (w₂ := capWord s (p ++ [x]) x q) ?_ ?_ ?_ ?_
    (fun h0 => hasFactorialMultiplicity_zigzag p q x he' (by omega) h0)
  · exact congrArg (fun t => glWordComplex (nodeWord (2 * s) (cupWord s t x (x :: q))) _ _)
      (List.append_nil p)
  · simp only [Layer.whisker, List.nil_append]
    rfl
  · simpa using stageWeight_cup p x (x :: q) (by simpa [add_assoc] using he')
      (by simp; omega)
  · simpa using stageWeight_cap (p ++ [x]) x q
      (by simpa [add_comm, add_left_comm, add_assoc] using he') (by simp; omega)

/-- **A zig-zag.**  A cup after a strand followed by a cap before it has the complex of the straight
strand. -/
theorem nonempty_pathComplex_zagzig (hΦ : IsFoamation n Φ) (x : Strand n) (p q : List (Strand n))
    (w w' : List (Strand n))
    (h : IsTanglePath w ([(([x.reverse], Piece.cup x, []) : LinkLayer n),
      ([], Piece.cap x, [x.reverse])].map (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([] : List (LinkLayer n)) w') (he : Even w.length)
    (hfit : FitsStage s ([(([x.reverse], Piece.cup x, []) : LinkLayer n),
      ([], Piece.cap x, [x.reverse])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  obtain rfl : w = w' := h'
  have hl := hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))
  obtain rfl : w = p ++ [x.reverse] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom]
  simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod, Piece.dom, Layer.dom] at hl
  have he' : Even (p.length + q.length + 1) := by simpa [add_assoc] using he
  refine nonempty_pathComplex_of_multiplicity hΦ h (w := p ++ [x.reverse, x, x.reverse] ++ q)
    (by simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod])
    (by simp [Layer.whisker, Layer.dom, Piece.cap, Piece.dom])
    (by simp [Layer.whisker, Layer.cod, Piece.cap, Piece.cod])
    (w₁ := cupWord s (p ++ [x.reverse]) x q) (w₂ := capWord s p x (x.reverse :: q)) ?_ ?_ ?_ ?_
    (fun h0 => hasFactorialMultiplicity_zagzig p q x he' (by omega) h0)
  · simp only [Layer.whisker, List.nil_append]
    rfl
  · exact congrArg (fun t => glWordComplex (nodeWord (2 * s) (capWord s t x (x.reverse :: q))) _ _)
      (List.append_nil p)
  · simpa using stageWeight_cup (p ++ [x.reverse]) x q
      (by simpa [add_comm, add_left_comm, add_assoc] using he') (by simp; omega)
  · simpa using stageWeight_cap p x (x.reverse :: q) (by simpa [add_assoc] using he')
      (by simp; omega)

end FoamCat

end
