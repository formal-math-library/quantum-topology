/-
The third Reidemeister move keeps the complexes of its layers.
-/
import Canon.Lemmas.FoamCategories.Invariance.CrossingLayer
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral

/-!
# The third Reidemeister move

The two sequences of three crossings of a third Reidemeister move have homotopy equivalent
complexes, at a stage with a spare pair of labels `n`, `0`, as soon as the composites of Rickard
complexes at two neighbouring nodes satisfy the braid relation.

* `FoamCat.nonempty_pathComplex_three`: the complex of three layers.
* `FoamCat.IsFoamation.nonempty_killedImage_three`: composites of three shifted images.
* `FoamCat.nonempty_pathComplex_braid`: the move.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Limits KacMoody QuantumGroup
  Diagram.Layered HomologicalComplex

namespace FoamCat

variable {n : ℕ}

/-- The complex of three layers is their composite followed by straight strands. -/
theorem nonempty_pathComplex_three {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) {l₁ l₂ l₃ : LinkLayer n}
    {u u₁ u₂ v : List (Strand n)}
    (d₁ : l₁.dom Strand.reverse PEmpty.elim = u) (c₁ : l₁.cod Strand.reverse PEmpty.elim = u₁)
    (d₂ : l₂.dom Strand.reverse PEmpty.elim = u₁) (c₂ : l₂.cod Strand.reverse PEmpty.elim = u₂)
    (d₃ : l₃.dom Strand.reverse PEmpty.elim = u₂) (c₃ : l₃.cod Strand.reverse PEmpty.elim = v)
    (h : IsTanglePath u [l₁, l₂, l₃] v) :
    Nonempty (HomotopyEquiv (pathComplex o piece [l₁, l₂, l₃] u v h).1
      (hcompComplex (hcompComplex (castHomComplex (congrArg o d₁) (congrArg o c₁) (piece l₁))
        (hcompComplex (castHomComplex (congrArg o d₂) (congrArg o c₂) (piece l₂))
          (castHomComplex (congrArg o d₃) (congrArg o c₃) (piece l₃))))
        (identityComplex (o v))).1) := by
  have key : ∀ {a b c d a₁ b₁ b₂ c₂ c₃ d₃ : B} (K : BoundedHomComplex a₁ b₁)
      (L : BoundedHomComplex b₂ c₂) (M : BoundedHomComplex c₃ d₃) (p₁ : a₁ = a) (p₂ : b₁ = b)
      (p₃ : b₂ = b) (p₄ : c₂ = c) (p₅ : c₃ = c) (p₆ : d₃ = d) (q₁ : b₂ = b₁) (q₂ : c₃ = c₂)
      (q₃ : d₃ = d),
      Nonempty (HomotopyEquiv
        (hcompComplex (castHomComplex p₁ rfl K) (hcompComplex (castHomComplex q₁ rfl L)
          (hcompComplex (castHomComplex q₂ rfl M)
            (castHomComplex rfl q₃ (identityComplex d₃))))).1
        (hcompComplex (hcompComplex (castHomComplex p₁ p₂ K)
          (hcompComplex (castHomComplex p₃ p₄ L) (castHomComplex p₅ p₆ M)))
            (identityComplex d)).1) := by
    intro a b c d a₁ b₁ b₂ c₂ c₃ d₃ K L M p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃
    subst p₁ p₂ p₃ p₄ p₅ p₆
    exact ⟨((HomotopyEquiv.ofIso (hcompComplexAssociator K (hcompComplex L M) _)).trans
      (hcompComplexHomotopyEquiv (K := K) (.refl _)
        (.ofIso (hcompComplexAssociator L M (identityComplex _))))).symm⟩
  exact key (piece l₁) (piece l₂) (piece l₃) (congrArg o d₁) (congrArg o c₁) (congrArg o d₂)
    (congrArg o c₂) (congrArg o d₃) (congrArg o c₃) (congrArg o h.2.1.symm)
    (congrArg o h.2.2.1.symm) (congrArg o h.2.2.2)

variable {k : Type u} [Field k] {s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The layer of a crossing at a given node, between given words. -/
theorem IsFoamation.nonempty_layerComplex_cross_cast (hΦ : IsFoamation n Φ) (x y : Strand n)
    (over : Bool) (p q : List (Strand n)) {u v : List (Strand n)} (hu : p ++ [x, y] ++ q = u)
    (hv : p ++ [y, x] ++ q = v) (i : Fin (2 * s - 1)) (hi : (i : ℕ) = p.length)
    (hμ : glReflect i (stageWeight s u) = stageWeight s v) :
    Nonempty ((castHomComplex (congrArg (fun w => completedObj Φ (stageWeight s w)) hu)
        (congrArg (fun w => completedObj Φ (stageWeight s w)) hv)
          (layerComplex Φ hΦ.additive hΦ.rickardBounded (p, Piece.cross x y over, q))).1 ≅
      (hΦ.killedImage (killedShifted (killedRickard (k := k) n i (stageWeight s u)
        (stageWeight s v) hμ over) (crossingShift x y over))).1) := by
  subst hu hv
  obtain ⟨i, hlt⟩ := i
  obtain rfl : i = p.length := hi
  exact hΦ.nonempty_layerComplex_cross x y over p q _ hμ

/-- Three shifted images compose to the shifted image of the composite. -/
theorem IsFoamation.nonempty_killedImage_three (hΦ : IsFoamation n Φ)
    {l₀ l₁ l₂ l₃ : Fin (2 * s) → ℤ}
    (K₁ : BoundedHomComplex (killedWeight (k := k) n l₀) (killedWeight n l₁))
    (K₂ : BoundedHomComplex (killedWeight (k := k) n l₁) (killedWeight n l₂))
    (K₃ : BoundedHomComplex (killedWeight (k := k) n l₂) (killedWeight n l₃)) (t₁ t₂ t₃ : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (hΦ.killedImage (killedShifted K₁ t₁))
        (hcompComplex (hΦ.killedImage (killedShifted K₂ t₂))
          (hΦ.killedImage (killedShifted K₃ t₃)))).1
      (hΦ.killedImage
        (killedShifted (hcompComplex K₁ (hcompComplex K₂ K₃)) (t₃ + t₂ + t₁))).1) := by
  obtain ⟨a⟩ := hΦ.nonempty_killedImage_hcompComplex (killedShifted K₂ t₂) (killedShifted K₃ t₃)
  obtain ⟨b⟩ := nonempty_hcompComplex_killedShifted_add K₂ K₃ t₂ t₃
  obtain ⟨c⟩ := hΦ.nonempty_killedImage_hcompComplex (killedShifted K₁ t₁)
    (killedShifted (hcompComplex K₂ K₃) (t₃ + t₂))
  obtain ⟨d⟩ := nonempty_hcompComplex_killedShifted_add K₁ (hcompComplex K₂ K₃) t₁ (t₃ + t₂)
  exact ⟨((hcompComplexHomotopyEquiv (K := hΦ.killedImage (killedShifted K₁ t₁)) (.refl _)
    ((HomotopyEquiv.ofIso a).trans (hΦ.killedImageHomotopyEquiv b))).trans
      (HomotopyEquiv.ofIso c)).trans (hΦ.killedImageHomotopyEquiv d)⟩

/-- **The third Reidemeister move**, at a stage with one pair to spare, if the Rickard complexes
at neighbouring nodes satisfy the braid relation. -/
theorem nonempty_pathComplex_braid (hΦ : IsFoamation n Φ) (x y z : Strand n) (over : Bool)
    (p q w w' : List (Strand n))
    (h : IsTanglePath w ([(([], Piece.cross x y over, [z]) : LinkLayer n),
      ([y], Piece.cross x z over, []), ([], Piece.cross y z over, [x])].map
        (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([(([x], Piece.cross y z over, []) : LinkLayer n),
      ([], Piece.cross x z over, [y]), ([z], Piece.cross x y over, [])].map
        (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage (s - 1) ([(([], Piece.cross x y over, [z]) : LinkLayer n),
      ([y], Piece.cross x z over, []), ([], Piece.cross y z over, [x])].map
        (Layer.whisker p q)))
    (hbraid : ∀ (a b : Fin (2 * s - 1)), (a : ℕ) + 1 = b → ∀ (inverse : Bool)
      (lam l₁ l₂ l₁' l₂' mu : Fin (2 * s) → ℤ) (h₁ : glReflect a lam = l₁)
      (h₂ : glReflect b l₁ = l₂) (h₃ : glReflect a l₂ = mu) (h₁' : glReflect b lam = l₁')
      (h₂' : glReflect a l₁' = l₂') (h₃' : glReflect b l₂' = mu),
      IsBounded n lam → (∃ r : Fin (2 * s), (b : ℕ) + 1 < r ∧ lam r = n) →
      Nonempty (HomotopyEquiv
        (hcompComplex (killedRickard (k := k) n a lam l₁ h₁ inverse)
          (hcompComplex (killedRickard n b l₁ l₂ h₂ inverse)
            (killedRickard n a l₂ mu h₃ inverse))).1
        (hcompComplex (killedRickard (k := k) n b lam l₁' h₁' inverse)
          (hcompComplex (killedRickard n a l₁' l₂' h₂' inverse)
            (killedRickard n b l₂' mu h₃' inverse))).1)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  obtain rfl : w = p ++ [x, y, z] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom]
  obtain rfl : w' = p ++ [z, y, x] ++ q := by
    rw [← h.2.2.2]
    simp [Layer.whisker, Layer.cod, Piece.cross, Piece.cod]
  have hl := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).1
  simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom] at hl
  have hls : [(([], Piece.cross x y over, [z]) : LinkLayer n), ([y], Piece.cross x z over, []),
      ([], Piece.cross y z over, [x])].map (Layer.whisker p q) =
        [(p, Piece.cross x y over, [z] ++ q), (p ++ [y], Piece.cross x z over, q),
          (p, Piece.cross y z over, [x] ++ q)] := by
    simp [Layer.whisker]
  have hls' : [(([x], Piece.cross y z over, []) : LinkLayer n), ([], Piece.cross x z over, [y]),
      ([z], Piece.cross x y over, [])].map (Layer.whisker p q) =
        [(p ++ [x], Piece.cross y z over, q), (p, Piece.cross x z over, [y] ++ q),
          (p ++ [z], Piece.cross x y over, q)] := by
    simp [Layer.whisker]
  revert h h'
  rw [hls, hls']
  intro h h'
  -- the nodes of the crossings and the weights along them
  let a : Fin (2 * s - 1) := ⟨p.length, by omega⟩
  let b : Fin (2 * s - 1) := ⟨p.length + 1, by omega⟩
  have hr : ∀ (x y : Strand n) (p q : List (Strand n)) {u v : List (Strand n)}
      (_ : p ++ [x, y] ++ q = u) (_ : p ++ [y, x] ++ q = v) (i : Fin (2 * s - 1)),
      (i : ℕ) = p.length → glReflect i (stageWeight s u) = stageWeight s v := by
    intro x y p q u v hu hv i hi
    subst hu hv
    obtain ⟨i, hlt⟩ := i
    obtain rfl : i = p.length := hi
    exact stageWeight_cross p x y q _
  have hb₁ : ∀ t : Strand n, (b : ℕ) = (p ++ [t]).length := fun t => by simp [b]
  have hlabel : ∀ t : Strand n, t.label ≤ n := fun t => by
    have := t.colour_lt
    unfold Strand.label
    split <;> omega
  have hB : IsBounded n (stageWeight s (p ++ [x, y, z] ++ q)) := fun i => by
    refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
    rw [List.getD_eq_getElem?_getD]
    cases hg : (stageObject s (p ++ [x, y, z] ++ q))[(i : ℕ)]? with
    | none => exact Nat.zero_le n
    | some c =>
      have hc := List.mem_of_getElem? hg
      simp only [stageObject, List.mem_append, List.mem_map, List.mem_replicate] at hc
      rcases hc with (⟨t, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
      · exact hlabel t
      · exact le_rfl
      · exact Nat.zero_le n
  have hspare : ∃ r : Fin (2 * s), (b : ℕ) + 1 < r ∧
      stageWeight s (p ++ [x, y, z] ++ q) r = n := by
    have hlen : (p ++ [x, y, z] ++ q).length = p.length + q.length + 3 := by simp; omega
    obtain ⟨t, ht⟩ := he
    refine ⟨⟨(p ++ [x, y, z] ++ q).length, by omega⟩, by simp [b]; omega, ?_⟩
    show (((stageObject s _).getD _ 0 : ℕ) : ℤ) = _
    rw [stageObject, List.getD_eq_getElem?_getD, List.append_assoc _ (List.replicate _ n),
      List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_replicate, if_pos (by simp at ht ⊢; omega)]
    rfl
  -- the two sequences as images of the two sides of the braid relation
  obtain ⟨P⟩ := nonempty_pathComplex_three (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded)
    (u₁ := p ++ [y, x, z] ++ q) (u₂ := p ++ [y, z, x] ++ q)
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod])
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod])
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod]) h
  obtain ⟨P'⟩ := nonempty_pathComplex_three (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded)
    (u₁ := p ++ [x, z, y] ++ q) (u₂ := p ++ [z, x, y] ++ q)
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod])
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod])
    (by simp [Layer.dom, Piece.cross, Piece.dom]) (by simp [Layer.cod, Piece.cross, Piece.cod]) h'
  obtain ⟨e₁⟩ := hΦ.nonempty_layerComplex_cross_cast x y over p ([z] ++ q)
    (u := p ++ [x, y, z] ++ q) (v := p ++ [y, x, z] ++ q) (by simp) (by simp) a rfl
    (hr x y p ([z] ++ q) (by simp) (by simp) a rfl)
  obtain ⟨e₂⟩ := hΦ.nonempty_layerComplex_cross_cast x z over (p ++ [y]) q
    (u := p ++ [y, x, z] ++ q) (v := p ++ [y, z, x] ++ q) (by simp) (by simp) b (hb₁ y)
    (hr x z (p ++ [y]) q (by simp) (by simp) b (hb₁ y))
  obtain ⟨e₃⟩ := hΦ.nonempty_layerComplex_cross_cast y z over p ([x] ++ q)
    (u := p ++ [y, z, x] ++ q) (v := p ++ [z, y, x] ++ q) (by simp) (by simp) a rfl
    (hr y z p ([x] ++ q) (by simp) (by simp) a rfl)
  obtain ⟨f₁⟩ := hΦ.nonempty_layerComplex_cross_cast y z over (p ++ [x]) q
    (u := p ++ [x, y, z] ++ q) (v := p ++ [x, z, y] ++ q) (by simp) (by simp) b (hb₁ x)
    (hr y z (p ++ [x]) q (by simp) (by simp) b (hb₁ x))
  obtain ⟨f₂⟩ := hΦ.nonempty_layerComplex_cross_cast x z over p ([y] ++ q)
    (u := p ++ [x, z, y] ++ q) (v := p ++ [z, x, y] ++ q) (by simp) (by simp) a rfl
    (hr x z p ([y] ++ q) (by simp) (by simp) a rfl)
  obtain ⟨f₃⟩ := hΦ.nonempty_layerComplex_cross_cast x y over (p ++ [z]) q
    (u := p ++ [z, x, y] ++ q) (v := p ++ [z, y, x] ++ q) (by simp) (by simp) b (hb₁ z)
    (hr x y (p ++ [z]) q (by simp) (by simp) b (hb₁ z))
  obtain ⟨e⟩ := hbraid a b rfl over (stageWeight s (p ++ [x, y, z] ++ q))
    (stageWeight s (p ++ [y, x, z] ++ q)) (stageWeight s (p ++ [y, z, x] ++ q))
    (stageWeight s (p ++ [x, z, y] ++ q)) (stageWeight s (p ++ [z, x, y] ++ q))
    (stageWeight s (p ++ [z, y, x] ++ q))
    (hr x y p ([z] ++ q) (by simp) (by simp) a rfl)
    (hr x z (p ++ [y]) q (by simp) (by simp) b (hb₁ y))
    (hr y z p ([x] ++ q) (by simp) (by simp) a rfl)
    (hr y z (p ++ [x]) q (by simp) (by simp) b (hb₁ x))
    (hr x z p ([y] ++ q) (by simp) (by simp) a rfl)
    (hr x y (p ++ [z]) q (by simp) (by simp) b (hb₁ z)) hB hspare
  obtain ⟨g⟩ := hΦ.nonempty_killedImage_three (killedRickard (k := k) n a _ _ _ over)
    (killedRickard n b _ _ _ over) (killedRickard n a _ _ _ over) (crossingShift x y over)
    (crossingShift x z over) (crossingShift y z over)
  obtain ⟨g'⟩ := hΦ.nonempty_killedImage_three (killedRickard (k := k) n b _ _ _ over)
    (killedRickard n a _ _ _ over) (killedRickard n b _ _ _ over) (crossingShift y z over)
    (crossingShift x z over) (crossingShift x y over)
  obtain ⟨c⟩ := nonempty_killedShifted_congr _ e
    (crossingShift x y over + crossingShift x z over + crossingShift y z over)
  rw [show crossingShift y z over + crossingShift x z over + crossingShift x y over =
    crossingShift x y over + crossingShift x z over + crossingShift y z over by ring] at g
  exact ⟨(P.trans (hcompComplexHomotopyEquiv
    ((hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso e₁)
      (hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso e₂) (.ofIso e₃))).trans
        (g.trans ((hΦ.killedImageHomotopyEquiv c).trans (g'.symm.trans
          (hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso f₁)
            (hcompComplexHomotopyEquiv (HomotopyEquiv.ofIso f₂) (.ofIso f₃))).symm))))
    (.refl _))).trans P'.symm⟩

end FoamCat

end
