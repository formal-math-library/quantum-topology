import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjunctions with a named unit and counit

`HigherCat.UnitCounitCell` says that a 4-simplex of a bisimplicial space presents an adjunction
by some unit and some counit. This file names the two: `HigherCat.UnitCounitCellOf Y ω η ε`
says that the 4-simplex `ω` presents an adjunction with unit `η` and counit `ε`.

## Main statements

* `HigherCat.unitCounitCell_iff_exists_unitCounitCellOf`: a 4-simplex presents an adjunction
  exactly when it presents one with some unit and some counit.
* `HigherCat.UnitCounitCellOf.map`: maps of bisimplicial spaces preserve adjunctions, and send
  the unit and the counit to the unit and the counit.
* `HigherCat.unitCounitCellOf_degenerateSimplex`: the identity 1-morphism of an object is
  adjoint to itself, with identity 2-morphisms as unit and counit.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

variable (Y) in
/-- A 4-simplex `ω` with edges `r'`, `l`, `r`, `l'` presents an adjunction with unit `η` and
counit `ε`: the conditions of `HigherCat.UnitCounitCell`, for the given unit, from the identity
`ω_{11}` to `ω_{13}`, and the given counit, from `ω_{02}` to the identity `ω_{22}`. -/
def UnitCounitCellOf (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (Y _⦋1⦌)) : Prop :=
  ∃ (T T' : HoArrow (Y _⦋2⦌)) (η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)),
    T.src = triangleOf Y ω 0 1 2 ∧ T.tgt = triangleOf Y ω 2 3 4 ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
    ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
    HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η' ∧
    HoArrow.IsComposite (T'.map (Y.δ 1)) ε ε' ∧
    (∃ W : HoArrow (Y _⦋2⦌), W.src = triangleOf Y ω 0 1 1 ∧ W.tgt = triangleOf Y ω 0 1 3 ∧
      W.map (Y.δ 2) = HoArrow.id (edgeOf Y ω 0 1) ∧ W.map (Y.δ 0) = η ∧ W.map (Y.δ 1) = ηr) ∧
    (∃ W : HoArrow (Y _⦋2⦌), W.src = triangleOf Y ω 0 2 3 ∧ W.tgt = triangleOf Y ω 2 2 3 ∧
      W.map (Y.δ 2) = ε ∧ W.map (Y.δ 0) = HoArrow.id (edgeOf Y ω 2 3) ∧ W.map (Y.δ 1) = rε) ∧
    (∃ W : HoArrow (Y _⦋2⦌), W.src = triangleOf Y ω 3 3 4 ∧ W.tgt = triangleOf Y ω 1 3 4 ∧
      W.map (Y.δ 2) = η' ∧ W.map (Y.δ 0) = HoArrow.id (edgeOf Y ω 3 4) ∧ W.map (Y.δ 1) = lη) ∧
    (∃ W : HoArrow (Y _⦋2⦌), W.src = triangleOf Y ω 1 2 4 ∧ W.tgt = triangleOf Y ω 1 2 2 ∧
      W.map (Y.δ 2) = HoArrow.id (edgeOf Y ω 1 2) ∧ W.map (Y.δ 0) = ε' ∧ W.map (Y.δ 1) = εl) ∧
    (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite lη εl z ∧
      HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id (edgeOf Y ω 1 2))) ∧
    ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
      HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id (edgeOf Y ω 0 1))

/-- A 4-simplex presents an adjunction exactly when it presents an adjunction with some unit
and some counit. -/
theorem unitCounitCell_iff_exists_unitCounitCellOf (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    UnitCounitCell Y ω ↔ ∃ η ε : HoArrow (Y _⦋1⦌), UnitCounitCellOf Y ω η ε :=
  ⟨fun ⟨T, T', η, ε, h⟩ => ⟨η, ε, T, T', h⟩, fun ⟨η, ε, T, T', h⟩ => ⟨T, T', η, ε, h⟩⟩

/-- The unit of an adjunction presented by `ω` goes from the identity `ω_{11}` to the composite
`ω_{13}`, and the counit from the composite `ω_{02}` to the identity `ω_{22}`. -/
theorem UnitCounitCellOf.ends {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y ω η ε) :
    η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
      ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, -, -, -, -, h1, h2, h3, h4, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- A map of bisimplicial spaces sends a 4-simplex presenting an adjunction with unit `η` and
counit `ε` to one presenting an adjunction with the images of `η` and `ε` as unit and
counit. -/
theorem UnitCounitCellOf.map (φ : Y ⟶ Y') {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)}
    (h : UnitCounitCellOf Y ω η ε) :
    UnitCounitCellOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (η.map (φ.app (op ⦋1⦌))) (ε.map (φ.app (op ⦋1⦌))) := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, h₁, h₂, hηs, hηt, hεs, hεt, hη, hε,
    ⟨C, hCs, hCt, hC2, hC0, hC1⟩, ⟨D, hDs, hDt, hD2, hD0, hD1⟩, ⟨A, hAs, hAt, hA2, hA0, hA1⟩,
    ⟨B, hBs, hBt, hB2, hB0, hB1⟩, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) = (u.map (Y.δ i)).map (φ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op φ (SimplexCategory.δ i) u
  have hs : ∀ (u : HoArrow (Y _⦋2⦌)) (a b c : Fin 5), u.src = triangleOf Y ω a b c →
      (u.map (φ.app (op ⦋2⦌))).src =
        triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b c := by
    intro u a b c hu
    rw [HoArrow.src_map, hu, triangleOf_map]
  have ht : ∀ (u : HoArrow (Y _⦋2⦌)) (a b c : Fin 5), u.tgt = triangleOf Y ω a b c →
      (u.map (φ.app (op ⦋2⦌))).tgt =
        triangleOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b c := by
    intro u a b c hu
    rw [HoArrow.tgt_map, hu, triangleOf_map]
  have hid : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3) (a b : Fin 5),
      u.map (Y.δ i) = HoArrow.id (edgeOf Y ω a b) →
        (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) =
          HoArrow.id (edgeOf Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b) := by
    intro u i a b hu
    rw [hδ, hu, HoArrow.map_id_arrow, edgeOf_map]
  have hf : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3) (v : HoArrow (Y _⦋1⦌)), u.map (Y.δ i) = v →
      (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) = v.map (φ.app (op ⦋1⦌)) := by
    intro u i v hu
    rw [hδ, hu]
  refine ⟨T.map (φ.app (op ⦋2⦌)), T'.map (φ.app (op ⦋2⦌)), η'.map (φ.app (op ⦋1⦌)),
    ε'.map (φ.app (op ⦋1⦌)), lη.map (φ.app (op ⦋1⦌)), εl.map (φ.app (op ⦋1⦌)),
    ηr.map (φ.app (op ⦋1⦌)), rε.map (φ.app (op ⦋1⦌)), hs T _ _ _ hTs, ht T _ _ _ hTt, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨C.map (φ.app (op ⦋2⦌)), hs C _ _ _ hCs, ht C _ _ _ hCt, hid C 2 _ _ hC2, hf C 0 _ hC0,
      hf C 1 _ hC1⟩,
    ⟨D.map (φ.app (op ⦋2⦌)), hs D _ _ _ hDs, ht D _ _ _ hDt, hf D 2 _ hD2, hid D 0 _ _ hD0,
      hf D 1 _ hD1⟩,
    ⟨A.map (φ.app (op ⦋2⦌)), hs A _ _ _ hAs, ht A _ _ _ hAt, hf A 2 _ hA2, hid A 0 _ _ hA0,
      hf A 1 _ hA1⟩,
    ⟨B.map (φ.app (op ⦋2⦌)), hs B _ _ _ hBs, ht B _ _ _ hBt, hid B 2 _ _ hB2, hf B 0 _ hB0,
      hf B 1 _ hB1⟩,
    ⟨z.map (φ.app (op ⦋1⦌)), hz.map _, ?_⟩, ⟨w.map (φ.app (op ⦋1⦌)), hw.map _, ?_⟩⟩
  · have := h₁.map (φ.app (op ⦋2⦌))
    rwa [HoArrow.map_id_arrow] at this
  · have := h₂.map (φ.app (op ⦋2⦌))
    rwa [HoArrow.map_id_arrow] at this
  · rw [HoArrow.src_map, hηs, edgeOf_map]
  · rw [HoArrow.tgt_map, hηt, edgeOf_map]
  · rw [HoArrow.src_map, hεs, edgeOf_map]
  · rw [HoArrow.tgt_map, hεt, edgeOf_map]
  · have := hη.map (φ.app (op ⦋1⦌))
    rw [hδ]
    have e1 : ((T'.map (Y.δ 0)).map (φ.app (op ⦋1⦌))).map (Y'.δ 1) =
        ((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ.app (op ⦋0⦌)) :=
      HoArrow.map_map_op φ (SimplexCategory.δ 1) _
    have e2 : (((T'.map (Y.δ 0)).map (Y.δ 1)).map (φ.app (op ⦋0⦌))).map (Y'.σ 0) =
        (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)).map (φ.app (op ⦋1⦌)) :=
      HoArrow.map_map_op φ (SimplexCategory.σ 0) _
    rw [e1, e2]
    exact this
  · have := hε.map (φ.app (op ⦋1⦌))
    rw [hδ]
    exact this
  · have := hz'.map (φ.app (op ⦋1⦌))
    rw [HoArrow.map_id_arrow, ← edgeOf_map] at this
    rw [hδ]
    exact this
  · have := hw'.map (φ.app (op ⦋1⦌))
    rw [HoArrow.map_id_arrow, ← edgeOf_map] at this
    rw [hδ]
    exact this

/-- The degenerate 4-simplex on an object presents an adjunction of the identity 1-morphism
with itself whose unit and counit are the identity 2-morphism of that 1-morphism. -/
theorem unitCounitCellOf_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    UnitCounitCellOf Y (degenerateSimplex Y 4 x) (HoArrow.id (degenerateSimplex Y 1 x))
      (HoArrow.id (degenerateSimplex Y 1 x)) := by
  have hδ : ∀ i : Fin 3, ((Y.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) (degenerateSimplex Y 2 x) =
      degenerateSimplex Y 1 x := fun i => map_degenerateSimplex Y (SimplexCategory.δ i) x
  have hσ : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex Y 1 x)) = degenerateSimplex Y 1 x :=
    (congrArg (((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌))
      (map_degenerateSimplex Y (SimplexCategory.δ 1) x)).trans
      (map_degenerateSimplex Y (SimplexCategory.σ 0) x)
  have hW : ∀ a b c a' b' c' d e : Fin 5, ∀ i : Fin 3,
      ∃ W : HoArrow (Y _⦋2⦌), W.src = triangleOf Y (degenerateSimplex Y 4 x) a b c ∧
        W.tgt = triangleOf Y (degenerateSimplex Y 4 x) a' b' c' ∧
        W.map (Y.δ 2) = HoArrow.id (degenerateSimplex Y 1 x) ∧
        W.map (Y.δ 0) = HoArrow.id (degenerateSimplex Y 1 x) ∧
        W.map (Y.δ 1) = HoArrow.id (degenerateSimplex Y 1 x) := by
    intro a b c a' b' c' _ _ _
    refine ⟨HoArrow.id (degenerateSimplex Y 2 x), (triangleOf_degenerateSimplex Y x a b c).symm,
      (triangleOf_degenerateSimplex Y x a' b' c').symm, ?_, ?_, ?_⟩ <;>
    rw [HoArrow.map_id_arrow, hδ]
  refine ⟨HoArrow.id (degenerateSimplex Y 2 x), HoArrow.id (degenerateSimplex Y 2 x),
    HoArrow.id (degenerateSimplex Y 1 x), HoArrow.id (degenerateSimplex Y 1 x),
    HoArrow.id (degenerateSimplex Y 1 x), HoArrow.id (degenerateSimplex Y 1 x),
    HoArrow.id (degenerateSimplex Y 1 x), HoArrow.id (degenerateSimplex Y 1 x),
    (triangleOf_degenerateSimplex Y x 0 1 2).symm, (triangleOf_degenerateSimplex Y x 2 3 4).symm,
    HoArrow.isComposite_id _, HoArrow.isComposite_id _,
    (edgeOf_degenerateSimplex Y x 1 1).symm, (edgeOf_degenerateSimplex Y x 1 3).symm,
    (edgeOf_degenerateSimplex Y x 0 2).symm, (edgeOf_degenerateSimplex Y x 2 2).symm, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨HoArrow.id (degenerateSimplex Y 1 x), HoArrow.isComposite_id _, ?_⟩,
    ⟨HoArrow.id (degenerateSimplex Y 1 x), HoArrow.isComposite_id _, ?_⟩⟩
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow, hδ, hσ]
    exact HoArrow.isComposite_id _
  · rw [HoArrow.map_id_arrow, hδ]
    exact HoArrow.isComposite_id _
  · simpa only [edgeOf_degenerateSimplex] using hW 0 1 1 0 1 3 0 0 0
  · simpa only [edgeOf_degenerateSimplex] using hW 0 2 3 2 2 3 0 0 0
  · simpa only [edgeOf_degenerateSimplex] using hW 3 3 4 1 3 4 0 0 0
  · simpa only [edgeOf_degenerateSimplex] using hW 1 2 4 1 2 2 0 0 0
  · rw [HoArrow.map_id_arrow, hδ, edgeOf_degenerateSimplex]
    exact HoArrow.isComposite_id _
  · rw [HoArrow.map_id_arrow, hδ, edgeOf_degenerateSimplex]
    exact HoArrow.isComposite_id _

end HigherCat
