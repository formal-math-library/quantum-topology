import Canon.Lemmas.HigherCat.HoArrow

/-!
# Unit, counit and whiskerings of the arrows presenting an adjunction

The six arrows of the homotopy category of `Y_{2,•}` that present an adjunction in a
bisimplicial space `Y` (`HigherCat.AdjunctionArrows`) are four horizontal composites and an
identification of two triangles. This file names their faces: the unit and the counit, the
copies of these, and the four whiskerings, which are arrows of the homotopy category of
`Y_{1,•}`. It also computes the outer faces of a triangle of a simplex.

## Main statements

* `HigherCat.exists_unit_counit_iff_adjunctionArrows`: a unit, a counit, their copies and four
  whiskerings with the two triangle identities are the same as six arrows presenting an
  adjunction.
* `HigherCat.δ_zero_triangleOf`, `HigherCat.δ_two_triangleOf`: the outer faces of the triangle
  on the vertices `a ≤ b ≤ c` of a simplex are its edges from `b` to `c` and from `a` to `b`.
* `HigherCat.UnitCounitCell`: the presentation of an adjunction by a 4-simplex with a unit and
  a counit; `HigherCat.unitCounitCell_iff_adjunctionArrows`, `HigherCat.UnitCounitCell.map` and
  `HigherCat.unitCounitCell_degenerateSimplex` transport the lemmas on six arrows to it.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A unit `η` and a counit `ε`, their copies `η'` and `ε'` under an identification `T` of two
triangles, and four whiskerings `lη`, `εl`, `ηr`, `rε` given by arrows of the homotopy category
of `Y_{2,•}` with the stated faces, such that the two triangle composites are identity arrows,
are the same as six arrows presenting an adjunction: the unit and the counit are faces of the
arrows `C` and `D`, their copies are faces of `A` and `B`, and the whiskerings are the middle
faces. The sources and targets of the unit and of the counit are the faces `u₁`, `u₂`, `c₁`,
`c₂` of the triangles. -/
theorem exists_unit_counit_iff_adjunctionArrows
    (sA tA sB tB sC tC sD tD sT tT : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (eA eB eC eD e₁ e₂ u₁ u₂ c₁ c₂ : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (hu₁ : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sC = u₁)
    (hu₂ : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) tC = u₂)
    (hc₁ : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sD = c₁)
    (hc₂ : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) tD = c₂) :
    (∃ (T T' : HoArrow (Y _⦋2⦌)) (η ε η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)),
      T.src = sT ∧ T.tgt = tT ∧
      HoArrow.IsComposite T T' (HoArrow.id T.src) ∧
      HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
      η.src = u₁ ∧ η.tgt = u₂ ∧ ε.src = c₁ ∧ ε.tgt = c₂ ∧
      HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η' ∧
      HoArrow.IsComposite (T'.map (Y.δ 1)) ε ε' ∧
      (∃ W : HoArrow (Y _⦋2⦌), W.src = sC ∧ W.tgt = tC ∧
        W.map (Y.δ 2) = HoArrow.id eC ∧ W.map (Y.δ 0) = η ∧ W.map (Y.δ 1) = ηr) ∧
      (∃ W : HoArrow (Y _⦋2⦌), W.src = sD ∧ W.tgt = tD ∧
        W.map (Y.δ 2) = ε ∧ W.map (Y.δ 0) = HoArrow.id eD ∧ W.map (Y.δ 1) = rε) ∧
      (∃ W : HoArrow (Y _⦋2⦌), W.src = sA ∧ W.tgt = tA ∧
        W.map (Y.δ 2) = η' ∧ W.map (Y.δ 0) = HoArrow.id eA ∧ W.map (Y.δ 1) = lη) ∧
      (∃ W : HoArrow (Y _⦋2⦌), W.src = sB ∧ W.tgt = tB ∧
        W.map (Y.δ 2) = HoArrow.id eB ∧ W.map (Y.δ 0) = ε' ∧ W.map (Y.δ 1) = εl) ∧
      (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite lη εl z ∧
        HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id e₁)) ∧
      ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
        HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id e₂)) ↔
    AdjunctionArrows Y sA tA sB tB sC tC sD tD sT tT eA eB eC eD e₁ e₂ := by
  constructor
  · rintro ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, h₁, h₂, -, -, -, -, hη, hε,
      ⟨C, hCs, hCt, hC, rfl, rfl⟩, ⟨D, hDs, hDt, rfl, hD, rfl⟩, ⟨A, hAs, hAt, rfl, hA, rfl⟩,
      ⟨B, hBs, hBt, hB, rfl, rfl⟩, hl, hr⟩
    exact ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, h₁, h₂, hA, hB,
      hC, hD, hη, hε, hl, hr⟩
  · rintro ⟨A, B, C, D, T, T', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, h₁, h₂, hA, hB,
      hC, hD, hη, hε, hl, hr⟩
    refine ⟨T, T', C.map (Y.δ 0), D.map (Y.δ 2), A.map (Y.δ 2), B.map (Y.δ 0), A.map (Y.δ 1),
      B.map (Y.δ 1), C.map (Y.δ 1), D.map (Y.δ 1), hTs, hTt, h₁, h₂, ?_, ?_, ?_, ?_, hη, hε,
      ⟨C, hCs, hCt, hC, rfl, rfl⟩, ⟨D, hDs, hDt, rfl, hD, rfl⟩, ⟨A, hAs, hAt, rfl, hA, rfl⟩,
      ⟨B, hBs, hBt, hB, rfl, rfl⟩, hl, hr⟩
    · rw [HoArrow.src_map, hCs, hu₁]
    · rw [HoArrow.tgt_map, hCt, hu₂]
    · rw [HoArrow.src_map, hDs, hc₁]
    · rw [HoArrow.tgt_map, hDt, hc₂]

/-- A face of a face of a simplex is the face along the composite operator. -/
theorem map_op_map_op {n k m : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (ψ : ⦋m⦌ ⟶ ⦋k⦌)
    (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) :
    ((Y.map ψ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω) =
      ((Y.map (ψ ≫ θ).op).app (op ⦋0⦌)).app (op ⦋0⦌) ω :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) ω) (Y.map_comp θ.op ψ.op)).symm

/-- The face `d₀` of the triangle on the vertices `a ≤ b ≤ c` of a simplex is its edge from `b`
to `c`. -/
theorem δ_zero_triangleOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) = edgeOf Y ω b c := by
  have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe b (b ⊔ c) le_sup_left := by
    ext i
    fin_cases i <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hab, sup_of_le_right hbc]
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

/-- The face `d₂` of the triangle on the vertices `a ≤ b ≤ c` of a simplex is its edge from `a`
to `b`. -/
theorem δ_two_triangleOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) = edgeOf Y ω a b := by
  have h : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left := by
    ext i
    fin_cases i <;> rfl
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

variable (Y) in
/-- A 4-simplex `ω` with edges `r'`, `l`, `r`, `l'` presents an adjunction by a unit and a
counit: there are arrows `T`, `T'` identifying the triangle `ω_{012}` with `ω_{234}`, a unit `η`
from the identity `ω_{11}` to `ω_{13}`, a counit `ε` from `ω_{02}` to the identity `ω_{22}`,
their copies `η'` and `ε'` under `T'`, and four whiskerings `lη`, `εl`, `ηr`, `rε`, each the
middle face of an arrow of the homotopy category of `Y_{2,•}` between two triangles of `ω`,
such that the two triangle composites are identity arrows. -/
def UnitCounitCell (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ (T T' : HoArrow (Y _⦋2⦌)) (η ε η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)),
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

/-- A 4-simplex presents an adjunction by a unit and a counit exactly when six arrows between
its triangles present an adjunction. -/
theorem unitCounitCell_iff_adjunctionArrows (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    UnitCounitCell Y ω ↔ AdjunctionArrows Y
      (triangleOf Y ω 3 3 4) (triangleOf Y ω 1 3 4) (triangleOf Y ω 1 2 4) (triangleOf Y ω 1 2 2)
      (triangleOf Y ω 0 1 1) (triangleOf Y ω 0 1 3) (triangleOf Y ω 0 2 3) (triangleOf Y ω 2 2 3)
      (triangleOf Y ω 0 1 2) (triangleOf Y ω 2 3 4) (edgeOf Y ω 3 4) (edgeOf Y ω 1 2)
      (edgeOf Y ω 0 1) (edgeOf Y ω 2 3) (edgeOf Y ω 1 2) (edgeOf Y ω 0 1) :=
  exists_unit_counit_iff_adjunctionArrows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (δ_zero_triangleOf ω (by decide) (by decide)) (δ_zero_triangleOf ω (by decide) (by decide))
    (δ_two_triangleOf ω _ _ _) (δ_two_triangleOf ω _ _ _)

/-- A map of bisimplicial spaces sends a 4-simplex presenting an adjunction by a unit and a
counit to one presenting an adjunction. -/
theorem UnitCounitCell.map {Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (h : UnitCounitCell Y ω) :
    UnitCounitCell Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) :=
  (unitCounitCell_iff_adjunctionArrows _).2
    (AdjunctionArrows.map_simplex φ ω (3, 3, 4) (1, 3, 4) (1, 2, 4) (1, 2, 2) (0, 1, 1) (0, 1, 3)
      (0, 2, 3) (2, 2, 3) (0, 1, 2) (2, 3, 4) (3, 4) (1, 2) (0, 1) (2, 3) (1, 2) (0, 1)
      ((unitCounitCell_iff_adjunctionArrows ω).1 h))

/-- The degenerate 4-simplex on an object presents an adjunction by a unit and a counit: the
identity 1-morphism is adjoint to itself. -/
theorem unitCounitCell_degenerateSimplex (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    UnitCounitCell Y (degenerateSimplex Y 4 x) :=
  (unitCounitCell_iff_adjunctionArrows _).2
    (adjunctionArrows_simplex_degenerateSimplex Y x (3, 3, 4) (1, 3, 4) (1, 2, 4) (1, 2, 2)
      (0, 1, 1) (0, 1, 3) (0, 2, 3) (2, 2, 3) (0, 1, 2) (2, 3, 4) (3, 4) (1, 2) (0, 1) (2, 3)
      (1, 2) (0, 1))

end HigherCat
