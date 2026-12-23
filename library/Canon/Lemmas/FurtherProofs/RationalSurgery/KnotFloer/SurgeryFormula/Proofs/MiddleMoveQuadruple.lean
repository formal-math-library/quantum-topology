/-
The inputs of a move of the middle family in a quadruple.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMiddle

/-!
# The inputs of a move in a quadruple

As for the twisted triangle, the ends at the basepoint alone give those at three points, and two
of these that a connected set joins off the first three families make discs and triangles without
an edge on the last one unlabelled.  With cycles and products at the corners this gives the inputs
of the move of the middle family, at a far basepoint or with the basepoint one of the two.  Their
paths, and then their families, are any in some generic sets.

## Main results

* `KnotFloer.SurgeryFormula.MiddleMoveInputs.of_quadruple`: the inputs.
* `KnotFloer.SurgeryFormula.exists_generic_middleMoveInputs`: they hold at generic choices.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen Cls exponent)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) (m₀ : Fin M.k) {N m : ℕ}
  {J : Fin 4 → Fin 4 → M.PathOn} {L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}

/-- **The inputs of a move of the middle family in a quadruple**: from the ends at the basepoint
alone, positivity, two points joined off the first three families, cycles and products. -/
theorem MiddleMoveInputs.of_quadruple {w z : M.Surface}
    (hw : ∀ i, w ∉ circleSet (M.curve i)) (hz : ∀ i, z ∉ circleSet (M.curve i))
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i)))
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
    (ht : ∀ i j l, i < j → j < l → TriangleEnds (truncValue N) (M.curve i) (M.curve j) (M.curve l)
      (fun _ => M.w m₀) (J i j) (J j l) (J i l) (L i j l))
    (hrec : RectangleEnds (truncValue N) (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr)
    (hnn : ∀ x y u v
      (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y u v),
      ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k)
    {κ ι : Type*} [Fintype κ] [Fintype (Gen (M.curve 1) (M.curve 2))]
    [Fintype (Gen (M.curve 1) (M.curve 3))] [DecidableEq (Gen (M.curve 1) (M.curve 3))]
    {θ : κ → Gen (M.curve 1) (M.curve 2)} {θ' : ι → Gen (M.curve 1) (M.curve 3)}
    {θ'' : ι → Gen (M.curve 2) (M.curve 3)} {ℓ : ι → ZMod m}
    {e : ι → Gen (M.curve 1) (M.curve 3) → TwistedRing N m}
    (hθ : ∀ y, ∑ i, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, w, z] (J 1 2)
      (θ i) y = 0)
    (hθ' : ∀ k y, discSum (twistedValue N m) (M.curve 1) (M.curve 3) ![M.w m₀, w, z] (J 1 3)
      (θ' k) y = 0)
    (hθ'' : ∀ k y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, w, z] (J 2 3)
      (θ'' k) y = 0)
    (hprod : ∀ k v, ∑ i, triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3)
      ![M.w m₀, w, z] (L 1 2 3) (θ i) (θ'' k) v =
        (if v = θ' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) +
          ∑ y, e k y * discSum (twistedValue N m) (M.curve 1) (M.curve 3) ![M.w m₀, w, z] (J 1 3)
            y v) :
    MiddleMoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z]
      (J 0 1) (J 1 2) (J 2 3) (J 0 2) (J 1 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr
      θ θ' θ'' ℓ e := by
  have hT' : ∀ {i j : Fin 4}, i ≠ 3 → j ≠ 3 → ∀ {x y : Gen (M.curve i) (M.curve j)}
      (φ : Cls (M.curve i) (M.curve j) x y),
      exponent (M.curve i) (M.curve j) ![M.w m₀, w, z] φ 1 =
        exponent (M.curve i) (M.curve j) ![M.w m₀, w, z] φ 2 :=
    fun {i j} hi hj {x y} φ => exponent_eq_of_isPreconnected (i := 1) (j := 2)
      (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) hT hwT hzT (hTd i hi) (hTd j hj)
      (threePoints_offCurves m₀ hw hz i j) φ
  have htri := fun {i j l : Fin 4} (hij : i < j) (hjl : j < l) =>
    threePoints_triangleEnds Δ m₀ hw hz hij hjl hJ (hL i j l hij hjl) (ht i j l hij hjl)
  exact {
    family₀ := M.isCurveFamily_curve 0
    family₁ := M.isCurveFamily_curve 1
    family₂ := M.isCurveFamily_curve 2
    family₃ := M.isCurveFamily_curve 3
    crosses₀₁ := HS.crosses_curve (by decide)
    crosses₀₂ := HS.crosses_curve (by decide)
    crosses₀₃ := HS.crosses_curve (by decide)
    crosses₁₂ := HS.crosses_curve (by decide)
    crosses₁₃ := HS.crosses_curve (by decide)
    crosses₂₃ := HS.crosses_curve (by decide)
    triangles₁ := htri (by decide) (by decide)
    triangles₂ := htri (by decide) (by decide)
    triangles₄ := htri (by decide) (by decide)
    rectangles := threePoints_rectangleEnds Δ m₀ hw hz hJ hL hrec hnn
    label_old := fun _ _ t => hT' (by decide) (by decide) t.1.1
    label_new := fun _ _ t => hT' (by decide) (by decide) t.1.1
    label_move := fun _ _ _ t => triangleExponent_eq_of_isPreconnected (i := 1) (j := 2)
      (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) hT hwT hzT
      (hTd 0 (by decide)) (hTd 1 (by decide)) (hTd 2 (by decide))
      (fun a => ⟨threePoints_notMem m₀ hw hz a 0, threePoints_notMem m₀ hw hz a 1,
        threePoints_notMem m₀ hw hz a 2⟩) t.1.1
    cycle := hθ
    cycle' := hθ'
    cycle'' := hθ''
    product := hprod }

/-- **The inputs hold at generic choices.**  For paths in some generic sets of the pairs there are
generic sets of families of the triples such that families in them, with cycles and products at the
corners, give the inputs at every bound with some family of rectangles. -/
theorem exists_generic_middleMoveInputs [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : MultiAnalyticData M)
    (I : MinusParity.SystemInputs) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hfacts : Plus.HasPlusTriangleFacts) (m₀ : Fin M.k) {w z : M.Surface}
    (hw : ∀ i, w ∉ circleSet (M.curve i)) (hz : ∀ i, z ∉ circleSet (M.curve i))
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i))) :
    ∃ S : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → M.PathOn,
        (∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
      ∃ F : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn → Prop,
        (∀ i j l, i < j → j < l → HoldsForGenericTriangleFamily (range ∘ M.curve i)
          (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
          (J i l) (F i j l)) ∧
        ∀ L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn,
          (∀ i j l, i < j → j < l → F i j l (L i j l)) →
        ∀ {N m : ℕ} {κ ι : Type*} [Fintype κ] [Fintype (Gen (M.curve 1) (M.curve 2))]
          [Fintype (Gen (M.curve 1) (M.curve 3))] [DecidableEq (Gen (M.curve 1) (M.curve 3))]
          {θ : κ → Gen (M.curve 1) (M.curve 2)} {θ' : ι → Gen (M.curve 1) (M.curve 3)}
          {θ'' : ι → Gen (M.curve 2) (M.curve 3)} {ℓ : ι → ZMod m}
          {e : ι → Gen (M.curve 1) (M.curve 3) → TwistedRing N m},
          (∀ y, ∑ i, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, w, z] (J 1 2)
            (θ i) y = 0) →
          (∀ k y, discSum (twistedValue N m) (M.curve 1) (M.curve 3) ![M.w m₀, w, z] (J 1 3)
            (θ' k) y = 0) →
          (∀ k y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, w, z] (J 2 3)
            (θ'' k) y = 0) →
          (∀ k v, ∑ i, triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3)
            ![M.w m₀, w, z] (L 1 2 3) (θ i) (θ'' k) v =
              (if v = θ' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) +
                ∑ y, e k y * discSum (twistedValue N m) (M.curve 1) (M.curve 3) ![M.w m₀, w, z]
                  (J 1 3) y v) →
          ∃ Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
              TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x,
            MiddleMoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
              ![M.w m₀, w, z] (J 0 1) (J 1 2) (J 2 3) (J 0 2) (J 1 3) (J 0 3) (L 0 1 2) (L 0 2 3)
              (L 1 2 3) (L 0 1 3) Jr θ θ' θ'' ℓ e := by
  obtain ⟨S, hS, h⟩ := Plus.exists_generic_families Δ I hk hadm (hfacts _ Δ hk hadm) m₀
  refine ⟨S, hS, fun J hJ => ?_⟩
  obtain ⟨F, hF, hfam, -, hQ⟩ := h J hJ
  refine ⟨F, hF, ?_⟩
  intro L hL N m κ ι _ _ _ _ θ θ' θ'' ℓ e hθ hθ' hθ'' hprod
  obtain ⟨ht, hrec⟩ := hQ L hL
  obtain ⟨Jr, hr, hnn⟩ := hrec N
  exact ⟨Jr, MiddleMoveInputs.of_quadruple Δ m₀ hw hz hT hwT hzT hTd (fun i j h => (hJ i j h).1)
    (fun i j l a b => hfam i j l _ a b (hL i j l a b)) (fun i j l a b => ht i j l a b N) hr hnn
    hθ hθ' hθ'' hprod⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
