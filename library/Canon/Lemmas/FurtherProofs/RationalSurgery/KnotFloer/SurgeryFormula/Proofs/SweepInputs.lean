/-
The inputs of a move of a sweep in a quadruple.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepComposite

/-!
# The inputs of a move of a sweep

A move of a sweep lives in a quadruple with one basepoint: the first family, the second curve and
the two families of the move.  Two further points off its families are the points of the labels,
and as for the twisted triangle the ends at the basepoint give those at the three points.  So at
paths in some generic sets, families in further generic sets with cycles at the corners and their
product give the inputs of the move at every bound, and as the sets of a triple only depend on its
paths two moves with a common triple can use one family.

## Main results

* `KnotFloer.SurgeryFormula.MoveInputs.of_quadruple`: the inputs.
* `KnotFloer.SurgeryFormula.exists_generic_moveInputs`: they hold at generic choices.
* `KnotFloer.SurgeryFormula.exists_generic_move`: the same in the names of the four families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) (m₀ : Fin M.k) {N m : ℕ}
  {J : Fin 4 → Fin 4 → M.PathOn} {L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}

/-- **The inputs of a move in a quadruple**: from the ends at the basepoint alone, positivity at
two further points off the families, cycles at the corners and their product. -/
theorem MoveInputs.of_quadruple {p₁ p₂ : M.Surface} (hp₁ : ∀ i, p₁ ∉ circleSet (M.curve i))
    (hp₂ : ∀ i, p₂ ∉ circleSet (M.curve i))
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
    (ht : TriangleEnds (truncValue N) (M.curve 0) (M.curve 2) (M.curve 3) (fun _ => M.w m₀)
      (J 0 2) (J 2 3) (J 0 3) (L 0 2 3))
    (hrec : RectangleEnds (truncValue N) (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr)
    (hnn : ∀ x y u v
      (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y u v),
      ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k)
    {x : Gen (M.curve 1) (M.curve 2)} {x' : Gen (M.curve 1) (M.curve 3)}
    {τ : Gen (M.curve 2) (M.curve 3)} {ℓ : ZMod m}
    (hx : ∀ y, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, p₁, p₂] (J 1 2)
      x y = 0)
    (hτ : ∀ y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂] (J 2 3)
      τ y = 0)
    (hprod : ∀ y [Decidable (y = x')],
      triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂]
        (L 1 2 3) x τ y = if y = x' then AddMonoidAlgebra.single ℓ 1 else 0) :
    MoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂]
      (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 1 3) (L 0 2 3) (L 1 2 3) x x' τ ℓ where
  familyA := M.isCurveFamily_curve 0
  familyD := M.isCurveFamily_curve 1
  family := M.isCurveFamily_curve 2
  family' := M.isCurveFamily_curve 3
  crossesA := HS.crosses_curve (by decide)
  crossesAβ := HS.crosses_curve (by decide)
  crossesAβ' := HS.crosses_curve (by decide)
  crossesDβ := HS.crosses_curve (by decide)
  crossesDβ' := HS.crosses_curve (by decide)
  crosses := HS.crosses_curve (by decide)
  exists_rectangles := ⟨Jr, threePoints_rectangleEnds Δ m₀ hp₁ hp₂ hJ hL hrec hnn⟩
  triangles := threePoints_triangleEnds Δ m₀ hp₁ hp₂ (i := 0) (j := 2) (o := 3) (by decide)
    (by decide) hJ (hL 0 2 3 (by decide) (by decide)) ht
  cycle := hx
  cycleMove := hτ
  product := hprod

/-- **The inputs of a move hold at generic choices.**  For paths in some generic sets of the pairs
of an admissible quadruple there are generic sets of families of the triples such that families in
them give, for all cycles and products at the corners, the inputs at every bound. -/
theorem exists_generic_moveInputs [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs)
    (hk : M.k = 1) (hadm : M.IsAdmissible) (hfacts : Plus.HasPlusTriangleFacts) {p₁ p₂ : M.Surface}
    (hp₁ : ∀ i, p₁ ∉ circleSet (M.curve i)) (hp₂ : ∀ i, p₂ ∉ circleSet (M.curve i)) :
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
        ∀ {N m : ℕ} {x : Gen (M.curve 1) (M.curve 2)} {x' : Gen (M.curve 1) (M.curve 3)}
          {τ : Gen (M.curve 2) (M.curve 3)} {ℓ : ZMod m},
          (∀ y, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, p₁, p₂] (J 1 2)
            x y = 0) →
          (∀ y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂] (J 2 3)
            τ y = 0) →
          (∀ y [Decidable (y = x')],
            triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂]
              (L 1 2 3) x τ y = if y = x' then AddMonoidAlgebra.single ℓ 1 else 0) →
          MoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, p₁, p₂]
            (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 1 3) (L 0 2 3) (L 1 2 3)
            x x' τ ℓ := by
  obtain ⟨S, hS, h⟩ := Plus.exists_generic_families Δ I hk hadm (hfacts _ Δ hk hadm) m₀
  refine ⟨S, hS, fun J hJ => ?_⟩
  obtain ⟨F, hF, hfam, -, hQ⟩ := h J hJ
  refine ⟨F, hF, fun L hL N m x x' τ ℓ hx hτ hprod => ?_⟩
  obtain ⟨ht, hrec⟩ := hQ L hL
  obtain ⟨Jr, hr, hnn⟩ := hrec N
  exact MoveInputs.of_quadruple Δ m₀ hp₁ hp₂ (fun i j h => (hJ i j h).1)
    (fun i j l a b => hfam i j l _ a b (hL i j l a b)) (ht 0 2 3 (by decide) (by decide) N) hr hnn
    hx hτ hprod

section Named

variable {a δ β β' : Fin M.d → Circle → M.Surface} {B : Set M.Surface}
  {V : Set (SymmetricProductSpace M.Surface M.d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : M.Surface => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **A move at generic choices, in the names of its families.**  Quadruples of the moves of one
sweep have common data and share pairs and triples, so their generic sets are sets of one space. -/
theorem exists_generic_move [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs) (hk : M.k = 1)
    (hadm : M.IsAdmissible) (hfacts : Plus.HasPlusTriangleFacts) (ha : M.curve 0 = a)
    (hδ : M.curve 1 = δ) (hβ : M.curve 2 = β) (hβ' : M.curve 3 = β') (hB : Δ.marked = B)
    (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g) {p₁ p₂ : M.Surface}
    (hp₁ : ∀ i, p₁ ∉ circleSet (M.curve i)) (hp₂ : ∀ i, p₂ ∉ circleSet (M.curve i)) :
    ∃ (ha₁ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ δ) B V g J)
      (ha₂ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ β) B V g J)
      (ha₃ : ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ β') B V g J)
      (h₁₂ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β) B V g J)
      (h₁₃ : ∃ J, IsNearlySymmetric (range ∘ δ) (range ∘ β') B V g J)
      (h₂₃ : ∃ J, IsNearlySymmetric (range ∘ β) (range ∘ β') B V g J)
      (Sa₁ Sa₂ Sa₃ S₁₂ S₁₃ S₂₃ : M.PathOn → Prop),
      (HeegaardFloer.HoldsForGenericPath ha₁ Sa₁ ∧ HeegaardFloer.HoldsForGenericPath ha₂ Sa₂ ∧
        HeegaardFloer.HoldsForGenericPath ha₃ Sa₃ ∧ HeegaardFloer.HoldsForGenericPath h₁₂ S₁₂ ∧
        HeegaardFloer.HoldsForGenericPath h₁₃ S₁₃ ∧ HeegaardFloer.HoldsForGenericPath h₂₃ S₂₃) ∧
      ∀ Ja Jaβ Jaβ' Jδβ Jδβ' Jm : M.PathOn,
        (∀ J ∈ [Ja, Jaβ, Jaβ', Jδβ, Jδβ', Jm],
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) →
        Sa₁ Ja → Sa₂ Jaβ → Sa₃ Jaβ' → S₁₂ Jδβ → S₁₃ Jδβ' → S₂₃ Jm →
      ∃ FK FK' FT FP : M.FamilyOn → Prop,
        (HoldsForGenericTriangleFamily (range ∘ a) (range ∘ δ) (range ∘ β) B V g Ja Jδβ Jaβ FK ∧
          HoldsForGenericTriangleFamily (range ∘ a) (range ∘ δ) (range ∘ β') B V g Ja Jδβ' Jaβ'
            FK' ∧
          HoldsForGenericTriangleFamily (range ∘ a) (range ∘ β) (range ∘ β') B V g Jaβ Jm Jaβ' FT ∧
          HoldsForGenericTriangleFamily (range ∘ δ) (range ∘ β) (range ∘ β') B V g Jδβ Jm Jδβ'
            FP) ∧
        ∀ K K' T P : M.FamilyOn, FK K → FK' K' → FT T → FP P →
        ∀ {N m : ℕ} {x : Gen δ β} {x' : Gen δ β'} {τ : Gen β β'} {ℓ : ZMod m},
          (∀ y, discSum (twistedValue N m) δ β ![M.w m₀, p₁, p₂] Jδβ x y = 0) →
          (∀ y, discSum (twistedValue N m) β β' ![M.w m₀, p₁, p₂] Jm τ y = 0) →
          (∀ y [Decidable (y = x')],
            triangleSum (twistedValue N m) δ β β' ![M.w m₀, p₁, p₂] P x τ y =
              if y = x' then AddMonoidAlgebra.single ℓ 1 else 0) →
          MoveInputs N m a δ β β' ![M.w m₀, p₁, p₂] Ja Jaβ Jaβ' Jδβ Jm K K' T P x x' τ ℓ := by
  subst ha hδ hβ hβ' hB hV hg
  obtain ⟨S, hS, h⟩ := exists_generic_moveInputs Δ m₀ I hk hadm hfacts hp₁ hp₂
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨hS 0 1 (by decide), hS 0 2 (by decide),
    hS 0 3 (by decide), hS 1 2 (by decide), hS 1 3 (by decide), hS 2 3 (by decide)⟩,
    fun Ja Jaβ Jaβ' Jδβ Jδβ' Jm hpath h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ => ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hpath
  obtain ⟨p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃⟩ := hpath
  set J : Fin 4 → Fin 4 → M.PathOn :=
    ![![Ja, Ja, Jaβ, Jaβ'], ![Ja, Ja, Jδβ, Jδβ'], ![Ja, Ja, Ja, Jm], ![Ja, Ja, Ja, Ja]]
  have hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact ⟨p₀₁, h₀₁⟩ | exact ⟨p₀₂, h₀₂⟩ | exact ⟨p₀₃, h₀₃⟩
      | exact ⟨p₁₂, h₁₂⟩ | exact ⟨p₁₃, h₁₃⟩ | exact ⟨p₂₃, h₂₃⟩
  obtain ⟨F, hF, hQ⟩ := h J hJ
  refine ⟨F 0 1 2, F 0 1 3, F 0 2 3, F 1 2 3, ⟨hF 0 1 2 (by decide) (by decide),
    hF 0 1 3 (by decide) (by decide), hF 0 2 3 (by decide) (by decide),
    hF 1 2 3 (by decide) (by decide)⟩,
    fun K K' T P hK hK' hT hP N m x x' τ ℓ hx hτ hprod => ?_⟩
  refine hQ (fun i j l => if i = 1 then P else if j = 2 then T else if l = 2 then K else K')
    (fun i j l hij hjl => ?_) hx hτ hprod
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first
    | exact absurd hij (by decide) | exact absurd hjl (by decide)
    | exact hK | exact hK' | exact hT | exact hP

end Named

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
