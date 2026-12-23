import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.TriangleOfParts

/-!
# The exact triangle of the total plus groups

In an admissible quadruple whose pairs `(0, 3)`, `(0, 1)`, `(0, 2)` are diagrams of three
manifolds, coefficients with the identities and the triangularity of an ordered pair, at paths
with any generic properties, give an exact triangle of the total plus groups of the manifolds.

## Main definitions

* `FloerAnalysis.Surgery.Plus.HasTriangleData Δ`: the coefficients.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.exists_triangle_of_data`: the triangle of
  some total groups. -/

open Set HeegaardFloer FloerAnalysis.FlavourLevels
  FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery.Plus

variable {M : MultiDiagram 4}

/-- For any generic properties of paths of the pairs `(0, 1)`, `(0, 2)`, `(0, 3)` there are paths
with these properties and an ordered pair of maps with multiplicities between the differentials
of `+` counted at them. -/
def HasTriangleData (Δ : MultiAnalyticData M) : Prop :=
  ∀ (R₁ : PlusPath (M.pair 0 1 (by decide)) → Prop) (R₂ : PlusPath (M.pair 0 2 (by decide)) → Prop)
    (R₃ : PlusPath (M.pair 0 3 (by decide)) → Prop),
    (Δ.pairData 0 1 (by decide)).HoldsForGenericPath R₁ →
    (Δ.pairData 0 2 (by decide)).HoldsForGenericPath R₂ →
    (Δ.pairData 0 3 (by decide)).HoldsForGenericPath R₃ →
    ∃ J₁ J₂ J₃, R₁ J₁ ∧ R₂ J₂ ∧ R₃ J₃ ∧ ∀ m : Fin M.k,
      ∃ (e : (univ : Set (M.pair 0 1 (by decide)).Generator) ⊕
          (univ : Set (M.pair 0 3 (by decide)).Generator) ≃
          (univ : Set (M.pair 0 2 (by decide)).Generator))
        (lt : (univ : Set (M.pair 0 1 (by decide)).Generator) ⊕
          (univ : Set (M.pair 0 3 (by decide)).Generator) →
          (univ : Set (M.pair 0 1 (by decide)).Generator) ⊕
          (univ : Set (M.pair 0 3 (by decide)).Generator) → Prop)
        (_ : IsStrictOrder _ lt) (f : _ → _ → ℤ → ZMod 2) (g : _ → _ → ℤ → ZMod 2)
        (H : _ → _ → ℤ → ZMod 2),
        OrderedData (plusCount (M.pair 0 1 (by decide)) m J₁)
          (plusCount (M.pair 0 2 (by decide)) m J₂) (plusCount (M.pair 0 3 (by decide)) m J₃)
          f g H e lt

variable {Δ : MultiAnalyticData M}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀] [ConnectedSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}

/-- **The exact triangle of the total plus groups of a quadruple.** -/
theorem exists_triangle_of_data (I : PlusMoveInputs) (hsq : HasPlusSquareZero) (hk : M.k = 1)
    (hadm : M.IsAdmissible) (hY : (M.pair 0 3 (by decide)).IsDiagramOf oY)
    (h₀ : (M.pair 0 1 (by decide)).IsDiagramOf o₀) (h₁ : (M.pair 0 2 (by decide)).IsDiagramOf o₁)
    (h : HasTriangleData Δ) :
    ∃ (A B C : ModuleCat.{0} (ZMod 2)[X]), IsTotalPlusHomology oY A ∧
      IsTotalPlusHomology o₀ B ∧ IsTotalPlusHomology o₁ C ∧
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f := by
  obtain ⟨A, hA⟩ := exists_isTotalPlusHomology (o := oY) I hsq
    (moves_connect_pointed_diagrams_proved oY).2.2
  obtain ⟨B, hB⟩ := exists_isTotalPlusHomology (o := o₀) I hsq
    (moves_connect_pointed_diagrams_proved o₀).2.2
  obtain ⟨C, hC⟩ := exists_isTotalPlusHomology (o := o₁) I hsq
    (moves_connect_pointed_diagrams_proved o₁).2.2
  have hA' := holdsForGenericPath_totalPlus_pointed I hsq
    (moves_connect_pointed_diagrams_proved oY).2.2 hA hk hY (hadm.pair (by decide))
    (Δ.pairData 0 3 (by decide))
  have hB' := holdsForGenericPath_totalPlus_pointed I hsq
    (moves_connect_pointed_diagrams_proved o₀).2.2 hB hk h₀ (hadm.pair (by decide))
    (Δ.pairData 0 1 (by decide))
  have hC' := holdsForGenericPath_totalPlus_pointed I hsq
    (moves_connect_pointed_diagrams_proved o₁).2.2 hC hk h₁ (hadm.pair (by decide))
    (Δ.pairData 0 2 (by decide))
  obtain ⟨J₁, J₂, J₃, r₁, r₂, r₃, hdata⟩ := h _ _ _ hB' hC' hA'
  let m : Fin M.k := ⟨0, by omega⟩
  obtain ⟨e, lt, _, f, g, H, D⟩ := hdata m
  have : Finite (M.pair 0 1 (by decide)).Generator := PointedDiagram.finite_generator _
  have : Finite (M.pair 0 2 (by decide)).Generator := PointedDiagram.finite_generator _
  have : Finite (M.pair 0 3 (by decide)).Generator := PointedDiagram.finite_generator _
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := @OrderedData.exists_exact_triangle _ _ _ _ _ _ _ _ _ _ _
    finite_univ.to_subtype finite_univ.to_subtype finite_univ.to_subtype _ D
  obtain ⟨eB⟩ := r₁ m
  obtain ⟨eC⟩ := r₂ m
  obtain ⟨eA⟩ := r₃ m
  exact ⟨A, B, C, hA, hB, hC, exists_exact_triangle_transport eA eB eC hwu huv hvw⟩

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus
