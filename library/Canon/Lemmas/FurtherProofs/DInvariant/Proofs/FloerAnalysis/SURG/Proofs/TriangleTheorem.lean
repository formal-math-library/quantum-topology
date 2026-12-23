import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FloerAnalysis.SURG.HatTriangle
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransfer
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWeights
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleDiagrams
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryGroupLink

/-!
# The exact triangle of surgeries

For a frame of the surgery triangle the coarse picture is admissible, so finitely many points meet
each of its regions with total zero on its periodic domains.  If quadruples of small width are
models of the surgery triangle for such points, the hat homologies of a manifold and of its
surgeries with coefficients `0` and `1` form an exact triangle, given invariance along moves,
moves connecting diagrams, square-zero differentials and the theorem on triangles.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.HasTriangleModels`: quadruples of small width
  are models.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.hasHatTriangle_of_models`: the exact triangle.
-/

open Set Manifold3 HeegaardFloer

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

/-- For weighted far points of an admissible coarse picture the quadruples of small width are
admissible, the points filter them, and for all data and matchings within the windows they are
models of the surgery triangle. -/
def HasTriangleModels {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {t : ℕ} (F : TriangleFrame S t) : Prop :=
  ∀ (hS : _root_.Surface.IsOfType S (t + 1) 0 0),
    (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) →
    ∀ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q →
      ∀ z : Finset S, ↑z ⊆ Q →
        (∀ x ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), ∃ p ∈ z,
          p ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) x) →
        (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
          ∑ p ∈ z, φ p = 0) →
        ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
          ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
            (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
            (F.quadruple h hS hc).IsAdmissible ∧
            (∀ φ, (F.quadruple h hS hc).IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) ∧
            ∀ (Δ : MultiAnalyticData (F.quadruple h hS hc))
              (g : (F.quadruple h hS hc).Generator 0 1 ⊕ (F.quadruple h hS hc).Generator 0 3 ≃
                (F.quadruple h hS hc).Generator 0 2),
              (∀ x (s u : Fin (t + 1) → ℝ),
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) =
                  Sum.elim Subtype.val Subtype.val x →
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = (g x).1 →
                  SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u) →
              (∀ (v v' : (F.quadruple h hS hc).Generator 0 2) (s u : Fin (t + 1) → ℝ),
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = v.1 →
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v'.1 →
                  SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
                    v = v') →
              ∃ O, TriangleModel Δ F.coarseSystem Q K circ lo hi ch q z O (h.topFirst hS hc)
                (h.topSecond hS hc) g

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}

omit [T2Space M₀] [ConnectedSpace Y] in
/-- A surgery on a closed manifold is compact. -/
theorem compactSpace_surgery {p q : Fin 1 → ℤ}
    (h : IsOrientedDehnSurgery oY T p q o₀) : CompactSpace M₀ := by
  obtain ⟨hM, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  exact SurgeryData.compactSpace he.isEmbedding hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue

omit [CompactSpace Y] [T2Space M₀] in
/-- A surgery on a closed connected manifold is connected. -/
theorem connectedSpace_surgery {p q : Fin 1 → ℤ}
    (h : IsOrientedDehnSurgery oY T p q o₀) : ConnectedSpace M₀ := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := h.pathConnectedSpace
  infer_instance

/-- **The exact triangle of surgeries**, from models of the surgery triangle, invariance along
moves, moves connecting diagrams, square-zero differentials and the theorem on triangles. -/
theorem hasHatTriangle_of_models (I : BP.MoveInputs)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hsq : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (hlevels : ∀ (M : MultiDiagram 4) (_ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) → ∃ A, M.IsLevelSystem z A)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hmodels : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] {t : ℕ} (F : TriangleFrame S t), HasTriangleModels F)
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    HasHatTriangle oY o₀ o₁ := by
  classical
  have := compactSpace_surgery h₀
  have := compactSpace_surgery h₁
  have := connectedSpace_surgery h₀
  have := connectedSpace_surgery h₁
  obtain ⟨S, _, _, _, _, _, _, n, F, hS, ⟨U, P, -, -, hfing, hU⟩, -, hpairs⟩ :=
    exists_triangleDiagrams h₀.2.1 h₀ h₁
  have hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem)
      {F.base} φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0 :=
    fun φ hφ hpos => F.coarse_eq_zero hfing hU hφ hpos
  -- weighted points and a small width
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := F.exists_weighted_points hcoarse
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar, ε₀, hε₀, hsmall⟩ :=
    F.exists_isSmall (z.finite_toSet.insert F.base) (mem_insert _ _)
      (insert_subset ⟨mem_univ _, fun hm => hm.elim F.base_notMem F.base_notMem_coarse⟩ hzoff)
  have hzQ : ↑z ⊆ Q := (subset_insert _ _).trans hEQ
  obtain ⟨ε₁, hε₁, hmodel⟩ := hmodels F hS hcoarse Q K circ lo hi ch q hfar z hzQ hzmeet hzsum
  set ε := min (min ε₀ ε₁) 1 / 2 with hε_def
  have hm : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
  have hε : 0 < ε := half_pos hm
  have hlt : ε < min (min ε₀ ε₁) 1 := half_lt_self hm
  obtain ⟨hlt', hε'⟩ := lt_min_iff.1 hlt
  obtain ⟨hlt₀, hlt₁⟩ := lt_min_iff.1 hlt'
  have h := hsmall ε hε hε'.le hlt₀
  obtain ⟨hc, hM₀, hM₁, hMY⟩ := hpairs Q K circ lo hi ch q ε hε hε'.le h
  obtain ⟨hadm, hvan, hO⟩ := hmodel ε hε hε'.le hlt₁ h hc
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (F.quadruple h hS hc)
  obtain ⟨g, hgw, hgs⟩ := h.exists_matching hS hc
  obtain ⟨O, H⟩ := hO Δ g hgw hgs
  -- the three spaces
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams I (hjoin Y oY)
  obtain ⟨V₀, _, _, hV₀⟩ := INV.exists_isHomologyOfDiagrams I (hjoin M₀ o₀)
  obtain ⟨V₁, _, _, hV₁⟩ := INV.exists_isHomologyOfDiagrams I (hjoin M₁ o₁)
  obtain ⟨f, f', f'', h₁₂, h₂₃, h₃₁⟩ := exists_exact_triangle_of_model H rfl hadm
    (fun i j hij => hsq _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
    (htri _ Δ z hadm H.notMem hvan) (hlevels _ Δ z hadm H.notMem hvan) hMY hM₀ hM₁ hV hV₀ hV₁
  intro D D₀ D₁ hk hk₀ hk₁ hA hA₀ hA₁ hD hD₀ hD₁ A A₀ A₁
  exact holdsForGenericPath_exact_triangle hV hV₀ hV₁ h₁₂ h₂₃ h₃₁ hk hk₀ hk₁ hA hA₀ hA₁
    hD hD₀ hD₁ A A₀ A₁

/-- A manifold and its surgeries with coefficients `0` and `1` have admissible diagrams with one
basepoint and data. -/
theorem exists_triangle_admissibleDiagrams
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    (∃ D : PointedDiagram,
      D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf oY ∧ Nonempty (AnalyticData D)) ∧
    (∃ D : PointedDiagram,
      D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₀ ∧ Nonempty (AnalyticData D)) ∧
    ∃ D : PointedDiagram,
      D.k = 1 ∧ D.IsAdmissible ∧ D.IsDiagramOf o₁ ∧ Nonempty (AnalyticData D) := by
  have := compactSpace_surgery h₀
  have := compactSpace_surgery h₁
  have := connectedSpace_surgery h₀
  have := connectedSpace_surgery h₁
  exact ⟨Diag.exists_isDiagramOf_isAdmissible oY, Diag.exists_isDiagramOf_isAdmissible o₀,
    Diag.exists_isDiagramOf_isAdmissible o₁⟩

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
