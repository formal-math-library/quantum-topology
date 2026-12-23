/-
Lemmas only: knot Floer homology modulo two in every bidegree is hat grid homology.
-/
import Canon.GridConcordance.Invariance.Proofs
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotFiltrationInvariance
import Canon.Lemmas.FloerAnalysis.SURG.GridLevelPieces
import Canon.Lemmas.Grid.TileSurface.SupportedHomology
import Canon.Lemmas.Grid.TileSurface.TildeTop

/-!
# Knot Floer homology modulo two, bidegree by bidegree

For a generic path on a doubly pointed diagram of a knot the filtered hat complex is a hat complex
of the knot, as read on grid diagrams.  So the part of its differential that keeps the Alexander
grading has in every bidegree the homology of the hat complex of a grid diagram.

## Main results

* `FurtherNotions.SignedKnotFloer.holdsForGenericPath_isHatKnotComplex`: the hat complex.
* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_gridHomology`: bidegrees.
-/

open Set Function Finsupp HeegaardFloer GridConcordance FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The hat complex of a generic path** on a doubly pointed diagram of a knot is a hat complex of
the knot, as read on grid diagrams. -/
theorem holdsForGenericPath_isHatKnotComplex
    (hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J₀, IsNearlySymmetric a b B V η J₀) :
    HoldsForGenericPath hT fun J => ∃ C, IsHolomorphicHatComplex a b w z J K C ∧
      IsHatKnotComplex K C := by
  have hBP := fun (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) D z hK
      hD data D' hk' z' hK' hD' data' =>
    FloerAnalysis.hatComplex_equivalent_tensor_vPower_proved K D z hK hD data D' hk' z' hK' hD'
      data'
  obtain ⟨n, G, -, hG⟩ := _root_.Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := Grid.exists_isHatKnotComplex hG
  suffices h : HoldsForGenericPath hT fun J => ∃ C, IsHolomorphicHatComplex a b w z J K C ∧
      C.Equivalent C₀ by
    obtain ⟨U, hU, hUd, h⟩ := h
    exact ⟨U, hU, hUd, fun J hJ => (h J hJ).imp fun C hC =>
      ⟨hC.1, Grid.isHatKnotComplex_of_equivalent h₀ hC.2.symm⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Grid.holdsForGenericPath_isHolomorphicHatComplex_genus_zero hBP K S a b w z B V η hdiag
      hT C₀ h₀
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := id hdiag
  have hw : ι ∘ ![w] = ![ι w] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hz : ι ∘ ![z] = ![ι z] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [← hw] at hc hknot
  rw [← hz] at hknot
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  obtain rfl : b = range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  let D := PointedDiagram.ofComplex (w' := ![w]) hc hd hl fun _ => rfl
  let A : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  exact Grid.holdsForGenericPath_isHolomorphicHatComplex counts_in_nice_diagrams_polygonDomain hBP
    areEquivalentForGenericPaths_of_offCurves
    (fun _ _ _ hk hK A => Grid.holdsForGenericPath_hasFiniteModuli hk hK A)
    (fun _ _ _ _ _ A => Grid.holdsForGenericPath_hasTransverseModuli A) h₀ D rfl ![z]
    (Grid.isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot) (0 : Fin 1) hdiag A hV

/-- The homology of a bidegree of a filtered complex as that of the part of the differential that
keeps the levels. -/
theorem nonempty_gradedPieceHomology_linearEquiv_supportedHomology {G : Type*}
    {C : GridConcordance.FilteredComplex} (e : C.Generator ≃ G) {M A : G → ℤ}
    (hM : ∀ x, C.maslov x = M (e x)) (hA : ∀ x, C.level x = A (e x))
    (D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (hD : ∀ x y, D (single (e x) 1) (e y) =
      if C.level x = C.level y then C.d (single x 1) y else 0) (m s : ℤ) :
    Nonempty (GradedPieceHomology C.grading C.filtration C.d m s ≃ₗ[ZMod 2]
      supportedHomology D {x | M x = m ∧ A x = s} {x | M x = m + 1 ∧ A x = s}) := by
  obtain ⟨E⟩ := nonempty_gradedPieceHomology_equiv_levelPiece C m s
  let j : {x : C.Generator // C.level x ∈ ({s} : Set ℤ)} → G := fun x => e x.1
  have hj : Injective j := e.injective.comp Subtype.val_injective
  have hpiece : ∀ n, (degreePart C s n).map (lmapDomain (ZMod 2) (ZMod 2) j) =
      supported (ZMod 2) (ZMod 2) {x | M x = n ∧ A x = s} := fun n => by
    rw [degreePart, lmapDomain_supported]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hM y.1).symm.trans hy, (hA y.1).symm.trans y.2⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨y, rfl⟩ := e.surjective x
      exact ⟨⟨y, (hA y).trans h₂⟩, (hM y).trans h₁, rfl⟩
  have h := _root_.Grid.nonempty_cyclesModBoundaries_map_equiv
    (levelComponent C.level C.level {s} C.d) D (lmapDomain (ZMod 2) (ZMod 2) j)
    (mapDomain_injective hj) (fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single x r =>
        rw [show single x r = r • single x (1 : ZMod 2) by simp, map_smul, map_smul, map_smul,
          map_smul]
        refine congrArg (r • ·) (Finsupp.ext fun q => ?_)
        obtain ⟨y, rfl⟩ := e.surjective q
        rw [lmapDomain_apply, mapDomain_single, hD]
        have hx : C.level x.1 = s := x.2
        by_cases hy : C.level y = s
        · rw [if_pos (hx.trans hy.symm)]
          exact (levelComponent_single C.d x ⟨y, hy⟩).symm.trans
            (mapDomain_apply hj _ (⟨y, hy⟩ : {x : C.Generator // C.level x ∈ ({s} : Set ℤ)})).symm
        · rw [if_neg fun h => hy (h.symm.trans hx), lmapDomain_apply, mapDomain_of_notMem_range]
          rintro ⟨q, hq⟩
          exact hy (e.injective hq ▸ q.2)) (degreePart C s m) (degreePart C s (m + 1))
  rw [hpiece, hpiece] at h
  exact ⟨E.trans h.some⟩

/-- **Bidegrees.**  When a filtered complex is a hat complex of a knot, the part of its differential
that keeps the levels has the homology of the hat complex of every grid diagram of the knot in
every bidegree. -/
theorem nonempty_supportedHomology_linearEquiv_gridHomology {G : Type*}
    {C : GridConcordance.FilteredComplex} (h : IsHatKnotComplex K C) (e : C.Generator ≃ G)
    {M A : G → ℤ} (hM : ∀ x, C.maslov x = M (e x)) (hA : ∀ x, C.level x = A (e x))
    (D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
    (hD : ∀ x y, D (single (e x) 1) (e y) =
      if C.level x = C.level y then C.d (single x 1) y else 0) {n : ℕ} {E : _root_.Grid.Diagram n}
    (hE : E.Presents K) (i : Fin n) (m s : ℤ) :
    Nonempty (supportedHomology D {x | M x = m ∧ A x = s} {x | M x = m + 1 ∧ A x = s} ≃ₗ[ZMod 2]
      E.gridHomology (ZMod 2) (fun _ => 1) {i} m fun _ => (s : ℚ)) :=
  ⟨((nonempty_gridHomology_equiv_gradedPiece i hE.comp_eq (h.2 n E hE i) m s).some.trans
    (nonempty_gradedPieceHomology_linearEquiv_supportedHomology e hM hA D hD m s).some).symm⟩

end FurtherNotions.SignedKnotFloer

end
