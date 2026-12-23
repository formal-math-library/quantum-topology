/-
The images in the spine of the curves of an adjoint torsion.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.CuspLoopChains
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.LoopClasses
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopTranslation
import Canon.Lemmas.SpineCalculus.CuspTorus

/-!
# The image of the curve of a cusp

Let a normal loop with non-zero translation represent a curve on a cusp torus and let a closed
edge path in the torus be freely homotopic to it there.  Then a parallel section over the torus is
a multiple of the vectors of the cusp, and a chain map carries the twisted chain of the edge path
to that multiple of the flux of the loop, up to a boundary.

* `TuraevViro.GluedTetrahedra.Decoration.exists_loopImage`: the statement.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.Spinor Torsion Fin.NatCast
open scoped Classical unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M} (D : T.Decoration)
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  {R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ}
  (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b)) (hloc : T.HasLocalCharts γ)
  (h : T.IsOrientedIdeal) (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x)

include hA hloc in
/-- **The image of the curve of a cusp.** -/
theorem exists_loopImage (hexact : IsAugmentedExact (TriangulationB.augmentation x₀)
      (spineMatrix γ h)) (f₀ : Matrix (T.SpineCell 0) (K.Simplex 0) (LoopRing x₀))
    (f₁ : Matrix (T.SpineCell 1) (K.Simplex 1) (LoopRing x₀))
    (hf : spineMatrix γ h 0 * f₁ = f₀ * K.universalBoundary γK 0)
    (hf0 : ∀ q, ∑ p, TriangulationB.augmentation x₀ (f₀ p q) = 1) {c : T.Cusp}
    (hK : ∀ y ∈ T.cuspTorus c, ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus c ∧ y ∈ K.carrier s)
    (u : Fin K.numVertices → Fin 3 → ℂ)
    (hu0 : ∀ x, K.vertex x ∈ T.cuspTorus c → u x ≠ 0)
    (hu : ∀ x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ T.cuspTorus c →
      R (K.edgeLoop γK x y) *ᵥ u x = u y)
    {m : ℕ} (v : Fin (m + 1) → Fin K.numVertices) (cK μ : C(Circle, M))
    (hv : K.IsEdgeLoop (T.cuspTorus c) v cK)
    (hcμ : cK.HomotopicWith μ fun l => ∀ θ, l θ ∈ T.cuspTorus c) (L : T.CuspLoop)
    (hL : L.Represents μ)
    (htr : T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧
      (∀ x, K.vertex x ∈ T.cuspTorus c → u x = s • D.cuspVec γ R (γK (K.vertex x))) ∧
      ∃ w, Matrix.comp _ _ _ _ ℂ ((spineMatrix γ h 1).map (representationBlocks R)) *ᵥ w =
        Matrix.comp _ _ _ _ ℂ (f₁.map (representationBlocks R)) *ᵥ K.edgeLoopChain v u -
          s • fun q => D.faceVec (T.complexFlux (loopFlux L)) q.1 q.2 := by
  obtain ⟨x, q, cL, hq, hcL, hcLμ⟩ := SpineCalculus.exists_realization_of_represents hL
  obtain ⟨p₀, hp₀, hp₀a, hg'⟩ := exists_loopElement_eq γ L hq
  -- the homotopy through the tori
  obtain ⟨H₁⟩ := hcμ
  obtain ⟨H₂⟩ := hcLμ
  have hH : cK.HomotopicWith cL fun l => ∀ θ, l θ ∈ ⋃ h, T.cuspTorus h :=
    ⟨(⟨H₁.toHomotopy, fun r θ => mem_iUnion.2 ⟨c, H₁.prop' r θ⟩⟩ :
        ContinuousMap.HomotopyWith cK μ fun l => ∀ θ, l θ ∈ ⋃ h, T.cuspTorus h).trans
      (⟨H₂.toHomotopy, fun r θ => mem_iUnion.2 (H₂.prop' r θ)⟩ :
        ContinuousMap.HomotopyWith cL μ fun l => ∀ θ, l θ ∈ ⋃ h, T.cuspTorus h).symm⟩
  obtain ⟨η, hη, hcomm⟩ := TriangulationB.exists_path_of_homotopicWith hH
  have ey : K.vertex (v 0) = cK 1 := by
    rw [← (hv 0).2.2.1]
    simp
  have ex : x = cL 1 := by
    have h0 := hcL 0
    simpa using h0.symm
  have hq' : q = (FundamentalGroup.circleLoop cL).cast ex ex :=
    Path.ext (funext fun s => (hcL s).symm)
  let ℓ := (FundamentalGroup.circleLoop cK).cast ey ey
  have hcast : ∀ {y y' z z' : M} (ey : y' = y) (ez : z' = z) (a : Path y y) (b : Path z z)
      (η : Path y z), (Path.Homotopic.Quotient.mk a).trans (Path.Homotopic.Quotient.mk η) =
        (Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk b) →
      (Path.Homotopic.Quotient.mk (a.cast ey ey)).trans
          (Path.Homotopic.Quotient.mk (η.cast ey ez)) =
        (Path.Homotopic.Quotient.mk (η.cast ey ez)).trans
          (Path.Homotopic.Quotient.mk (b.cast ez ez)) := by
    rintro y y' z z' rfl rfl a b η he
    simpa using he
  have hcomm' := hcast ey ex (FundamentalGroup.circleLoop cK) (FundamentalGroup.circleLoop cL) η
    hcomm
  rw [← hq'] at hcomm'
  obtain ⟨b, hconj, hb⟩ := D.exists_conj_apply_cuspVec γ hA hloc hp₀a hp₀ ℓ q (η.cast ey ex)
    (fun s => mem_iUnion.1 (hη s)) hcomm' (γK (K.vertex (v 0)))
  rw [← hg', ← K.edgeWalk_eq_fromPath γK v hv ℓ fun s => rfl] at hconj
  obtain ⟨s, hs, hsu, hw⟩ := D.exists_loopClass γ hA hloc h K γK hexact f₀ f₁ hf hf0
    (isPreconnected_cuspTorus h.1 c) hK u hu0 hu v (fun k => (hv k).1) (fun k => (hv k).2.1)
    (crossingChain γ L) (g' := loopElement γ L (L.n + 1)) (t := (L.step 0).1)
    (a := (L.step 0).2 0)
    (by
      rw [spineMatrix_mulVec_crossingChain γ L h]
      funext p
      rw [Pi.single_apply])
    hconj hb fun P hP => D.exists_smul_sqVec_of_loopTrans_fixed L htr
      (by rwa [D.map_loopElement γ L hA] at hP)
  rw [D.blockVec_crossingChain γ L hA] at hw
  exact ⟨s, hs, hsu, hw⟩

end TuraevViro.GluedTetrahedra.Decoration

end
