/-
The Neumann–Zagier data of developed triangulations along simple essential curves.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedData
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DevelopedCharts

/-!
# Developed triangulations

A development onto a complete structure charts the cusps, and a developing holonomy decorates the
tetrahedra along its crossing loops, so simple essential curves on the cusps have their data.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.exists_decoration_data`: the decoration and the data.
-/

noncomputable section

open Finset
open scoped MatrixGroups

namespace TuraevViro.IdealDeveloping.IsDevelopment

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z}
  {S : Hyperbolic.CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

open Classical in
/-- **The decoration and the data of a development** along simple essential curves, one on each
cusp, for omitted edges that leave basic ones. -/
theorem exists_decoration_data (hD : IsDevelopment hI F S G) (hT : T.IsTorusCusped) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hdev : T.HasDevelopingHolonomy z ρ) {n : ℕ} (c : Fin n ≃ T.Cusp)
    (μ : Fin n → C(Circle, M))
    (hμ : ∀ i, Function.Injective (μ i) ∧ (∀ θ, μ i θ ∈ T.cuspTorus (c i)) ∧
      ¬∃ b, (μ i).HomotopicWith (ContinuousMap.const Circle b)
        fun l => ∀ θ, l θ ∈ T.cuspTorus (c i))
    (L : Fin n → T.CuspLoop) (hL : ∀ i, (L i).Represents (μ i))
    (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet) {Q : T.Tet → Fin 3}
    (hB : T.IsBasicEdges Q ((univ \ univ.map r).map e.toEmbedding)) :
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (D : T.Decoration),
      (∀ f, (D.trans (T.side (f, false)).1 (T.side (f, false)).2 :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f)) ∧
      (∀ t b, D.trans (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (D.trans t b)⁻¹) ∧
      (∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) ∧
      (∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k) ∧
      (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4 ∧
      (∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0) ∧
      (D.scaledMatrix e r L).det ≠ 0 ∧
      (∃ f, ∀ k, T.IsCombinatorialFlattening (L k) f) ∧
      ∀ f, (∀ k, T.IsCombinatorialFlattening (L k) f) →
        T.oneLoopInvariant e r L z f ^ 2 =
          ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  have hcs := hD.isCompleteShape hT.1
  obtain ⟨γ, D, htrans, hinv, hz⟩ := exists_decoration hcs hdev
  have : Nonempty T.Tet := by
    obtain ⟨⟨t, -⟩, -⟩ := (isQuotientMap_homeo_mk T).surjective x₀
    exact ⟨t⟩
  exact ⟨γ, D, htrans, hinv, hz, D.exists_data_of_charts hT hz F.im_pos hcs
    (hD.exists_isCuspChart hT.1) (reflTransGen_cuspAdjacent γ) c μ hμ L hL e r hB⟩

end TuraevViro.IdealDeveloping.IsDevelopment

end
