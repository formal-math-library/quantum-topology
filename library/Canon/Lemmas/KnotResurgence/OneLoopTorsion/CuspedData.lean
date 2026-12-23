/-
The Neumann–Zagier data of charted positive triangulations along simple essential curves.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspClass
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspConnected
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DecorationOfShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Flattening
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.OmittedDet
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.OneLoopValue
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Positivity

/-!
# Loops along simple essential curves

For positive complete shapes with charted cusps, one loop along a simple essential curve on each
cusp and omitted edges that leave basic ones, the translations are not zero, the scaled gluing
matrix is regular, flattenings exist and they give one square of the one-loop invariant.

## Main results

* `TuraevViro.GluedTetrahedra.cuspAt_eq_of_represents`: the cusp of a loop along a curve.
* `TuraevViro.GluedTetrahedra.Decoration.exists_data_of_charts`: the data.
-/

noncomputable section

open Finset
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The cusp of a loop** is that of the curves it represents. -/
theorem cuspAt_eq_of_represents (hI : ∀ t a, T.ideal t a) (L : T.CuspLoop) {μ : C(Circle, M)}
    {h : T.Cusp} (hμT : ∀ θ, μ θ ∈ T.cuspTorus h) (hrep : L.Represents μ) :
    T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h := by
  obtain ⟨x, γ, c, hγ, hcγ, ⟨F⟩⟩ := SpineCalculus.exists_realization_of_represents hrep
  have h0 : c 1 ∈ T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
    have e := hγ 0 0
    simp only [Fin.val_zero, Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_div] at e
    rw [show c 1 = γ 0 by rw [← hcγ 0]; simp, ← γ.extend_zero.trans γ.source.symm, e]
    exact ⟨_, _, _, L.ideal_step 0, rfl, by simp [CuspLoop.segmentPoint], rfl⟩
  have := IdealDeveloping.forall_mem_cuspTorus hI F.toHomotopy.toContinuousMap
    (fun p => F.prop' p.1 p.2) (x₀ := ((0 : I), (1 : Circle)))
    (by rw [show F.toHomotopy.toContinuousMap (0, 1) = c 1 from F.apply_zero 1]; exact h0)
    ((1 : I), (1 : Circle))
  rw [show F.toHomotopy.toContinuousMap (1, 1) = μ 1 from F.apply_one 1] at this
  exact IdealDeveloping.eq_of_mem_cuspTorus hI this (hμT 1)

namespace Decoration

variable (D : T.Decoration)

open Classical in
/-- **The data of simple essential curves** on charted cusps. -/
theorem exists_data_of_charts [Nonempty T.Tet] (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (him : ∀ t, 0 < (z t).im)
    (hcs : T.IsCompleteShape z)
    (hchart : ∀ h, ∃ Λ q P Φ, T.IsCuspChart z h Λ q P Φ)
    (hconn : ∀ x y : T.Cusp, Relation.ReflTransGen CuspAdjacent x y)
    {n : ℕ} (c : Fin n ≃ T.Cusp) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i, Function.Injective (μ i) ∧ (∀ θ, μ i θ ∈ T.cuspTorus (c i)) ∧
      ¬∃ b, (μ i).HomotopicWith (ContinuousMap.const Circle b)
        fun l => ∀ θ, l θ ∈ T.cuspTorus (c i))
    (L : Fin n → T.CuspLoop) (hL : ∀ i, (L i).Represents (μ i))
    (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet) {Q : T.Tet → Fin 3}
    (hB : T.IsBasicEdges Q ((univ \ univ.map r).map e.toEmbedding)) :
    (∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k) ∧
      (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4 ∧
      (∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0) ∧
      (D.scaledMatrix e r L).det ≠ 0 ∧
      (∃ f, ∀ k, T.IsCombinatorialFlattening (L k) f) ∧
      ∀ f, (∀ k, T.IsCombinatorialFlattening (L k) f) →
        T.oneLoopInvariant e r L z f ^ 2 =
          ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  have hI : ∀ t a, T.ideal t a := hT.1.1
  have hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k := fun k =>
    cuspAt_eq_of_represents hI (L k) (hμ k).2.1 (hL k)
  obtain ⟨t₀⟩ := ‹Nonempty T.Tet›
  have hinc := sqDet_cuspIncidence hconn (T.cuspAt t₀ 0) e r c hB
  have htr : ∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0 := fun k => by
    obtain ⟨Λ, q, P, Φ, hch⟩ := hchart (c k)
    exact hch.translation_ne_zero hI D hz (L k) (hc k) (hμ k).2.1 (hμ k).2.2 (hL k)
  have hdual : ∀ k, ∃ φ ∈ T.cuspCycles (c k),
      T.cuspPairing (T.complexFlux (loopFlux (L k))) (T.complexFlux φ) = 1 := fun k => by
    obtain ⟨Λ, q, P, Φ, hch⟩ := hchart (c k)
    exact hch.exists_dual hT D hz (L k) (hc k) (hμ k).1 (hμ k).2.1 (hμ k).2.2 (hL k)
  have h0 : 0 < n := by
    have := Fintype.card_congr c
    rw [Fintype.card_fin] at this
    rw [this]
    exact Fintype.card_pos_iff.2 ⟨T.cuspAt t₀ 0⟩
  refine ⟨hc, hinc, htr, D.det_scaledMatrix_ne_zero hT.1 hz him e r L c hc htr
    (by rw [hinc]; norm_num), D.exists_flattening hT hz him hcs L c hc hdual, fun f hf => ?_⟩
  exact D.oneLoopInvariant_sq e r L hz f (hf ⟨0, h0⟩).2.1 (hf ⟨0, h0⟩).2.2.1

end Decoration

end TuraevViro.GluedTetrahedra

end
