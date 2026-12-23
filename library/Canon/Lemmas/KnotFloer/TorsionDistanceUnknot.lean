/-
The torsion distance of a knot from the unknot is its torsion order.
-/
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.ShiftedUnknot
import Canon.Lemmas.Grid.Torsion.FullCollapse
import Canon.Lemmas.Grid.Torsion.Gauge
import Canon.Lemmas.Grid.Torsion.RankOne
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.KnotFloer.TorsionDistance
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The distance from the unknot

A grid diagram of a knot has the `X`s of a diagram of the unknot, whose minus homology is free of
rank one over `F₂[v]`.  So the minus homology of a knot has rank one up to `v`-torsion, and the
torsion distance of a knot from the unknot is its torsion order.

## Main results

* `Grid.Diagram.powRangeDistance_markedMinusHomology_self`: the statement for grid diagrams.
* `KnotFloer.torsionDistance_unknot_eq_torsionOrder`: the statement for knots.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Diagrams of knots with the same `X`s have minus homologies related by maps of copies of them
whose composites are a power of the variable. -/
private theorem exists_maps_markedMinusHomology_of_X_eq {l : ℕ} (G G' : Diagram (l + 1))
    (hX : G'.X = G.X) (c c' : Fin (l + 1)) (hG : ∀ i j, G.comp i = G.comp j)
    (hG' : ∀ i j, G'.comp i = G'.comp j) :
    ∃ (N : ℕ) (F : (Fin (2 ^ l) → G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])
        →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
          (Fin (2 ^ l) → G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']))
      (E : (Fin (2 ^ l) → G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c'])
        →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
          (Fin (2 ^ l) → G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])),
      (∀ x, E (F x) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ N • x) ∧
      ∀ y, F (E y) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ N • y := by
  obtain ⟨N, F, E, hF, hE, hEF, hFE⟩ := exists_maps_collapsedHomology_of_X_eq G G' hX
  have aux : ∀ (D : Diagram (l + 1)) (d : Fin (l + 1)), (∀ i j, D.comp i = D.comp j) →
      ∃ g : (Fin (2 ^ l) → D.markedMinusHomology (ZMod 2) (fun _ => 1) ![d]) ≃+
        D.collapsedHomology id,
        ∀ x, g ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
          D.collapsedVar id (g x) := by
    intro D d hD
    obtain ⟨e, he⟩ := D.exists_pi_equiv_collapsedHomology id Function.injective_id
      fun t => hD _ _
    obtain ⟨g, hg⟩ := D.exists_collapsedHomology_addEquiv fun _ : Fin 1 => (id 0 : Fin (l + 1))
    obtain ⟨ε, -⟩ := D.exists_markedMinusHomology_linearEquiv_of_comp_eq
      (k := ZMod 2) (S := fun _ => 1) (isSignFunction_of_two_eq_zero (by decide) _)
      ![d] (fun _ : Fin 1 => (id 0 : Fin (l + 1))) fun i => hD _ _
    refine ⟨(AddEquiv.piCongrRight fun _ => ε.toAddEquiv.trans g).trans e.toAddEquiv,
      fun x => ?_⟩
    change e (fun a => g (ε ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x a))) = _
    rw [show (fun a => g (ε ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x a))) =
      fun a => D.collapsedVar _ (g (ε (x a))) from funext fun a => by rw [map_smul, hg]]
    exact he _
  obtain ⟨g, hg⟩ := aux G c hG
  obtain ⟨g', hg'⟩ := aux G' c' hG'
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_of_X_smul
    ((g'.symm.toAddMonoidHom.comp F.toAddMonoidHom).comp g.toAddMonoidHom) fun x =>
      g'.injective (by simp [hg, hg', hF])
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_of_X_smul
    ((g.symm.toAddMonoidHom.comp E.toAddMonoidHom).comp g'.toAddMonoidHom) fun x =>
      g.injective (by simp [hg, hg', hE])
  refine ⟨N, Φ, Ψ, fun x => g.injective ?_, fun y => g'.injective ?_⟩
  · have hpow : ∀ (k : ℕ), g ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ k • x) =
        (G.collapsedVar id ^ k) (g x) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, hg, ih, pow_succ', Module.End.mul_apply]
    rw [hpow, hΨ, hΦ]
    simp [hEF]
  · have hpow : ∀ (k : ℕ), g' ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ k • y) =
        (G'.collapsedVar id ^ k) (g' y) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, hg', ih, pow_succ', Module.End.mul_apply]
    rw [hpow, hΦ, hΨ]
    simp [hFE]

/-- Modulo two the minus homology of the diagram of the unknot of grid number two is free of rank
one, whatever the signs. -/
private theorem nonempty_unknotTwo_linearEquiv :
    Nonempty (unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0]
      ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2)) := by
  obtain ⟨f⟩ := unknotTwo_nonempty_markedMinusHomology_linearEquiv (k := ZMod 2)
    TwoGrid.lowerRowSign 0
  have heq : unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0] =
      unknotTwo.markedMinusHomology (ZMod 2) TwoGrid.lowerRowSign.sign ![0] := by
    unfold markedMinusHomology
    rw [unknotTwo.minusHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide)
      (fun _ => 1) TwoGrid.lowerRowSign.sign]
  exact ⟨heq ▸ f⟩

/-- **For a diagram of a knot the range distance from `F₂[v]` is the torsion order.** -/
theorem powRangeDistance_markedMinusHomology_self {m : ℕ} (G : Diagram (m + 2))
    (c : Fin (m + 2)) (hG : ∀ i j, G.comp i = G.comp j) :
    Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c]) (MvPolynomial (Fin 1) (ZMod 2)) =
      Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c]) := by
  have : IsPrincipalIdealRing (MvPolynomial (Fin 1) (ZMod 2)) :=
    IsPrincipalIdealRing.of_surjective
      (MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)).symm.toRingEquiv.toRingHom
      (MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)).symm.surjective
  set e := (finRotate (m + 2))⁻¹ * G.X with he
  have hX : (shifted e).X = G.X := mul_inv_cancel_left _ _
  obtain ⟨δ⟩ : Nonempty ((shifted e).markedMinusHomology (ZMod 2) (fun _ => 1) ![(0 : Fin (m + 2))]
      ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)] MvPolynomial (Fin 1) (ZMod 2)) := by
    have := subsingleton_component_of_forall_comp_eq (shifted e) (shifted_comp_eq e)
    have := subsingleton_component_of_forall_comp_eq unknotTwo unknotTwo_comp_eq
    let q : (shifted e).Component ≃ Fin 1 :=
      (equivOfSubsingletonOfSubsingleton (fun _ => 0) fun _ => (shifted e).comp 0)
    let q' : unknotTwo.Component ≃ Fin 1 :=
      (equivOfSubsingletonOfSubsingleton (fun _ => 0) fun _ => unknotTwo.comp 0)
    obtain ⟨⟨Φ, hΦ, -⟩, -⟩ :=
      (isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMoveEquiv (shifted_lMoveEquiv e) q
        (fun _ => Subsingleton.elim _ _) q' (fun _ => Subsingleton.elim _ _)
        ![0] (fun _ => Subsingleton.elim _ _) ![0] (fun _ => Subsingleton.elim _ _)
        (isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
        (isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
    obtain ⟨f⟩ := nonempty_unknotTwo_linearEquiv
    exact ⟨(markedLinearEquiv Φ hΦ).trans f⟩
  obtain ⟨N, F, E, hEF, hFE⟩ :=
    exists_maps_markedMinusHomology_of_X_eq G (shifted e) hX c 0 hG (shifted_comp_eq e)
  let Δ := LinearEquiv.piCongrRight fun _ : Fin (2 ^ (m + 1)) => δ
  refine Module.powRangeDistance_self_eq_powTorsionOrder (ι := Fin (2 ^ (m + 1)))
    (MvPolynomial.X_ne_zero 0) (N := N) (Δ.toLinearMap ∘ₗ F) (E ∘ₗ Δ.symm.toLinearMap) ?_ ?_
  · exact fun x => by simp [hEF]
  · exact fun y => by simp [hFE]

end Diagram

end Grid

namespace KnotFloer

/-- **The torsion distance of a knot from the unknot is its torsion order.** -/
theorem torsionDistance_unknot_eq_torsionOrder
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K Knot.unknot.toSphere = torsionOrder K := by
  have hU : Grid.Diagram.unknotTwo.PresentsAt ![0] Knot.unknot.toSphere :=
    (Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
      (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
      Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt K
  have hcomp : ∀ i j, G.comp i = G.comp j := fun i j => by
    obtain ⟨L, ⟨hb, -⟩, -⟩ := hG
    exact (Equiv.ofBijective _ hb).symm.injective (Subsingleton.elim _ _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    have h : 2 ≤ n := by
      by_contra! h
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact G.O_ne_X c (Subsingleton.elim _ _)
    omega⟩
  obtain ⟨f⟩ := Grid.Diagram.nonempty_unknotTwo_linearEquiv
  rw [torsionDistance_eq_of_presentsAt hG hU, torsionOrder_eq_of_presentsAt hG,
    ← G.powRangeDistance_markedMinusHomology_self c hcomp]
  refine le_antisymm ?_ ?_ <;> refine Module.powRangeDistance_triangle.trans (max_le le_rfl ?_)
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv f.symm]
    exact zero_le
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv f]
    exact zero_le

end KnotFloer
