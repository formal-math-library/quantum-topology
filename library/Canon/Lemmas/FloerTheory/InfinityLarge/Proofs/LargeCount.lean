/-
Large surgeries on null-homologous knots and the number of towers.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.CountDescent
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.Frame
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.PointedCount
import Canon.Lemmas.FloerTheory.InfinityLarge.Proofs.Total
import Canon.Lemmas.FloerTheory.LargeSurgery.TotalIndex.Proofs.Triangle

/-!
# Towers of large surgeries on null-homologous knots

For a Seifert framed tube of a knot in a rational homology sphere `Y` the surgeries with large
coefficient `a` have at least `a - C` times the towers of `Y`, with `C` independent of `a`.  When
the towers are equally many in each class, so that each count is a multiple of the order of the
first homology, and the surgery has `a` times as many classes, this is at least `a` times as many.
The surgery triangles carry that bound down to every positive coefficient.

## Main results

* `FloerTheory.InfinityLarge.exists_sub_mul_towerCount_le`: the bound up to a constant.
* `FloerTheory.InfinityLarge.exists_mul_towerCount_le`: the exact bound from equal classes.
* `FloerTheory.InfinityLarge.mul_towerCount_le`: the bound for every positive coefficient.
-/

open scoped Manifold ContDiff Polynomial
open Set Module HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GradedTower
open FloerAnalysis.Surgery FloerTheory.LargeSurgery

noncomputable section

namespace FloerTheory.InfinityLarge

variable (Y : BordismB.ClosedOrientedManifold 3) {K : Knot.Link (𝓡 3) Y.carrier 1}
  {T : Knot.Tube K}

/-- **Large surgeries have nearly as many times the towers as turns.** -/
theorem exists_sub_mul_towerCount_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation) {u : C(↥K.complement, Circle)}
    (hu : IsSeifertMap T u) :
    ∃ C : ℕ, ∀ a : ℕ, C ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier →
      ((a : ℤ) - C) * towerCount Y ≤ towerCount N := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  obtain ⟨S, _, _, _, _, d, F, hcore, hwind, hfd⟩ := exists_frame ho hu
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨M, hM⟩ := WindingFrame.exists_bandLifts hW
  obtain ⟨B, hB⟩ := exists_le_total_folded (M := M) hfd hW
  refine ⟨2 * B + 2, fun a ha N hN hNq => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = B + 1 + b + 1 := ⟨a - (B + 2), by omega⟩
  obtain ⟨hDW, hDZ⟩ := hwind (B + 1) b N.carrier N.orientation hN
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  obtain ⟨Hw, hHw⟩ := WindingFrame.exists_windingLifts hW hM (B + 1) b
  obtain ⟨Δ, hz⟩ := F.exists_data_mem_marked (B + 1) b
  obtain ⟨J₁, J₂, h₁, h₂, hle⟩ := hB (B + 1) b (by omega) (by omega)
    (fun f hf => hDZ.eq_zero_of_forall_isNull rfl (Diag.isNull_of_isRationalHomologySphere hNq) hf)
    (fun f hf => (hcore (B + 1) b).eq_zero_of_forall_isNull rfl
      (Diag.isNull_of_isRationalHomologySphere hY) hf)
    Hw hHw Δ hz _ _
    (holdsForGenericPath_towerCount_pointed hNq (rfl : ((F.tripleW (B + 1) b).pair 0 1
      (by decide)).k = 1) hDW (Δ.pairData 0 1 (by decide)) ⟨0, one_pos⟩)
    (holdsForGenericPath_towerCount_pointed hY (rfl : ((F.tripleW (B + 1) b).pair 0 2
      (by decide)).k = 1) (hcore (B + 1) b) (Δ.pairData 0 2 (by decide)) ⟨0, one_pos⟩)
  rw [show towerCount N = _ from h₁, show towerCount Y = _ from h₂,
    show ((B + 1 + b + 1 : ℕ) : ℤ) - ((2 * B + 2 : ℕ) : ℤ) = ((B + 1 + b - (2 * B + 1) : ℕ) : ℤ) by
      omega]
  exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by omega)) hle

/-- **Large surgeries have at least as many times the towers as the coefficient**, when towers
are equally many in each class. -/
theorem exists_mul_towerCount_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation) {u : C(↥K.complement, Circle)}
    (hu : IsSeifertMap T u)
    (hequal : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ r : ℕ, towerCount M = firstHomologyOrder M.carrier * r) :
    ∃ B : ℕ, ∀ a : ℕ, B ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier →
      firstHomologyOrder N.carrier = a * firstHomologyOrder Y.carrier →
      (a : ℤ) * towerCount Y ≤ towerCount N :=
  exists_mul_count_le towerCount Y hY (exists_sub_mul_towerCount_le Y hY ho hu) hequal

/-- **Positive surgeries have at least as many times the towers as the coefficient**: the bound
of the large ones comes down along the surgery triangles. -/
theorem mul_towerCount_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation) {u : C(↥K.complement, Circle)}
    (hu : IsSeifertMap T u)
    (hequal : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ r : ℕ, towerCount M = firstHomologyOrder M.carrier * r)
    (hord : ∀ a : ℕ, 0 < a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier ∧
        firstHomologyOrder N.carrier = a * firstHomologyOrder Y.carrier)
    {c : ℕ} (hc : 0 < c) {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation) :
    (c : ℤ) * towerCount Y ≤ towerCount N := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  exact mul_count_le towerCount Y hY ho (exists_sub_mul_towerCount_le Y hY ho hu) hequal hord
    (fun _ N N' _ _ hN hN' => towerCount_triangle Y N N' hN hN') hc hN

end FloerTheory.InfinityLarge

end
