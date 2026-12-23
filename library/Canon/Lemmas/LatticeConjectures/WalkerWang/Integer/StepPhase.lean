import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.EdgeChains
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Outflow
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquetteFlux

/-!
# The phase of a plaquette from the phases of its chords

Summed along the loop of a plaquette, the pairings of the differences of potentials with the
label of the string are the form of the flux of the plaquette, less its monodromy part in the
upper sheet. With the self-linking of the loop this is the phase of `PhaseForm` at one plaquette.

## Main results

* `LatticeConjectures.PlaquetteCurves.sum_range_loop`: sums along a loop by the number of steps.
* `LatticeConjectures.PlaquetteCurves.sum_sheet_pairing_pot`: the part linear in the flows.
* `LatticeConjectures.PlaquetteCurves.phase_single_eq`: the phase at one plaquette.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB PhaseForm

universe u

namespace PlaquetteCurves

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (r : V → D) (dir : E → D)

omit [Fintype M] [DecidableEq M] in
/-- A sum along the loop of a plaquette as a sum over the number of steps. -/
theorem sum_range_loop {H : Type*} [AddCommMonoid H] (p : P)
    (g : Γ.SidePoint L.mid L.corner → H) :
    ∑ k ∈ Finset.range (Function.minimalPeriod L.next (L.start p)), g (L.next^[k] (L.start p)) =
      ((L.loop p).map g).sum := by
  rw [loop, ← List.range_map_iterate, List.map_map]; rfl

/-- The differences of the potentials along the chords of a loop, paired with the string in the
manner of their sheets, give the form of the flux less its monodromy part in the upper sheet. -/
theorem sum_sheet_pairing_pot (p : P) (s : A) (z : D → A) :
    ∑ k ∈ Finset.range (Function.minimalPeriod L.next (L.start p)),
      (let x := L.next^[k] (L.start p)
       let S := pointPotential Γ r dir z (L.chord x) - pointPotential Γ r dir z x
       if x.2.2.1 then -(K.bichar s S) else K.bichar S s) =
    K.bichar (fluxPotential Γ r dir (L.flux p) z) s -
      (K.bichar (topFluxPotential Γ r dir (L.flux p) z) s +
        K.bichar s (topFluxPotential Γ r dir (L.flux p) z)) := by
  set pot := pointPotential (mid := L.mid) (corner := L.corner) Γ r dir z with hpot
  refine (L.sum_range_loop p (fun x => if x.2.2.1 then -(K.bichar s (pot (L.chord x) - pot x))
    else K.bichar (pot (L.chord x) - pot x) s)).trans ?_
  have h : ∀ x : Γ.SidePoint L.mid L.corner,
      (if x.2.2.1 then -(K.bichar s (pot (L.chord x) - pot x))
        else K.bichar (pot (L.chord x) - pot x) s) =
      (fun y : Γ.SidePoint L.mid L.corner => K.bichar (pot y) s -
        if y.2.2.1 then K.bichar (pot y) s + K.bichar s (pot y) else 0) (L.chord x) -
      (fun y : Γ.SidePoint L.mid L.corner => K.bichar (pot y) s -
        if y.2.2.1 then K.bichar (pot y) s + K.bichar s (pot y) else 0) x := fun x => by
    simp only [L.chord_sheet]
    split_ifs <;> simp only [map_sub, AddMonoidHom.sub_apply, sub_zero]
    abel
  simp only [h]
  rw [← L.sum_flux_smul p (fun y => K.bichar (pot y) s -
    if y.2.2.1 then K.bichar (pot y) s + K.bichar s (pot y) else 0)]
  simp only [fluxPotential, topFluxPotential, map_sum, AddMonoidHom.finsetSum_apply, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← hpot, map_zsmul, AddMonoidHom.zsmul_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [smul_add]

/-- The phase of `PhaseForm` at one plaquette, from its form on the flows and its crossings with
itself in the upper sheet. -/
theorem phase_single_eq [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
    (hb : Γ.IsBranching dir) (p : P) (s : A) (lam : E → A) :
    phase K.bichar (fun q => edgeChain Γ dir (L.flux q))
        (fun q => ribbonRow Γ r dir (L.flux q)) (fun q => topRow Γ r dir (L.flux q))
        (Pi.single p s) lam =
      K.bichar (fluxPotential Γ r dir (L.flux p) (edgeFlow Γ dir lam)) s -
          (K.bichar (topFluxPotential Γ r dir (L.flux p) (edgeFlow Γ dir lam)) s +
            K.bichar s (topFluxPotential Γ r dir (L.flux p) (edgeFlow Γ dir lam))) -
        topFluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux p)) • K.bichar s s := by
  rw [phase_single, evalForm_ribbonRow, evalForm_topRow,
    pairing_topRow Γ r dir hb (fun q x => L.flux_join q x)]

/-- **The phase of a plaquette from its chords.** If the chord `k` of the loop sees the flows
`z` and `N k` times the string besides, and the self-linking `∑ σ_k N_k + m` is minus the crossing
of the flux with itself in the upper sheet, where `σ_k` is `-1` in the upper and `1` in the lower
sheet, then the chords and `m` self-exchanges together give the phase of `PhaseForm`. -/
theorem sum_chords_eq_phase [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
    (hb : Γ.IsBranching dir) (p : P) (s : A) (lam : E → A) (N : ℕ → ℤ) (m : ℤ)
    (hself : (∑ k ∈ Finset.range (Function.minimalPeriod L.next (L.start p)),
        (if (L.next^[k] (L.start p)).2.2.1 then -1 else 1) * N k) + m =
      -topFluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux p))) :
    (∑ k ∈ Finset.range (Function.minimalPeriod L.next (L.start p)),
        (let x := L.next^[k] (L.start p)
         let S := pointPotential Γ r dir (edgeFlow Γ dir lam) (L.chord x) -
           pointPotential Γ r dir (edgeFlow Γ dir lam) x + N k • s
         if x.2.2.1 then -(K.bichar s S) else K.bichar S s)) + m • K.bichar s s =
      phase K.bichar (fun q => edgeChain Γ dir (L.flux q))
        (fun q => ribbonRow Γ r dir (L.flux q)) (fun q => topRow Γ r dir (L.flux q))
        (Pi.single p s) lam := by
  rw [L.phase_single_eq K r dir hb, ← L.sum_sheet_pairing_pot K r dir, sub_eq_add_neg _
    (topFluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux p)) • _), ← neg_smul, ← hself,
    add_smul, Finset.sum_smul, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (L.next^[k] (L.start p)).2.2.1 = true <;>
    simp [h, map_add, map_zsmul, add_comm]

end PlaquetteCurves

end LatticeConjectures
