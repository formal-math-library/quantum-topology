import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# The flux of a plaquette

The curve of a plaquette gives an integer flux on the points of the hexagons: `1` where the curve
leaves a hexagon and `-1` where it enters one. The end of a string that runs along the curve
raises the flow out of a vertex where it leaves and lowers it where it enters, so the flux says
how a string changes the flows.

## Main definitions and results

* `LatticeConjectures.PlaquetteCurves.flux`: the flux of a plaquette.
* `LatticeConjectures.PlaquetteCurves.flux_chord`, `flux_join`: it changes sign along chords and
  across sides.
* `LatticeConjectures.PlaquetteCurves.sum_flux_smul`: a sum against it, along the loop.
* `LatticeConjectures.PlaquetteCurves.curveWeight_eq_neg_sum_flux`: the weight of an assignment
  in terms of fluxes.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

open Classical in
/-- The flux of the plaquette `p`: `1` where its curve leaves a hexagon, `-1` where it enters
one and `0` at the points of the other curves. -/
noncomputable def flux (p : P) (x : Γ.SidePoint L.mid L.corner) : ℤ :=
  (if EntersAt L.chord joinPoint L.start p (L.chord x) then 1 else 0) -
    if EntersAt L.chord joinPoint L.start p x then 1 else 0

/-- The flux changes sign along a chord. -/
theorem flux_chord (p : P) (x : Γ.SidePoint L.mid L.corner) :
    L.flux p (L.chord x) = -L.flux p x := by
  rw [flux, flux, L.chord_chord, neg_sub]

/-- The flux changes sign across a side. -/
theorem flux_join (p : P) (x : Γ.SidePoint L.mid L.corner) :
    L.flux p (joinPoint x) = -L.flux p x := by
  classical
  have hL := L.isCurveFamily
  have h₁ := hL.entersAt_join_iff p x
  have h₂ := hL.entersAt_join_iff p (joinPoint x)
  rw [joinPoint_joinPoint] at h₂
  rw [flux, flux, neg_sub, if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]

/-- A sum against the flux of a plaquette is the sum, along its loop, of the values at the exits
less those at the entries. -/
theorem sum_flux_smul [Fintype D] {H : Type*} [AddCommGroup H] (p : P)
    (f : Γ.SidePoint L.mid L.corner → H) :
    ∑ x, L.flux p x • f x = ((L.loop p).map fun x => f (L.chord x) - f x).sum := by
  classical
  have h₁ : ∑ x, (if EntersAt L.chord joinPoint L.start p (L.chord x) then f x else 0) =
      ((L.loop p).map fun x => f (L.chord x)).sum := by
    rw [← L.sum_filter_entersAt p, Finset.sum_filter]
    exact Fintype.sum_equiv L.chord _ _ fun x => by rw [L.chord_chord]
  have h₂ : ∑ x, (if EntersAt L.chord joinPoint L.start p x then f x else 0) =
      ((L.loop p).map f).sum := by
    rw [← L.sum_filter_entersAt p, Finset.sum_filter]
  have h₃ : ∀ l : List (Γ.SidePoint L.mid L.corner), (l.map fun x => f (L.chord x) - f x).sum =
      (l.map fun x => f (L.chord x)).sum - (l.map f).sum := fun l => by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel
  rw [h₃, ← h₁, ← h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [flux, sub_smul, ite_smul, one_smul, zero_smul]

/-- The weight of an assignment to the plaquettes is minus the combination of their fluxes. -/
theorem curveWeight_eq_neg_sum_flux {G : Type*} [AddCommGroup G] [Fintype P] (σ : P → G)
    (x : Γ.SidePoint L.mid L.corner) :
    curveWeight L.chord joinPoint L.start σ x = -∑ p, L.flux p x • σ p := by
  classical
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [flux, sub_smul, ite_smul, one_smul, zero_smul, neg_sub]

end LatticeConjectures.PlaquetteCurves
