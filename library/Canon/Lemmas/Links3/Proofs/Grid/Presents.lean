/-
The links presented by a grid diagram, in two treatments.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links3.Proofs.Grid.Commutation
import Canon.Other.Proofs.Floer.Grid.Link
import Canon.Other.Proofs.Lemmas.Floer.Grid.Link

/-!
# Links presented by a grid diagram, twice

`Canon.GridDiagram.Presents` asks that a link of `ℝ³` be isotopic to the link drawn by explicit
curves, with cell centres at the points with whole coordinates.  The official
`Grid.Diagram.Presents` is about links of the 3-sphere, allows every link in grid position and has
the cell centres at half-integral points.  After a translation the explicit curves are in grid
position, so the two notions agree.

## Main results

* `Published3.Links.isGridCurve_shiftedCurve`: the explicit curves are in grid position.
* `Published3.Links.gridDiagram_presents_iff`: the two notions of presentation agree.
-/

open scoped Manifold Topology
open Real

noncomputable section

namespace Published3.Links

variable {n : ℕ} (G : Canon.GridDiagram n)

/-- The closed curve through the component `c` of a grid diagram, moved by half a cell in both
directions of the plane and run in the time `2π`. -/
def shiftedCurve (c : G.Component) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  G.componentCurve c ((2 * π)⁻¹ * t) + !₂[1 / 2, 1 / 2, 0]

/-- The slope of `a + b S(c u - d)` for the smooth transition `S`, along `u = m t`. -/
theorem hasDerivAt_transition (a b d m e : ℝ) (s : ℝ) :
    HasDerivAt (fun t => a + b * smoothTransition (2 * (m * ((2 * π)⁻¹ * t)) - d) + e)
      (b * (deriv smoothTransition (2 * (m * ((2 * π)⁻¹ * s)) - d) * (2 * (m * (2 * π)⁻¹)))) s := by
  have h : HasDerivAt (fun t => 2 * (m * ((2 * π)⁻¹ * t)) - d) (2 * (m * (2 * π)⁻¹)) s := by
    simpa using ((((hasDerivAt_id s).const_mul (2 * π)⁻¹).const_mul m).const_mul 2).sub_const d
  exact (((Canon.hasDerivAt_smoothTransition _).comp s h).const_mul b).const_add a |>.add_const e

/-- The closed curve through a component, moved by half a cell, is in grid position in the official
sense. -/
theorem isGridCurve_shiftedCurve (c : G.Component) :
    (gridDiagram G).IsGridCurve (Quotient.out c) (shiftedCurve G c) := by
  set b : Fin n := Quotient.out c with hb
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((Function.minimalPeriod G.componentPerm b : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast G.minimalPeriod_pos b
  have hp := pi_pos
  -- the time on the component, in columns
  have hcurve : ∀ t, shiftedCurve G c t =
      G.strand b (N * ((2 * π)⁻¹ * t)) + !₂[1 / 2, 1 / 2, 0] := fun t => by rw [hNdef]; rfl
  have hle : ∀ x t : ℝ, x * (π / N) ≤ t ↔ x / 2 ≤ N * ((2 * π)⁻¹ * t) := fun x t => by
    rw [← mul_div_assoc, div_le_iff₀ hN, ← div_eq_inv_mul, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hge : ∀ x t : ℝ, t ≤ x * (π / N) ↔ N * ((2 * π)⁻¹ * t) ≤ x / 2 := fun x t => by
    rw [← mul_div_assoc, le_div_iff₀ hN, ← div_eq_inv_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hnext : ∀ q : ℤ, (gridDiagram G).next ^ q = G.componentPerm ^ q := fun q => rfl
  intro q
  rw [show Function.minimalPeriod (gridDiagram G).next b =
    Function.minimalPeriod G.componentPerm b from rfl, ← hNdef, hnext, hnext]
  set i := (G.componentPerm ^ q) b with hi
  have hi' : (G.componentPerm ^ (q + 1)) b = G.componentPerm i := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  -- the curve inside the `q`-th unit of time
  have hev : ∀ s, N * ((2 * π)⁻¹ * s) ∈ Set.Ioo (q : ℝ) (q + 1) → ∀ᶠ t in 𝓝 s,
      shiftedCurve G c t = !₂[(i : ℝ) + ((G.componentPerm i : ℝ) - i) *
          smoothTransition (2 * (N * ((2 * π)⁻¹ * t)) - (2 * q + 1)) + 1 / 2,
        (G.X i : ℝ) + ((G.O i : ℝ) - G.X i) *
          smoothTransition (2 * (N * ((2 * π)⁻¹ * t)) - 2 * q) + 1 / 2,
        sin (2 * π * (N * ((2 * π)⁻¹ * t)))] := fun s hs => by
    have hc : Continuous fun t : ℝ => N * ((2 * π)⁻¹ * t) := by fun_prop
    filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hs)] with t ht
    rw [hcurve, G.strand_eventuallyEq_snd b q ht, ← hi, mul_sub, sub_sub]
    ext k
    fin_cases k <;> simp
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Set.mem_Icc, hle, hge] at hs
    have hfl : ⌊N * ((2 * π)⁻¹ * s)⌋ = q := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [hcurve]
    simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, Int.fract, hfl]
    rw [smoothTransition.zero_of_nonpos (x := 2 * (N * ((2 * π)⁻¹ * s) - q) - 1) (by linarith)]
    simp [hi]
  · rw [Set.mem_Ioo, ← not_le, ← not_le, hle, hge, not_le, not_le] at hs
    have h := hev s ⟨by linarith, by linarith⟩
    have h1 : (fun t => shiftedCurve G c t 1) =ᶠ[𝓝 s] fun t => (G.X i : ℝ) + ((G.O i : ℝ) - G.X i) *
        smoothTransition (2 * (N * ((2 * π)⁻¹ * t)) - 2 * q) + 1 / 2 := by
      filter_upwards [h] with t ht
      rw [ht]; rfl
    rw [h1.deriv_eq, (hasDerivAt_transition _ _ _ _ _ _).deriv, h.self_of_nhds]
    have hOX : ((G.O i : ℝ) - G.X i) ≠ 0 :=
      sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne (G.O_ne_X i))
    have hd := Canon.deriv_smoothTransition_pos (x := 2 * (N * ((2 * π)⁻¹ * s)) - 2 * q)
      (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hOX) (by positivity)
    · change 0 < sin (2 * π * (N * ((2 * π)⁻¹ * s)))
      rw [← sin_sub_int_mul_two_pi _ q]
      exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  · rw [Set.mem_Icc, hle, hge] at hs
    rcases hs.2.lt_or_eq with h | h
    · have hfl : ⌊N * ((2 * π)⁻¹ * s)⌋ = q := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [hcurve]
      simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, Int.fract, hfl]
      rw [smoothTransition.one_of_one_le (x := 2 * (N * ((2 * π)⁻¹ * s) - q)) (by linarith)]
      simp [← hi, gridDiagram]
    · have hs' : N * ((2 * π)⁻¹ * s) = ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
      rw [hcurve, hs']
      simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, Int.fract_intCast,
        Int.floor_intCast, hi']
      simp [Canon.GridDiagram.componentPerm, gridDiagram]
  · rw [Set.mem_Ioo, ← not_le, ← not_le, hle, hge, not_le, not_le] at hs
    have h := hev s ⟨by linarith, by linarith⟩
    have h1 : (fun t => shiftedCurve G c t 0) =ᶠ[𝓝 s] fun t => (i : ℝ) +
        ((G.componentPerm i : ℝ) - i) *
          smoothTransition (2 * (N * ((2 * π)⁻¹ * t)) - (2 * q + 1)) + 1 / 2 := by
      filter_upwards [h] with t ht
      rw [ht]; rfl
    rw [h1.deriv_eq, (hasDerivAt_transition _ _ _ _ _ _).deriv, h.self_of_nhds, hi']
    have hne : ((G.componentPerm i : ℝ) - i) ≠ 0 :=
      sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne (G.componentPerm_ne i))
    have hd := Canon.deriv_smoothTransition_pos (x := 2 * (N * ((2 * π)⁻¹ * s)) - (2 * q + 1))
      (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hne) (by positivity)
    · change sin (2 * π * (N * ((2 * π)⁻¹ * s))) < 0
      rw [← sin_sub_int_mul_two_pi _ (q + 1)]
      push_cast
      exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)

/-- The link drawn by a grid diagram, with any numbering of its components, is presented by the
diagram in the official sense. -/
theorem presents_ofPeriodOne_link {l : ℕ} (f : Fin l ≃ Fin G.link.numComponents) :
    (gridDiagram G).Presents (Knot.Link.ofPeriodOne G.link f).toSphere := by
  let v : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 2, 0]
  let k : Fin l ≃ G.Component := f.trans (Fintype.equivFin G.Component).symm
  have hk : (gridDiagram G).comp ∘ (fun i => Quotient.out (k i)) = k :=
    funext fun i => Quotient.out_eq (k i)
  exact (Grid.Diagram.presentsAt_toSphere (L := (Knot.Link.ofPeriodOne G.link f).translate v)
    (start := fun i => Quotient.out (k i)) (by rw [hk]; exact k.bijective)
    fun i => isGridCurve_shiftedCurve G (k i)).presents.of_isotopic
      (Knot.Link.translate_isotopic _ v).toSphere

/-- A grid diagram presents the links isotopic to the link that it draws. -/
theorem presents_iff_isIsotopic_link {L : Canon.Link} : G.Presents L ↔ G.link.IsIsotopic L := by
  let k : G.Component ≃ Fin G.link.numComponents := Fintype.equivFin G.Component
  constructor
  · rintro ⟨e, ψ, h, H⟩
    exact ⟨k.symm.trans e, ψ, fun i => h (k.symm i), fun i t => H (k.symm i) t⟩
  · rintro ⟨e, ψ, h, H⟩
    refine ⟨k.trans e, ψ, fun c => h (k c), fun c t => ?_⟩
    rw [Equiv.trans_apply, ← H]
    exact congrArg (fun c => ψ.toFun 1 (G.componentCurve c t)) (k.symm_apply_apply c).symm

/-- **Links presented by a grid diagram**: the oriented link `L` of `ℝ³` has the grid presentation
`G` in the sense of `Canon.GridDiagram.Presents` if and only if its image in the 3-sphere has it in
the official sense, for any numbering `e` of the components of `L`. -/
theorem gridDiagram_presents_iff {L : Canon.Link} {l : ℕ} (e : Fin l ≃ Fin L.numComponents) :
    (gridDiagram G).Presents (Knot.Link.ofPeriodOne L e).toSphere ↔ G.Presents L := by
  have hper : ∀ (M : Canon.Link) (f : Fin l ≃ Fin M.numComponents),
      (Knot.Link.ofPeriodOne M f).toPeriodOne.IsIsotopic M := fun M f =>
    Canon.Link.isIsotopic_of_curve_eq (Equiv.refl _) f fun i => funext fun t =>
      congrArg (M.curve _) (inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0) t)
  have key : ∀ f : Fin l ≃ Fin G.link.numComponents,
      (Knot.Link.ofPeriodOne G.link f).toSphere.Equivalent (Knot.Link.ofPeriodOne L e).toSphere ↔
        G.Presents L := fun f => by
    rw [Knot.Link.equivalent_toSphere_iff, ← Knot.Link.isIsotopic_toPeriodOne_iff_equivalent,
      presents_iff_isIsotopic_link]
    exact ⟨fun h => (hper _ f).symm.trans (h.trans (hper _ e)),
      fun h => (hper _ f).trans (h.trans (hper _ e).symm)⟩
  constructor
  · intro h
    let f : Fin l ≃ Fin G.link.numComponents := finCongr h.card_eq.symm
    exact (key f).1 ((presents_ofPeriodOne_link G f).equivalent h)
  · intro h
    obtain ⟨e', -⟩ := presents_iff_isIsotopic_link G |>.1 h
    let f : Fin l ≃ Fin G.link.numComponents := e.trans e'.symm
    exact (presents_ofPeriodOne_link G f).of_equivalent ((key f).2 h)

end Published3.Links
