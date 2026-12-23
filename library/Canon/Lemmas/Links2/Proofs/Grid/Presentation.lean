import Canon.Bridge.Proofs.Export.Knot.AmbientIsotopy
import Canon.Grid.NumberedLink
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links2.Proofs.Grid.CromwellMoves
import Canon.Other.Proofs.Floer.Grid.Link
import Canon.Other.Proofs.Lemmas.Floer.Grid.Link

/-!
# The link of a grid diagram in the proof of Cromwell's theorem

The proof of Cromwell's theorem draws the components of the link of a grid diagram by explicit
curves in space, and says that the diagram presents a link, its components matched by `e`, when an
ambient isotopy carries these curves onto the link.  The official notion is
`Grid.Diagram.PresentsNumbered`, for links in the 3-sphere.

## Main results

* `isGridCurve_componentCurve`: the curves of the proof are in grid position.
* `presentsVia_iff`: the two notions of a presentation with numbered components agree.
-/

open scoped Manifold ContDiff
open Real

namespace Published2.Links.GridCromwell

variable {n : ℕ} (G : Canon.GridDiagram n)

/-- During the first half of a unit of time a strand stays over the line of its column. -/
theorem strand_apply_zero (b : Fin n) (q : ℤ) {u : ℝ} (hu : u ∈ Set.Icc (q : ℝ) (q + 1 / 2)) :
    G.strand b u 0 = ((G.componentPerm ^ q) b : ℕ) := by
  have hq : ⌊u⌋ = q := Int.floor_eq_iff.2 ⟨hu.1, by linarith [hu.2]⟩
  have hf : Int.fract u = u - q := by rw [Int.fract, hq]
  simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, hq, hf, Matrix.cons_val_zero,
    PiLp.toLp_apply]
  rw [smoothTransition.zero_of_nonpos (by linarith [hu.2]), mul_zero, add_zero]

/-- During the second half of a unit of time a strand stays under the line of the row of the `O` of
its column. -/
theorem strand_apply_one (b : Fin n) (q : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (q + 1 / 2 : ℝ) (q + 1)) :
    G.strand b u 1 = (G.O ((G.componentPerm ^ q) b) : ℕ) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : ⌊(q + 1 : ℝ)⌋ = q + 1 := by exact_mod_cast Int.floor_intCast (q + 1)
    have hX : G.X ((G.componentPerm ^ (q + 1)) b) = G.O ((G.componentPerm ^ q) b) := by
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      exact G.X.apply_symm_apply _
    simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, hq, Int.fract, hX]
    simp [smoothTransition.zero]
  · have hq : ⌊u⌋ = q := Int.floor_eq_iff.2 ⟨by linarith [hu.1], hlt⟩
    have hf : Int.fract u = u - q := by rw [Int.fract, hq]
    simp only [Canon.GridDiagram.strand, Canon.GridDiagram.columnAt, hq, hf]
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * (u - q) by linarith [hu.1])]
    simp

/-- The velocity and the height of a strand while it runs over the line of a column. -/
theorem hasDerivAt_strand_one (b : Fin n) (q : ℤ) {u : ℝ}
    (hu : u ∈ Set.Ioo (q : ℝ) (q + 1 / 2)) :
    (∃ v > 0, HasDerivAt (fun s => G.strand b s 1)
      (((G.O ((G.componentPerm ^ q) b) : ℕ) - (G.X ((G.componentPerm ^ q) b) : ℕ)) * v) u) ∧
      0 < G.strand b u 2 := by
  refine ⟨⟨deriv smoothTransition (2 * (u - q)) * 2, ?_, ?_⟩, ?_⟩
  · exact mul_pos (Canon.deriv_smoothTransition_pos (by linarith [hu.1]) (by linarith [hu.2]))
      two_pos
  · have h1 : HasDerivAt (fun s : ℝ => 2 * (s - q)) 2 u := by
      simpa using ((hasDerivAt_id' u).sub_const (q : ℝ)).const_mul (2 : ℝ)
    have h2 := (((Canon.hasDerivAt_smoothTransition (2 * (u - q))).comp u h1).const_mul
      ((G.O ((G.componentPerm ^ q) b) : ℝ) - G.X ((G.componentPerm ^ q) b))).const_add
        (G.X ((G.componentPerm ^ q) b) : ℝ)
    refine h2.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds hu.1 (hu.2.trans (by linarith : (q : ℝ) + 1 / 2 < q + 1))) fun s hs => ?_)
    simp [G.strand_eventuallyEq_snd b q hs]
  · rw [G.strand_eventuallyEq_snd b q ⟨hu.1, by linarith [hu.2]⟩]
    have h : sin (2 * π * u) = sin (2 * π * (u - q)) := by
      rw [mul_sub, show 2 * π * (q : ℝ) = q * (2 * π) by ring, sin_sub_int_mul_two_pi]
    simp only [Matrix.cons_val, h]
    exact (Canon.GridDiagram.sin_pos_iff_fract (by linarith [hu.1]) (by linarith [hu.2])).2
      ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The velocity and the height of a strand while it runs under the line of a row. -/
theorem hasDerivAt_strand_zero (b : Fin n) (q : ℤ) {u : ℝ}
    (hu : u ∈ Set.Ioo (q + 1 / 2 : ℝ) (q + 1)) :
    (∃ v > 0, HasDerivAt (fun s => G.strand b s 0)
      ((((G.componentPerm ^ (q + 1)) b : ℕ) - ((G.componentPerm ^ q) b : ℕ)) * v) u) ∧
      G.strand b u 2 < 0 := by
  have hq : G.componentPerm ((G.componentPerm ^ q) b) = (G.componentPerm ^ (q + 1)) b := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  refine ⟨⟨deriv smoothTransition (2 * (u - q) - 1) * 2, ?_, ?_⟩, ?_⟩
  · exact mul_pos (Canon.deriv_smoothTransition_pos (by linarith [hu.1]) (by linarith [hu.2]))
      two_pos
  · have h1 : HasDerivAt (fun s : ℝ => 2 * (s - q) - 1) 2 u := by
      simpa using (((hasDerivAt_id' u).sub_const (q : ℝ)).const_mul (2 : ℝ)).sub_const 1
    have h2 := (((Canon.hasDerivAt_smoothTransition (2 * (u - q) - 1)).comp u h1).const_mul
      (((G.componentPerm ^ (q + 1)) b : ℝ) - (G.componentPerm ^ q) b)).const_add
        ((G.componentPerm ^ q) b : ℝ)
    refine h2.congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioo_mem_nhds ((by linarith : (q : ℝ) < q + 1 / 2).trans hu.1) hu.2) fun s hs => ?_)
    simp [G.strand_eventuallyEq_snd b q hs, hq]
  · rw [G.strand_eventuallyEq_snd b q ⟨by linarith [hu.1], hu.2⟩]
    have h : sin (2 * π * u) = sin (2 * π * (u - q)) := by
      rw [mul_sub, show 2 * π * (q : ℝ) = q * (2 * π) by ring, sin_sub_int_mul_two_pi]
    simp only [Matrix.cons_val, h]
    exact (Canon.GridDiagram.sin_neg_iff_fract (by linarith [hu.1]) (by linarith [hu.2])).2
      (by linarith [hu.1])

/-- The curve that the proof draws for a component, run with period `2π` and moved by half a square
to the right and upwards, is in grid position for the official grid diagram. -/
theorem isGridCurve_componentCurve (c : G.Component) :
    (toDiagram G).IsGridCurve (Quotient.out c)
      (fun t => G.componentCurve c ((2 * π)⁻¹ * t) + !₂[1 / 2, 1 / 2, 0]) := by
  set b := Quotient.out c with hb
  have hnext : (toDiagram G).next = G.componentPerm := rfl
  have hp0 : 0 < (Function.minimalPeriod G.componentPerm b : ℝ) :=
    Nat.cast_pos.2 (G.minimalPeriod_pos b)
  rw [Grid.Diagram.IsGridCurve, hnext]
  set p : ℝ := (Function.minimalPeriod G.componentPerm b : ℝ) with hp
  have hw : 0 < p * (2 * π)⁻¹ := by positivity
  have hcurve : ∀ t k, (G.componentCurve c ((2 * π)⁻¹ * t) + !₂[1 / 2, 1 / 2, 0] :
      EuclideanSpace ℝ (Fin 3)) k = G.strand b (p * (2 * π)⁻¹ * t) k + ![1 / 2, 1 / 2, 0] k :=
    fun t k => by
      rw [mul_assoc]
      rfl
  have hlin : ∀ x s : ℝ, x * (π / p) ≤ s ↔ x / 2 ≤ p * (2 * π)⁻¹ * s := fun x s => by
    rw [← mul_le_mul_iff_right₀ hw, show p * (2 * π)⁻¹ * (x * (π / p)) = x / 2 by field_simp]
  have hlin' : ∀ x s : ℝ, s ≤ x * (π / p) ↔ p * (2 * π)⁻¹ * s ≤ x / 2 := fun x s => by
    rw [← mul_le_mul_iff_right₀ hw, show p * (2 * π)⁻¹ * (x * (π / p)) = x / 2 by field_simp]
  have hder : ∀ (k : Fin 3) (s v : ℝ),
      HasDerivAt (fun u => G.strand b u k) v (p * (2 * π)⁻¹ * s) →
      deriv (fun t => (G.componentCurve c ((2 * π)⁻¹ * t) + !₂[1 / 2, 1 / 2, 0] :
        EuclideanSpace ℝ (Fin 3)) k) s = v * (p * (2 * π)⁻¹) := fun k s v h => by
    simp only [hcurve]
    have h1 : HasDerivAt (fun t : ℝ => p * (2 * π)⁻¹ * t) (p * (2 * π)⁻¹) s := by
      simpa using (hasDerivAt_id' s).const_mul (p * (2 * π)⁻¹)
    exact ((h.comp s h1).add_const _).deriv
  intro q
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [hcurve, strand_apply_zero G b q ⟨by linarith [(hlin _ _).1 hs.1],
      by linarith [(hlin' _ _).1 hs.2]⟩]
    rfl
  · have hs' : p * (2 * π)⁻¹ * s ∈ Set.Ioo (q : ℝ) (q + 1 / 2) :=
      ⟨by linarith [not_le.1 (mt (hlin' _ _).2 hs.1.not_ge)],
        by linarith [not_le.1 (mt (hlin _ _).2 hs.2.not_ge)]⟩
    obtain ⟨⟨v, hv, h⟩, hz⟩ := hasDerivAt_strand_one G b q hs'
    rw [hder 1 s _ h, hcurve]
    refine ⟨?_, by simpa using hz⟩
    have hne : ((G.O ((G.componentPerm ^ q) b) : ℕ) : ℝ) - (G.X ((G.componentPerm ^ q) b) : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun e => G.O_ne_X _ (Fin.ext (Nat.cast_injective e))
    change 0 < (((G.O ((G.componentPerm ^ q) b) : ℕ) : ℝ) - (G.X ((G.componentPerm ^ q) b) : ℕ)) * _
    rw [mul_assoc, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hne) (mul_pos hv hw)
  · rw [hcurve, strand_apply_one G b q ⟨by linarith [(hlin _ _).1 hs.1],
      by linarith [(hlin' _ _).1 hs.2]⟩]
    rfl
  · have hs' : p * (2 * π)⁻¹ * s ∈ Set.Ioo (q + 1 / 2 : ℝ) (q + 1) :=
      ⟨by linarith [not_le.1 (mt (hlin' _ _).2 hs.1.not_ge)],
        by linarith [not_le.1 (mt (hlin _ _).2 hs.2.not_ge)]⟩
    obtain ⟨⟨v, hv, h⟩, hz⟩ := hasDerivAt_strand_zero G b q hs'
    rw [hder 0 s _ h, hcurve]
    refine ⟨?_, by simpa using hz⟩
    have hne : (((G.componentPerm ^ (q + 1)) b : ℕ) : ℝ) - ((G.componentPerm ^ q) b : ℕ) ≠ 0 := by
      refine sub_ne_zero.2 fun e => G.componentPerm_ne ((G.componentPerm ^ q) b) ?_
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
      exact Fin.ext (Nat.cast_injective e)
    rw [mul_assoc, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hne) (mul_pos hv hw)

variable {l : ℕ}

/-- The link of the curves that the proof draws, run with period `2π`, its components numbered by
`e`. -/
noncomputable def curveLink (e : G.Component ≃ Fin l) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l :=
  Knot.Link.ofPeriodOne G.link (e.symm.trans (Fintype.equivFin G.Component))

/-- The components of the link of the curves that the proof draws. -/
theorem curveLink_apply (e : G.Component ≃ Fin l) (k : Fin l) (t : ℝ) :
    curveLink G e k t = G.componentCurve (e.symm k) ((2 * π)⁻¹ * t) := by
  change G.componentCurve ((Fintype.equivFin G.Component).symm
    (Fintype.equivFin G.Component (e.symm k))) _ = _
  rw [Equiv.symm_apply_apply]

/-- The components of a grid diagram are the same for both notions. -/
theorem comp_out (c : G.Component) : (toDiagram G).comp (Quotient.out c) = c := Quotient.out_eq c

/-- The curves that the proof draws give a link that the official grid diagram presents, the
component number `k` passing through the marked column of the component `e.symm k`. -/
theorem presentsAt_curveLink (e : G.Component ≃ Fin l) :
    (toDiagram G).PresentsAt (fun k => Quotient.out (e.symm k)) (curveLink G e).toSphere := by
  refine (Grid.Diagram.presentsAt_toSphere (L := (curveLink G e).translate !₂[1 / 2, 1 / 2, 0])
    ?_ fun k => ?_).of_isotopic ((curveLink G e).translate_isotopic _).toSphere
  · have h : (fun k => ((toDiagram G).comp (Quotient.out (e.symm k)) : G.Component)) = e.symm :=
      funext fun k => comp_out G (e.symm k)
    exact (congrArg Function.Bijective h).mpr e.symm.bijective
  · convert isGridCurve_componentCurve G (e.symm k) using 1
    funext t
    rw [Knot.Link.translate_apply, curveLink_apply]

/-- **Presentations with numbered components.**  A grid diagram of the proof presents a link of
space, its components matched by `e`, exactly when the official grid diagram presents this link,
seen in the 3-sphere, and the `O` of every column lies on the component whose number `e` gives to
the component of the column: for all grid diagrams of positive grid number, all links and all
`e`. -/
theorem presentsVia_iff (M : Canon.Link) (e : G.Component ≃ Fin M.numComponents) :
    G.PresentsVia M e ↔ (toDiagram G).PresentsNumbered (fun i => e (G.component i))
      (Knot.Link.ofPeriodOne M (Equiv.refl _)).toSphere := by
  constructor
  · rintro ⟨ψ, r, h⟩
    have h1 : (curveLink G e).IsotopicB (Knot.Link.ofPeriodOne M (Equiv.refl _)) := by
      refine Knot.Link.isotopicB_ofPeriodOne (Equiv.refl _) ψ (fun k => r (e.symm k))
        fun (k : Fin M.numComponents) t => ?_
      change ψ.toFun 1 (curveLink G e k (2 * π * t)) = M.curve k ((r (e.symm k)).toFun t)
      rw [curveLink_apply, inv_mul_cancel_left₀ (by positivity), h, Equiv.apply_symm_apply]
    refine ⟨_, (presentsAt_curveLink G e).of_isotopic h1.toSphere, fun i => ?_⟩
    rw [Equiv.symm_apply_apply, comp_out]
    rfl
  · rintro ⟨marked, h, hm⟩
    have h1 : (curveLink G e).IsotopicB (Knot.Link.ofPeriodOne M (Equiv.refl _)) := by
      refine Knot.Link.isotopic_toSphere_iff.1
        ((presentsAt_curveLink G e).isotopic_of_comp_eq h fun k => ?_)
      have hk : e (G.component (Quotient.out (e.symm k))) = k :=
        (congrArg e (comp_out G (e.symm k))).trans (e.apply_symm_apply k)
      exact (hm _).trans (congrArg (fun k => (toDiagram G).comp (marked k)) hk)
    obtain ⟨ψ, hψ⟩ := Export.exists_ambientIsotopy_of_isotopicB h1
    refine ⟨ψ, fun _ => .id, fun c t => ?_⟩
    have := hψ (e c) t
    rw [Knot.Link.toPeriodOne_curve, Knot.Link.toPeriodOne_curve, curveLink_apply,
      inv_mul_cancel_left₀ (by positivity), Knot.Link.ofPeriodOne_apply,
      inv_mul_cancel_left₀ (by positivity), Equiv.symm_apply_apply] at this
    exact this

/-- An official presentation of a link of space, seen in the 3-sphere, with components numbered by
any map `f` from the columns, is a presentation of the proof for the matching that `f` induces. -/
theorem presentsNumbered_iff (f : Fin n → Fin l)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) :
    (toDiagram G).PresentsNumbered f K.toSphere ↔
      ∃ e : G.Component ≃ Fin l, (∀ i, e (G.component i) = f i) ∧ G.PresentsVia K.toPeriodOne e := by
  have hK : Knot.Link.ofPeriodOne K.toPeriodOne (Equiv.refl _) = K :=
    Knot.Link.ofPeriodOne_toPeriodOne K
  constructor
  · rintro ⟨marked, h, hm⟩
    let e : G.Component ≃ Fin l := (Equiv.ofBijective _ h.bijective).symm
    have he : ∀ i, e (G.component i) = f i := fun i =>
      (Equiv.symm_apply_eq _).2 (hm i)
    refine ⟨e, he, (presentsVia_iff G K.toPeriodOne e).2 ?_⟩
    rw [hK]
    exact ⟨marked, h, fun i => (hm i).trans (congrArg (fun k => (toDiagram G).comp (marked k))
      (he i).symm)⟩
  · rintro ⟨e, he, h⟩
    have h1 := (presentsVia_iff G K.toPeriodOne e).1 h
    rw [hK] at h1
    exact (funext he : (fun i => e (G.component i)) = f) ▸ h1

end Published2.Links.GridCromwell
