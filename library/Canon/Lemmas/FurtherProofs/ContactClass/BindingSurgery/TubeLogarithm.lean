/-
A map to the circle that is one off a solid torus has a logarithm.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Maps to the circle that are one off a solid torus

Every loop of a solid torus is homotopic to one on its boundary.  So a map to the circle that is
one off a closed solid torus about a knot is the exponential of a real function.

## Main result

* `FurtherProofs.ContactClass.isNull_of_eq_one_off_closedTube`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}

/-- A map to the circle that is one off a closed solid torus has a logarithm. -/
theorem isNull_of_eq_one_off_closedTube (T : Knot.Tube K) {q : C(M, Circle)}
    (hq : ∀ x ∉ T.closedTube, q x = 1) : Bruschlinsky.IsNull q := by
  classical
  obtain ⟨L₀, hL₀⟩ := Bruschlinsky.isNull_of_contractibleSpace (q.comp ⟨T 0, T.continuous 0⟩)
  have hoff : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → T 0 p ∉ T.closedTube := fun p hp h => by
    obtain ⟨r, hr, he⟩ := T.mem_closedTube_iff_one.1 h
    rw [T.disc_eq_of_apply_eq (i := 0) (s := r.1) (t := p.1) (w := r.2) (w' := p.2) he] at hr
    exact hr.not_gt hp
  set L : ℝ × ℂ → ℝ := fun p => L₀ p - L₀ (0, 2) with hL
  have hLc : Continuous L := L₀.continuous.sub continuous_const
  have h2 : Circle.exp (L₀ (0, 2)) = 1 := by
    rw [← hL₀]
    exact hq _ (hoff (0, 2) (by norm_num))
  have hLq : ∀ p, Circle.exp (L p) = q (T 0 p) := fun p => by
    rw [hL, Circle.exp_sub, h2, div_one, ← hL₀]
    rfl
  have hS : IsPreconnected {p : ℝ × ℂ | 1 < ‖p.2‖} := by
    have h : {p : ℝ × ℂ | 1 < ‖p.2‖} =
        Knot.Tube.dualPolarMap '' ((univ : Set ℝ) ×ˢ {z : ℂ | 0 < z.re}) := by
      ext p
      constructor
      · intro hp
        have h0 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans hp)
        refine ⟨_, ⟨mem_univ _, ?_⟩, Knot.Tube.dualPolarMap_log h0⟩
        rw [mem_ofPred_eq, Complex.log_re]
        exact Real.log_pos hp
      · rintro ⟨r, ⟨-, hr⟩, rfl⟩
        rw [mem_ofPred_eq, Knot.Tube.norm_snd_dualPolarMap]
        exact Real.one_lt_exp_iff.2 hr
    rw [h]
    exact (isPreconnected_univ.prod (convex_halfSpace_re_gt 0).isPreconnected).image _
      Knot.Tube.contDiff_dualPolarMap.continuous.continuousOn
  have hout : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → L p = 0 := fun p hp =>
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (g₂ := fun _ => 0) hS hLc.continuousOn
      continuousOn_const (fun r hr => by
        rw [Function.comp_apply, Function.comp_apply, hLq, Circle.exp_zero, hq _ (hoff r hr)])
      (a := (0, 2)) (by norm_num) (by simp [hL]) hp
  have hper : ∀ t w, L (t + 2 * Real.pi, w) = L (t, w) := fun t w => by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun p : ℝ × ℂ => L (p.1 + 2 * Real.pi, p.2)) (g₂ := L) (by fun_prop) hLc
      (funext fun p => by
        rw [Function.comp_apply, Function.comp_apply, hLq, hLq, T.periodic]) (0, 2)
      (by rw [hout _ (by norm_num), hout _ (by norm_num)])
    exact congrFun h (t, w)
  have hcr : ∀ x ∉ range (T 0), x ∉ T.closedTube := fun x hx h => by
    obtain ⟨r, -, hr⟩ := T.mem_closedTube_iff_one.1 h
    exact hx ⟨r, hr⟩
  let v : M → ℝ := fun x => if x ∈ range (T 0) then T.dualDescend L x else 0
  have hv : ∀ p, v (T 0 p) = L p := fun p =>
    (if_pos (mem_range_self p)).trans (T.dualDescend_apply hper p)
  have hv0 : ∀ x ∉ range (T 0), v x = 0 := fun x hx => if_neg hx
  refine ⟨⟨v, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · by_cases hx : x ∈ range (T 0)
    · have hx' := hx
      obtain ⟨p, rfl⟩ := hx'
      refine (hLc.continuousAt.comp (T.isLocalDiffeomorphAt_self 0
        p).localInverse_contMDiffAt.continuousAt).congr ?_
      filter_upwards [(T.isOpenMap 0).isOpen_range.mem_nhds hx,
        T.dualDescend_eventuallyEq hper p] with y hy hy'
      exact (if_pos hy).trans hy' |>.symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [T.isClosed_closedTube.isOpen_compl.mem_nhds (hcr x hx)] with y hy
      by_cases hy' : y ∈ range (T 0)
      · obtain ⟨p, rfl⟩ := hy'
        rw [hv, hout p]
        exact not_le.1 fun h => hy (T.mem_closedTube_iff_one.2 ⟨p, h, rfl⟩)
      · rw [hv0 y hy']
  · show q x = Circle.exp (v x)
    by_cases hx : x ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hx
      rw [hv, hLq]
    · rw [hv0 x hx, Circle.exp_zero, hq x (hcr x hx)]

end FurtherProofs.ContactClass
