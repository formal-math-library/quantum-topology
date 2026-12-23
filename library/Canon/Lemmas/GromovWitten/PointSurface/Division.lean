/-
Division of functions on a nodal Riemann surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.FiniteGluing
import Canon.Lemmas.GromovWitten.PointSurface.RegularValues
import Canon.Lemmas.GromovWitten.PointSurface.TaylorSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Division near a point

A holomorphic function on a part of a compact Riemann surface that divides another one at a point
divides a multiple of it by a function that does not vanish at the point.

## Main definitions

* `GromovWitten.holomorphicFunctions U`: the meromorphic functions that are holomorphic on `U`.

## Main results

* `GromovWitten.exists_mul_eq_mul`: the quotient by a function whose zeros are removed.
* `GromovWitten.LineCoordinate.exists_mul_eq_mul`: the division on a part.
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold Topology PowerSeries

noncomputable section

namespace GromovWitten

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The meromorphic functions on a Riemann surface that are holomorphic on a part of it. -/
def holomorphicFunctions (U : Set S) : Subalgebra ℂ (S → ℂ) where
  carrier := {F | RiemannSurface.MeromorphicOn F univ ∧ ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y}
  mul_mem' hF hG := ⟨fun y hy => (hF.1 y hy).mul (hG.1 y hy), fun y hy =>
    (hF.2 y hy).mul (hG.2 y hy)⟩
  add_mem' hF hG := ⟨fun y hy => (hF.1 y hy).add (hG.1 y hy), fun y hy =>
    (hF.2 y hy).add (hG.2 y hy)⟩
  algebraMap_mem' c := ⟨fun _ _ => MeromorphicAt.const c _, fun _ _ => mdifferentiableAt_const⟩

variable {U : Set S} {s a u : S → ℂ} {p : S}

/-- Functions that are holomorphic on an open part are so near each of its points. -/
theorem eventually_mdifferentiableAt (hU : IsOpen U) (hs : s ∈ holomorphicFunctions U)
    (hp : p ∈ U) : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y :=
  eventually_of_mem (hU.mem_nhds hp) hs.2

/-- A function that vanishes near a point vanishes on the connected component of the point. -/
theorem apply_eq_zero_of_order_eq_top (hs : s ∈ holomorphicFunctions U)
    (h : RiemannSurface.order s p = ⊤) {y : S} (hy : y ∈ U) (hyp : y ∈ connectedComponent p) :
    s y = 0 :=
  apply_eq_zero_of_order_pos (hs.2 y hy)
    ((WithTop.coe_lt_top 0).trans_eq (order_eq_top_of_mem_connectedComponent hs.1 h hyp).symm)

/-- **Division**: if a function divides another one at a point, then it divides the product of that
with a function that is zero on the other components and whose orders are large enough. -/
theorem exists_mul_eq_mul (hU : IsOpen U) (hs : s ∈ holomorphicFunctions U)
    (ha : a ∈ holomorphicFunctions U) (hp : p ∈ U) {b : ℂ⟦X⟧} (hb : taylorAt p a = taylorAt p s * b)
    (h0 : RiemannSurface.order s p ≠ ⊤) (hu : u ∈ holomorphicFunctions U)
    (hu0 : ∀ y ∉ connectedComponent p, u y = 0)
    (hus : ∀ y ∈ U, y ∈ connectedComponent p → y ≠ p →
      RiemannSurface.order s y ≤ RiemannSurface.order u y) :
    ∃ w ∈ holomorphicFunctions U, w p = u p * PowerSeries.constantCoeff b ∧
      EqOn (s * w) (u * a) U ∧ ∀ y ∈ U, y ≠ p → (y ∈ connectedComponent p →
        RiemannSurface.order s y < RiemannSurface.order u y) → w y = 0 := by
  have hnear {f : S → ℂ} (hf : f ∈ holomorphicFunctions U) :
      ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := eventually_mdifferentiableAt hU hf hp
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hK : IsClopen (connectedComponent p) := isClopen_connectedComponent
  have hs0 {y} (hy : y ∈ connectedComponent p) : RiemannSurface.order s y ≠ ⊤ := fun h =>
    h0 (order_eq_top_of_mem_connectedComponent hs.1 h
      (connectedComponent_eq hy ▸ mem_connectedComponent))
  have hu1 {y} (hy : y ∉ connectedComponent p) : RiemannSurface.order u y = ⊤ :=
    (order_congr_nhds (G := 0) (eventually_of_mem (hK.compl.2.mem_nhds hy) hu0)).trans
      (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl))
  have hW : RiemannSurface.MeromorphicOn (u * a * s⁻¹) univ := fun y hy =>
    ((hu.1 y hy).mul (ha.1 y hy)).mul (hs.1 y hy).inv
  have hord (y) : RiemannSurface.order (u * a * s⁻¹) y =
      RiemannSurface.order u y + RiemannSurface.order a y + -RiemannSurface.order s y :=
    (meromorphicOrderAt_mul ((hu.1 y trivial).mul (ha.1 y trivial)) (hs.1 y trivial).inv).trans
      (congrArg₂ (· + ·) (meromorphicOrderAt_mul (hu.1 y trivial) (ha.1 y trivial))
        meromorphicOrderAt_inv)
  have hpos {j k : WithTop ℤ} (hk : k ≠ ⊤) : (k ≤ j → 0 ≤ j + -k) ∧ (k < j → 0 < j + -k) := by
    lift k to ℤ using hk
    cases j with
    | top => simp
    | coe j =>
      norm_cast
      omega
  have hle {y} (hy : y ∈ U) : 0 ≤ RiemannSurface.order (u * a * s⁻¹) y := by
    rw [hord]
    by_cases hyK : y ∈ connectedComponent p
    · refine (hpos (hs0 hyK)).1 ?_
      obtain rfl | hyp := eq_or_ne y p
      · exact (order_le_order (hnear hs) (hnear ha) ⟨b, hb⟩).trans
          (le_add_of_nonneg_left (hu.1.order_nonneg (hu.2 y hy)))
      · exact (hus y hy hyK hyp).trans (le_add_of_nonneg_right (ha.1.order_nonneg (ha.2 y hy)))
    · rw [hu1 hyK, top_add, top_add]
      exact le_top
  obtain ⟨w, h1, h2, h3⟩ := hW.exists_eventuallyEq
  have hw : w ∈ holomorphicFunctions U := ⟨h2, fun y hy => h3 y (hle hy)⟩
  have heq : EqOn (s * w) (u * a) U := by
    have h4 : ∀ᶠ y in codiscrete S, s y ≠ 0 ∨ u y = 0 := by
      refine mem_codiscrete.2 fun y => ?_
      rw [disjoint_principal_right, compl_compl]
      by_cases hy : y ∈ connectedComponent p
      · filter_upwards [(tendsto_chartAt_punctured y).eventually
          ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hs.1 y trivial)).1 (hs0 hy)),
          mem_nhdsWithin_of_mem_nhds
            ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))] with z hz hzs
        rw [Function.comp_apply, (chartAt ℂ y).left_inv hzs] at hz
        exact .inl hz
      · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hK.compl.2.mem_nhds hy) fun z hz =>
          .inr (hu0 z hz))
    refine fun y hy => RiemannSurface.eq_of_eventuallyEq_codiscrete ?_
      ((mul_mem hs hw).2 y hy) ((mul_mem hu ha).2 y hy)
    filter_upwards [h1, h4] with y h1 h4
    rw [Pi.mul_apply, h1, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply]
    obtain h | h := h4
    · field_simp
    · simp [h]
  refine ⟨w, hw, ?_, heq, fun y hy hyp h => apply_eq_zero_of_order_pos (hw.2 y hy) ?_⟩
  · have h5 := taylorAt_congr (eventually_of_mem (hU.mem_nhds hp) heq)
    rw [taylorAt_mul (hnear hs) (hnear hw), taylorAt_mul (hnear hu) (hnear ha), hb,
      mul_left_comm] at h5
    simpa using congrArg PowerSeries.constantCoeff
      (mul_left_cancel₀ (mt (taylorAt_eq_zero_iff (hnear hs)).1 h0) h5)
  · rw [RiemannSurface.order_congr h1, hord]
    by_cases hyK : y ∈ connectedComponent p
    · exact (hpos (hs0 hyK)).2 ((h hyK).trans_le
        (le_add_of_nonneg_right (ha.1.order_nonneg (ha.2 y hy))))
    · rw [hu1 hyK, top_add, top_add]
      exact WithTop.coe_lt_top 0

end Surface

namespace LineCoordinate

variable {n : ℕ} {N : NodalCurve n} {c : LineCoordinate N} {i : Fin 2} {p : N.carrier}

/-- The parts where the coordinates are finite are open. -/
theorem isOpen_part (c : LineCoordinate N) (i : Fin 2) : IsOpen (c.part i) :=
  isClosed_compl_iff.1 (c.finite_compl_part i).isClosed

/-- **Division on a part**: if a function divides another one at a point, then it divides a multiple
of it by a function with the value one at the point; the quotient has the right value there, and
both vanish at given other points. -/
theorem exists_mul_eq_mul (hp : p ∈ c.part i) {s a : N.carrier → ℂ}
    (hs : s ∈ holomorphicFunctions (c.part i)) (ha : a ∈ holomorphicFunctions (c.part i)) {b : ℂ⟦X⟧}
    (hb : taylorAt p a = taylorAt p s * b) {Z : Set N.carrier} (hZ : Z.Finite)
    (hZi : Z ⊆ c.part i) (hpZ : p ∉ Z) :
    ∃ u ∈ holomorphicFunctions (c.part i), ∃ w ∈ holomorphicFunctions (c.part i), u p = 1 ∧
      w p = PowerSeries.constantCoeff b ∧ (∀ y ∈ Z, u y = 0 ∧ w y = 0) ∧
      EqOn (s * w) (u * a) (c.part i) := by
  suffices h : ∃ u ∈ holomorphicFunctions (c.part i), ∃ w ∈ holomorphicFunctions (c.part i),
      RiemannSurface.order u p = 0 ∧ w p = u p * PowerSeries.constantCoeff b ∧
      (∀ y ∈ Z, u y = 0 ∧ w y = 0) ∧ EqOn (s * w) (u * a) (c.part i) by
    obtain ⟨u, hu, w, hw, h1, h2, h3, h4⟩ := h
    have h5 : u p ≠ 0 := fun h => ((hu.1.order_pos_iff (hu.2 p hp)).2 h).ne' h1
    refine ⟨(u p)⁻¹ • u, Subalgebra.smul_mem _ hu _, (u p)⁻¹ • w, Subalgebra.smul_mem _ hw _,
      inv_mul_cancel₀ h5, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · simp [h2, h5]
    · simp [h3 y hy]
    · have := h4 hy
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination (u p)⁻¹ * this
  have hpos {u : N.carrier → ℂ} (hu : u ∈ holomorphicFunctions (c.part i)) {m : ℕ}
      {y} (hy : y ∈ c.part i) (h : ((m + 1 : ℕ) : ℤ) ≤ RiemannSurface.order u y) : u y = 0 :=
    apply_eq_zero_of_order_pos (hu.2 y hy)
      ((WithTop.coe_lt_coe.2 (Int.natCast_pos.2 m.succ_pos)).trans_le h)
  by_cases h0 : RiemannSurface.order s p = ⊤
  · obtain ⟨u, hu, h1, h2, h3, hd⟩ := c.exists_meromorphicOn_order_eq hZ hZi hp hpZ 0 1
    replace hu : u ∈ holomorphicFunctions (c.part i) := ⟨hu, hd⟩
    have h4 : RiemannSurface.order a p = ⊤ := by
      rw [← taylorAt_eq_zero_iff (eventually_mdifferentiableAt (c.isOpen_part i) ha hp), hb,
        (taylorAt_eq_zero_iff (eventually_mdifferentiableAt (c.isOpen_part i) hs hp)).2 h0,
        zero_mul]
    refine ⟨u, hu, PowerSeries.constantCoeff b • u, Subalgebra.smul_mem _ hu _, h1, mul_comm _ _,
      fun y hy => ?_, fun y hy => ?_⟩
    · simp [hpos hu (hZi hy) (h2 y hy)]
    · by_cases hyp : y ∈ connectedComponent p
      · simp [apply_eq_zero_of_order_eq_top hs h0 hy hyp,
          apply_eq_zero_of_order_eq_top ha h4 hy hyp]
      · simp [h3 y hyp]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ y ∈ connectedComponent p,
        RiemannSurface.order s y < (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
      obtain ⟨m, hm⟩ := RiemannSurface.MeromorphicOn.exists_forall_le_order (F := s⁻¹)
        fun y hy => (hs.1 y hy).inv
      refine ⟨m, fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 fun h => h0
        (order_eq_top_of_mem_connectedComponent hs.1 h
          (connectedComponent_eq hy ▸ mem_connectedComponent))
      have h1 := (hm y).trans_eq (meromorphicOrderAt_inv.trans (congrArg _ hk.symm))
      rw [← hk]
      norm_cast at h1 ⊢
      omega
    have hne {y} (hy : y ∈ Z) : y ≠ p := fun h => hpZ (h ▸ hy)
    obtain ⟨u, hu, h1, h2, h3, hd⟩ := c.exists_meromorphicOn_order_eq
      (T := (Z ∪ {y ∈ connectedComponent p | RiemannSurface.order s y ≠ 0} ∩ c.part i) \ {p})
      (hZ.union ((finite_order_ne_zero hs.1 h0).inter_of_left _)).sdiff
      (sdiff_subset.trans (union_subset hZi inter_subset_right)) hp (fun h => h.2 rfl) 0 (m + 1)
    replace hu : u ∈ holomorphicFunctions (c.part i) := ⟨hu, hd⟩
    obtain ⟨w, hw, h4, h5, h6⟩ := GromovWitten.exists_mul_eq_mul (c.isOpen_part i) hs ha hp hb h0 hu
      h3 fun y hy hyK hyp => by
        by_cases h : RiemannSurface.order s y = 0
        · exact h.trans_le (hu.1.order_nonneg (hu.2 y hy))
        · exact (hm y hyK).le.trans (h2 y ⟨.inr ⟨⟨hyK, h⟩, hy⟩, hyp⟩)
    exact ⟨u, hu, w, hw, h1, h4, fun y hy => ⟨hpos hu (hZi hy) (h2 y ⟨.inl hy, hne hy⟩),
      h6 y (hZi hy) (hne hy) fun hyK => (hm y hyK).trans_le (h2 y ⟨.inl hy, hne hy⟩)⟩, h5⟩

end LineCoordinate

end GromovWitten
