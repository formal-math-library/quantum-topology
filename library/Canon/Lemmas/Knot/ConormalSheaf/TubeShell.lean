/-
Lemmas only: the tube of a knot without its core.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Sets.Opens

/-!
# The tube of a knot without its core

A point of a knot has arbitrarily small neighbourhoods that are products of an arc of the knot and a
disc. The part of such a neighbourhood outside the knot is path connected, and its loops are
homotopic to powers of the meridian.

## Main definitions

* `Knot.IsTube.shell`: the tube without its core, in polar coordinates.
* `Knot.IsTube.shellMeridian`: the meridian circle of radius `r`.

## Main results

* `Knot.IsTube.exists_cylinder`
-/

open Topology Set

noncomputable section

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

theorem notMem_of_ne_zero (h : IsTube K ν) {q : Circle × Metric.closedBall (0 : ℂ) 1}
    (hq : (q.2 : ℂ) ≠ 0) : ν q ∉ K := by
  rw [← h.2.1]
  rintro ⟨q', hq', e⟩
  exact hq (h.1.injective e ▸ hq')

/-- The tube of a knot without its core, in polar coordinates: the point `ν (z, r * w)`. -/
def shell (h : IsTube K ν) : C((Circle × Circle) × Ioc (0 : ℝ) 1, ↥Kᶜ) where
  toFun q := ⟨ν (q.1.1, ⟨(q.2 : ℝ) * (q.1.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg q.2.2.1.le]
    exact q.2.2.2⟩), h.notMem_of_ne_zero (mul_ne_zero (by exact_mod_cast q.2.2.1.ne')
      (Circle.coe_ne_zero _))⟩
  continuous_toFun := (h.1.continuous.comp (by fun_prop)).subtype_mk _

theorem norm_shell (w : Circle) (r : Ioc (0 : ℝ) 1) : ‖((r : ℝ) : ℂ) * w‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.1.le]

/-- The radius one gives the boundary torus. -/
theorem shell_one (h : IsTube K ν) (p : Circle × Circle) :
    h.shell (p, ⟨1, by norm_num⟩) = h.boundaryTorus p := by
  refine Subtype.ext (congrArg ν (Prod.ext rfl (Subtype.ext ?_)))
  simp [torusInclusion]

/-- The meridian circle of radius `r` in the tube of a knot. -/
def shellMeridian (h : IsTube K ν) (p : Circle × Circle) (r : Ioc (0 : ℝ) 1) :
    Path (h.shell (p, r)) (h.shell (p, r)) :=
  ((torusMeridianLoop p).prod (Path.refl r)).map h.shell.continuous

/-- A loop of the shell whose first coordinate can be contracted is homotopic to a power of the
meridian. -/
theorem exists_eq_zpow (h : IsTube K ν) {p : Circle × Circle} {s : Ioc (0 : ℝ) 1} (a : Path p.1 p.1)
    (b : Path p.2 p.2) (c : Path s s) (ha : a.Homotopic (.refl _)) :
    ∃ n : ℤ, FundamentalGroup.fromPath (.mk (((a.prod b).prod c).map h.shell.continuous)) =
      FundamentalGroup.fromPath (.mk (h.shellMeridian p s)) ^ n := by
  let m : Path p.2 p.2 :=
    { toFun t := p.2 * Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hm : Circle.fundamentalGroupEquiv p.2 (FundamentalGroup.fromPath (.mk m)) = .ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff m ⟨fun t ↦ Complex.arg p.2 + 2 * Real.pi * t,
      by fun_prop⟩ (fun t ↦ by simp [m, Circle.exp_add]) 1).2 (by simp)
  let i : C(Circle, ↥Kᶜ) := h.shell.comp ⟨fun w ↦ ((p.1, w), s), by fun_prop⟩
  have hc : c.Homotopic (.refl _) := by
    have : ContractibleSpace (Ioc (0 : ℝ) 1) := (convex_Ioc 0 1).contractibleSpace ⟨s.1, s.2⟩
    exact SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨n, hn⟩ : ∃ n : ℤ, FundamentalGroup.fromPath (.mk b) =
      FundamentalGroup.fromPath (.mk m) ^ n := by
    refine ⟨(Circle.fundamentalGroupEquiv p.2 (FundamentalGroup.fromPath (.mk b))).toAdd,
      (Circle.fundamentalGroupEquiv p.2).injective ?_⟩
    rw [map_zpow, hm]
    exact Multiplicative.toAdd.injective (by simp)
  refine ⟨n, ?_⟩
  have h1 : (((a.prod b).prod c).map h.shell.continuous).Homotopic (b.map i.continuous) :=
    Path.Homotopic.map (q := ((Path.refl p.1).prod b).prod (.refl s))
      (Nonempty.map2 Path.Homotopic.prodHomotopy
        (Nonempty.map2 Path.Homotopic.prodHomotopy ha (Path.Homotopic.refl b)) hc) h.shell
  calc _ = FundamentalGroup.fromPath (.mk (b.map i.continuous)) :=
        congrArg FundamentalGroup.fromPath (Quotient.sound h1)
    _ = FundamentalGroup.map i p.2 (FundamentalGroup.fromPath (.mk b)) := rfl
    _ = _ := by
      rw [hn, map_zpow]
      rfl

/-- The image of an open set of the solid torus in the interior of the tube is open. -/
theorem isOpen_image (h : IsTube K ν) {O : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hO : IsOpen O) (hO' : ν '' O ⊆ interior (range ν)) : IsOpen (ν '' O) := by
  obtain ⟨V, hV, rfl⟩ := h.1.isInducing.isOpen_iff.1 hO
  rw [image_preimage_eq_inter_range] at hO' ⊢
  have : V ∩ range ν = V ∩ interior (range ν) :=
    (subset_inter inter_subset_left hO').antisymm (inter_subset_inter_right _ interior_subset)
  rw [this]
  exact hV.inter isOpen_interior

/-- A point of the knot has a neighbourhood inside a given one that is the product of an arc and a
disc. -/
theorem exists_arc_disc (h : IsTube K ν) (z : Circle) {W : Set M}
    (hW : W ∈ 𝓝 (ν (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩))) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < ε ∧ ∀ q : Circle × Metric.closedBall (0 : ℂ) 1,
      |Complex.arg (z⁻¹ * q.1 : Circle)| < δ → ‖(q.2 : ℂ)‖ < ε → ν q ∈ W := by
  have h1 := h.1.continuous.continuousAt.preimage_mem_nhds hW
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
  have h2 : (fun c : Circle ↦ z * c) ⁻¹' A ∈ 𝓝 1 :=
    (continuous_const_mul z).continuousAt.preimage_mem_nhds (by rwa [mul_one])
  obtain ⟨n, -, hn⟩ := Circle.hasBasis_centeredArc_div_two_pow.mem_iff.1 h2
  obtain ⟨ε, hε, hB'⟩ := Metric.mem_nhds_iff.1 hB
  have h3 : Real.pi / 2 ^ (n + 1) < Real.pi :=
    div_lt_self Real.pi_pos (one_lt_pow₀ one_lt_two n.succ_ne_zero)
  refine ⟨Real.pi / 2 ^ (n + 1), ε, by positivity, h3, hε, fun q hq hq' ↦ ?_⟩
  refine hAB (mk_mem_prod ?_ (hB' ?_))
  · have := hn ((Circle.mem_centeredArc h3.le).2 hq)
    simpa using this
  · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
    exact hq'

/-- Near a point of a knot there are arbitrarily small neighbourhoods whose part outside the knot is
path connected, with loops homotopic to powers of a small meridian. -/
theorem exists_cylinder (h : IsTube K ν) (z : Circle) {W : Set M} (hW : W ∈ 𝓝 (ν (z, 0))) :
    ∃ (N : TopologicalSpace.Opens M) (r : Ioc (0 : ℝ) 1), (N : Set M) ⊆ W ∧ ν (z, 0) ∈ N ∧
      IsPathConnected {x : ↥Kᶜ | x.1 ∈ N} ∧
      ∀ p : Circle × Circle, ν (p.1, 0) ∈ N → ∀ s ≤ r, (h.shell (p, s)).1 ∈ N ∧
        ∀ γ : Path (h.shell (p, s)) (h.shell (p, s)), (∀ t, (γ t).1 ∈ N) →
          ∃ n : ℤ, FundamentalGroup.fromPath (.mk γ) =
            FundamentalGroup.fromPath (.mk (h.shellMeridian p s)) ^ n := by
  have hz : ν (z, 0) ∈ K := h.2.1 ▸ mem_image_of_mem ν rfl
  obtain ⟨δ, ε, hδ, hδ', hε, hq⟩ := h.exists_arc_disc z
    (Filter.inter_mem hW (interior_mem_nhds.2 (mem_nhdsSet_iff_forall.1 h.2.2 _ hz)))
  let O : Set (Circle × Metric.closedBall (0 : ℂ) 1) :=
    {q | |Complex.arg (z⁻¹ * q.1 : Circle)| < δ ∧ ‖(q.2 : ℂ)‖ < ε}
  have hO : IsOpen O := by
    have : O = (fun q ↦ z⁻¹ * q.1) ⁻¹' Circle.centeredArc δ ∩ {q | ‖(q.2 : ℂ)‖ < ε} := by
      ext q
      exact and_congr_left' (Circle.mem_centeredArc hδ'.le).symm
    rw [this]
    exact ((Circle.isOpen_centeredArc δ).preimage (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hOW : ν '' O ⊆ W ∩ interior (range ν) := by
    rintro _ ⟨q, hq', rfl⟩
    exact hq q hq'.1 hq'.2
  let N : TopologicalSpace.Opens M := ⟨ν '' O, h.isOpen_image hO (hOW.trans inter_subset_right)⟩
  have hN (q) : ν q ∈ N ↔ q ∈ O := h.1.injective.mem_set_image
  refine ⟨N, ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, hOW.trans inter_subset_left,
    (hN _).2 ⟨by simpa using hδ, by simpa using hε⟩, ?_, fun p hp s hs ↦ ⟨?_, fun γ hγ ↦ ?_⟩⟩
  · let S : Set (ℝ × ℝ × ℝ) := Ioo (-δ) δ ×ˢ univ ×ˢ (Ioc 0 1 ∩ Iio ε)
    have hS : Convex ℝ S :=
      (convex_Ioo _ _).prod (convex_univ.prod ((convex_Ioc _ _).inter (convex_Iio _)))
    have hne : S.Nonempty := ⟨(0, 0, min (ε / 2) 1), ⟨neg_lt_zero.2 hδ, hδ⟩, mem_univ _,
      ⟨by positivity, min_le_right _ _⟩, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 (hS.isPathConnected hne)
    let u : S → ↥Kᶜ := fun x ↦
      h.shell ((z * Circle.exp x.1.1, Circle.exp x.1.2.1), ⟨x.1.2.2, x.2.2.2.1⟩)
    have hu : Continuous u := by fun_prop
    have key : {x : ↥Kᶜ | x.1 ∈ N} = range u := by
      ext x
      constructor
      · rintro ⟨q, hq', e⟩
        have h0 : (q.2 : ℂ) ≠ 0 := fun h0 ↦ x.2 (e ▸ h.2.1 ▸ mem_image_of_mem ν h0)
        refine ⟨⟨(Complex.arg (z⁻¹ * q.1 : Circle), Complex.arg q.2, ‖(q.2 : ℂ)‖),
          abs_lt.1 hq'.1, mem_univ _, ⟨norm_pos_iff.2 h0, mem_closedBall_zero_iff.1 q.2.2⟩,
          hq'.2⟩, Subtype.ext (Eq.trans (congrArg ν (Prod.ext ?_ (Subtype.ext ?_))) e)⟩
        · exact (congrArg (z * ·) (Circle.exp_arg _)).trans (mul_inv_cancel_left z q.1)
        · exact (congrArg _ (Circle.coe_exp _)).trans (Complex.norm_mul_exp_arg_mul_I _)
      · rintro ⟨x, rfl⟩
        refine (hN _).2 ⟨?_, ?_⟩
        · show |Complex.arg (z⁻¹ * (z * Circle.exp x.1.1) : Circle)| < δ
          rw [inv_mul_cancel_left, Circle.arg_exp (by linarith [x.2.1.1]) (by linarith [x.2.1.2])]
          exact abs_lt.2 x.2.1
        · exact (norm_shell _ _).trans_lt x.2.2.2.2
    exact key ▸ isPathConnected_range hu
  · refine (hN _).2 ⟨((hN _).1 hp).1, (norm_shell _ _).trans_lt ?_⟩
    exact (Subtype.coe_le_coe.2 hs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  · choose q hq' e using hγ
    have hqc : Continuous q := h.1.isInducing.continuous_iff.2
      ((continuous_subtype_val.comp γ.continuous).congr fun t ↦ (e t).symm)
    have h0 t : (q t).2.1 ≠ 0 := fun h0 ↦ (γ t).2 (e t ▸ h.2.1 ▸ mem_image_of_mem ν h0)
    have hq0 (t) (ht : γ t = h.shell (p, s)) : q t = (p.1, ⟨(s : ℝ) * (p.2 : ℂ),
        mem_closedBall_zero_iff.2 ((norm_shell _ _).trans_le s.2.2)⟩) :=
      h.1.injective ((e t).trans (congrArg Subtype.val ht))
    let a : Path p.1 p.1 :=
      { toFun t := (q t).1
        continuous_toFun := by fun_prop
        source' := congrArg Prod.fst (hq0 0 γ.source)
        target' := congrArg Prod.fst (hq0 1 γ.target) }
    let b : Path p.2 p.2 :=
      { toFun t := ⟨(q t).2.1 / ‖(q t).2.1‖, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 t))])⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_) _
          exact_mod_cast norm_ne_zero_iff.2 (h0 t)
        source' := by
          refine Subtype.ext ?_
          simp only [hq0 0 γ.source, norm_shell]
          exact mul_div_cancel_left₀ _ (by exact_mod_cast s.2.1.ne')
        target' := by
          refine Subtype.ext ?_
          simp only [hq0 1 γ.target, norm_shell]
          exact mul_div_cancel_left₀ _ (by exact_mod_cast s.2.1.ne') }
    let c : Path s s :=
      { toFun t := ⟨‖(q t).2.1‖, norm_pos_iff.2 (h0 t), mem_closedBall_zero_iff.1 (q t).2.2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp only [hq0 0 γ.source, norm_shell])
        target' := Subtype.ext (by simp only [hq0 1 γ.target, norm_shell]) }
    have hγ' : γ = ((a.prod b).prod c).map h.shell.continuous := by
      ext t
      refine (e t).symm.trans (congrArg ν (Prod.ext rfl (Subtype.ext ?_)))
      exact (mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (h0 t))).symm
    have ha : a.Homotopic (.refl _) := by
      have hs (t) : (z⁻¹ * (q t).1 : Circle).1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff_arg.2
          ⟨fun hπ ↦ by linarith [(le_abs_self _).trans_lt (hq' t).1], Circle.coe_ne_zero _⟩
      let Γ : C(unitInterval, ℝ) := ⟨fun t ↦ Complex.arg (z⁻¹ * (q t).1 : Circle) + Complex.arg z,
        continuous_iff_continuousAt.2 fun t ↦ ((Complex.continuousAt_arg (hs t)).comp
          (f := fun t ↦ ((z⁻¹ * (q t).1 : Circle) : ℂ)) (by fun_prop)).add continuousAt_const⟩
      have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff a Γ (fun t ↦ by
        simp only [Γ, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg]
        exact inv_mul_cancel_comm z (q t).1) 0).2 (by simp [Γ, hq0 0 γ.source, hq0 1 γ.target])
      exact Path.Homotopic.Quotient.exact
        ((Circle.fundamentalGroupEquiv p.1).injective (h1.trans (map_one _).symm))
    exact hγ' ▸ h.exists_eq_zpow a b c ha

end Knot.IsTube
