/-
The framing circle and the loops of the surface in the complement of a dual core.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.CircleTurns
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.DiscValues
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.WallTwist
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.PathSquare

/-!
# The framing circle is joined to a parallel

A disc in a handlebody meets a knot once, and a circle on the boundary surface meets the disc once,
at its rim.  When the loop of this circle dies in the surgered body, in which all other loops come
from the surface, it is freely homotopic to a parallel of the knot along a radius of the disc, and
the loops of the surface give all loops off the knot.

The disc is a wall, at which a local cocycle that sees every loop once is changed by its values on
the parallels.  The changed cocycle does not see the parallels, so it lives on the surgered body.

## Main result

* `FurtherProofs.ContactClass.DualCore.IsCoreDisc.exists_isJoined`
-/

open scoped Real
open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

section Wall

/-- A closed set with a logarithm of a circle map on it, and one off it, is a wall. -/
theorem exists_isWall {X D : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace D]
    {f : D → X} (hf : IsClosedEmbedding f) {N₀ : Set X} (hN₀ : IsOpen N₀) (hfN : range f ⊆ N₀)
    {u : X → Circle} (hu : Continuous u) {L : X → ℝ} (hL : ContinuousOn L (range f)ᶜ)
    (hLu : ∀ x ∉ range f, Circle.exp (L x) = u x) {Λ : D → ℝ} (hΛ : Continuous Λ)
    (hΛu : ∀ z, Circle.exp (Λ z) = u (f z)) :
    ∃ N ⊆ N₀, ∃ Λ' L', IsWall u (range f) N Λ' L' := by
  classical
  obtain ⟨Λ₀, hΛ₀⟩ := ContinuousMap.exists_extension hf ⟨Λ, hΛ⟩
  have hΛf : ∀ z, Λ₀ (f z) = Λ z := fun z => DFunLike.congr_fun hΛ₀ z
  let v : X → ℂ := fun x => (u x / Circle.exp (Λ₀ x) : Circle)
  have hv : Continuous v :=
    continuous_subtype_val.comp (hu.div' (Circle.exp.continuous.comp Λ₀.continuous))
  have hvf : ∀ z, v (f z) = 1 := fun z => by
    simp only [v]
    rw [hΛf, hΛu, div_self', Circle.coe_one]
  let Λ' : X → ℝ := fun x => Λ₀ x + Complex.arg (v x)
  refine ⟨N₀ ∩ v ⁻¹' Complex.slitPlane, inter_subset_left, Λ',
    fun x => if x ∈ range f then Λ' x else L x, hu, hf.isClosed_range,
    hN₀.inter (Complex.isOpen_slitPlane.preimage hv), ?_, ⟨fun x hx => ?_, fun x _ => ?_⟩,
    ⟨hL.congr fun x hx => if_neg hx, fun x hx => ?_⟩, fun x hx => (if_pos hx).symm⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨hfN ⟨z, rfl⟩, ?_⟩
    rw [mem_preimage, hvf]
    exact Complex.one_mem_slitPlane
  · exact (Λ₀.continuous.continuousAt.add
      ((Complex.continuousAt_arg hx.2).comp hv.continuousAt)).continuousWithinAt
  · show Circle.exp (Λ₀ x + Complex.arg (v x)) = u x
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  · rw [if_neg hx]
    exact hLu x hx

end Wall

section Annulus

variable {X : Type*} [TopologicalSpace X]

/-- Every point of the circle is that of its fraction of a turn. -/
theorem exp_fract (t : ℝ) : Circle.exp (2 * π * Int.fract t) = Circle.exp (2 * π * t) :=
  Circle.exp_eq_exp.2 ⟨-⌊t⌋, by
    rw [Int.fract]
    push_cast
    ring⟩

/-- A closed curve that is conjugate to a loop along a path is joined to it by an annulus. -/
theorem exists_annulus {γ : C(Circle, X)} {y : X} {ρ : Path (γ 1) y} {l : Path y y}
    (h : ((curveLoop γ).trans ρ).Homotopic (ρ.trans l)) :
    ∃ G : C(Circle × unitInterval, X), (∀ u, G (u, 0) = γ u) ∧ (∀ t, G (1, t) = ρ t) ∧
      ∀ t : unitInterval, G (Circle.exp (2 * π * t), 1) = l t := by
  obtain ⟨K, h0, h1, hl, hr⟩ := h.exists_square
  let e : C(unitInterval × unitInterval, Circle × unitInterval) :=
    ⟨fun p => (Circle.exp (2 * π * p.1), p.2), by fun_prop⟩
  have hsurj : Surjective e := by
    rintro ⟨u, r⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨(⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, r), ?_⟩
    refine Prod.ext ((exp_fract _).trans ?_) rfl
    rw [mul_div_cancel₀ _ (by positivity)]
  have hQ : IsQuotientMap e := e.continuous.isClosedMap.isQuotientMap e.continuous hsurj
  have hK : FactorsThrough K e := by
    rintro ⟨t, r⟩ ⟨t', r'⟩ hp
    obtain ⟨hp, rfl : r = r'⟩ := Prod.mk.inj hp
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hp
    have h2 : (t : ℝ) = t' + m := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
    have h3 : (m : ℝ) ≤ 1 := by linarith [t.2.2, t'.2.1]
    have h4 : (-1 : ℝ) ≤ m := by linarith [t.2.1, t'.2.2]
    have h5 : m = 0 ∨ m = 1 ∨ m = -1 := by
      have h6 : m ≤ 1 := by exact_mod_cast h3
      have h7 : -1 ≤ m := by exact_mod_cast h4
      omega
    rcases h5 with rfl | rfl | rfl <;> push_cast at h2
    · rw [Subtype.ext (h2.trans (add_zero _))]
    · rw [show t = 1 from Subtype.ext (by rw [Icc.coe_one]; linarith [t.2.2, t'.2.1]),
        show t' = 0 from Subtype.ext (by rw [Icc.coe_zero]; linarith [t.2.2, t'.2.1]), hl, hr]
    · rw [show t = 0 from Subtype.ext (by rw [Icc.coe_zero]; linarith [t.2.1, t'.2.2]),
        show t' = 1 from Subtype.ext (by rw [Icc.coe_one]; linarith [t.2.1, t'.2.2]), hl, hr]
  have hG : ∀ p, hQ.lift K hK (e p) = K p := fun p => DFunLike.congr_fun (hQ.lift_comp K hK) p
  refine ⟨hQ.lift K hK, fun u => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨⟨t, r⟩, ht⟩ := hsurj (u, 0)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    exact (hG (t, 0)).trans (h0 t)
  · have h2 : e (0, t) = (1, t) := by simp [e]
    rw [← h2, hG, hl]
  · exact (hG (t, 1)).trans (h1 t)

end Annulus

section Values

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}

/-- The value on a loop depends only on its points. -/
private theorem holonomy_congr (hφ : IsLocalCocycle φ) {x y : X} {l : Path x x} {l' : Path y y}
    (h : ∀ t, l t = l' t) : hφ.holonomy x (Path.Homotopic.Quotient.mk l) =
      hφ.holonomy y (Path.Homotopic.Quotient.mk l') := by
  obtain rfl : x = y := by rw [← l.source, h, l'.source]
  rw [Path.ext (funext h)]

/-- The values on loops carried back along a path. -/
theorem exists_holonomy_conj (hφ : IsLocalCocycle φ) {x y : X} (ρ : Path x y) :
    ∃ c : G, (∀ l : Path y y,
        hφ.holonomy x (Path.Homotopic.Quotient.mk ((ρ.trans l).trans ρ.symm)) =
          c * hφ.holonomy y (Path.Homotopic.Quotient.mk l) * c⁻¹) ∧
      ∀ a : X → G, (∀ t, ∀ᶠ z in 𝓝 (ρ t), a (ρ t) = MulAut.conj (φ (ρ t) z) • a z) →
        a x = c * a y * c⁻¹ := by
  obtain ⟨w, hw, -⟩ := hφ.exists_follows ρ.continuous (1 : G)
  refine ⟨w 0 * (w 1)⁻¹, fun l => ?_, fun a ha => ?_⟩
  · have h1 : (((ρ.trans l).trans ρ.symm).trans ρ).Homotopic (ρ.trans l) :=
      Path.Homotopic.Quotient.exact (by simp)
    obtain ⟨K, h2, h3, h4, h5⟩ := h1.exists_square
    rw [hφ.holonomy_eq_conj_of_homotopy K h2 h3 h4 h5 hw]
    group
  · have h1 : Follows (fun x y => MulAut.conj (φ x y)) ρ fun t => a (ρ t) := fun t =>
      (ρ.continuous.tendsto t).eventually (ha t)
    have h2 : Follows (fun x y => MulAut.conj (φ x y)) ρ
        fun t => w t * (w 1)⁻¹ * a y * (w t * (w 1)⁻¹)⁻¹ := fun t => by
      filter_upwards [hw t] with s hs
      rw [hs, MulAut.smul_def, MulAut.conj_apply, smul_eq_mul]
      group
    have h3 := congrFun (h1.eq h2 (s₀ := 1) (by simp)) 0
    simpa using h3

end Values

section Disc

variable {X : Type} [TopologicalSpace X] {j : PuncturedTube X} {f : PuncturedDisc → X} {r : ℝ}
  {q : PuncturedDisc → ℝ × PuncturedDisc}

/-- The cocycle changed at the crossings of the disc is one on all parallels. -/
theorem IsCoreDisc.holonomy_parallel_eq_one {G : Type*} [Group G] {φ : X → X → G}
    (h : IsCoreDisc j f r q) (hφ : IsLocalCocycle φ) {u : X → Circle} {N : Set X} {Λ L : X → ℝ}
    {a : X → G} (hw : IsWall u (range f) N Λ L)
    (ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y)
    (har : ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r →
      a (f z) = hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel (q z))))
    (hdeg : ∀ p, ∃ θ : unitInterval → ℝ, Continuous θ ∧
      (∀ t, Circle.exp (θ t) = u (j.parallel p t)) ∧ θ 1 - θ 0 = -(2 * π))
    (p : ℝ × PuncturedDisc) : (hw.isLocalCocycle hφ ha).holonomy _
      (Path.Homotopic.Quotient.mk (j.parallel p)) = 1 := by
  obtain ⟨δ, hδ, hnear⟩ := h.near
  obtain ⟨s, hs, hsδ⟩ := h.tendsto δ hδ
  obtain ⟨z, hzs, hzr⟩ : ∃ z : PuncturedDisc, ‖(z : ℂ)‖ < s ∧ ‖(z : ℂ)‖ < r := by
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (lt_min hs h.pos) one_pos)
    have h1 := hc'.trans_le (min_le_left _ _)
    refine ⟨.ofRadius ⟨c, hc, (hc'.trans_le (min_le_right _ _)).le⟩, ?_⟩
    have h2 : ‖((PuncturedDisc.ofRadius ⟨c, hc, (hc'.trans_le (min_le_right _ _)).le⟩ :
        PuncturedDisc) : ℂ)‖ = c := by simp [PuncturedDisc.ofRadius, abs_of_pos hc]
    rw [h2]
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  suffices h1 : (hw.isLocalCocycle hφ ha).holonomy _
      (Path.Homotopic.Quotient.mk (j.parallel (q z))) = 1 by
    obtain ⟨g, hg⟩ := j.exists_conj_parallel (hw.isLocalCocycle hφ ha) (q z) p
    rw [hg, h1, mul_one, mul_inv_cancel]
  obtain ⟨θ, hθ, hθu, hθd⟩ := hdeg (q z)
  refine hw.holonomy_eq_one hφ ha ⟨z, h.apply_eq z hzr⟩ (a' := fun t => hφ.holonomy _
    (Path.Homotopic.Quotient.mk (j.parallel ((q z).1 + 2 * π * t, (q z).2))))
    (follows_holonomy_family hφ (f := fun t : unitInterval =>
      j.toFun ((q z).1 + 2 * π * t, (q z).2)) ?_) ?_ ?_ hθ hθu hθd
  · exact j.continuous_toFun.comp (by fun_prop)
  · rintro t ⟨z', hz'⟩
    have hz'r := hnear _ _ _ (hsδ z hzs) hz'
    replace hz' : f z' = j.toFun ((q z).1 + 2 * π * t, (q z).2) := hz'
    show _ = a (j.toFun ((q z).1 + 2 * π * t, (q z).2))
    rw [← hz', har z' hz'r]
    obtain ⟨h2, k, hk⟩ := j.injective _ _ _ _ ((h.apply_eq z' hz'r).symm.trans hz')
    have hper : Function.Periodic (fun t => j.toFun (t, (q z).2)) (2 * π) := fun t =>
      j.periodic t _
    refine holonomy_congr hφ fun s => ((congrArg j.toFun ?_).trans (hper.int_mul k _)).symm
    exact Prod.ext (by linarith) h2
  · rw [← har z hzr, h.apply_eq z hzr]

/-- The case in which the circle map turns once backwards along the parallels. -/
private theorem IsCoreDisc.exists_isJoined_of_degree [T2Space X] [ParacompactSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (h : IsCoreDisc j f r q) {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] (i : C(S, X)) (hiS : IsPathConnected (i ⁻¹' range f))
    {γ : C(Circle, S)} (hγ : ∀ u, i (γ u) ∈ range f ↔ u = 1) (hγ1 : i (γ 1) = f (.ofCircle 1))
    (hfill : IsFilled j i (curveLoop γ)) {u : C(X, Circle)} {L : X → ℝ} {Λ : PuncturedDisc → ℝ}
    (hL : ContinuousOn L (range f)ᶜ) (hLu : ∀ x ∉ range f, Circle.exp (L x) = u x)
    (hΛ : Continuous Λ) (hΛu : ∀ z, Circle.exp (Λ z) = u (f z))
    (hu : (Circle.degree ((u.comp i).comp γ)).natAbs = 1)
    (hdeg : ∀ p, ∃ θ : unitInterval → ℝ, Continuous θ ∧
      (∀ t, Circle.exp (θ t) = u (j.parallel p t)) ∧ θ 1 - θ 0 = -(2 * π)) :
    (∃ s : Ioc (0 : ℝ) 1, (s : ℝ) < r ∧ IsJoined (i ∘ γ)
      (fun t => j.toFun ((q (.ofRadius s)).1 + 2 * π * t, (q (.ofRadius s)).2))
      fun t => f (.ofRadius (radiusTo s t))) ∧
    ∀ x, Surjective (FundamentalGroup.map i x) := by
  obtain ⟨Γ, _, φ, hφ, hbij⟩ := exists_bijective_holonomy hX (i (γ 1))
  obtain ⟨N₀, a, hN₀, hfN₀, ha₀, har⟩ := h.exists_values hφ
  obtain ⟨N, hN, Λ', L', hw⟩ :=
    exists_isWall h.isClosedEmbedding hN₀ hfN₀ u.continuous hL hLu hΛ hΛu
  have ha : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y := fun x hx => ha₀ x (hN hx)
  obtain ⟨h1, h2⟩ := hfill Γ _ (hw.isLocalCocycle hφ ha)
    (h.holonomy_parallel_eq_one hφ hw ha har hdeg)
  set g : Path (i (γ 1)) (i (γ 1)) := (curveLoop γ).map i.continuous with hg
  have hpf : i (γ 1) ∈ range f := (hγ 1).2 rfl
  have hgA : ∀ t, g t ∈ range f → t = 0 ∨ t = 1 := fun t ht => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (((hγ _).1 ht).trans Circle.exp_zero.symm)
    have h3 : (t : ℝ) = m := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
    have h4 : m = 0 ∨ m = 1 := by
      have h5 : m ≤ 1 := by exact_mod_cast h3 ▸ t.2.2
      have h6 : 0 ≤ m := by exact_mod_cast h3 ▸ t.2.1
      omega
    rcases h4 with rfl | rfl
    · exact .inl (Subtype.ext (h3.trans Int.cast_zero))
    · exact .inr (Subtype.ext (h3.trans Int.cast_one))
  -- the value on the framing circle
  set w := Circle.degree ((u.comp i).comp γ) with hwdef
  have hφg : hφ.holonomy _ (Path.Homotopic.Quotient.mk g) = a (i (γ 1)) ^ (-w) := by
    obtain ⟨F, hF⟩ := Circle.exists_lift ((u.comp i).comp γ)
    have hd := Circle.lift_add_two_pi F.continuous hF 0
    rw [zero_add] at hd
    obtain ⟨k, hk⟩ := hw.holonomy_eq hφ ha hpf hgA (θ := fun t => F (2 * π * t)) (by fun_prop)
      (fun t => hF _) (w := w) (by
        simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero]
        rw [hd, add_sub_cancel_left])
    rw [h1, eq_comm, mul_inv_eq_one] at hk
    rw [eq_inv_mul_of_mul_eq hk, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  have hw1 : w = 1 ∨ w = -1 := Int.natAbs_eq_iff.1 hu
  have hsurj : Surjective (FundamentalGroup.map i (γ 1)) := by
    let H := ((hφ.holonomy (i (γ 1))).comp (FundamentalGroup.map i (γ 1))).range
    have hgH : a (i (γ 1)) ^ (-w) ∈ H := hφg ▸ ⟨Path.Homotopic.Quotient.mk (curveLoop γ), rfl⟩
    have haH : a (i (γ 1)) ∈ H := by
      rcases hw1 with h3 | h3 <;> simpa [h3] using hgH
    have := PuncturedDisc.pathConnectedSpace
    have h3 := hw.holonomy_mem_of_twist hφ ha
      (isPreconnected_range h.isClosedEmbedding.continuous) hpf haH
      (h2 H (hw.holonomy_mem hφ ha i hiS hpf haH fun l => ⟨Path.Homotopic.Quotient.mk l, rfl⟩))
    intro A
    obtain ⟨A, rfl⟩ := Path.Homotopic.Quotient.mk_surjective A
    obtain ⟨B, hB⟩ := h3 A
    exact ⟨B, hbij.1 hB⟩
  refine ⟨?_, fun y A => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (lt_min h.pos one_pos)
    let s : Ioc (0 : ℝ) 1 := ⟨c, hc, (hc'.trans_le (min_le_right _ _)).le⟩
    have hs : (s : ℝ) < r := hc'.trans_le (min_le_left _ _)
    refine ⟨s, hs, ?_⟩
    have hz : ‖(PuncturedDisc.ofRadius s : ℂ)‖ < r := by
      simpa [PuncturedDisc.ofRadius, abs_of_pos s.2.1] using hs
    set p := q (.ofRadius s)
    -- the path along the radius
    let ρ : Path (i (γ 1)) (j.toFun p) :=
      { toFun := fun t => f (.ofRadius (radiusTo s t))
        continuous_toFun := h.isClosedEmbedding.continuous.comp
          (Continuous.subtype_mk (by unfold radiusTo; fun_prop) _)
        source' := by
          rw [hγ1]
          exact congrArg f (Subtype.ext (by simp [PuncturedDisc.ofRadius, radiusTo,
            PuncturedDisc.ofCircle]))
        target' := by
          rw [← h.apply_eq _ hz]
          exact congrArg f (Subtype.ext (by simp [PuncturedDisc.ofRadius, radiusTo])) }
    obtain ⟨c, hcl, hca⟩ := exists_holonomy_conj hφ ρ
    have hval : a (i (γ 1)) =
        c * hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p)) * c⁻¹ := by
      rw [hca a fun t => ha _ (hw.subset ⟨_, rfl⟩), ← h.apply_eq _ hz, har _ hz]
    have key : ∀ l : Path (j.toFun p) (j.toFun p), hφ.holonomy _ (Path.Homotopic.Quotient.mk g) =
        c * hφ.holonomy _ (Path.Homotopic.Quotient.mk l) * c⁻¹ →
        ∃ G : C(Circle × unitInterval, X), (∀ u, G (u, 0) = i (γ u)) ∧ (∀ t, G (1, t) = ρ t) ∧
          ∀ t : unitInterval, G (Circle.exp (2 * π * t), 1) = l t := fun l hl => by
      have h3 := hbij.1 (hl.trans (hcl l).symm)
      refine exists_annulus (γ := i.comp γ) (Path.Homotopic.Quotient.exact ?_)
      rw [Path.Homotopic.Quotient.mk_trans,
        show Path.Homotopic.Quotient.mk (curveLoop (i.comp γ)) = _ from h3]
      simp
    have hper : Function.Periodic (fun t => j.toFun (t, p.2)) (2 * π) := fun t => j.periodic t _
    rcases hw1 with h3 | h3
    · have hinv : hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p).symm) =
          (hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel p)))⁻¹ :=
        map_inv (hφ.holonomy (j.toFun p)) (FundamentalGroup.fromPath (.mk (j.parallel p)))
      obtain ⟨G, h4, h5, h6⟩ := key (j.parallel p).symm (by
        rw [hφg, h3, zpow_neg, zpow_one, hval, hinv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc])
      refine ⟨G, h4, h5, .inr fun t => ?_⟩
      have h7 := h6 ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [exp_fract] at h7
      refine h7.trans (Eq.trans ?_ (hper.int_mul (1 + ⌊t⌋) (p.1 + 2 * π * -t)))
      refine congrArg (fun s => j.toFun (s, p.2)) (?_ : p.1 + 2 * π * (1 - Int.fract t) = _)
      rw [← Int.self_sub_floor]
      push_cast
      ring
    · obtain ⟨G, h4, h5, h6⟩ := key (j.parallel p) (by
        rw [hφg, h3, neg_neg, zpow_one, hval])
      refine ⟨G, h4, h5, .inl fun t => ?_⟩
      have h7 := h6 ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [exp_fract] at h7
      refine h7.trans (Eq.trans ?_ (hper.int_mul (-⌊t⌋) (p.1 + 2 * π * t)))
      refine congrArg (fun s => j.toFun (s, p.2)) (?_ : p.1 + 2 * π * Int.fract t = _)
      rw [← Int.self_sub_floor]
      push_cast
      ring
  · set σ := PathConnectedSpace.somePath (γ 1) y
    obtain ⟨B, hB⟩ := hsurj
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath (σ.map i.continuous)).symm A)
    exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath σ B, by
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hB, MulEquiv.apply_symm_apply]⟩

/-- **The loops of the surface fill the complement**, and the framing circle is joined to a
parallel along a radius of the disc. -/
theorem IsCoreDisc.exists_isJoined [T2Space X] [ParacompactSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (h : IsCoreDisc j f r q)
    {S : Type} [TopologicalSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (i : C(S, X)) (hiS : IsPathConnected (i ⁻¹' range f)) {γ : C(Circle, S)}
    (hγ : ∀ u, i (γ u) ∈ range f ↔ u = 1) (hγ1 : i (γ 1) = f (.ofCircle 1))
    (hfill : IsFilled j i (curveLoop γ)) {u : C(X, Circle)} {L : X → ℝ} {Λ : PuncturedDisc → ℝ}
    (hL : ContinuousOn L (range f)ᶜ) (hLu : ∀ x ∉ range f, Circle.exp (L x) = u x)
    (hΛ : Continuous Λ) (hΛu : ∀ z, Circle.exp (Λ z) = u (f z))
    (hu : (Circle.degree ((u.comp i).comp γ)).natAbs = 1) :
    (∃ s : Ioc (0 : ℝ) 1, (s : ℝ) < r ∧ IsJoined (i ∘ γ)
      (fun t => j.toFun ((q (.ofRadius s)).1 + 2 * π * t, (q (.ofRadius s)).2))
      fun t => f (.ofRadius (radiusTo s t))) ∧
    ∀ x, Surjective (FundamentalGroup.map i x) := by
  obtain ⟨d, hd⟩ := j.exists_degree u.continuous
  obtain ⟨F, hF⟩ := Circle.exists_lift ((u.comp i).comp γ)
  have hF1 := Circle.lift_add_two_pi F.continuous hF 0
  have hd1 : d.natAbs = 1 := by
    have h1 := (hfill (Multiplicative (ZMod d.natAbs)) _
      (isLocalCocycle_cutJump u.continuous d.natAbs) fun p => by
        obtain ⟨θ, hθ, hθu, hθd⟩ := hd p
        rw [holonomy_cutJump u.continuous _ _ hθ hθu hθd, ofAdd_eq_one, neg_eq_zero,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]).1
    rw [holonomy_cutJump u.continuous _ _ (θ := fun t => F (2 * π * t)) (by fun_prop)
      (fun t => hF _) (d := Circle.degree ((u.comp i).comp γ)) (by
        rw [zero_add] at hF1
        simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero]
        rw [hF1, add_sub_cancel_left]), ofAdd_eq_one, neg_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, hu] at h1
    exact Nat.dvd_one.1 h1
  rcases Int.natAbs_eq_iff.1 hd1 with rfl | rfl
  · let e : C(Circle, Circle) := ⟨fun z => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
    have he : ∀ t, Circle.exp (-t) = e (Circle.exp t) := fun t => by simp [e, Circle.exp_neg]
    refine h.exists_isJoined_of_degree hX i hiS hγ hγ1 hfill (u := e.comp u) hL.neg
      (fun x hx => (he _).trans (congrArg e (hLu x hx))) hΛ.neg
      (fun z => (he _).trans (congrArg e (hΛu z))) ?_ fun p => ?_
    · rw [show ((e.comp u).comp i).comp γ = e.comp ((u.comp i).comp γ) from rfl,
        Circle.degree_comp, Circle.degree_zpow, Int.natAbs_mul, hu]
      rfl
    · obtain ⟨θ, hθ, hθu, hθd⟩ := hd p
      exact ⟨fun t => -θ t, hθ.neg, fun t => (he _).trans (congrArg e (hθu t)), by
        rw [neg_sub_neg, ← neg_sub, hθd]
        simp⟩
  · exact h.exists_isJoined_of_degree hX i hiS hγ hγ1 hfill hL hLu hΛ hΛu hu fun p => by
      obtain ⟨θ, hθ, hθu, hθd⟩ := hd p
      exact ⟨θ, hθ, hθu, hθd.trans (by simp)⟩

end Disc

end FurtherProofs.ContactClass.DualCore

end
