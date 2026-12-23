/-
The great circle of the three-sphere as a knot, and the homotopy groups of its complement.
-/
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The great circle as a knot and the homotopy groups of some complements in the three-sphere  The three-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex
coordinates `z₁`, `z₂` of `Knot.OpenBook`.

* `Knot.OpenBook.axisMap`: the great circle `z₂ = 0` as a map of the circle, a topological
  embedding with image `Knot.OpenBook.axis`, and `Knot.OpenBook.axisTube`, an embedded solid torus
  whose core is that circle.
* The complement of the great circle is path-connected, its homotopy groups `π_n` are trivial for
  `n ≥ 2`, and its fundamental group is infinite cyclic.
* The complement of the pair of poles `±e₀` is path-connected and has non-trivial `π₂`.
* The complement of the zero set of a continuous function on the sphere that changes sign is not
  path-connected; the homotopy groups of the complement of the great two-sphere `x₀ = 0` are
  trivial in every positive dimension.
* Every non-empty subset of the three-sphere is the set of values of a function on the circle.
-/

open Metric
open scoped Topology

noncomputable section

namespace Knot.OpenBook

/-- The great circle `z₂ = 0` of the three-sphere as a map of the circle: `z ↦ (z, 0)`. -/
def axisMap (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt z 0, pt_mem_sphere (by simp [Circle.norm_coe])⟩

/-- The complex coordinates of a point of the great circle. -/
theorem coe_axisMap (z : Circle) : (axisMap z : EuclideanSpace ℝ (Fin 4)) = pt z 0 := rfl

/-- The map `z ↦ (z, 0)` is continuous. -/
theorem continuous_axisMap : Continuous axisMap :=
  Continuous.subtype_mk (continuous_pt.comp (continuous_subtype_val.prodMk continuous_const)) _

/-- The map `z ↦ (z, 0)` is injective. -/
theorem axisMap_injective : Function.Injective axisMap := fun z z' h => by
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    z₁ (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_axisMap, z₁_pt] at h1
  exact Circle.ext h1

/-- The map `z ↦ (z, 0)` is a topological embedding of the circle in the three-sphere. -/
theorem isEmbedding_axisMap : Topology.IsEmbedding axisMap :=
  (continuous_axisMap.isClosedEmbedding axisMap_injective).isEmbedding

/-- The image of `z ↦ (z, 0)` is the great circle `z₂ = 0`. -/
theorem range_axisMap : Set.range axisMap = axis := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    change z₂ (pt z 0) = 0
    simp
  · intro hx
    have h1 : ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_axis_iff_norm_z₁.1 hx
    have h2 : z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
    refine ⟨⟨z₁ (x : EuclideanSpace ℝ (Fin 4)), mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext ?_⟩
    change pt (z₁ (x : EuclideanSpace ℝ (Fin 4))) 0 = x
    rw [← h2, pt_z₁_z₂]

/-- Half of a point of the closed unit disc lies in the open unit disc. -/
theorem norm_half_lt (w : closedBall (0 : ℂ) 1) : ‖(w : ℂ) / 2‖ < 1 := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rw [norm_div, Complex.norm_ofNat]
  linarith

/-- The solid torus around the great circle `z₂ = 0` formed by the points with `|z₂| ≤ 1/2`,
parametrised by the circle and the closed unit disc: `(z, w) ↦ (√(1 - |w/2|²) z, w/2)`. -/
def axisTube (p : Circle × closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt (rad ((p.2 : ℂ) / 2) • (p.1 : ℂ)) ((p.2 : ℂ) / 2), pt_mem_sphere (by
    rw [norm_rad_smul, rad_sq (norm_half_lt p.2).le]; ring)⟩

/-- The complex coordinates of a point of the solid torus. -/
theorem coe_axisTube (p : Circle × closedBall (0 : ℂ) 1) :
    (axisTube p : EuclideanSpace ℝ (Fin 4)) =
      pt (rad ((p.2 : ℂ) / 2) • (p.1 : ℂ)) ((p.2 : ℂ) / 2) := rfl

/-- The core of the solid torus is the great circle. -/
theorem axisTube_zero (z : Circle) :
    axisTube (z, ⟨0, mem_closedBall_self zero_le_one⟩) = axisMap z := by
  apply Subtype.ext
  rw [coe_axisTube, coe_axisMap]
  simp [rad]

/-- The parametrisation of the solid torus is continuous. -/
theorem continuous_axisTube : Continuous axisTube := by
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · exact (continuous_rad.comp (by fun_prop)).smul (continuous_subtype_val.comp continuous_fst)
  · fun_prop

/-- The parametrisation of the solid torus is injective. -/
theorem axisTube_injective : Function.Injective axisTube := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    z₁ (x : EuclideanSpace ℝ (Fin 4))) h
  have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    z₂ (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_axisTube, z₁_pt, z₂_pt] at h1 h2
  have hw : (w : ℂ) = w' := by
    have := congrArg (fun c : ℂ => c * 2) h2
    simpa using this
  rw [hw] at h1
  have hz : (z : ℂ) = z' := smul_right_injective ℂ (rad_pos (norm_half_lt w')).ne' h1
  exact Prod.ext (Circle.ext hz) (Subtype.ext hw)

/-- The solid torus around the great circle is embedded in the three-sphere. -/
theorem isEmbedding_axisTube : Topology.IsEmbedding axisTube :=
  (continuous_axisTube.isClosedEmbedding axisTube_injective).isEmbedding

/-- The complement of the great circle `z₂ = 0` in the three-sphere is path-connected. -/
theorem pathConnectedSpace_compl_axis :
    PathConnectedSpace ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have h1 : PathConnectedSpace (ball (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, mem_ball_self zero_lt_one⟩)
  exact homeomorph.symm.surjective.pathConnectedSpace homeomorph.symm.continuous

/-- The homotopy groups of the circle are trivial in dimensions at least two: the real line
covers the circle. -/
theorem subsingleton_homotopyGroup_circle (z : Circle) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (π_ n Circle z) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact Circle.isCoveringMap_exp.subsingleton_homotopyGroup_base t
    (HomotopyGroup.subsingleton_of_module t)

/-- The homotopy groups of the open unit disc are trivial. -/
theorem subsingleton_homotopyGroup_ball (w : ball (0 : ℂ) 1) (n : ℕ) :
    Subsingleton (π_ n (ball (0 : ℂ) 1) w) := by
  have h := HomotopyGroup.subsingleton_of_homeomorph (N := Fin n)
    (Homeomorph.unitBall (E := ℂ)) (x := Homeomorph.unitBall.symm w)
    (HomotopyGroup.subsingleton_of_module _)
  rwa [Homeomorph.apply_symm_apply] at h

/-- The homotopy groups `π_n`, `n ≥ 2`, of the complement of the great circle `z₂ = 0` in the
three-sphere are trivial: the complement is the product of the circle and an open disc. -/
theorem subsingleton_homotopyGroup_compl_axis
    (x : ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (π_ n ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x) := by
  have h := HomotopyGroup.subsingleton_of_homeomorph (N := Fin n) homeomorph.symm
    (x := homeomorph x)
    (HomotopyGroup.subsingleton_prod (subsingleton_homotopyGroup_circle _ hn)
      (subsingleton_homotopyGroup_ball _ n))
  rwa [Homeomorph.symm_apply_apply] at h

/-- The great circle `z₂ = 0` is the great circle of `Sphere3`. -/
theorem axis_eq_greatCircle : axis = Sphere3.greatCircle :=
  Set.ext fun _ => mem_axis_iff

/-- The fundamental group of the complement of the great circle `z₂ = 0` in the three-sphere is
infinite cyclic, at every base point. -/
theorem nonempty_fundamentalGroup_compl_axis_mulEquiv
    (x : ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Nonempty (FundamentalGroup ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x ≃*
      Multiplicative ℤ) := by
  have key : ∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), S = Sphere3.greatCircle →
      ∀ y : ↥(Sᶜ), Nonempty (FundamentalGroup ↥(Sᶜ) y ≃* Multiplicative ℤ) := by
    rintro _ rfl y
    exact ⟨Sphere3.fundamentalGroupGreatCircleCompl y⟩
  exact key _ axis_eq_greatCircle x

/-- The group `π₁` of the complement of the great circle `z₂ = 0` in the three-sphere is not
trivial. -/
theorem not_subsingleton_pi_one_compl_axis
    (x : ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ¬ Subsingleton (π_ 1 ↥(axisᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x) := by
  intro h
  obtain ⟨e⟩ := nonempty_fundamentalGroup_compl_axis_mulEquiv x
  have h1 : Subsingleton (Multiplicative ℤ) :=
    (HomotopyGroup.pi1EquivFundamentalGroup.trans e.toEquiv).symm.subsingleton
  have h2 := @Subsingleton.elim _ h1 (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (0 : ℤ))
  exact one_ne_zero (Multiplicative.ofAdd.injective h2)

end Knot.OpenBook

namespace Sphere3

open SphereCollapse Cardinal

/-- The pair of poles `±e₀` of the three-sphere: the points whose last three coordinates
vanish. -/
def polePair : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
    (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

/-- The last three coordinates of a vector of `ℝ⁴`. -/
def tail (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => y i.succ

/-- The map taking the last three coordinates is continuous. -/
theorem continuous_tail : Continuous tail :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.succ)

/-- The last three coordinates of the vector with first coordinate `a` and remaining
coordinates `v`. -/
theorem tail_vec (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : tail (vec a v.ofLp) = v := rfl

/-- A point of the three-sphere is a pole `±e₀` exactly when its last three coordinates
vanish. -/
theorem mem_polePair_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ polePair ↔ tail (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    ext i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h,
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h⟩

/-- The norm of the vector `(0, v)` of `ℝ⁴` is the norm of `v`. -/
theorem norm_vec_zero (v : EuclideanSpace ℝ (Fin 3)) : ‖vec 0 v.ofLp‖ = ‖v‖ := by
  have h : ‖vec 0 v.ofLp‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec, EuclideanSpace.real_norm_sq_eq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The equatorial two-sphere `x₀ = 0` of the three-sphere, as a map of the standard two-sphere
into the complement of the poles `±e₀`. -/
def polePairInclusion : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ↥(polePairᶜ)) where
  toFun u := ⟨⟨vec 0 (u : EuclideanSpace ℝ (Fin 3)).ofLp, by
      rw [mem_sphere_zero_iff_norm, norm_vec_zero, mem_sphere_zero_iff_norm.1 u.2]⟩, by
    change ¬ _ ∈ polePair
    rw [mem_polePair_iff]
    change ¬ tail (vec 0 (u : EuclideanSpace ℝ (Fin 3)).ofLp) = 0
    rw [tail_vec]
    exact ne_zero_of_mem_unit_sphere u⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_vec continuous_const
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- The radial retraction of the complement of the poles `±e₀` onto the equatorial two-sphere:
the direction of the last three coordinates. -/
def polePairRetraction : C(↥(polePairᶜ), sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨‖tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)), by
    have h : tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
      fun h => x.2 (mem_polePair_iff.2 h)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩
  continuous_toFun := by
    have h1 : Continuous fun x : ↥(polePairᶜ) =>
        tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
      continuous_tail.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine Continuous.subtype_mk ((h1.norm.inv₀ fun x => ?_).smul h1) _
    exact norm_ne_zero_iff.2 fun h => x.2 (mem_polePair_iff.2 h)

/-- The radial retraction is a left inverse of the inclusion of the equatorial two-sphere. -/
theorem polePairRetraction_inclusion (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    polePairRetraction (polePairInclusion u) = u := by
  apply Subtype.ext
  change ‖tail (vec 0 (u : EuclideanSpace ℝ (Fin 3)).ofLp)‖⁻¹ •
    tail (vec 0 (u : EuclideanSpace ℝ (Fin 3)).ofLp) = u
  rw [tail_vec, mem_sphere_zero_iff_norm.1 u.2, inv_one, one_smul]

/-- The second homotopy group of the complement of the poles `±e₀` in the three-sphere is not
trivial, at a point of the equatorial two-sphere: that two-sphere is a retract of the complement
and is not contractible. -/
theorem not_subsingleton_pi_two_compl_polePair :
    ¬ Subsingleton (π_ 2 ↥(polePairᶜ) (polePairInclusion (northPole 2))) :=
  EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic (k := 2) two_pos
    polePairInclusion
    (Brouwer.not_nullhomotopic_of_leftInverse polePairInclusion polePairRetraction
      polePairRetraction_inclusion)

/-- The complement of the poles `±e₀` in the three-sphere is path-connected: it is the image of
`ℝ × (ℝ³ ∖ {0})` under `(a, w) ↦ (a, w) / |(a, w)|`. -/
theorem pathConnectedSpace_compl_polePair : PathConnectedSpace ↥(polePairᶜ) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h0 : PathConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank hrank 0)
  have hne : ∀ p : ℝ × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
      vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp ≠ 0 := fun p h =>
    p.2.2 ((tail_vec _ _).symm.trans (congrArg tail h))
  let q : ℝ × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) → ↥(polePairᶜ) := fun p =>
    ⟨⟨‖vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp‖⁻¹ •
        vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))]⟩, by
      change ¬ _ ∈ polePair
      rw [mem_polePair_iff]
      change ¬ tail (‖vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp‖⁻¹ •
        vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp) = 0
      intro h
      have h2 : ‖vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp‖⁻¹ •
          (p.2 : EuclideanSpace ℝ (Fin 3)) = 0 := h
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hne p (norm_eq_zero.1 (inv_eq_zero.1 h3))
      · exact p.2.2 h3⟩
  have hq : Continuous q := by
    have h1 : Continuous fun p : ℝ × ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
        vec p.1 (p.2 : EuclideanSpace ℝ (Fin 3)).ofLp :=
      continuous_vec continuous_fst
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((h1.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul h1) _) _
  have hs : Function.Surjective q := by
    intro x
    have hx : tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
      fun h => x.2 (mem_polePair_iff.2 h)
    refine ⟨(((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0,
      ⟨tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)), hx⟩),
      Subtype.ext (Subtype.ext ?_)⟩
    have h1 : vec (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0)
        (tail ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))).ofLp =
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) :=
      vec_eta _
    change ‖vec _ _‖⁻¹ • vec _ _ = _
    rw [h1, mem_sphere_zero_iff_norm.1 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2, inv_one,
      one_smul]
  exact hs.pathConnectedSpace hq

/-- The complement of the zero set of a continuous real function that takes a negative and a
positive value is not path-connected. -/
theorem not_pathConnectedSpace_compl_of_sign_change {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : Continuous g) {a b : X} (ha : g a < 0) (hb : 0 < g b) {K : Set X}
    (hK : K = g ⁻¹' {0}) : ¬ PathConnectedSpace ↥(Kᶜ) := by
  subst hK
  intro h
  obtain ⟨z, hz⟩ := intermediate_value_univ (f := fun y : ↥((g ⁻¹' {0})ᶜ) => g y)
    ⟨a, ha.ne⟩ ⟨b, hb.ne'⟩ (hg.comp continuous_subtype_val)
    (show (0 : ℝ) ∈ Set.Icc (g a) (g b) from ⟨ha.le, hb.le⟩)
  exact z.2 hz

/-- The three-sphere has at most as many points as the circle. -/
theorem mk_sphere_le_mk_circle :
    Cardinal.mk (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≤ Cardinal.mk Circle := by
  have h4 : Cardinal.mk (Fin 4 → ℝ) = 𝔠 := by
    rw [← power_def, mk_real, mk_fin, power_natCast,
      power_nat_eq aleph0_le_continuum (by norm_num)]
  have hS : Cardinal.mk Circle = 𝔠 := by
    rw [mk_congr Circle.argEquiv, mk_Ioc_real (neg_lt_self Real.pi_pos)]
  rw [hS, ← h4, ← mk_congr (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv.toEquiv]
  exact mk_le_of_injective Subtype.val_injective

/-- Every non-empty set of points of the three-sphere is the set of values of some function on
the circle, which need not be continuous. -/
theorem exists_circle_map_range_eq (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hS : S.Nonempty) : ∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Set.range f = S := by
  obtain ⟨g⟩ := (le_def S Circle).1
    ((mk_le_of_injective Subtype.val_injective).trans mk_sphere_le_mk_circle)
  have : Nonempty S := hS.to_subtype
  refine ⟨fun z => ((Function.invFun (g : S → Circle) z : S) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Set.eq_of_subset_of_subset ?_ fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (Function.invFun (g : S → Circle) z).2
  · obtain ⟨z, hz⟩ := Function.invFun_surjective g.injective ⟨x, hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩

end Sphere3

