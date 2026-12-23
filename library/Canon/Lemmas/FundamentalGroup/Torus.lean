/-
The fundamental groups of the torus and of the solid torus; surfaces that are not projective
planes.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Slice
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The fundamental groups of the torus and of the solid torus

The fundamental group of the torus `Circle × Circle` is `ℤ × ℤ`, and the fundamental group of a
product `Circle × D` with `D` simply connected (the solid torus for `D` a closed disc, the
annulus for `D` an interval) is `ℤ`.  The map `Circle × Circle → Circle × D` induced by a map
`Circle → D` (the inclusion of the boundary torus into the solid torus) acts on fundamental
groups as the first projection `ℤ × ℤ → ℤ`: it kills the meridian and keeps the longitude.

## Main definitions and results

* `Metric.simplyConnectedSpace_closedBall`: closed balls of a real normed space are simply
  connected.
* `FundamentalGroup.torusEquiv`: `π₁(Circle × Circle) ≃* ℤ × ℤ`.
* `FundamentalGroup.torusLoop a b p q`: the loop `t ↦ (exp (a + 2πpt), exp (b + 2πqt))`, and
  `FundamentalGroup.torusEquiv_torusLoop`: its class is `(p, q)`.
* `FundamentalGroup.mem_range_map_subtype_torus_iff`: the circle `Circle × {w}` on the torus
  carries exactly the classes `(k, 0)`.
* `FundamentalGroup.circleProdEquiv`: `π₁(Circle × D) ≃* ℤ` for `D` simply connected.
* `FundamentalGroup.circleProdEquiv_map_torusToCircleProd`: the map induced by
  `Circle × Circle → Circle × D` is the first projection.
* `FundamentalGroup.map_torusToCircleProd_meridian`,
  `FundamentalGroup.not_injective_map_torusToCircleProd`: the meridian of the torus becomes
  trivial in `Circle × D`, so the induced map is not injective.

## Surfaces that are not projective planes

A projective plane is the image of the unit sphere of `ℝ³` under a quotient map whose fibres are
the pairs of antipodal points.  Its fundamental group has two elements, so neither a simply
connected space nor a product with the circle is one.

* `Surface.exists_antipodal_quotient_congr`: being such a quotient is invariant under
  homeomorphisms.
* `Surface.not_exists_antipodal_quotient_of_simplyConnectedSpace`,
  `Surface.not_exists_antipodal_quotient_of_homeomorph_closedBall`: a simply connected space, in
  particular a closed disc, is not a projective plane.
* `Surface.not_exists_antipodal_quotient_prod_circle`,
  `Surface.not_exists_antipodal_quotient_of_homeomorph_prod_circle`: a product `X × Circle` with
  `X` nonempty, in particular the torus `Circle × Circle`, is not a projective plane.
-/

open Topology unitInterval

/-- A closed ball of non-negative radius in a real normed space is simply connected. -/
theorem Metric.simplyConnectedSpace_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    SimplyConnectedSpace (Metric.closedBall x r) := by
  have := Metric.contractibleSpace_closedBall (x := x) hr
  infer_instance

namespace FundamentalGroup

/-- The fundamental group of the torus `Circle × Circle` is `ℤ × ℤ`: the two components are the
winding numbers of the two coordinate loops. -/
noncomputable def torusEquiv (z w : Circle) :
    FundamentalGroup (Circle × Circle) (z, w) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (prodMulEquiv z w).trans
    (MulEquiv.prodCongr (Circle.fundamentalGroupEquiv z) (Circle.fundamentalGroupEquiv w))

/-- The first component of `torusEquiv` is the winding number of the first coordinate loop. -/
theorem torusEquiv_fst (z w : Circle) (α : FundamentalGroup (Circle × Circle) (z, w)) :
    (torusEquiv z w α).1 = Circle.fundamentalGroupEquiv z (map ContinuousMap.fst (z, w) α) :=
  rfl

/-- The second component of `torusEquiv` is the winding number of the second coordinate
loop. -/
theorem torusEquiv_snd (z w : Circle) (α : FundamentalGroup (Circle × Circle) (z, w)) :
    (torusEquiv z w α).2 = Circle.fundamentalGroupEquiv w (map ContinuousMap.snd (z, w) α) :=
  rfl

/-- The loop `t ↦ (exp (a + 2πpt), exp (b + 2πqt))`, `t ∈ [0, 1]`, on the torus: it winds `p`
times around the first factor and `q` times around the second. -/
noncomputable def torusLoop (a b : ℝ) (p q : ℤ) :
    Path (Circle.exp a, Circle.exp b) (Circle.exp a, Circle.exp b) :=
  (Circle.loop a p).prod (Circle.loop b q)

/-- The formula for the torus loop. -/
theorem torusLoop_apply (a b : ℝ) (p q : ℤ) (t : I) :
    torusLoop a b p q t =
      (Circle.exp (a + p * t * (2 * Real.pi)), Circle.exp (b + q * t * (2 * Real.pi))) :=
  rfl

/-- The class of the torus loop winding `p` times around the first factor and `q` times around
the second is `(p, q)`. -/
theorem torusEquiv_torusLoop (a b : ℝ) (p q : ℤ) :
    torusEquiv (Circle.exp a) (Circle.exp b)
      (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b p q))) =
      (Multiplicative.ofAdd p, Multiplicative.ofAdd q) := by
  show Prod.map _ _ (prodMulEquiv _ _ _) = _
  rw [torusLoop, prodMulEquiv_mk_prod]
  exact Prod.ext (Circle.fundamentalGroupEquiv_loop a p) (Circle.fundamentalGroupEquiv_loop b q)

/-- The value of `torusEquiv` on the class of a loop `γ` can be read off from lifts `Γ₁`, `Γ₂`
of its two coordinate loops through `Circle.exp`: it is `(k, l)` exactly when
`Γ₁ 1 = Γ₁ 0 + k * 2π` and `Γ₂ 1 = Γ₂ 0 + l * 2π`. -/
theorem torusEquiv_apply_eq_iff {z w : Circle} (γ : Path (z, w) (z, w)) (Γ₁ Γ₂ : C(I, ℝ))
    (h₁ : ∀ t, Circle.exp (Γ₁ t) = (γ t).1) (h₂ : ∀ t, Circle.exp (Γ₂ t) = (γ t).2) (k l : ℤ) :
    torusEquiv z w (fromPath (Path.Homotopic.Quotient.mk γ)) =
      (Multiplicative.ofAdd k, Multiplicative.ofAdd l) ↔
      Γ₁ 1 = Γ₁ 0 + k * (2 * Real.pi) ∧ Γ₂ 1 = Γ₂ 0 + l * (2 * Real.pi) := by
  rw [← Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map continuous_fst) Γ₁ h₁ k,
    ← Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map continuous_snd) Γ₂ h₂ l]
  exact Prod.ext_iff

/-- The circle `Circle × {w}` on the torus carries exactly the classes `(k, 0)`: a class of the
torus comes from this circle if and only if its second winding number vanishes. -/
theorem mem_range_map_subtype_torus_iff (z w : Circle)
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    α ∈ (map ⟨((↑) : {p : Circle × Circle | p.2 = w} → Circle × Circle),
      continuous_subtype_val⟩ ⟨(z, w), rfl⟩).range ↔ (torusEquiv z w α).2 = 1 := by
  rw [range_map_subtype_snd_eq, MonoidHom.mem_ker, torusEquiv_snd]
  exact (map_eq_one_iff (Circle.fundamentalGroupEquiv w)
    (Circle.fundamentalGroupEquiv w).injective).symm

section CircleProd

variable {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]

/-- The fundamental group of a product `Circle × D` with `D` simply connected is `ℤ`, through
the winding number of the first coordinate loop.  For `D` a closed disc this is the solid
torus, for `D` an interval the annulus. -/
noncomputable def circleProdEquiv (z : Circle) (v : D) :
    FundamentalGroup (Circle × D) (z, v) ≃* Multiplicative ℤ :=
  (fstMulEquiv z v).trans (Circle.fundamentalGroupEquiv z)

/-- `circleProdEquiv` is the winding number of the first coordinate loop. -/
theorem circleProdEquiv_apply (z : Circle) (v : D) (α : FundamentalGroup (Circle × D) (z, v)) :
    circleProdEquiv z v α = Circle.fundamentalGroupEquiv z (map ContinuousMap.fst (z, v) α) :=
  rfl

/-- The value of `circleProdEquiv` on the class of a loop `γ` can be read off from a lift `Γ`
of its first coordinate loop through `Circle.exp`: it is `k` exactly when
`Γ 1 = Γ 0 + k * 2π`. -/
theorem circleProdEquiv_apply_eq_iff {z : Circle} {v : D} (γ : Path (z, v) (z, v))
    (Γ : C(I, ℝ)) (hΓ : ∀ t, Circle.exp (Γ t) = (γ t).1) (k : ℤ) :
    circleProdEquiv z v (fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd k ↔
      Γ 1 = Γ 0 + k * (2 * Real.pi) :=
  Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map continuous_fst) Γ hΓ k

/-- The longitude `t ↦ (exp (a + 2πkt), v)` of `Circle × D` has class `k`. -/
theorem circleProdEquiv_map_sliceLeft_loop (a : ℝ) (v : D) (k : ℤ) :
    circleProdEquiv (Circle.exp a) v (map (sliceLeft v) (Circle.exp a)
      (fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k)))) = Multiplicative.ofAdd k := by
  have h : map (sliceLeft v) (Circle.exp a)
      (fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k))) =
      (fstMulEquiv (Circle.exp a) v).symm
        (fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k))) := rfl
  show Circle.fundamentalGroupEquiv _ (fstMulEquiv (Circle.exp a) v _) = _
  rw [h, MulEquiv.apply_symm_apply, Circle.fundamentalGroupEquiv_loop]

/-- The map `(z, w) ↦ (z, g w)` from the torus to `Circle × D` induced by a map
`g : Circle → D`.  For `g` the inclusion of the unit circle into the closed unit disc this is
the inclusion of the boundary torus into the solid torus. -/
noncomputable def torusToCircleProd (g : C(Circle, D)) : C(Circle × Circle, Circle × D) :=
  ⟨fun p => (p.1, g p.2), by fun_prop⟩

/-- The map induced on fundamental groups by `(z, w) ↦ (z, g w)` from the torus to `Circle × D`
is the first projection `ℤ × ℤ → ℤ`. -/
theorem circleProdEquiv_map_torusToCircleProd (g : C(Circle, D)) (z w : Circle)
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    circleProdEquiv z (g w) (map (torusToCircleProd g) (z, w) α) = (torusEquiv z w α).1 := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α)
  rfl

/-- The meridian `t ↦ (exp a, exp (b + 2πqt))` of the torus becomes trivial in `Circle × D`. -/
theorem map_torusToCircleProd_meridian (g : C(Circle, D)) (a b : ℝ) (q : ℤ) :
    map (torusToCircleProd g) (Circle.exp a, Circle.exp b)
      (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b 0 q))) = 1 := by
  apply (circleProdEquiv (Circle.exp a) (g (Circle.exp b))).injective
  refine (circleProdEquiv_map_torusToCircleProd g _ _ _).trans ?_
  rw [torusEquiv_torusLoop]
  exact (map_one _).symm

/-- The map induced on fundamental groups by `(z, w) ↦ (z, g w)` from the torus to `Circle × D`,
`D` simply connected, is not injective: the torus is compressible in `Circle × D`. -/
theorem not_injective_map_torusToCircleProd (g : C(Circle, D)) (a b : ℝ) :
    ¬ Function.Injective (map (torusToCircleProd g) (Circle.exp a, Circle.exp b)) := by
  intro h
  have h1 : fromPath (Path.Homotopic.Quotient.mk (torusLoop a b 0 1)) = 1 :=
    h ((map_torusToCircleProd_meridian g a b 1).trans (map_one _).symm)
  have h2 := congrArg (torusEquiv (Circle.exp a) (Circle.exp b)) h1
  rw [torusEquiv_torusLoop, map_one (torusEquiv (Circle.exp a) (Circle.exp b))] at h2
  have h3 : (1 : ℤ) = 0 := congrArg (fun x => Multiplicative.toAdd x.2) h2
  exact absurd h3 (by decide)

/-- The map induced on fundamental groups by `(z, w) ↦ (z, g w)` from the torus to `Circle × D`,
`D` simply connected, is surjective. -/
theorem surjective_map_torusToCircleProd (g : C(Circle, D)) (z w : Circle) :
    Function.Surjective (map (torusToCircleProd g) (z, w)) := by
  intro β
  refine ⟨(torusEquiv z w).symm (circleProdEquiv z (g w) β, 1), ?_⟩
  apply (circleProdEquiv z (g w)).injective
  rw [circleProdEquiv_map_torusToCircleProd, MulEquiv.apply_symm_apply]

end CircleProd

end FundamentalGroup

namespace Surface

/-- Being a quotient of the unit sphere of `ℝ³` by the antipodal map is invariant under
homeomorphisms. -/
theorem exists_antipodal_quotient_congr {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) :
    (∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y,
        IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ↔
      ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z,
        IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  constructor
  · rintro ⟨q, hq, hfib⟩
    exact ⟨e ∘ q, e.isQuotientMap.comp hq, fun v w => by
      rw [Function.comp_apply, Function.comp_apply, e.injective.eq_iff, hfib]⟩
  · rintro ⟨q, hq, hfib⟩
    exact ⟨e.symm ∘ q, e.symm.isQuotientMap.comp hq, fun v w => by
      rw [Function.comp_apply, Function.comp_apply, e.symm.injective.eq_iff, hfib]⟩

/-- A simply connected space is not a projective plane: it is not the image of the unit sphere
of `ℝ³` under a quotient map whose fibres are the pairs of antipodal points. -/
theorem not_exists_antipodal_quotient_of_simplyConnectedSpace {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] :
    ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  rintro ⟨q, hq, hfib⟩
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  refine not_simplyConnectedSpace_of_antipodal hq (fun x y => ?_) inferInstance
  rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg]

/-- The product of a nonempty space with the circle is not a projective plane: it is not the
image of the unit sphere of `ℝ³` under a quotient map whose fibres are the pairs of antipodal
points.  On such a quotient every continuous complex function without zeros has a continuous
logarithm, and the projection to the circle has none. -/
theorem not_exists_antipodal_quotient_prod_circle (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X × Circle,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  rintro ⟨q, hq, hfib⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have hl : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨φ, hφ, hexp⟩ := exists_log_of_antipodal hq
    (fun x y => by rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg])
    (fun F hF h0 => by
      obtain ⟨l, hlc, h⟩ := CircleLog.exists_continuous_log F hF h0
      exact ⟨l, hlc, fun x => (h x).symm⟩)
    (fun p : X × Circle => (p.2 : ℂ)) (by fun_prop) (fun p => p.2.coe_ne_zero)
  refine CircleLog.not_exists_log_sq ⟨fun z => 2 * φ (x₀, z), by fun_prop, fun z => ?_⟩
  change Complex.exp (2 * φ (x₀, z)) = (z : ℂ) ^ 2
  rw [two_mul, Complex.exp_add, ← hexp (x₀, z), sq]

/-- A space homeomorphic to the product of a nonempty space with the circle, such as the torus
`Circle × Circle` or an annulus, is not a projective plane. -/
theorem not_exists_antipodal_quotient_of_homeomorph_prod_circle {S X : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [Nonempty X] (h : Nonempty (S ≃ₜ X × Circle)) :
    ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  obtain ⟨e⟩ := h
  rw [exists_antipodal_quotient_congr e]
  exact not_exists_antipodal_quotient_prod_circle X

/-- A space homeomorphic to the closed unit disc of `ℂ` is not a projective plane. -/
theorem not_exists_antipodal_quotient_of_homeomorph_closedBall {S : Type*} [TopologicalSpace S]
    (h : Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → S,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  obtain ⟨e⟩ := h
  rw [exists_antipodal_quotient_congr e]
  have := Metric.simplyConnectedSpace_closedBall (0 : ℂ) zero_le_one
  exact not_exists_antipodal_quotient_of_simplyConnectedSpace

end Surface
