/-
Self-maps of the torus that keep the first coordinate, on the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.Topology.CircleDegree

/-!
# Fibred self-maps of the torus

A self-map `(z, w) ↦ (z, β (z, w))` of the torus acts on the classes of the coordinate circles by
a triangular matrix with diagonal `1`, `n`, where `n` is the degree of `β` on a fibre.

* `FundamentalGroup.mapOfEq_fibred_meridian`: the image of the class of the fibre circle.
* `FundamentalGroup.surjective_mapOfEq_fibred`: the induced homomorphism is onto if `n = ± 1`.
* `FundamentalGroup.exists_map_eq_of_homotopic`: homotopic maps induce one homomorphism up to a
  change of base point.
-/

open Topology unitInterval

namespace FundamentalGroup

/-- Homotopic maps induce the same homomorphism up to a change of base point, the base point of
the first being named. -/
theorem exists_map_eq_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (H : f.Homotopic f') {x : X} {y : Y} (hy : f x = y) :
    ∃ δ : Path y (f' x), ∀ g, map f' x g =
      fundamentalGroupMulEquivOfPath δ (mapOfEq f hy g) := by
  subst hy
  obtain ⟨H⟩ := H
  exact ⟨H.evalAt x, fun g => by rw [mapOfEq_rfl_apply, map_eq_mulEquivOfPath_evalAt H]⟩

variable {M : C(Circle × Circle, Circle × Circle)} {n : ℤ}

/-- The image of the class of the fibre circle is its `n`-th power, `n` being the degree of the
map on that fibre. -/
theorem mapOfEq_fibred_meridian (hM : M (1, 1) = (1, 1)) (hfst : ∀ p, (M p).1 = p.1)
    (hn : Circle.degree ⟨fun w => (M (1, w)).2, by fun_prop⟩ = n)
    (m : Path ((1 : Circle), (1 : Circle)) (1, 1))
    (hm : ∀ t : I, m t = (1, Circle.exp (2 * Real.pi * t))) :
    mapOfEq M hM (fromPath (Path.Homotopic.Quotient.mk m)) =
      fromPath (Path.Homotopic.Quotient.mk m) ^ n := by
  obtain ⟨F, hF⟩ := Circle.exists_lift ⟨fun w => (M (1, w)).2, by fun_prop⟩
  have key : mapOfEq M hM (fromPath (Path.Homotopic.Quotient.mk m)) =
      fromPath (Path.Homotopic.Quotient.mk ((m.map M.continuous).cast hM.symm hM.symm)) := by
    rw [mapOfEq_apply]
    rfl
  apply (torusEquiv (1 : Circle) 1).injective
  have e1 : torusEquiv (1 : Circle) 1 (fromPath (Path.Homotopic.Quotient.mk m)) =
      (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
    refine (torusEquiv_apply_eq_iff m ⟨fun _ => 0, continuous_const⟩
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) (fun t => ?_) 0 1).2 ?_ <;> simp [hm]
  rw [key, map_zpow, e1, ← hn]
  refine ((torusEquiv_apply_eq_iff _ ⟨fun _ => 0, continuous_const⟩
    ⟨fun t => F (2 * Real.pi * t), by fun_prop⟩ (fun t => ?_) (fun t => ?_) 0
      (Circle.degree ⟨fun w => (M (1, w)).2, by fun_prop⟩)).2
      ⟨by simp, ?_⟩).trans (Prod.ext ?_ ?_)
  · show _ = (M (m t)).1
    simp [hfst, hm]
  · show _ = (M (m t)).2
    simp [hm, hF]
  · have h := Circle.lift_add_two_pi F.continuous hF 0
    simpa using h
  · simp
  · simp [← ofAdd_zsmul]

/-- A fibred self-map of degree `± 1` on the fibre induces a surjection. -/
theorem surjective_mapOfEq_fibred (hM : M (1, 1) = (1, 1)) (hfst : ∀ p, (M p).1 = p.1)
    (hn : Circle.degree ⟨fun w => (M (1, w)).2, by fun_prop⟩ = n) (hn1 : n = 1 ∨ n = -1) :
    Function.Surjective (mapOfEq M hM) := by
  let l : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
    ⟨⟨fun t => (Circle.exp (2 * Real.pi * t), 1), by fun_prop⟩, by simp, by simp⟩
  let m : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
    ⟨⟨fun t => (1, Circle.exp (2 * Real.pi * t)), by fun_prop⟩, by simp, by simp⟩
  let lc := fromPath (Path.Homotopic.Quotient.mk l)
  let mc := fromPath (Path.Homotopic.Quotient.mk m)
  have hgen := torus_exists_eq_zpow_mul_zpow (1 : Circle) 1 l m
    (fun t => by simp [l]) (fun t => by simp [m])
  obtain ⟨a, c, hl⟩ := hgen (mapOfEq M hM lc)
  have hm : mapOfEq M hM mc = mc ^ n := mapOfEq_fibred_meridian hM hfst hn m fun _ => rfl
  have e1 : torusEquiv (1 : Circle) 1 lc = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := by
    refine (torusEquiv_apply_eq_iff l ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      ⟨fun _ => 0, continuous_const⟩ (fun t => ?_) (fun t => ?_) 1 0).2 ?_ <;> simp [l]
  have e2 : torusEquiv (1 : Circle) 1 mc = (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
    refine (torusEquiv_apply_eq_iff m ⟨fun _ => 0, continuous_const⟩
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) (fun t => ?_) 0 1).2 ?_ <;> simp [m]
  have ha : a = 1 := by
    have h1 := congrArg (fun x => (torusEquiv (1 : Circle) 1 x).1) hl
    have h2 : map ContinuousMap.fst ((1 : Circle), (1 : Circle)) (mapOfEq M hM lc) =
        map ContinuousMap.fst ((1 : Circle), (1 : Circle)) lc := by
      rw [mapOfEq_apply]
      refine congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => ?_) : ((l.map M.continuous).cast hM.symm hM.symm).map
          (ContinuousMap.fst : C(Circle × Circle, Circle)).continuous = l.map _)
      exact hfst (l t)
    have h3 : (torusEquiv (1 : Circle) 1 (mapOfEq M hM lc)).1 = Multiplicative.ofAdd 1 := by
      rw [torusEquiv_fst, h2, ← torusEquiv_fst, e1]
    rw [h3, map_mul, map_zpow, map_zpow, e1, e2] at h1
    simpa [← ofAdd_zsmul] using h1.symm
  intro α
  obtain ⟨p, q, rfl⟩ := hgen α
  refine ⟨lc ^ p * mc ^ (n * (q - c * p)), ?_⟩
  apply (torusEquiv (1 : Circle) 1).injective
  rw [map_mul, map_zpow, map_zpow, hl, hm, ha]
  simp only [map_mul, map_zpow]
  rw [show torusEquiv (1 : Circle) 1 (fromPath (Path.Homotopic.Quotient.mk l)) = _ from e1,
    show torusEquiv (1 : Circle) 1 (fromPath (Path.Homotopic.Quotient.mk m)) = _ from e2]
  have hnn : n * n = 1 := by rcases hn1 with rfl | rfl <;> norm_num
  refine Prod.ext ?_ ?_
  · simp [← ofAdd_zsmul, ← ofAdd_add]
  · simp [← ofAdd_zsmul, ← ofAdd_add]
    linear_combination (q - c * p) * hnn

end FundamentalGroup
