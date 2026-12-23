/-
Peripheral systems seen in the complement of some of the components.
-/
import Canon.Knot.MilnorMu
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.TorusHom
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Peripheral systems in the complement of a sublink

A peripheral system of a link gives one of each sublink, by the inclusion of the complements.
Where a component is filled in, its meridian dies and its longitude becomes freely homotopic to
the component itself.

## Main results

* `Knot.IsPeripheralSystem.sublink`: the system of a sublink.
* `Knot.IsPeripheralSystem.map_mer_eq_one`: the meridian dies.
* `Knot.IsPeripheralSystem.representsLoop_map_lon`: the longitude becomes the component.
-/

open Metric Set Topology FundamentalGroup
open scoped unitInterval

noncomputable section

namespace Knot

/-- A periodic map takes at the argument of `exp t` its value at `t`. -/
theorem apply_arg_exp_eq {X : Type*} {c : ℝ → X} (hp : Function.Periodic c (2 * Real.pi))
    (t : ℝ) : c (Complex.arg (Circle.exp t)) = c t := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [hn]
  exact hp.int_mul n t

/-- A continuous periodic family of closed curves descends to the circle. -/
theorem continuous_apply_arg {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {G : S × ℝ → X} (hG : Continuous G)
    (hp : ∀ s, Function.Periodic (fun t => G (s, t)) (2 * Real.pi)) :
    Continuous fun q : S × Circle => G (q.1, Complex.arg q.2) := by
  have hq : IsQuotientMap (Prod.map id Circle.exp : S × ℝ → S × Circle) :=
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (Function.surjective_id.prodMap fun z => ⟨_, Circle.exp_arg z⟩)
  rw [hq.continuous_iff]
  exact hG.congr fun q => (apply_arg_exp_eq (hp q.1) q.2).symm

/-- A continuous closed curve of period `2π`, as a map of the circle. -/
def circleCurve {X : Type*} [TopologicalSpace X] (c : ℝ → X) (hc : Continuous c)
    (hp : Function.Periodic c (2 * Real.pi)) : C(Circle, X) :=
  ⟨fun z => c (Complex.arg z),
    (continuous_apply_arg (S := PUnit.{1}) (G := fun p => c p.2) (hc.comp continuous_snd)
      fun _ => hp).comp (continuous_const.prodMk continuous_id : Continuous fun z : Circle =>
        ((PUnit.unit : PUnit.{1}), z))⟩

/-- Closed curves joined by a homotopy of closed curves give homotopic maps of the circle. -/
theorem circleCurve_homotopic {X : Type*} [TopologicalSpace X] {c c' : ℝ → X}
    {hc : Continuous c} {hp : Function.Periodic c (2 * Real.pi)}
    {hc' : Continuous c'} {hp' : Function.Periodic c' (2 * Real.pi)} (G : ℝ × ℝ → X)
    (hG : Continuous G) (hGp : ∀ t s, G (t + 2 * Real.pi, s) = G (t, s))
    (h0 : ∀ t, G (t, 0) = c t) (h1 : ∀ t, G (t, 1) = c' t) :
    (circleCurve c hc hp).Homotopic (circleCurve c' hc' hp') := by
  refine ⟨⟨⟨fun q => G (Complex.arg q.2, q.1),
    continuous_apply_arg (S := I) (G := fun p => G (p.2, p.1)) (hG.comp (by fun_prop))
      fun s t => hGp t s⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact h0 _
  · exact h1 _

namespace IsPeripheralSystem

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {x : ↥(⋃ j, range (L j))ᶜ} {mer lon : Fin m → FundamentalGroup ↥(⋃ j, range (L j))ᶜ x}

/-- The system of a sublink. -/
theorem sublink (h : IsPeripheralSystem L mer lon) {m' : ℕ}
    {S : Fin m' → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {e : Fin m' → Fin m}
    (he : Function.Injective e) (hS : ∀ j, S j = L (e j))
    (i : C(↥(⋃ j, range (L j))ᶜ, ↥(⋃ j, range (S j))ᶜ)) (hi : ∀ y, (i y).1 = y.1) :
    IsPeripheralSystem S (fun j => FundamentalGroup.map i x (mer (e j)))
      (fun j => FundamentalGroup.map i x (lon (e j))) := by
  intro j
  obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar, hmer, hlon⟩ := h (e j)
  have hν' : IsPositiveTube (range (S j)) ν := by rw [hS]; exact hν
  have hd' : ∀ k, k ≠ j → Disjoint (range ν) (range (S k)) := fun k hk => by
    rw [hS]
    exact hd _ (he.ne hk)
  have hT : hν'.isTube.linkTorus hd' = i.comp (hν.isTube.linkTorus hd) :=
    ContinuousMap.ext fun p => Subtype.ext (hi (hν.isTube.linkTorus hd p)).symm
  let γ' : Path (hν'.isTube.linkTorus hd' (1, 1)) (i x) :=
    (γ.map i.continuous).cast (DFunLike.congr_fun hT _) rfl
  have hval : ∀ g, fundamentalGroupMulEquivOfPath γ'
      (FundamentalGroup.map (hν'.isTube.linkTorus hd') (1, 1) g) =
      FundamentalGroup.map i x (fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (hν.isTube.linkTorus hd) (1, 1) g)) := by
    intro g
    rw [map_fundamentalGroupMulEquivOfPath, ← FundamentalGroup.map_comp_apply]
    have key : ∀ (T : C(Circle × Circle, ↥(⋃ j, range (S j))ᶜ))
        (hTT : T = i.comp (hν.isTube.linkTorus hd)),
        fundamentalGroupMulEquivOfPath ((γ.map i.continuous).cast (DFunLike.congr_fun hTT _) rfl)
            (FundamentalGroup.map T (1, 1) g) =
          fundamentalGroupMulEquivOfPath (γ.map i.continuous)
            (FundamentalGroup.map (i.comp (hν.isTube.linkTorus hd)) (1, 1) g) := by
      rintro T rfl
      rfl
    exact key _ hT
  refine ⟨ν, hν', hd', θ, γ', hθ, fun t => ?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact hcore t
  · have key : ∀ (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTube K ν),
        K = range (L (e j)) → Abelianization.of (hK.parallel (1, 1)) = 1 := by
      rintro K hK rfl
      exact hpar
    exact key _ hν'.isTube (by rw [hS])
  · rw [hval, hmer]
  · rw [hval, hlon]

variable {Y : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Where a component is filled in, its meridian dies. -/
theorem map_mer_eq_one (h : IsPeripheralSystem L mer lon) (i : C(↥(⋃ j, range (L j))ᶜ, ↥Y))
    (hi : ∀ y, (i y).1 = y.1) (k : Fin m)
    (hY : ∀ y, (∀ j, j ≠ k → y ∉ range (L j)) → y ∈ Y) :
    FundamentalGroup.map i x (mer k) = 1 := by
  obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar, hmer, -⟩ := h k
  have hin : ∀ p, ν p ∈ Y := fun p =>
    hY _ fun j hj hy => Set.disjoint_left.1 (hd j hj) ⟨p, rfl⟩ hy
  let T := i.comp (hν.isTube.linkTorus hd)
  let c : C(Circle, Circle × Circle) := ⟨fun w => (1, w), by fun_prop⟩
  have h1 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1)))) c :=
    representsLoop_fromPath _ c fun t => by simp [c, torusMeridianLoop]
  have h2 : RepresentsLoop (FundamentalGroup.map i x (mer k)) (T.comp c) := by
    rw [← hmer, map_fundamentalGroupMulEquivOfPath, representsLoop_mulEquivOfPath_iff,
      ← FundamentalGroup.map_comp_apply]
    exact h1.map T
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have h3 : (T.comp c).Homotopic (ContinuousMap.const Circle ⟨ν (1, z₀), hin _⟩) := by
    refine ⟨⟨⟨fun q => ⟨ν (1, ⟨(1 - (q.1 : ℝ)) • (q.2 : ℂ), mem_closedBall_zero_iff.2 ?_⟩),
      hin _⟩, ?_⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩
    · exact (hν.isTube.1.continuous.comp (by fun_prop)).subtype_mk _
    · refine Eq.trans ?_ (hi (hν.isTube.linkTorus hd (c z))).symm
      exact congrArg ν (Prod.ext rfl (Subtype.ext (by simp [c, torusInclusion])))
    · exact congrArg ν (Prod.ext rfl (Subtype.ext (by simp [z₀])))
  exact ((representsLoop_const_iff _).1 (h2.of_homotopic h3)).2

/-- Where a component is filled in, its longitude becomes the component. -/
theorem representsLoop_map_lon (h : IsPeripheralSystem L mer lon)
    (i : C(↥(⋃ j, range (L j))ᶜ, ↥Y)) (hi : ∀ y, (i y).1 = y.1) (k : Fin m)
    (hY : ∀ y, (∀ j, j ≠ k → y ∉ range (L j)) → y ∈ Y) (c : ℝ → ↥Y) (hc : Continuous c)
    (hp : Function.Periodic c (2 * Real.pi)) (hck : ∀ t, (c t).1 = L k t) :
    RepresentsLoop (FundamentalGroup.map i x (lon k)) (circleCurve c hc hp) := by
  obtain ⟨ν, hν, hd, θ, γ, hθ, hcore, hpar, -, hlon⟩ := h k
  have hin : ∀ p, ν p ∈ Y := fun p =>
    hY _ fun j hj hy => Set.disjoint_left.1 (hd j hj) ⟨p, rfl⟩ hy
  let T := i.comp (hν.isTube.linkTorus hd)
  let a : C(Circle, Circle × Circle) := ⟨fun z => (z, 1), by fun_prop⟩
  have h1 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1)))) a :=
    representsLoop_fromPath _ a fun t => by simp [a, torusParallelLoop]
  have h2 : RepresentsLoop (FundamentalGroup.map i x (lon k)) (T.comp a) := by
    rw [← hlon, map_fundamentalGroupMulEquivOfPath, representsLoop_mulEquivOfPath_iff,
      ← FundamentalGroup.map_comp_apply]
    exact h1.map T
  let C₀ : C(Circle, ↥Y) :=
    ⟨fun z => ⟨ν (z, ⟨0, mem_closedBall_self zero_le_one⟩), hin _⟩,
      (hν.isTube.1.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h3 : (T.comp a).Homotopic C₀ := by
    refine ⟨⟨⟨fun q => ⟨ν (q.2, ⟨((1 - (q.1 : ℝ) : ℝ) : ℂ), mem_closedBall_zero_iff.2 ?_⟩),
      hin _⟩, ?_⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩
    · exact (hν.isTube.1.continuous.comp (by fun_prop)).subtype_mk _
    · refine Eq.trans ?_ (hi (hν.isTube.linkTorus hd (a z))).symm
      exact congrArg ν (Prod.ext rfl (Subtype.ext (by simp [a, torusInclusion])))
    · exact congrArg ν (Prod.ext rfl (Subtype.ext (by simp)))
  have hθc : Continuous θ := θ.continuous
  let G : ℝ × ℝ → ↥Y := fun p => C₀ (Circle.exp ((1 - p.2) * p.1 + p.2 * θ p.1))
  have h4 : (circleCurve (fun t => C₀ (Circle.exp t)) (by fun_prop)
      fun t => by simp [Circle.exp_add]).Homotopic (circleCurve c hc hp) := by
    refine circleCurve_homotopic G (C₀.continuous.comp (by fun_prop)) (fun t s => ?_)
      (fun t => by simp [G]) fun t => Subtype.ext ?_
    · simp only [G]
      rw [hθ, show (1 - s) * (t + 2 * Real.pi) + s * (θ t + 2 * Real.pi) =
        (1 - s) * t + s * θ t + 2 * Real.pi by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · rw [hck]
      simp [G, C₀, hcore]
  have h5 : C₀ = circleCurve (fun t => C₀ (Circle.exp t)) (by fun_prop)
      fun t => by simp [Circle.exp_add] :=
    ContinuousMap.ext fun z => by
      change C₀ z = C₀ (Circle.exp (Complex.arg z))
      rw [Circle.exp_arg]
  exact (h2.of_homotopic h3).of_homotopic (h5 ▸ h4)

end IsPeripheralSystem

end Knot
