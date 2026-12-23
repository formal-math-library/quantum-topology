/-
Degrees of maps to the circle along closed curves.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Degrees along closed curves

A map to the circle has exactly one degree along each closed curve, and the degree of a product is
the sum of the degrees.

## Main results

* `FurtherProofs.PropertyP.exists_int_eq_add`: angles differ by whole numbers.
* `FurtherProofs.PropertyP.HasDegree.unique`
* `FurtherProofs.PropertyP.exists_hasDegree`
-/

noncomputable section

open Set Function Topology Complex

namespace FurtherProofs.PropertyP

variable {X : Type*}

/-- Two angles of one map on a connected space differ by a whole number. -/
theorem exists_int_eq_add [TopologicalSpace X] [PreconnectedSpace X] {α β : X → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ x, exp (2 * Real.pi * α x * I) = exp (2 * Real.pi * β x * I)) :
    ∃ k : ℤ, ∀ x, α x = β x + k := by
  have h1 : ∀ x, ∃ k : ℤ, α x - β x = k := fun x => CircleLattice.turn_eq_turn_iff.1 (h x)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨k, hk⟩ := h1 x₀
  refine ⟨k, fun x => ?_⟩
  have h2 := (isPreconnected_univ (α := X)).constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range (hα.sub hβ).continuousOn
    (fun y _ => (h1 y).imp fun m hm => hm.symm) (mem_univ x) (mem_univ x₀)
  simp only [Pi.sub_apply] at h2
  linarith

variable {f g : X → ℂ} {c : ℝ → X} {m n : ℤ}

/-- A map has at most one degree along a curve. -/
theorem HasDegree.unique (hm : HasDegree f c m) (hn : HasDegree f c n) : m = n := by
  obtain ⟨α, hα, hα1, hαf⟩ := hm
  obtain ⟨β, hβ, hβ1, hβf⟩ := hn
  obtain ⟨k, hk⟩ := exists_int_eq_add hα hβ fun t => (hαf t).symm.trans (hβf t)
  have h := hk (0 + 1)
  rw [hα1, hβ1, hk 0] at h
  exact_mod_cast (by linarith : (m : ℝ) = n)

/-- The degree of a product. -/
theorem HasDegree.mul (hf : HasDegree f c m) (hg : HasDegree g c n) :
    HasDegree (fun x => f x * g x) c (m + n) := by
  obtain ⟨α, hα, hα1, hαf⟩ := hf
  obtain ⟨β, hβ, hβ1, hβg⟩ := hg
  refine ⟨fun t => α t + β t, hα.add hβ, fun t => ?_, fun t => ?_⟩
  · simp only [hα1, hβ1]
    push_cast
    ring
  · simp only [hαf, hβg, ← exp_add]
    push_cast
    ring_nf

/-- A map to the circle has a degree along every closed curve. -/
theorem exists_hasDegree (hf : Continuous fun t => f (c t)) (h1 : ∀ t, ‖f (c t)‖ = 1)
    (hc : Periodic c 1) : ∃ n, HasDegree f c n := by
  let F : C(ℝ, Circle) := ⟨fun t => ⟨f (c t), mem_sphere_zero_iff_norm.2 (h1 t)⟩, hf.subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 a ha
  have hLf : ∀ t, f (c t) = exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * L t : ℝ) * I) := fun t => by
    have h : ((Circle.exp (L t) : Circle) : ℂ) = f (c t) :=
      congrArg ((↑) : Circle → ℂ) (congrFun hL t)
    rw [← h, Circle.coe_exp]
    push_cast
    field_simp
  have hLc : Continuous fun t => (2 * Real.pi)⁻¹ * L t := by fun_prop
  obtain ⟨k, hk⟩ := exists_int_eq_add (α := fun t => (2 * Real.pi)⁻¹ * L (t + 1)) (by fun_prop) hLc
    fun t => by rw [← hLf, ← hLf, hc]
  exact ⟨k, _, hLc, hk, hLf⟩

/-- The degree along a curve run through with another parameter. -/
theorem HasDegree.comp (h : HasDegree f c m) {u : ℝ → ℝ} (hu : Continuous u) {k : ℤ}
    (hk : ∀ t, u (t + 1) = u t + k) : HasDegree f (fun t => c (u t)) (m * k) := by
  obtain ⟨θ, hθ, hθ1, hf⟩ := h
  have hp : Periodic (fun t => θ t - m * t) 1 := fun t => by
    simp only [hθ1]
    ring
  refine ⟨fun t => θ (u t), hθ.comp hu, fun t => ?_, fun t => hf (u t)⟩
  have h1 := hp.int_mul k (u t)
  simp only [mul_one] at h1
  simp only [hk]
  push_cast
  linarith

variable [TopologicalSpace X] [T2Space X] {c' : ℝ → X}

/-- A closed curve in a simple closed curve is the latter with another parameter. -/
theorem exists_parameter (hc : Continuous c) (hp : Periodic c 1)
    (hi : InjOn c (Ico 0 1)) (hc' : Continuous c') (hp' : Periodic c' 1)
    (h : range c' ⊆ range c) :
    ∃ (u : ℝ → ℝ) (k : ℤ), Continuous u ∧ (∀ t, u (t + 1) = u t + k) ∧ ∀ t, c (u t) = c' t := by
  let C : AddCircle (1 : ℝ) → X := hp.lift
  have hC : Continuous C :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hc
  have hint : ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) = t ↔ ∃ k : ℤ, s = t + k := fun s t => by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact exists_congr fun k => by
      rw [zsmul_one, eq_sub_iff_add_eq, add_comm, eq_comm]
  have hfr : ∀ s, c (Int.fract s) = c s := fun s => by
    have := hp.sub_int_mul_eq ⌊s⌋ (x := s)
    rwa [mul_one] at this
  have hCi : Injective C := fun x y hxy => by
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    have h1 : c s = c t := hxy
    rw [← hfr s, ← hfr t] at h1
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h1)
    exact (hint s t).2 ⟨k, by linarith⟩
  have hCe : IsEmbedding C := (hC.isClosedEmbedding hCi).isEmbedding
  choose v hv using fun t => h (mem_range_self t)
  have hφ : Continuous fun t => (v t : AddCircle (1 : ℝ)) := by
    rw [hCe.continuous_iff]
    exact hc'.congr fun t => (hv t).symm
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨_, hφ⟩ 0 (v 0) rfl
  have hcu : ∀ t, c (u t) = c' t := fun t =>
    (congrArg C (congrFun hu t)).trans (hv t)
  obtain ⟨k, hk⟩ := exists_int_eq_add (α := fun t => u (t + 1)) (by fun_prop) u.continuous
    fun t => CircleLattice.turn_eq_turn_iff.2 (by
      obtain ⟨k, hk⟩ := (hint _ _).1 (hCi (show c (u (t + 1)) = c (u t) by rw [hcu, hcu, hp']))
      exact ⟨k, by linarith⟩)
  exact ⟨u, k, u.continuous, hk, hcu⟩

/-- A map has one degree, up to sign, along all simple closed curves with the same range. -/
theorem HasDegree.natAbs_eq (hc : Continuous c) (hp : Periodic c 1) (hi : InjOn c (Ico 0 1))
    (hc' : Continuous c') (hp' : Periodic c' 1) (hi' : InjOn c' (Ico 0 1))
    (h : range c' = range c) (hm : HasDegree f c m) (hn : HasDegree f c' n) :
    m.natAbs = n.natAbs := by
  obtain ⟨u, k, hu, hk, hcu⟩ := exists_parameter hc hp hi hc' hp' h.subset
  obtain ⟨v, l, hv, hl, hcv⟩ := exists_parameter hc' hp' hi' hc hp h.symm.subset
  have h1 := hm.comp hu hk
  have h2 := hn.comp hv hl
  simp only [hcu] at h1
  simp only [hcv] at h2
  exact Int.natAbs_eq_of_dvd_dvd ⟨k, hn.unique h1⟩ ⟨l, hm.unique h2⟩

end FurtherProofs.PropertyP
