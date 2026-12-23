/-
Germs at the points of a nodal curve that are orthogonal to functions.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LocalConditions

/-!
# Germs that are orthogonal to the functions on a nodal curve

Let a meromorphic function of the coordinate be given next to every point of a finite set `A` of a
nodal curve, which contains the branches of the nodes.  Suppose that these germs are orthogonal, for
the sum of the residues of the products, to the holomorphic functions next to the points of `A` that
agree at the nodes.  Then they have simple poles at the branches of the nodes, with opposite
residues, and no other poles.

## Main results

* `RiemannSurface.tendsto_residue_of_orthogonal`: the poles are simple.
* `RiemannSurface.residue_eq_zero_of_orthogonal`: there is none off the nodes.
* `RiemannSurface.residue_node_of_orthogonal`: the residues at a node.
-/

open Filter Set Topology StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold

noncomputable section

/-- A meromorphic function without residues with the powers of positive degree has at most a simple
pole. -/
theorem TopologicalRecursion.tendsto_sub_mul_residue {u : ℂ → ℂ} {c : ℂ} (hu : MeromorphicAt u c)
    (h : ∀ k : ℕ, residue (fun z => u z * (z - c) ^ (k + 1)) c = 0) :
    Tendsto (fun z => (z - c) * u z) (𝓝[≠] c) (𝓝 (residue u c)) := by
  obtain ⟨H, hH, hHu⟩ := exists_eq_principalPart_add hu
  have h1 := (((continuous_sub_right c).tendsto c).mul hH.continuousAt.tendsto).const_add
    (residue u c)
  rw [sub_self, zero_mul, add_zero] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hHu, self_mem_nhdsWithin] with z h2 h3
  rw [h2, principalPart_eq_sum (N := 1) fun k hk => ?_, Finset.sum_range_one]
  · have h4 : z - c ≠ 0 := sub_ne_zero.2 h3
    simp only [pow_zero, mul_one, zero_add, pow_one]
    field_simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact h k

namespace RiemannSurface

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y} {A : Finset Y}
  {u : Y → ℂ → ℂ}
  (h : ∀ K : Y → ℂ → ℂ, (∀ x, AnalyticAt ℂ (K x) (chartAt ℂ x x)) →
    (∀ k, K (node k).1 (chartAt ℂ (node k).1 (node k).1) =
      K (node k).2 (chartAt ℂ (node k).2 (node k).2)) →
        ∑ x ∈ A, residue (fun z => u x z * K x z) (chartAt ℂ x x) = 0)

include h

/-- The germ at one point is orthogonal to the functions that vanish if it is on a node. -/
theorem residue_mul_eq_zero_of_orthogonal {x : Y} (hx : x ∈ A) {P : ℂ → ℂ}
    (hP : AnalyticAt ℂ P (chartAt ℂ x x)) (hP0 : x ∈ branches node → P (chartAt ℂ x x) = 0) :
    residue (fun z => u x z * P z) (chartAt ℂ x x) = 0 := by
  classical
  have h1 := h (Pi.single x P) (fun y => ?_) fun k => ?_
  · rw [Finset.sum_eq_single_of_mem x hx fun y _ hyx => ?_] at h1
    · rwa [Pi.single_eq_same] at h1
    · simp only [Pi.single_eq_of_ne hyx, Pi.zero_apply, mul_zero]
      exact residue_eq_zero_of_analyticAt analyticAt_const
  · obtain rfl | hyx := eq_or_ne y x
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hyx]
      exact analyticAt_const
  · have h2 : ∀ y ∈ branches node, (Pi.single x P : Y → ℂ → ℂ) y (chartAt ℂ y y) = 0 :=
      fun y hy => by
      obtain rfl | hyx := eq_or_ne y x
      · rw [Pi.single_eq_same, hP0 hy]
      · rw [Pi.single_eq_of_ne hyx, Pi.zero_apply]
    rw [h2 _ (.inl ⟨k, rfl⟩), h2 _ (.inr ⟨k, rfl⟩)]

/-- **The poles are simple.** -/
theorem tendsto_residue_of_orthogonal {x : Y} (hx : x ∈ A)
    (hu : _root_.MeromorphicAt (u x) (chartAt ℂ x x)) :
    Tendsto (fun z => (z - chartAt ℂ x x) * u x z) (𝓝[≠] chartAt ℂ x x)
      (𝓝 (residue (u x) (chartAt ℂ x x))) :=
  tendsto_sub_mul_residue hu fun k =>
    residue_mul_eq_zero_of_orthogonal h hx (P := fun z => (z - chartAt ℂ x x) ^ (k + 1))
      (by fun_prop) fun _ => by simp

/-- **Off the nodes** there are no residues. -/
theorem residue_eq_zero_of_orthogonal {x : Y} (hx : x ∈ A) (hxn : x ∉ branches node) :
    residue (u x) (chartAt ℂ x x) = 0 := by
  have h1 := residue_mul_eq_zero_of_orthogonal h hx (P := fun _ => 1) analyticAt_const
    fun h' => absurd h' hxn
  simpa only [mul_one] using h1

/-- **At the branches of a node** the residues are opposite. -/
theorem residue_node_of_orthogonal
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    (hA : branches node ⊆ A) (k : κ) :
    residue (u (node k).2) (chartAt ℂ (node k).2 (node k).2) =
      -residue (u (node k).1) (chartAt ℂ (node k).1 (node k).1) := by
  classical
  have hne : (node k).1 ≠ (node k).2 := fun h => by
    simpa using hinj (a₁ := (k, false)) (a₂ := (k, true)) h
  have h1 := h (fun x _ => if x = (node k).1 ∨ x = (node k).2 then 1 else 0)
    (fun x => analyticAt_const) fun j => ?_
  · rw [← Finset.sum_subset (s₁ := {(node k).1, (node k).2}) (fun x hx => ?_) fun x _ hx => ?_,
      Finset.sum_pair hne] at h1
    · simp only [true_or, or_true, if_true, mul_one] at h1
      exact eq_neg_of_add_eq_zero_right h1
    · obtain rfl | hx := Finset.mem_insert.1 hx
      exacts [hA (.inl ⟨k, rfl⟩), Finset.mem_singleton.1 hx ▸ hA (.inr ⟨k, rfl⟩)]
    · rw [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [if_neg hx, mul_zero]
      exact residue_eq_zero_of_analyticAt analyticAt_const
  · obtain rfl | hjk := eq_or_ne j k
    · simp
    · have h2 := fun b b' h => hjk (congrArg Prod.fst (hinj (a₁ := (j, b)) (a₂ := (k, b')) h))
      exact (if_neg (not_or.2 ⟨h2 false false, h2 false true⟩)).trans
        (if_neg (not_or.2 ⟨h2 true false, h2 true true⟩)).symm

end RiemannSurface
