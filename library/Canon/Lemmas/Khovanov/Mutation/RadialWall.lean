/-
A link that meets a neighbourhood of the cylinder wall in four radial segments.
-/
import Canon.Lemmas.Diagram.CuspFree
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Khovanov.Mutation.TurnedPair
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Links with four radial segments at the cylinder wall

The points of a link near the wall of the cylinder `x² + y² = 1` are the points of four
horizontal radial segments.  Near the wall the projection has no double point; at a point of
the wall the velocity is radial and the distance from the axis passes strictly through `1`.

## Main results

* `Knot.eq_of_radial`: near the wall, the projection is injective on the link.
* `Knot.exists_radial_crossing`: the velocity and the side of the link at a point of the wall.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace Knot

/-- The vertical projection of a point on the wall has norm one. -/
theorem norm_vertProj_wallPoint (k : ZMod 4) : ‖vertProj (wallPoint k)‖ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain rfl | rfl | rfl | rfl := hk k <;>
    simp +decide [EuclideanSpace.norm_eq, Fin.sum_univ_two, vertProj, wallPoint] <;>
    ring_nf <;> simp [h2]

/-- Four horizontal points with different projections. -/
theorem injective_vertProj_wallPoint : Function.Injective fun k => vertProj (wallPoint k) := by
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  intro j k h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  obtain rfl | rfl | rfl | rfl := hk j <;> obtain rfl | rfl | rfl | rfl := hk k <;>
    simp +decide [vertProj, wallPoint] at h0 h1 ⊢ <;> linarith

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {ρ : ℝ}

/-- **The projection is injective near the wall.** -/
theorem eq_of_radial (hρ : ρ < 1)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k))
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : vertProj x = vertProj y) (hn : |‖vertProj x‖ - 1| ≤ ρ) : x = y := by
  obtain ⟨k, hk⟩ := (hwall x hn).1 hx
  obtain ⟨j, hj⟩ := (hwall y (hxy ▸ hn)).1 hy
  rw [← hxy] at hj
  have hpos : ‖vertProj x‖ ≠ 0 := fun h0 => by
    rw [h0, zero_sub, abs_neg, abs_one] at hn
    linarith
  have : vertProj (wallPoint k) = vertProj (wallPoint j) := by
    have h1 : vertProj x = ‖vertProj x‖ • vertProj (wallPoint k) := by
      rw [← vertProj_smul, ← hk]
    have h2 : vertProj x = ‖vertProj x‖ • vertProj (wallPoint j) := by
      rw [← vertProj_smul, ← hj, hxy]
    exact smul_right_injective _ hpos (h1.symm.trans h2)
  rw [hk, injective_vertProj_wallPoint this, ← hj]

/-- Every one of the four points on the wall is a point of the link. -/
theorem exists_apply_eq_wallPoint (hρ : 0 ≤ ρ)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k)) (k : ZMod 4) :
    ∃ i s, L i s = wallPoint k := by
  have h : wallPoint k ∈ L.carrier := by
    refine (hwall _ ?_).2 ⟨k, ?_⟩
    · rwa [norm_vertProj_wallPoint, sub_self, abs_zero]
    · rw [norm_vertProj_wallPoint, one_smul]
  simpa [Link.carrier, eq_comm] using h

/-- A point of the link on the wall is one of the four points. -/
theorem exists_eq_wallPoint_of_norm_eq_one (hρ : 0 ≤ ρ)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k))
    {i : Fin n} {s : ℝ} (hs : ‖vertProj (L i s)‖ = 1) : ∃ k, L i s = wallPoint k := by
  obtain ⟨k, hk⟩ := (hwall (L i s) (by rwa [hs, sub_self, abs_zero])).1
    (mem_iUnion.2 ⟨i, mem_range_self s⟩)
  exact ⟨k, by rwa [hs, one_smul] at hk⟩

/-- Near a parameter of a point of the wall the link runs on the ray through that point. -/
theorem eventually_eq_radial (hρ : 0 < ρ)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k))
    {i : Fin n} {s : ℝ} {k : ZMod 4} (hs : L i s = wallPoint k) :
    ∀ᶠ t in 𝓝 s, L i t = ‖vertProj (L i t)‖ • wallPoint k := by
  classical
  have hcont : Continuous fun t => vertProj (L i t) :=
    vertProjL.continuous.comp (L.contDiff i).continuous
  have hn : ‖vertProj (L i s)‖ = 1 := by rw [hs, norm_vertProj_wallPoint]
  have h1 : ∀ᶠ t in 𝓝 s, |‖vertProj (L i t)‖ - 1| < ρ :=
    ((hcont.norm.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const
      (by simpa [hn] using hρ)
  have h2 : ∀ᶠ t in 𝓝 s, ∀ j, j ≠ k →
      L i t ≠ ‖vertProj (L i t)‖ • wallPoint j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ h => absurd hj h
    · have hne : L i s ≠ ‖vertProj (L i s)‖ • wallPoint j := by
        rw [hn, one_smul, hs]
        exact fun h => hj (injective_vertProj_wallPoint (congrArg vertProj h.symm))
      filter_upwards [(isOpen_ne_fun (L.contDiff i).continuous
        (hcont.norm.smul continuous_const)).mem_nhds hne] with t ht _ using ht
  filter_upwards [h1, h2] with t ht ht'
  obtain ⟨j, hj⟩ := (hwall _ ht.le).1 (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  obtain rfl : j = k := by
    by_contra hjk
    exact ht' j hjk hj
  exact hj

/-- **Passing through the wall.**  At a point of the wall the velocity is a multiple `c` of the
point, not zero, and the distance from the axis passes through `1` in the sense of `c`. -/
theorem exists_radial_crossing (hρ : 0 < ρ)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k))
    {i : Fin n} {s : ℝ} {k : ZMod 4} (hs : L i s = wallPoint k) :
    ∃ c : ℝ, c ≠ 0 ∧ deriv (L i) s = c • wallPoint k ∧
      ∀ᶠ t in 𝓝[≠] s, 0 < c * (t - s) * (‖vertProj (L i t)‖ - 1) := by
  set g : ℝ → ℝ := fun t => ‖vertProj (L i t)‖ with hg
  have hn : g s = 1 := by rw [hg]; simp [hs, norm_vertProj_wallPoint]
  have hev := eventually_eq_radial hρ hwall hs
  have hne : vertProj (L i s) ≠ 0 := fun h0 => by
    rw [hg] at hn
    simp [h0] at hn
  have hd : DifferentiableAt ℝ (fun t => vertProj (L i t)) s :=
    vertProjL.differentiableAt.comp s ((L.contDiff i).differentiable (by simp) s)
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt g c s := ⟨_, (hd.norm ℝ hne).hasDerivAt⟩
  have heq : deriv (L i) s = c • wallPoint k :=
    (((hc.smul_const (wallPoint k))).congr_of_eventuallyEq hev).deriv
  have hc0 : c ≠ 0 := fun h0 => L.deriv_ne_zero i s (by rw [heq, h0, zero_smul])
  refine ⟨c, hc0, heq, ?_⟩
  have hpos : ∀ᶠ t in 𝓝[≠] s, 0 < c * slope g s t :=
    ((hasDerivAt_iff_tendsto_slope.1 hc).const_mul c).eventually_const_lt
      (mul_self_pos.2 hc0)
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht hts
  have hts' : t - s ≠ 0 := sub_ne_zero.2 hts
  have : c * (t - s) * (g t - 1) = c * slope g s t * (t - s) ^ 2 := by
    rw [slope_def_field, hn]
    field_simp
  rw [this]
  positivity

end Knot
