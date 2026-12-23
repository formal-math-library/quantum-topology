/-
A strand of a link as a graph over a curve in the plane.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Columns
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Slab
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SplitProjection

/-!
# A strand as a graph

In a chart over the plane the second axis is a strand.  It is a graph over a curve in the plane.

## Main results

* `FurtherProofs.SingularCube.IsColumnChart.shadow_eq_iff`
* `FurtherProofs.SingularCube.IsColumnChart.exists_strandGraph`
-/

open Set Topology Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hψ : IsColumnChart ψ)
include hψ

/-- Two points of a chart over the plane have one shadow if they only differ by the first
coordinate. -/
theorem IsColumnChart.shadow_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    shadow (ψ p) = shadow (ψ q) ↔ p 1 = q 1 ∧ p 2 = q 2 := by
  rw [SingularCube.shadow_eq_iff, hψ.vertProj_apply, hψ.vertProj_apply,
    hψ.injective_planeChart.eq_iff, Prod.mk.injEq]

/-- **A strand is a graph** over a curve in the plane, at the height over the graph of `H`. -/
theorem IsColumnChart.exists_strandGraph {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H)
    {q : EuclideanSpace ℝ (Fin 3)} (hq2 : q 2 = 0) :
    ∃ f η : ℂ → ℝ, (∀ᶠ z in 𝓝 (shadow (ψ q)), ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ η z) ∧
      f (shadow (ψ q)) = 0 ∧ fderiv ℝ f (shadow (ψ q)) ≠ 0 ∧ ∀ᶠ z in 𝓝 (shadow (ψ q)), ∀ u, ∃ p,
        ψ p = overGraph H (z, u) ∧ (p 0 = 0 ∧ p 2 = 0 ↔ f z = 0 ∧ u = η z) := by
  obtain ⟨a, ha, hsh⟩ := hψ.exists_shift
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ :=
    hψ.isOrientedBall.2.1.isLocalDiffeomorph hψ.isOrientedBall.1
  set w := shadow (ψ q)
  let ρ := Complex.orthonormalBasisOneI.repr
  -- points over the plane at the height of the given point, in the chart
  let h (z : ℂ) : ℝ := ψ q 2 - H (ρ z)
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub (hH.comp ρ.contDiff)
  let y (z : ℂ) : EuclideanSpace ℝ (Fin 3) := overGraph H (z, h z)
  have hy : ContDiff ℝ ∞ y := (isLocalDiffeomorph_overGraph hH).contMDiff.contDiff.comp
    (contDiff_id.prodMk hh)
  have hyw : y w = ψ q := by
    have h1 := overGraph_shadow (H := H) (ψ q)
    rwa [← ρ.apply_symm_apply (vertProj (ψ q))] at h1
  let x (z : ℂ) : EuclideanSpace ℝ (Fin 3) := (hl q).localInverse (y z)
  have hx0 : x w = q := by
    show (hl q).localInverse (y w) = q
    rw [hyw]
    exact (hl q).localInverse_left_inv (hl q).localInverse_mem_target
  have hx : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ x z ∧ ψ (x z) = y z := by
    filter_upwards [hy.continuous.continuousAt.eventually_mem
      ((hl q).localInverse_open_source.mem_nhds (hyw ▸ (hl q).localInverse_mem_source))] with z hz
    refine ⟨((hl q).localInverse_contMDiffOn.contMDiffAt
      ((hl q).localInverse_open_source.mem_nhds hz)).contDiffAt.comp z hy.contDiffAt,
        (hl q).localInverse_right_inv hz⟩
  have hxk (k : Fin 3) : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ (fun z => x z k) z := hx.mono fun z hz =>
    contDiffAt_euclidean.1 hz.1 k
  refine ⟨fun z => x z 2, fun z => h z - a * x z 0, ?_, by simp [hx0, hq2], fun h0 => ?_, ?_⟩
  · filter_upwards [hxk 0, hxk 2] with z h0 h2
    exact ⟨h2, hh.contDiffAt.sub (contDiffAt_const.mul h0)⟩
  · let v (t : ℝ) : ℂ := shadow (ψ (q + t • EuclideanSpace.single 2 1))
    have hv0 : v 0 = w := by simp [v, w]
    have hv : ContDiff ℝ ∞ v := ρ.symm.contDiff.comp (vertProjL.contDiff.comp
      (hψ.isOrientedBall.1.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))))
    have h1 : (fun t => x (v t) 2) =ᶠ[𝓝 0] id := by
      filter_upwards [(hv.continuous.tendsto' 0 w hv0).eventually hx] with t ht
      have h1 := (hψ.shadow_eq_iff.1 ((congrArg shadow ht.2).trans (shadow_overGraph _))).2
      rw [h1]
      simp [hq2]
    have h2 := (((hxk 2).self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
    rw [h0, ← hv0] at h2
    have h3 := h2.comp_hasDerivAt 0 (hv.differentiable (by simp) 0).hasDerivAt
    have h4 := h3.unique ((hasDerivAt_id 0).congr_of_eventuallyEq h1)
    simp at h4
  · filter_upwards [hx] with z hz u
    refine ⟨x z + ((u - h z) / a) • EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [hsh, hz.2, mul_div_cancel₀ _ ha.ne']
      ext k
      fin_cases k <;> simp [y, overGraph, add_assoc]
    · rw [and_comm]
      refine and_congr (by simp) ?_
      have h1 : (x z + ((u - h z) / a) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 =
          x z 0 + (u - h z) / a := by simp
      rw [h1, ← mul_right_inj' ha.ne', mul_zero, mul_add, mul_div_cancel₀ _ ha.ne']
      constructor <;> intro h <;> linarith

/-- **Columns up to a strand** `c` which is the second axis in a chart. -/
theorem IsColumnChart.exists_isColumn {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H)
    {c A : Set (EuclideanSpace ℝ (Fin 3))} (hc : ∀ q, ψ q ∈ c ↔ q 0 = 0 ∧ q 2 = 0)
    (hA : IsCompact A) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ 2 = 0)
    (hAq : ∀ q ∈ A, shadow q ≠ shadow (ψ q₀)) {ε : ℝ} (hε : 0 < ε)
    (hcA : ∀ q ∈ c ∪ A, ε * (Real.pi / 2) ≤ q 2 - H (vertProj q))
    {O : Set ℂ} (hO : IsOpen O) (hO' : IsPreconnected O) (hw : shadow (ψ q₀) ∈ O)
    {X : Type*} [Finite X] {a : X → ℂ} (haO : ∀ x, a x ∈ O) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (ha : ∀ x, g (a x) = 0) (hg' : ∀ z, g z = 0 → fderiv ℝ g z ≠ 0) {M : X → Set ℂ}
    (hM : ∀ x, M x ∈ 𝓝 (a x)) :
    ∃ (V : X → Set ℂ) (l : X → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ x, IsOpen (V x) ∧ V x ⊆ M x ∧ (g ⁻¹' {0} ∩ V x).Nonempty) ∧
      (∀ x, IsColumn A c (overGraph H) (V x) (g ⁻¹' {0} ∩ V x) (l x)) ∧
      (Pairwise fun x y => Disjoint (range (l x)) (range (l y))) ∧
      ∀ x p, ∃ v ∈ O, ∃ u, l x p = overGraph H (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
        (p.2 ≤ 0 → -(ε * (Real.pi / 4)) < u ∧ l x (p.1, 0) = overGraph H (v, 0)) := by
  obtain ⟨f, η, hfη, hf0, hf', hst⟩ := hψ.exists_strandGraph hH hq₀
  have hnear : ∀ᶠ z in 𝓝 (shadow (ψ q₀)), ∀ u, overGraph H (z, u) ∉ A ∧
      (overGraph H (z, u) ∈ c ↔ f z = 0 ∧ u = η z) := by
    filter_upwards [hst, (hA.image continuous_shadow).isClosed.isOpen_compl.mem_nhds
      fun ⟨q, hq, h1⟩ => hAq q hq h1] with z h2 h3 u
    refine ⟨fun h4 => h3 ⟨_, h4, shadow_overGraph _⟩, ?_⟩
    obtain ⟨p, hp, h5⟩ := h2 u
    rw [← hp, hc, h5]
  obtain ⟨V, l, B, hV, -, hAB, hl, hd, hlH⟩ := SingularCube.exists_isColumn
    (isLocalDiffeomorph_overGraph hH) injective_overGraph
    (mul_pos hε (div_pos Real.pi_pos four_pos)) (c := c) (A := A) (fun z u hu h => by
      have h1 := hcA (overGraph H (z, u)) h
      rw [overGraph_apply_two, add_sub_cancel_left] at h1
      linarith [mul_pos hε Real.pi_pos])
    hO hO' hw hfη hf0 hf' hnear haO hg ha hg' hM
  exact ⟨V, l, hV, fun x => { hl x with disjoint := (hl x).disjoint.mono_right hAB }, hd, hlH⟩

end FurtherProofs.SingularCube
