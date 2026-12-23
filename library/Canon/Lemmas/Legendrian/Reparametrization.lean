import Canon.Lemmas.Knot.FamilyThrough
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Legendrian.IsotopyEquiv

/-!
# Legendrian isotopy of oriented links without parametrisation

A Legendrian link stays Legendrian, and in its class of Legendrian isotopy, when its components are
renumbered and run through at other speeds in the same directions.  So an isotopy need not start at
the given parametrisation, nor end at one, and its time need not run beyond `[0, 1]`.

## Main statements

* `Knot.Link.IsReparametrization.legendrianIsotopic`: other parametrisations of one oriented
  Legendrian link are Legendrian isotopic.
* `Knot.Link.legendrianIsotopic_iff_isReparametrization`: two oriented Legendrian links are
  Legendrian isotopic exactly when a smooth family of Legendrian links over `[0, 1]` leads from a
  parametrisation of the first to one of the second.
-/

open Set
open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A Legendrian link is Legendrian in every other parametrisation. -/
theorem IsLegendrian.of_isReparametrization (hL : L.IsLegendrian)
    (h : L.IsReparametrization L') : L'.IsLegendrian := by
  obtain ⟨σ, θ, hθ⟩ := h
  intro i t
  have hi := hθ i
  have hfun : (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => L (σ i) (θ i t) := funext hi.2.2.2
  have hd := (((L.contDiff (σ i)).differentiable (by simp)) (θ i t)).hasDerivAt.scomp t
    ((hi.1.differentiable (by simp)) t).hasDerivAt
  have hd' : deriv (L' i) t = deriv (θ i) t • deriv (L (σ i)) (θ i t) := by
    rw [hfun]
    exact hd.deriv
  rw [hd', hi.2.2.2 t]
  simp only [PiLp.smul_apply, smul_eq_mul, hL (σ i) (θ i t)]
  ring

/-- Two parametrisations of one oriented Legendrian link are Legendrian isotopic. -/
theorem IsReparametrization.legendrianIsotopic (h : L.IsReparametrization L')
    (hL : L.IsLegendrian) : L.LegendrianIsotopic L' := by
  obtain ⟨σ, φ, hφ⟩ := h
  have hrep : (L.reindex σ).reparam φ (fun i => (hφ i).1) (fun i => (hφ i).2.1)
      (fun i => (hφ i).2.2.1) = L' := by
    ext i t
    simp [(hφ i).2.2.2]
  obtain ⟨F, hF, h0, h1, hP⟩ := joinedThrough_reparam (P := IsLegendrian) (L := L.reindex σ)
    (fun ψ hψ hpos hper => hL.of_isReparametrization
      ⟨σ, ψ, fun i => ⟨hψ i, hpos i, hper i, fun _ => rfl⟩⟩)
    φ (fun i => (hφ i).1) (fun i => (hφ i).2.1) (fun i => (hφ i).2.2.1)
  exact ⟨σ, F, hF, h0, h1.trans hrep, hP⟩

/-- **Legendrian isotopy of oriented links without parametrisation.**  Two links are Legendrian
isotopic exactly when some smooth family of Legendrian links over `[0, 1]` leads from a
parametrisation of the first oriented link to a parametrisation of the second. -/
theorem legendrianIsotopic_iff_isReparametrization :
    L.LegendrianIsotopic L' ↔ ∃ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2) (Icc 0 1 ×ˢ univ)) ∧
        L.IsReparametrization (F 0) ∧ L'.IsReparametrization (F 1) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsLegendrian := by
  constructor
  · rintro ⟨σ, F, hF, h0, rfl, hL⟩
    exact ⟨F, fun i => (contMDiff_prod_iff_contDiff.1 (hF i)).contDiffOn,
      h0 ▸ ⟨σ, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun _ => rfl⟩⟩,
      .refl _, fun u _ => hL u⟩
  · rintro ⟨F, hF, h0, h1, hL⟩
    have hmem : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hG : (F 0).LegendrianIsotopic (F 1) :=
      ⟨1, fun u => F (Real.smoothTransition u), fun i =>
        contMDiff_prod_iff_contDiff.2 ((hF i).comp_contDiff
          ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
          fun p => ⟨hmem p.1, mem_univ _⟩), by simp, by simp, fun u => hL _ (hmem u)⟩
    have hL0 := hL 0 (left_mem_Icc.2 zero_le_one)
    have hL1 := hL 1 (right_mem_Icc.2 zero_le_one)
    exact ((h0.symm.legendrianIsotopic hL0).symm.trans hG).trans
      (h1.symm.legendrianIsotopic hL1)

end Knot.Link
