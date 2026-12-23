/-
Families of weighted paths in the slices of a product part of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Family
import Canon.Lemmas.FurtherProofs.PropertyP.End.LiftedPaths

/-!
# Lifted weights

Let a part of a framed four-manifold be the product of an interval of times with a closed manifold,
and let the parameter of a family of weighted paths in the slices be a function on the product.  The
lifted paths have weights on the four-manifold, and the sum of the transports vanishes at a point if
and only if it does in the slice.

## Main definitions

* `FurtherProofs.PropertyP.WeightedPaths.only`: one of finitely many families, with the paths of
  all of them.
* `FurtherProofs.PropertyP.slabWeight`: the lifted weights.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isTransportWeight_slabWeight`
* `FurtherProofs.PropertyP.IsProductPart.sum_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {O : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {y₀ : N}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

attribute [local instance] WeightedPaths.fintype

/-- One of finitely many families, with the paths of all of them. -/
def WeightedPaths.only {ν : Type} [Fintype ν] [DecidableEq ν] (W : ν → WeightedPaths f G y₀ P)
    (m : ν) : WeightedPaths f G y₀ P where
  index := Σ l, (W l).index
  fintype := inferInstance
  path k := (W k.1).path k.2
  weight k z := if k.1 = m then (W k.1).weight k.2 z else 0
  part k := (W k.1).part k.2
  isCompact_part k := (W k.1).isCompact_part k.2
  part_subset k := (W k.1).part_subset k.2
  contMDiff_weight k := by
    by_cases h : k.1 = m
    · simp only [if_pos h]
      exact (W k.1).contMDiff_weight k.2
    · simp only [if_neg h]
      exact contMDiff_const
  weight_eq_zero k z hz := by
    rw [(W k.1).weight_eq_zero k.2 hz, ite_self]

theorem WeightedPaths.sum_only {ν : Type} [Fintype ν] [DecidableEq ν]
    (W : ν → WeightedPaths f G y₀ P) (m : ν) (q : G → ℍ[ℝ]) (A : Fin 3 → N → ℍ[ℝ]) (p : P) (x : N) :
    (WeightedPaths.only W m).sum q A p x = (W m).sum q A p x := by
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single m (fun l _ hl =>
    Finset.sum_eq_zero fun k _ => ?_) fun h => absurd (Finset.mem_univ m) h).trans
      (Finset.sum_congr rfl fun k _ => ?_))
  · exact smul_eq_zero_of_left (if_neg hl) _
  · exact congrArg (· • _) (if_pos rfl)

/-- The weights of a family for a parameter which is a function on the product, cut off by a
function of the time. -/
def slabWeight (W : WeightedPaths f G y₀ P) (χ : ℝ → ℝ) (ζ : ℝ × N → P) (k : W.index) (p : ℝ × N) :
    ℝ :=
  χ p.1 * W.weight k (ζ p, p.2)

namespace IsProductPart

variable (h : IsProductPart G f e O τ R j) {a b t₀ : ℝ} (hO : Ioo a b ⊆ O) (ht₀ : t₀ ∈ Ioo a b)
  (W : WeightedPaths f G y₀ P) {χ : ℝ → ℝ} {ζ : ℝ × N → P}
include h

/-- **The weights for the lifted paths.** -/
theorem isTransportWeight_slabWeight [T2Space M] (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ Ioo a b)
    (hζ : ∀ p : ℝ × N, p.1 ∈ Ioo a b → ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, P) ∞ ζ p) :
    IsTransportWeight (fun k => h.liftPaths hO ht₀ (W.path k))
      (fun k => liftWeight j (slabWeight W χ ζ k)) ∧
      ∀ k, (h.liftPaths hO ht₀ (W.path k)).RunsIn (j '' (Ioo a b ×ˢ univ)) ∧
        HasCompactSupport (liftWeight j (slabWeight W χ ζ k)) ∧
        tsupport (liftWeight j (slabWeight W χ ζ k)) ⊆ j '' (Ioo a b ×ˢ univ) :=
  h.isTransportWeight_liftPaths hO ht₀ (K := fun k => tsupport χ ×ˢ W.part k)
    (fun k => ⟨hχc.isCompact.prod (W.isCompact_part k), prod_mono hχO (W.part_subset k)⟩)
    (fun k p hp => ((hχ.contMDiff.comp contMDiff_fst).contMDiffAt).mul
      ((W.contMDiff_weight k _).comp p ((hζ p (hχO hp.1)).prodMk contMDiffAt_snd)))
    fun k p hp => by
      by_contra h0
      exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul h0), not_not.1 fun h1 =>
        right_ne_zero_of_mul h0 (W.weight_eq_zero k h1)⟩

/-- **Zeros of the sum of the transports** of a connection are zeros of those in the slice. -/
theorem sum_eq_zero {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {t : ℝ}
    (ht : t ∈ Ioo a b) (hχ : χ t = 1) {y : N}
    (h0 : transportSum q (fun k => h.liftPaths hO ht₀ (W.path k))
      (fun k => liftWeight j (slabWeight W χ ζ k)) A (j (t, y)) = 0) :
    W.sum q (fun i y => productForm R j A i.succ (t, y)) (ζ (t, y)) y = 0 := by
  obtain ⟨v, hv, hv'⟩ := h.exists_transportSum_liftPaths (γ := W.path) (w := slabWeight W χ ζ) hO
    ht₀ hA ht
  have h1 : ∀ k y, slabWeight W χ ζ k (t, y) = W.weight k (ζ (t, y), y) := fun k y => by
    rw [slabWeight, hχ, one_mul]
  have h2 := hv' y fun k hk => W.part_subset k (not_not.1 fun h3 => hk ((h1 k y).trans
    (W.weight_eq_zero k h3)))
  rw [h0] at h2
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    ((mul_eq_zero.1 h2.symm).resolve_right (norm_ne_zero_iff.1 (by simp [hv])))
  exact congrArg (· • _) (h1 k y).symm

end IsProductPart

end FurtherProofs.PropertyP
