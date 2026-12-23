/-
Horizontal lifts of smooth curves of representations to the prequantum circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame
import Canon.Lemmas.FurtherTheory.Faithful.Locus.VarietyCurve
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic

/-!
# Horizontal lifts of curves of representations

Over the reducible classes the prequantum circle bundle is a topological bundle, and its connection
is given by the horizontal lifts of smooth curves of representations.

## Main definition

* `FurtherTheory.Faithful.IsParallelLift`: these lifts.

## Main results

* `FurtherTheory.Faithful.exists_isParallelLift`: smooth curves of representations have them.
-/

open FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- A lift of a curve of representations to the circle bundle that is horizontal over the
irreducible locus. -/
structure IsParallelLift (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (c : ℝ → Q.Total) : Prop where
  continuous : Continuous c
  proj_eq : ∀ t, Q.proj (c t) = Quotient.mk'' (γ t)
  isHorizontalAt : ∀ (t : ℝ) (q : ℝ → IrrTotal Q), (∀ᶠ s in 𝓝 t, (q s).1 = c s) →
    IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ q t

variable {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}

/-- **Smooth curves of representations have horizontal lifts.** -/
theorem exists_isParallelLift (hγ : IsSmoothCurve γ) : ∃ c, IsParallelLift Q γ c := by
  obtain ⟨c, hc, hcγ, hch⟩ := Q.exists_horizontal_lift γ hγ
  exact ⟨c, hc, hcγ, hch⟩

variable {Q}

/-- Over the irreducible locus a horizontal lift is a horizontal curve. -/
theorem IsParallelLift.exists_curve {c : ℝ → Q.Total} (h : IsParallelLift Q γ c) {t : ℝ}
    (ht : Q.proj (c t) ∈ irreducibleModuli g n d) : ∃ q : ℝ → IrrTotal Q, ∀ᶠ s in 𝓝 t,
      (q s).1 = c s ∧ IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ q s := by
  classical
  let q : ℝ → IrrTotal Q := fun s =>
    if hs : Q.proj (c s) ∈ irreducibleModuli g n d then ⟨c s, hs⟩ else ⟨c t, ht⟩
  have hq : ∀ᶠ s in 𝓝 t, (q s).1 = c s := by
    have h1 := (Q.isQuotientMap_proj.continuous.comp h.continuous).continuousAt.eventually
      (isOpen_irreducibleModuli.mem_nhds ht)
    exact h1.mono fun s hs => congrArg Subtype.val (dif_pos hs)
  refine ⟨q, ?_⟩
  filter_upwards [hq.eventually_nhds] with s hs
  exact ⟨hs.self_of_nhds, h.isHorizontalAt s q hs⟩

end FurtherTheory.Faithful
