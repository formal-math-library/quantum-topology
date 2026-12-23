/-
Limits of solutions over a cobordism of links whose surface has closed components.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice

/-!
# Limits of solutions over surfaces with closed components

Over the orbifold of a cobordism of links, let there be no solutions of negative dimension on any
bundle which is changed between the ends.  Then solutions of small dimension have limits without
bubbles, also if the surface has closed components.

## Main result

* `SingularInstanton.CobordismData.hasInnerLimits_of_hasRegluedDimensions`
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀}

/-- **Solutions of small dimension** have limits without bubbles, if there are none of negative
dimension on any bundle which is changed between the ends. -/
theorem _root_.SingularInstanton.CobordismData.hasInnerLimits_of_hasRegluedDimensions
    (hD : IsStructureOf D Z c.metric)
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term) {Q : Family F Unit}
    (hQW : Q.IsCylindrical W)
    (hQ : Q.HasRegluedDimensions W {q : ConeManifold D | q.1 ∈ Iic 0 ∪ Ici 1} univ 0) :
    Q.HasInnerLimits W univ 4 := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).Slice := by
    rcases k with k | k <;> assumption
  obtain ⟨r, hr⟩ := QuaternionBundle.Ends.exists_forall_lt_time W 0
  have hr' : r < |(|r| + 1)| :=
    (le_abs_self r).trans_lt ((lt_add_one _).trans_le (le_abs_self _))
  have hF : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  refine hQ.hasInnerLimits ConeManifold.isLocallyDouble.hasIndexStep hQW (fun k => ?_)
    ConeManifold.isSharp (fun U hU ⟨q, hq⟩ => ?_) (fun x hx =>
      W.isEndSystem.hasOuterExtension_of_mem (fun U hU hxU => ?_)
        fun k => (W.endAt k).isIdentification)
    (ConeManifold.not_isClopenOnStrata_singleton hF) fun x _ => ConeManifold.hasSignChart hF x
  · rcases k with k | k
    · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1
  · exact ⟨(|r| + 1, q.2), (isClopen_iff.1 hU).resolve_left (nonempty_iff_ne_empty.1 ⟨q, hq⟩) ▸
      mem_univ _, hr _ hr'⟩
  · have h1 (y : ConeManifold D) : y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (ConeManifold D) ↔ (y.1, toQuaternion y.2) ∈ Z :=
      (Set.ext_iff.1 ConeManifold.singularSet_eq y).trans (hD.mem_zeros_iff y)
    have key {s : Set ℝ} (hs : IsPreconnected s) (hxs : x.1 ∈ s)
        (h : ∀ t ∈ s, (t, toQuaternion x.2) ∈ Z ↔ (x.1, toQuaternion x.2) ∈ Z)
        {t : ℝ} (ht : t ∈ s) (htr : r < |t|) : ∃ y ∈ U, 0 < W.time y := by
      refine ⟨(t, x.2), ConeManifold.isLocallyDouble.subset_of_isPreconnected
        (C := (fun t => ((t, x.2) : ConeManifold D)) '' s) (hs.image _ (by fun_prop))
        (fun y _ => hU y) ⟨x.1, hxs, rfl⟩ hxU ?_ ⟨t, ht, rfl⟩, hr _ htr⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (h1 (t, x.2)).trans ((h t ht).trans (h1 x).symm)
    obtain hx | hx := hx
    · exact key isPreconnected_Iic hx (fun t ht => (c.mem_iff_of_nonpos t ht _).trans
        (c.mem_iff_of_nonpos _ hx _).symm) (t := -(|r| + 1))
          (mem_Iic.2 (neg_nonpos.2 (by positivity))) (by rwa [abs_neg])
    · exact key isPreconnected_Ici hx (fun t ht => (c.mem_iff_of_one_le t ht _).trans
        (c.mem_iff_of_one_le _ hx _).symm) (le_add_of_nonneg_left (abs_nonneg r)) hr'

end FurtherProofs.Orbifold
