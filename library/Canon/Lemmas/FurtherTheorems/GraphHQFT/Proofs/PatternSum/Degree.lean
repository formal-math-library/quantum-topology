/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimInvarianceFree

/-!
# Degrees of paths off a part of the boundary

A bordism moves into its interior along its collars.  So a map given off a part of the boundary,
with paths to the base point, has degrees of paths in the whole bordism, and degrees of paths are
known by those of the paths that avoid the part.

## Main definitions

* `FurtherTheorems.GraphHQFT.pushIn`: the motion into the interior.

## Main results

* `FurtherTheorems.GraphHQFT.exists_pathsDegree_extend`: the degrees in the whole bordism.
* `FurtherTheorems.GraphHQFT.deg_eq_of_forall_free`: degrees that agree off a part of the boundary.
-/

open Function Set HQFT HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults
  FieldTheoryResults.RimSystem
open scoped Manifold ContDiff unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {P Q : BordismB.ClosedOrientedManifold 2} (V : BordismB P Q)

/-- The motion of a bordism into its interior along the collars. -/
def pushIn : C(I × V.carrier, V.carrier) :=
  CollarShrink.track (isOpenEmbedding_elimCollar V) (ContinuousMap.const _ (1 / 2 : ℝ))

theorem pushIn_zero (w : V.carrier) : pushIn V (0, w) = w :=
  (CollarShrink.trackPath (isOpenEmbedding_elimCollar V) (ContinuousMap.const _ (1 / 2 : ℝ))
    w).source

/-- Only points of the boundary that have not moved are on the boundary. -/
theorem eq_zero_of_pushIn_mem_boundary {l : I} {w : V.carrier}
    (h : pushIn V (l, w) ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    l = 0 ∧ w ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
  set c := Manifold.elimCollar V.inCollar V.outCollar
  by_cases hw : w ∈ range c
  · obtain ⟨p, rfl⟩ := hw
    have e : pushIn V (l, c p) =
        c (CollarShrink.raisePoint (ContinuousMap.const _ (1 / 2 : ℝ)) l p) :=
      CollarShrink.trackFun_apply (isOpenEmbedding_elimCollar V) _ l p
    rw [e] at h
    replace h := (elimCollar_mem_boundary_iff V
      (CollarShrink.raisePoint (ContinuousMap.const _ (1 / 2 : ℝ)) l p)).1 h
    have h0 : 0 ≤ (l : ℝ) * (1 / 2) * max 0 (1 - Manifold.halfLineCoord p.1) :=
      mul_nonneg (mul_nonneg l.2.1 (by norm_num)) (le_max_left _ _)
    have h1 := Manifold.halfLineCoord_nonneg p.1
    have h2 : Manifold.halfLineCoord p.1 +
        (l : ℝ) * (1 / 2) * max 0 (1 - Manifold.halfLineCoord p.1) = 0 :=
      (Manifold.halfLineCoord_mk_of_nonneg (add_nonneg h1 h0)).symm.trans h
    have h3 : Manifold.halfLineCoord p.1 = 0 := by linarith
    rw [h3] at h2
    refine ⟨?_, (elimCollar_mem_boundary_iff V p).2 h3⟩
    norm_num at h2
    exact h2
  · have e : pushIn V (l, w) = w := CollarShrink.trackFun_of_notMem _ hw l
    rw [e, boundary_eq_endsCollar] at h
    obtain ⟨z, -, hz⟩ := h
    exact absurd ⟨z, hz⟩ hw

variable {V} {S : Set V.carrier} (hS : S ⊆ (𝓡∂ (2 + 1)).boundary V.carrier)

include hS

/-- The motion keeps points off a part of the boundary. -/
theorem pushIn_notMem {l : I} {w : V.carrier} (h : l ≠ 0 ∨ w ∉ S) : pushIn V (l, w) ∉ S :=
  fun hw => by
    obtain ⟨rfl, -⟩ := eq_zero_of_pushIn_mem_boundary V (hS hw)
    rw [pushIn_zero] at hw
    exact h.elim (fun h => h rfl) fun h => h hw

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The degrees of paths in the whole bordism** of a map with paths to the base point off a part
of the boundary. -/
theorem exists_pathsDegree_extend (f : C(↥Sᶜ, X)) (η : ∀ q, Path (f q) x) :
    ∃ (g : C(V.carrier, X)) (η' : ∀ q, Path (g q) x), ∀ {a b : ↥Sᶜ} (p : Path a b),
      (pathsDegree φ g η').deg (p.map continuous_subtype_val) = (pathsDegree φ f η).deg p := by
  classical
  let s : C(V.carrier, ↥Sᶜ) := ⟨fun w => ⟨pushIn V (1, w), pushIn_notMem hS (.inl one_ne_zero)⟩,
    ((pushIn V).continuous.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let g : C(V.carrier, X) := f.comp s
  let i : C(↥Sᶜ, V.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let H : (g.comp i).Homotopy f :=
    { toFun := fun z => f ⟨pushIn V (unitInterval.symm z.1, z.2.1),
        pushIn_notMem hS (.inr z.2.2)⟩
      continuous_toFun := f.continuous.comp (((pushIn V).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun q => congrArg f (Subtype.ext (by simp [s, i]))
      map_one_left := fun q => congrArg f (Subtype.ext (by simp [pushIn_zero])) }
  let η' : ∀ q, Path (g q) x := fun q =>
    if h : q ∉ S then (H.evalAt ⟨q, h⟩).trans (η ⟨q, h⟩) else η (s q)
  refine ⟨g, η', fun {a b} p => ?_⟩
  refine FurtherProofs.HQFTComparison.holonomy_eq_of_homotopy H ?_ ?_ p
  · have e : η' a = (H.evalAt a).trans (η a) := dif_pos a.2
    exact e ▸ Path.Homotopic.refl _
  · have e : η' b = (H.evalAt b).trans (η b) := dif_pos b.2
    exact e ▸ Path.Homotopic.refl _

/-- **Degrees of paths that agree off a part of the boundary** agree on all paths whose ends are
off it. -/
theorem deg_eq_of_forall_free {ρ ρ' : PathDegree V.carrier G}
    (h : ∀ {a b : ↥Sᶜ} (p : Path a b), ρ.deg (p.map continuous_subtype_val) =
      ρ'.deg (p.map continuous_subtype_val)) {a b : V.carrier} (ha : a ∉ S) (hb : b ∉ S)
    (p : Path a b) : ρ.deg p = ρ'.deg p := by
  have key : ∀ {a b : V.carrier} (q : Path a b), (∀ t, q t ∉ S) → ρ.deg q = ρ'.deg q :=
    fun {a b} q hq => by
    let q' : Path (⟨a, q.source ▸ hq 0⟩ : ↥Sᶜ) ⟨b, q.target ▸ hq 1⟩ :=
      { toFun := fun t => ⟨q t, hq t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    exact h q'
  have hc := isOpenEmbedding_elimCollar V
  have e₁ := deg_shrink_eq (ρ := ρ) hc (ContinuousMap.const _ (1 / 2 : ℝ)) p
  have e₂ := deg_shrink_eq (ρ := ρ') hc (ContinuousMap.const _ (1 / 2 : ℝ)) p
  rw [key _ fun t => show pushIn V (1, p t) ∉ S from pushIn_notMem hS (.inl one_ne_zero), e₂,
    key (CollarShrink.trackPath hc _ a) fun t => show pushIn V (t, a) ∉ S from
      pushIn_notMem hS (.inr ha),
    key (CollarShrink.trackPath hc _ b) fun t => show pushIn V (t, b) ∉ S from
      pushIn_notMem hS (.inr hb)] at e₁
  exact (mul_left_cancel (mul_right_cancel e₁)).symm

end FurtherTheorems.GraphHQFT

end
