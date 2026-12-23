/-
Compact domains of Euclidean space with collared boundary: the two notions agree.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain
import Canon.Published2.CollaredDomain

/-!
# Compact domains with collared boundary

The proofs use compact subsets of `ℝ^(d+1)` with an injective local diffeomorphism `T × ℝ → ℝ^(d+1)`
that meets the domain in the levels `t ≥ 0` and whose level zero is all that keeps the domain from
being open.  They are the official compact domains with collared boundary in `ℝ^(d+1)`: to ask that
the domain without the level zero is open is to ask that the level zero is its topological boundary.

## Main definitions

* `Published2.Links.Manifold.collaredDomainEquiv`: the two notions are equivalent, with the same
  domains and the same collars.

## Main results

* `Published2.Links.Manifold.isBicollarBounding_compl_iff`: the conditions agree, for a compact
  subset of any Hausdorff manifold.
-/

open Function Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.Manifold

section General

variable {ET HT EM HM : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T] [ChartedSpace HT T]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- For a closed subset `D` of a manifold and an injective local diffeomorphism `C` of `T × ℝ` that
meets `D` in the levels `t ≥ 0`, the level zero is the topological boundary of `D` exactly when `D`
without the level zero is open.  So `C` bounds the complement of `D` exactly in this case. -/
theorem isBicollarBounding_compl_iff {D : Set M} (hD : IsClosed D) {C : T × ℝ → M} :
    _root_.Manifold.IsBicollarBounding J I C Dᶜ ↔
      Injective C ∧ IsLocalDiffeomorph (J.prod 𝓘(ℝ)) I ∞ C ∧ (∀ p, C p ∈ D ↔ 0 ≤ p.2) ∧
        IsOpen (D \ C '' {p | p.2 = 0}) := by
  have hzero : (univ ×ˢ {0} : Set (T × ℝ)) = {p | p.2 = 0} := by
    ext p
    simp
  have hside : (∀ p t, C (p, t) ∈ Dᶜ ↔ t < 0) ↔ ∀ p, C p ∈ D ↔ 0 ≤ p.2 :=
    ⟨fun h p => by
      have := h p.1 p.2
      rw [mem_compl_iff, ← not_le] at this
      exact not_iff_not.1 this,
      fun h p t => by rw [mem_compl_iff, h, not_le]⟩
  rw [_root_.Manifold.IsBicollarBounding, hside, hzero, frontier_compl]
  constructor
  · rintro ⟨hl, hi, -, hf, hm⟩
    refine ⟨hi, hl, hm, ?_⟩
    rw [← hf, hD.frontier_eq, sdiff_sdiff_cancel_left interior_subset]
    exact isOpen_interior
  · rintro ⟨hi, hl, hm, ho⟩
    refine ⟨hl, hi, hD.isOpen_compl, ?_, hm⟩
    refine Subset.antisymm (fun x hx => ?_) ?_
    · by_contra hx'
      rw [hD.frontier_eq] at hx
      exact hx.2 (interior_maximal sdiff_subset ho ⟨hx.1, hx'⟩)
    · rintro _ ⟨⟨p, t⟩, rfl : t = 0, rfl⟩
      refine ⟨subset_closure ((hm (p, 0)).2 le_rfl), fun hint => ?_⟩
      have hc : Filter.Tendsto (fun s : ℝ => C (p, s)) (𝓝[<] 0) (𝓝 (C (p, 0))) :=
        ((hl.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
          0).mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs, hs'⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hint)).and
        self_mem_nhdsWithin).exists
      exact absurd ((hm (p, s)).1 hs) (not_le.2 hs')

end General

variable {d : ℕ} {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T]
  [IsManifold (𝓡 d) ∞ T]

/-- **The compact domains of Euclidean space with collared boundary agree**: a domain of the proofs
is an official domain in `ℝ^(d+1)`, with the same points and the same collar. -/
def collaredDomainEquiv :
    Canon.Manifold.CollaredDomain d T ≃
      CollaredDomain (𝓡 d) T (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1))) where
  toFun D :=
    { carrier := D.carrier
      collar := D.collarMap
      isCompact_carrier := D.isCompact_carrier
      isBicollarBounding_compl := (isBicollarBounding_compl_iff D.isCompact_carrier.isClosed).2
        ⟨D.injective_collarMap, D.isLocalDiffeomorph_collarMap, D.mem_carrier_iff, D.isOpen_diff⟩ }
  invFun D :=
    have h := (isBicollarBounding_compl_iff D.isCompact_carrier.isClosed).1
      D.isBicollarBounding_compl
    { carrier := D.carrier
      collarMap := D.collar
      isCompact_carrier := D.isCompact_carrier
      injective_collarMap := h.1
      isLocalDiffeomorph_collarMap := h.2.1
      mem_carrier_iff := h.2.2.1
      isOpen_diff := h.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The domain is unchanged. -/
@[simp]
theorem carrier_collaredDomainEquiv (D : Canon.Manifold.CollaredDomain d T) :
    (collaredDomainEquiv D).carrier = D.carrier :=
  rfl

/-- The collar is unchanged. -/
@[simp]
theorem collar_collaredDomainEquiv (D : Canon.Manifold.CollaredDomain d T) :
    (collaredDomainEquiv D).collar = D.collarMap :=
  rfl

end Published2.Links.Manifold
