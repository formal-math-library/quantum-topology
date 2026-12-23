/-
Operators with compact resolvent that are given on a domain of their own.
-/
import Canon.Lemmas.Links3.Analysis.CompactResolvent
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow

/-!
# Operators with compact resolvent that are given on a domain of their own

The proofs give an unbounded operator in a real Hilbert space by two bounded maps on a Banach space
`X`: the inclusion `j` of the domain and the operator `T`.  As an operator with domain the range of
`j` it has the official properties.

## Main results

* `Published3.Links.CompactResolvent.compactResolvent_iff`: the operators of the proofs are the
  self-adjoint operators with compact resolvent.
* `Published3.Links.CompactResolvent.isResolvent_toPMap_iff`: the resolvents.
-/

namespace Published3.Links.CompactResolvent

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The domain of the operator is the range of `j`. -/
theorem domain_toPMap : (toPMap j T).domain = j.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩

/-- The operator maps `j w` to `T w`. -/
theorem toPMap_apply (hj : Function.Injective j) (w : X) (hw : j w ∈ (toPMap j T).domain) :
    toPMap j T ⟨j w, hw⟩ = T w := by
  obtain ⟨v, hv⟩ := Submodule.mem_graph_toLinearPMap
    (g := LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗))) (by
      rintro _ ⟨v, rfl⟩ h
      exact (congrArg T (hj (h.trans (map_zero j).symm))).trans (map_zero T)) ⟨j w, hw⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hv
  exact h2.symm.trans (congrArg T (hj h1))

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The operators.**  The operators of the proofs are those on a compactly included domain that
are self-adjoint with compact resolvent. -/
theorem compactResolvent_iff :
    SpectralFlow.CompactResolvent j T ↔ IsCompactOperator j ∧ Function.Injective j ∧
      IsSelfAdjoint (toPMap j T) ∧ HasCompactResolvent (toPMap j T) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (isSelfAdjoint_and_hasCompactResolvent_iff h2 h1 domain_toPMap
      (toPMap_apply h2)).2 ⟨h3, h4⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := (isSelfAdjoint_and_hasCompactResolvent_iff h2 h1 domain_toPMap
      (toPMap_apply h2)).1 h3
    exact ⟨h1, h2, h4, h5⟩

/-- **The resolvents.**  The number `c` lies outside the spectrum exactly when `T - c j` is
bijective, and then the resolvent is the map of the proofs. -/
theorem isResolvent_toPMap_iff (hj : Function.Injective j) {c : ℝ} {R : 𝓗 →L[ℝ] 𝓗} :
    IsResolvent (toPMap j T) c R ↔ Function.Bijective (T - c • j) ∧ R = resolventMap j T c := by
  have hR (hc : Function.Bijective (T - c • j)) :=
    isResolvent_comp_inverse domain_toPMap (toPMap_apply hj) hc
  refine ⟨fun h => ?_, fun ⟨hc, h⟩ => h ▸ hR hc⟩
  have hd (w : X) : j w ∈ (toPMap j T).domain := domain_toPMap.ge ⟨w, rfl⟩
  have h1 (w : X) : R ((T - c • j) w) = j w := by
    have h2 := h.2 ⟨j w, hd w⟩
    rwa [toPMap_apply hj] at h2
  have hc : Function.Bijective (T - c • j) := by
    refine ⟨fun v w e => hj ?_, fun y => ?_⟩
    · rw [← h1, e, h1]
    · obtain ⟨hy, e⟩ := h.1 y
      obtain ⟨w, hw⟩ := domain_toPMap.le hy
      refine ⟨w, e ▸ ?_⟩
      have h2 : toPMap j T ⟨R y, hy⟩ = T w :=
        (congrArg (toPMap j T) (Subtype.ext hw.symm)).trans (toPMap_apply hj w (hd w))
      rw [h2, ← hw]
      rfl
  exact ⟨hc, h.unique (hR hc)⟩

end Published3.Links.CompactResolvent
