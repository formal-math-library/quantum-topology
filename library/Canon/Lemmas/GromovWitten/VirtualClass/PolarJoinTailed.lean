/-
The domain of a polar map as a stable curve with spheres attached.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.MarkedTails

/-!
# The domain of a polar map

A polar map that comes from a function on a stable curve has this curve with spheres attached as its
domain.

## Main results

* `GromovWitten.IsPolarJoin.isTailed`
-/

open Function Set OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
  {j : Fin n → OnePoint ℂ → P.curve.carrier}

/-- **The domain of the polar map** is the stable curve with spheres attached. -/
theorem IsPolarJoin.isTailed (h : IsPolarJoin C x f P t i j) :
    P.curve.IsTailed C i {k | (x k).1 = 0} fun k => j k ((0 : ℂ) : OnePoint ℂ) := by
  have hK (k) (hk : (x k).1 = 0) : connectedComponent (P.curve.mark k) = range (j k) := by
    rw [h.mark_sphere k hk, h.connectedComponent_sphere hk]
  refine ⟨h.curve.1, h.curve.2, ?_, fun k hk => ?_, fun k hk => ?_, h.mark_curve, ?_⟩
  · refine Eq.trans ?_ (iUnion₂_congr hK).symm
    ext y
    obtain ⟨y | ⟨⟨k, hk⟩, w⟩, rfl⟩ := h.bijective.2 y
    · refine iff_of_false (not_not.2 (mem_range_self y)) fun hy => ?_
      obtain ⟨k, hk, w, hw⟩ := mem_iUnion₂.1 hy
      exact h.sphere_ne_curve hk w y hw
    · exact iff_of_true (fun ⟨y, hy⟩ => h.sphere_ne_curve hk w y hy.symm)
        (mem_iUnion₂.2 ⟨k, hk, w, rfl⟩)
  · rw [hK k hk]
    exact genus_eq_zero_of_homeomorph (h.sphere k hk).2.isEmbedding.toHomeomorph.symm
  · rw [hK k hk, h.mark_sphere k hk]
    refine (h.specialSet_inter_range_subset hk).antisymm (insert_subset ⟨.inl ?_, mem_range_self _⟩
      (singleton_subset_iff.2 ⟨.inr ⟨k, h.mark_sphere k hk⟩, mem_range_self _⟩))
    exact P.curve.mem_branchSet_iff_exists_pair.2
      ⟨_, (h.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩), Sym2.mem_mk_right _ _⟩
  · ext z
    rw [h.mem_nodePairs]
    exact or_congr_right (exists_congr fun k => and_congr_right fun _ => eq_comm)

end GromovWitten
