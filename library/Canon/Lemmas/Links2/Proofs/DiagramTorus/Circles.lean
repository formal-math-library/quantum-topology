/-
The tori of a pointed diagram in the proofs and the official torus of a family of curves.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting

/-!
# The tori of a pointed diagram

The official torus `HeegaardFloer.torus` is defined for any family of subsets of a surface.  The
proofs use the two tori of a pointed diagram, `FloerAnalysis.TR.lowerTorus` and
`FloerAnalysis.TR.upperTorus`.  These are the official tori of the two families of circles, in any
order, and of no other family of disjoint nonempty sets.

## Main statements

* `Published2.Links.DiagramTorus.torus_eq_lowerTorus_iff`: the lower circles.
* `Published2.Links.DiagramTorus.torus_eq_upperTorus_iff`: the upper circles.
-/

open Function HeegaardFloer Set

namespace Published2.Links.DiagramTorus

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {γ δ : Fin d → Set S}

/-- A tuple lies in the torus of a family exactly when its entries lie, in some order, in the sets
of the family. -/
theorem mk_mem_torus_iff (γ : Fin d → Set S) (p : Fin d → S) :
    SymmetricProductSpace.mk p ∈ torus γ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k, p (σ k) ∈ γ k := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 h.symm
    exact ⟨σ, hq⟩
  · rintro ⟨σ, h⟩
    exact ⟨p ∘ σ, h, ((SymmetricProductSpace.mk_eq_mk_iff p _).2 ⟨σ, rfl⟩).symm⟩

/-- The torus of a family does not depend on its order. -/
theorem torus_comp_perm (γ : Fin d → Set S) (σ : Equiv.Perm (Fin d)) :
    torus (γ ∘ σ) = torus γ := by
  ext x
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  rw [mk_mem_torus_iff, mk_mem_torus_iff]
  exact ⟨fun ⟨τ, h⟩ => ⟨σ.symm.trans τ, fun k => by simpa using h (σ.symm k)⟩,
    fun ⟨τ, h⟩ => ⟨σ.trans τ, fun k => h (σ k)⟩⟩

/-- If the torus of a family of nonempty sets lies in the torus of a family of disjoint sets, then
the sets of the first family lie, in some order, in those of the second. -/
theorem exists_perm_subset (hγ : Pairwise (Disjoint on γ)) (hδ : ∀ k, (δ k).Nonempty)
    (h : torus δ ⊆ torus γ) : ∃ σ : Equiv.Perm (Fin d), ∀ k, δ (σ k) ⊆ γ k := by
  choose p hp using hδ
  obtain ⟨σ, hσ⟩ := (mk_mem_torus_iff γ p).1 (h ⟨p, hp, rfl⟩)
  refine ⟨σ, fun k x hx => ?_⟩
  obtain ⟨τ, hτ⟩ := (mk_mem_torus_iff γ (update p (σ k) x)).1
    (h ⟨_, fun j => by
      obtain rfl | hj := eq_or_ne j (σ k)
      exacts [by rwa [update_self], by rw [update_of_ne hj]; exact hp j], rfl⟩)
  have hj : ∀ j ≠ k, τ.symm (σ j) = j := fun j hj => by
    by_contra hne
    refine disjoint_left.1 (hγ hne) (hτ (τ.symm (σ j))) ?_
    rw [τ.apply_symm_apply, update_of_ne (σ.injective.ne hj)]
    exact hσ j
  have hk : τ.symm (σ k) = k := by
    by_contra hne
    exact hne (σ.injective (τ.symm.injective (hj _ hne)))
  have := hτ k
  rwa [← τ.eq_symm_apply.1 hk.symm, update_self] at this

/-- Two families of disjoint nonempty sets have the same torus exactly when they differ by their
order. -/
theorem torus_eq_torus_iff (hγ : Pairwise (Disjoint on γ)) (hγ' : ∀ k, (γ k).Nonempty)
    (hδ : Pairwise (Disjoint on δ)) (hδ' : ∀ k, (δ k).Nonempty) :
    torus γ = torus δ ↔ ∃ σ : Equiv.Perm (Fin d), ∀ k, γ k = δ (σ k) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_subset hγ hδ' h.ge
    obtain ⟨τ, hτ⟩ := exists_perm_subset hδ hγ' h.le
    refine ⟨σ, fun k => Subset.antisymm ?_ (hσ k)⟩
    have hk : τ (σ k) = k := by
      by_contra hne
      obtain ⟨x, hx⟩ := hγ' (τ (σ k))
      exact disjoint_left.1 (hγ hne) hx (hσ k (hτ (σ k) hx))
    exact (congrArg γ hk).ge.trans (hτ (σ k))
  · rintro ⟨σ, h⟩
    obtain rfl : γ = δ ∘ σ := funext h
    exact torus_comp_perm δ σ

/-- **The torus of the lower circles.**  The official torus of a family of disjoint nonempty subsets
of the surface of a pointed diagram is the torus of the lower circles in the proofs exactly when
the family consists of the lower circles, in some order. -/
theorem torus_eq_lowerTorus_iff (D : FloerAnalysis.PointedDiagram) {γ : Fin D.d → Set D.Surface}
    (hγ : Pairwise (Disjoint on γ)) (hγ' : ∀ k, (γ k).Nonempty) :
    torus γ = FloerAnalysis.TR.lowerTorus D ↔
      ∃ σ : Equiv.Perm (Fin D.d), ∀ k, γ k = range (D.lower (σ k)) :=
  torus_eq_torus_iff hγ hγ' (fun _ _ h => D.lower_disjoint h) fun _ => range_nonempty _

/-- **The torus of the upper circles.**  The official torus of a family of disjoint nonempty subsets
of the surface of a pointed diagram is the torus of the upper circles in the proofs exactly when
the family consists of the upper circles, in some order. -/
theorem torus_eq_upperTorus_iff (D : FloerAnalysis.PointedDiagram) {γ : Fin D.d → Set D.Surface}
    (hγ : Pairwise (Disjoint on γ)) (hγ' : ∀ k, (γ k).Nonempty) :
    torus γ = FloerAnalysis.TR.upperTorus D ↔
      ∃ σ : Equiv.Perm (Fin D.d), ∀ k, γ k = range (D.upper (σ k)) :=
  torus_eq_torus_iff hγ hγ' (fun _ _ h => D.upper_disjoint h) fun _ => range_nonempty _

end Published2.Links.DiagramTorus
