/-
A class of first cohomology which vanishes on an open set and on disjoint further open sets.
-/
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.SingularCohomology.VanishUnion

/-!
# Vanishing of a first cohomology class on a space with disjoint parts

If a space is the union of an open set `U` and of disjoint open sets `V k`, each of which meets `U`
in a path-connected set, a class of first cohomology which vanishes on the loops of `U` and of each
`V k` is zero.

## Main results

* `FurtherTheory.FRSGluing.eq_zero_of_parts`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open SingularSimplex SingularCochain

universe u v w

namespace FurtherTheory.FRSGluing

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- **A class which vanishes on an open set and on disjoint open parts that meet it in
path-connected sets is zero.** -/
theorem eq_zero_of_parts {κ : Type*} {U : Set X} {V : κ → Set X} (hU : IsOpen U)
    (hV : ∀ k, IsOpen (V k)) (hcov : ∀ x, x ∈ U ∨ ∃ k, x ∈ V k)
    (hdisj : ∀ k l x, x ∈ V k → x ∈ V l → k = l) (hW : ∀ k, IsPathConnected (U ∩ V k))
    (c : singularCohomologyB R X A 1)
    (hcU : ∀ (x : X) (γ : Path x x), (∀ t, γ t ∈ U) → singularCohomologyB.evalLoop R A γ c = 0)
    (hcV : ∀ (k : κ) (x : X) (γ : Path x x), (∀ t, γ t ∈ V k) →
      singularCohomologyB.evalLoop R A γ c = 0) : c = 0 := by
  classical
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain X A 1) ∈ oneCocycles X A :=
    (mem_oneCocyclesSubmodule R).1 ((singularCocycles_one_eq R X A).le φ.2)
  obtain ⟨f, hf⟩ := exists_potential_of_forall_ofPath_eq_zero hφ hcU
  choose g hg using fun k => exists_potential_of_forall_ofPath_eq_zero hφ (hcV k)
  -- the potentials differ by a constant on each part
  have hg' : ∀ k, ∃ a, ∀ x ∈ U ∩ V k, g k x + a = f x := fun k => by
    obtain ⟨w, hw, hwj⟩ := hW k
    refine ⟨f w - g k w, fun x hx => ?_⟩
    have hj := hwj hx
    have h1 := hf _ _ hj.somePath fun t => (hj.somePath_mem t).1
    have h2 := hg k _ _ hj.somePath fun t => (hj.somePath_mem t).2
    have h3 := h1.symm.trans h2
    rw [sub_eq_iff_eq_add] at h3
    rw [h3]
    abel
  choose a ha using hg'
  let F : X → A := fun x =>
    if x ∈ U then f x else if h : ∃ k, x ∈ V k then g h.choose x + a h.choose else 0
  have hFU : ∀ x ∈ U, F x = f x := fun x hx => if_pos hx
  have hFV : ∀ k, ∀ x ∈ V k, F x = g k x + a k := fun k x hx => by
    by_cases hxU : x ∈ U
    · exact (if_pos hxU).trans (ha k x ⟨hxU, hx⟩).symm
    · have h : ∃ k, x ∈ V k := ⟨k, hx⟩
      refine (if_neg hxU).trans ((dif_pos h).trans ?_)
      rw [hdisj _ _ x h.choose_spec hx]
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero R X A _ fun x γ => ?_
  change (φ : singularCochain X A 1) (ofPath γ) = 0
  rw [map_ofPath_eq_sub_of_local hφ F (fun p => ?_) γ, sub_self]
  rcases hcov p with hp | ⟨k, hp⟩
  · refine ⟨U, hU.mem_nhds hp, fun y z δ hδ => ?_⟩
    rw [hf y z δ hδ, hFU y (δ.source ▸ hδ 0), hFU z (δ.target ▸ hδ 1)]
  · refine ⟨V k, (hV k).mem_nhds hp, fun y z δ hδ => ?_⟩
    rw [hg k y z δ hδ, hFV k y (δ.source ▸ hδ 0), hFV k z (δ.target ▸ hδ 1)]
    abel

end FurtherTheory.FRSGluing
