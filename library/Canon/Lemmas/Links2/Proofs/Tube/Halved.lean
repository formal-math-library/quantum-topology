/-
The tubes of the proofs, which have a collar, are the halved official tubes.
-/
import Canon.Bridge.Proofs.Knot.HalvedTube

/-!
# Tubes with a collar

The proofs call a map of the solid torus `S¹ × D²` into a space a tube if it extends to an open
embedding of `S¹ × ℂ`.  The official tubes `Knot.IsTube` are topological embeddings of the solid
torus that cover a neighbourhood of the core.  Every tube of the proofs is an official tube of its
core.  Conversely the tubes of the proofs are exactly the official tubes that have been given half
their thickness: in a 3-manifold for every official tube, and in any space for the official tubes
that map the open solid torus onto an open set.

## Main results

* `Published2.Links.Tube.isTube_iff_exists_halved`: the comparison in any space.
* `Published2.Links.Tube.isTube_iff_exists_halved_of_chartedSpace`: the comparison in a 3-manifold.
* `Published2.Links.Tube.isTube_id_and_not_isTube_id`: an official tube without a collar.
-/

open Set Metric Topology

namespace Published2.Links.Tube

variable {X : Type*} [TopologicalSpace X] {τ : Canon.SolidTorus → X}

/-- A map of the solid torus into a space is a tube in the sense of the proofs exactly when it is an
official tube of its core, with open image of the open solid torus, that has been given half its
thickness. -/
theorem isTube_iff_exists_halved :
    Canon.IsTube τ ↔ ∃ ν : Canon.SolidTorus → X, Knot.IsTube (Canon.tubeCore τ) ν ∧
      IsOpen (ν '' {p | ‖(p.2 : ℂ)‖ < 1}) ∧ τ = ν ∘ Manifold3.solidTorusShrink := by
  constructor
  · rintro ⟨f, hf, hτ⟩
    let e : Circle × ℂ ≃ₜ Circle × ℂ :=
      (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ 2 two_ne_zero)
    let ν : Canon.SolidTorus → X := fun p => f (e (p.1, p.2))
    have hν : Canon.IsTube ν := ⟨f ∘ e, hf.comp e.isOpenEmbedding, fun _ => rfl⟩
    have hcore : Canon.tubeCore ν = Canon.tubeCore τ := by
      refine congrArg range (funext fun z => ?_)
      show f (z, 2 * 0) = τ (z, 0)
      rw [hτ, mul_zero]
      rfl
    refine ⟨ν, hcore ▸ Knot.isTube_of_isTube hν, ?_, funext fun p => ?_⟩
    · have h : ν '' {p | ‖(p.2 : ℂ)‖ < 1} = f ∘ e '' {p | ‖p.2‖ < 1} := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1, p.2), hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
      rw [h]
      exact (hf.comp e.isOpenEmbedding).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    · rw [hτ]
      refine congrArg f (Prod.ext rfl ?_)
      show (p.2 : ℂ) = 2 * ((p.2 : ℂ) / 2)
      ring
  · rintro ⟨ν, hν, hopen, rfl⟩
    exact Knot.isTubeBridge_comp_solidTorusShrink hν.1 hopen

/-- In a 3-manifold a map of the solid torus is a tube in the sense of the proofs exactly when it is
an official tube of its core that has been given half its thickness. -/
theorem isTube_iff_exists_halved_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] :
    Canon.IsTube τ ↔ ∃ ν : Canon.SolidTorus → X, Knot.IsTube (Canon.tubeCore τ) ν ∧
      τ = ν ∘ Manifold3.solidTorusShrink := by
  rw [isTube_iff_exists_halved]
  exact exists_congr fun ν => and_congr_right fun h =>
    and_iff_right (Knot.isOpen_image_openSolidTorus_of_chartedSpace h.1.continuous h.1.injective)

/-- The halving is necessary: the identity of the solid torus is an official tube of the core
circle, but no tube in the sense of the proofs, because it has no collar. -/
theorem isTube_id_and_not_isTube_id :
    Knot.IsTube {p : Canon.SolidTorus | (p.2 : ℂ) = 0} id ∧
      ¬ Canon.IsTube (id : Canon.SolidTorus → Canon.SolidTorus) := by
  refine ⟨⟨IsEmbedding.id, image_id _, by rw [range_id]; exact Filter.univ_mem⟩, ?_⟩
  rintro ⟨f, hf, h⟩
  have h2 : f (1, 2) = f ((f (1, 2)).1, (f (1, 2)).2) := h (f (1, 2))
  have h3 : (2 : ℂ) = ((f (1, 2)).2 : ℂ) := congrArg Prod.snd (hf.injective h2)
  have h4 := mem_closedBall_zero_iff.1 (f (1, 2)).2.2
  rw [← h3, Complex.norm_ofNat] at h4
  norm_num at h4

end Published2.Links.Tube
