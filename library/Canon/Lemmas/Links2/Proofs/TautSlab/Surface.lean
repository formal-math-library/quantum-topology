import Canon.Bridge.Proofs.Manifold3.SurfaceClass
import Canon.Bridge.Proofs.Surface.ChiMinusDiscs
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Closed surfaces without spheres

The Euler characteristic of a closed surface without sphere components is the negative of its
complexity.

## Main results

* `Published2.Links.TautSlab.hasEulerChar_neg`
-/

open Set Metric Topology

noncomputable section

namespace Published2.Links.TautSlab

/-- No component of the space is a sphere. -/
def HasNoSphere (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ x : S, IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A space homeomorphic to one without spheres has none. -/
theorem HasNoSphere.of_homeomorph (h : HasNoSphere S) (e : S ≃ₜ T) : HasNoSphere T := fun y => by
  refine ⟨fun E => (h (e.symm y)).false ?_⟩
  have himg : e '' connectedComponent (e.symm y) = connectedComponent y := by
    rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ _), image_univ,
      e.surjective.range_eq, connectedComponentIn_univ, e.apply_symm_apply]
  exact ((e.image _).trans (Homeomorph.setCongr himg)).trans E

/-- Two copies of a space have no spheres exactly when the space has none. -/
theorem hasNoSphere_prod_bool_iff : HasNoSphere (S × Bool) ↔ HasNoSphere S := by
  have key : ∀ (x : S) (b : Bool), Nonempty (connectedComponent (x, b) ≃ₜ connectedComponent x) :=
    fun x b => by
      rw [connectedComponent_prod, connectedComponent_eq_singleton b]
      exact ⟨{ toFun := fun p => ⟨p.1.1, p.2.1⟩
               invFun := fun p => ⟨(p.1, b), p.2, rfl⟩
               left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
               right_inv := fun p => rfl
               continuous_toFun := by fun_prop
               continuous_invFun := by fun_prop }⟩
  refine ⟨fun h x => ⟨fun E => ?_⟩, fun h p => ⟨fun E => ?_⟩⟩
  · obtain ⟨k⟩ := key x true
    exact (h (x, true)).false (k.trans E)
  · obtain ⟨k⟩ := key p.1 p.2
    exact (h p.1).false (k.symm.trans E)

/-- The components of a set, as subsets and as components of the subspace. -/
theorem hasNoSphere_coe_iff {A : Set S} : HasNoSphere A ↔
    ∀ x ∈ A, IsEmpty (connectedComponentIn A x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have key : ∀ x : A, connectedComponent x ≃ₜ connectedComponentIn A (x : S) := fun x =>
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)
  exact ⟨fun h x hx => ⟨fun E => (h ⟨x, hx⟩).false ((key ⟨x, hx⟩).trans E)⟩,
    fun h x => ⟨fun E => (h x x.2).false ((key x).symm.trans E)⟩⟩

/-- **Closed surfaces without spheres.** The Euler characteristic of a surface without boundary and
without sphere components is the negative of its complexity. -/
theorem hasEulerChar_neg {S : Type} [TopologicalSpace S] {c : ℕ} (h : Surface.HasChiMinus S c)
    (hp : ∀ x : S, Surface.IsPlanarAt x) (hs : HasNoSphere S) :
    Canon.HasEulerChar S (-(c : ℤ)) := by
  obtain ⟨hfin, χ, hχ, -, heq⟩ := h.exists_hasEulerChar_discs
  have hd : Surface.discComponents S = ∅ := eq_empty_of_forall_notMem fun Z ⟨x, hx, ⟨E⟩⟩ => by
    have hopen : IsOpen Z := by
      obtain ⟨k, C, g, n, hopen, -, hcover, htype, -⟩ := h
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ y))
      have := (htype j).connectedSpace
      rw [← hx] at hy ⊢
      rw [connectedComponent_eq hy]
      exact Filter.mem_of_superset ((hopen j).mem_nhds hj)
        ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hj)
    exact one_ne_zero (Surface.isOfType_closedBall_complex.eq_zero_of_forall_isPlanarAt fun z =>
      E.apply_symm_apply z ▸ (Surface.isPlanarAt_homeomorph_iff E).2
        ((Surface.isPlanarAt_subtype_iff hopen).1 (hp _)))
  rw [heq hs, hd, ncard_empty, Nat.cast_zero, add_zero] at hχ
  exact hχ

end Published2.Links.TautSlab
