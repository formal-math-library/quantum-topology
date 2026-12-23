import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Compact sides with injective edge

The proofs about hierarchies ask of the side `{h ≥ 0}` of a level surface `{h = 0}` that each loop
in the surface that bounds a singular disc in the side is null-homotopic in the surface. This says
that the surface is π₁-injective in the side.

## Main results

* `Published2.Links.Hierarchy.hasInjectiveEdge_iff`: the two conditions are equivalent.
-/

open Set Metric Topology

noncomputable section

namespace Published2.Links.Hierarchy

variable {N : Type*} [TopologicalSpace N] {h : N → ℝ}

/-- The plane as the complex numbers. -/
abbrev plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The closed disc in the two planes. -/
def discEquiv : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  plane.toHomeomorph.subtype fun z => by simp

/-- **The edge of a side is injective if and only if the level surface is π₁-injective in the
side**, for every function `h`. -/
theorem hasInjectiveEdge_iff : Canon.Chartwise.HasInjectiveEdge h ↔
    Manifold3.IsPi1Injective {x : {x // 0 ≤ h x} | h x = 0} := by
  classical
  have hc : ∀ z : Circle, plane (z : ℂ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    simp [Circle.norm_coe]
  constructor
  · intro hinj
    refine Manifold3.isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
    have hs : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(discEquiv.symm ⟨p, sphere_subset_closedBall p.2⟩ : ℂ)‖ = 1 := fun p =>
      (plane.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 p.2)
    let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x = 0}) :=
      ⟨fun p => ⟨d (discEquiv.symm ⟨p, sphere_subset_closedBall p.2⟩), hb _ (hs p)⟩, by fun_prop⟩
    let F : EuclideanSpace ℝ (Fin 2) → N := fun p =>
      if hp : p ∈ closedBall 0 1 then d (discEquiv.symm ⟨p, hp⟩)
      else d ⟨0, mem_closedBall_self zero_le_one⟩
    have hF : ∀ p (hp : p ∈ closedBall 0 1), F p = d (discEquiv.symm ⟨p, hp⟩) := fun p hp =>
      dif_pos hp
    have hγ : γ.Nullhomotopic := hinj F γ
      (continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        (f := fun p => (d (discEquiv.symm p)).1) (by fun_prop) fun p => (hF p p.2).symm))
      (fun p hp => by rw [hF p hp]; exact (d _).2) fun p => (hF p _).symm
    let c : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨plane z, by simp [Circle.norm_coe]⟩, by fun_prop⟩
    obtain ⟨G, hG⟩ := Canon.exists_disc_extension_of_nullhomotopic (hγ.comp_left c)
    refine ⟨fun z => ⟨G (discEquiv z), (G (discEquiv z)).2.ge⟩, by fun_prop, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (G (discEquiv z)).2
    · refine Subtype.ext ((congrArg Subtype.val (hG (Circle.ofNormOne z hz) (hc _))).trans ?_)
      exact congrArg (fun w => (d w).1) (discEquiv.symm_apply_apply z)
  · intro hinj F γ hF hF0 hγ
    have hs : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        (discEquiv z : EuclideanSpace ℝ (Fin 2)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun z hz => mem_sphere_zero_iff_norm.2 ((plane.norm_map _).trans hz)
    obtain ⟨g, hg, hgS, hgd⟩ := hinj.exists_extension
      (fun z => ⟨F (discEquiv z), hF0 _ (discEquiv z).2⟩)
      ((hF.comp_continuous (by fun_prop) fun z => (discEquiv z).2).subtype_mk _)
      fun z hz => by
        have := (γ ⟨discEquiv z, hs z hz⟩).2
        rwa [hγ] at this
    let G : C(closedBall (0 : ℂ) 1, {x // h x = 0}) := ⟨fun z => ⟨g z, hgS ⟨z, rfl⟩⟩, by fun_prop⟩
    let i : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, closedBall (0 : ℂ) 1) :=
      ⟨fun p => discEquiv.symm ⟨p, sphere_subset_closedBall p.2⟩, by fun_prop⟩
    have hi : γ = G.comp i := ContinuousMap.ext fun p => Subtype.ext <| (hγ p).trans <| by
      refine Eq.trans ?_ (congrArg Subtype.val (hgd _ ?_)).symm
      · exact congrArg (fun q => F q.1)
          (discEquiv.apply_symm_apply ⟨p, sphere_subset_closedBall p.2⟩).symm
      · exact (plane.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 p.2)
    have := contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
    rw [hi]
    exact ((id_nullhomotopic _).comp_right G).comp_left i

end Published2.Links.Hierarchy

end
