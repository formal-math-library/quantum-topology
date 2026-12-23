import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Graph.PlanarRotation

/-!
# Planar multigraphs and face potentials

`Graph.IsPlanar` asks for a rotation system whose orbit counts satisfy Euler's formula on every
component.  For the rotation and the flip of a finite multigraph this count says that the
combinatorial map has genus zero, which is the same as every rational one-cycle having a face
potential (`CombinatorialMapB.HasFacePotentials`), a form that is carried through changes of
the map without counting orbits.  This file passes between the two:

* `Graph.isPlanar_of_hasFacePotentials`: a multigraph is planar as soon as a finite type in
  bijection with its darts carries a rotation system with face potentials (the certificate
  `Graph.isPlanar_of_dartEquiv` with the count replaced by the potentials);
* `Graph.IsPlanar.exists_hasFacePotentials`: a planar multigraph has a rotation system with
  face potentials on its own darts.
-/

namespace Graph

open CombinatorialMapB Equiv

variable {α β : Type*}

/-- The flip of the darts of a multigraph is an involution. -/
theorem dartFlip_apply_dartFlip (G : Graph α β) (d : ↥G.edgeSet × Bool) :
    G.dartFlip (G.dartFlip d) = d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- The flip of the darts of a multigraph has no fixed point. -/
theorem dartFlip_apply_ne (G : Graph α β) (d : ↥G.edgeSet × Bool) : G.dartFlip d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)

/-- In a rotation system the bases of a dart and of its flip are the two ends of the edge of
the dart. -/
theorem IsRotationSystem.isLink_dartFlip {G : Graph α β} {base : ↥G.edgeSet × Bool → α}
    {σ : Perm (↥G.edgeSet × Bool)} (h : G.IsRotationSystem base σ) (d : ↥G.edgeSet × Bool) :
    G.IsLink d.1 (base d) (base (G.dartFlip d)) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact h.1 e
  · exact (h.1 e).symm

/-- **Planarity from face potentials.**  A multigraph with finitely many vertices is planar as
soon as some finite type `D` in bijection with its darts carries a rotation `σ`, a flip `τ` and a
base map that form a rotation system of genus zero, in the form that every one-cycle of the map
`(σ, τ)` has a face potential. -/
theorem isPlanar_of_hasFacePotentials (G : Graph α β) (hV : G.vertexSet.Finite) {D : Type*}
    [Fintype D] (e : D ≃ ↥G.edgeSet × Bool) (σ τ : Perm D) (base : D → α)
    (hflip : ∀ d, e (τ d) = G.dartFlip (e d))
    (hlink : ∀ d, G.IsLink (e d).1 (base d) (base (τ d)))
    (hbase : ∀ d, base (σ d) = base d)
    (hcyc : ∀ d d', base d = base d' → σ.SameCycle d d')
    (h : HasFacePotentials σ τ) : G.IsPlanar := by
  classical
  have hτ : ∀ d, τ (τ d) = d := fun d => e.injective (by
    rw [hflip, hflip, dartFlip_apply_dartFlip])
  have hτ' : ∀ d, τ d ≠ d := fun d hd => G.dartFlip_apply_ne (e d) (by rw [← hflip, hd])
  have heuler := (hasFacePotentials_iff_euler σ τ hτ hτ').1 h
  have hα : G.dartFlip = e.permCongr τ := by
    ext1 d
    rw [Equiv.permCongr_apply, hflip, Equiv.apply_symm_apply]
  have h4 : numOrbits ({τ} : Set (Perm D)) = G.edgeSet.ncard := by
    have h5 : ({G.dartFlip} : Set (Perm (↥G.edgeSet × Bool))) = e.permCongr '' {τ} := by
      rw [Set.image_singleton, hα]
    rw [← numOrbits_image_permCongr e, ← h5, ← Nat.card_coe_set_eq]
    exact numOrbits_prodCongr_boolNot ↥G.edgeSet
  exact isPlanar_of_dartEquiv G hV e σ τ base hflip hlink hbase hcyc (by rw [heuler, h4])

/-- **Face potentials from planarity.**  A planar multigraph has a rotation system of genus
zero, in the form that every one-cycle of the rotation and the flip has a face potential. -/
theorem IsPlanar.exists_hasFacePotentials {G : Graph α β} (h : G.IsPlanar)
    [Fintype (↥G.edgeSet × Bool)] :
    ∃ (base : ↥G.edgeSet × Bool → α) (σ : Perm (↥G.edgeSet × Bool)),
      G.IsRotationSystem base σ ∧ HasFacePotentials σ G.dartFlip := by
  classical
  obtain ⟨-, -, base, σ, hrot, heq⟩ := h
  refine ⟨base, σ, hrot, (hasFacePotentials_iff_euler σ G.dartFlip G.dartFlip_apply_dartFlip
    G.dartFlip_apply_ne).2 ?_⟩
  have h1 : numOrbits ({G.dartFlip} : Set (Perm (↥G.edgeSet × Bool))) = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact numOrbits_prodCongr_boolNot ↥G.edgeSet
  rw [h1]
  exact heq

end Graph
