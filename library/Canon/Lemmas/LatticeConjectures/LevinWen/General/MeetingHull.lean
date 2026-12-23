import Canon.Lemmas.LatticeConjectures.LevinWen.General.Region
import Canon.Lemmas.LatticeConjectures.Surface.Hull

/-!
# The hull and the inner vertices of a set of sites in a disc

When the faces that meet a set `A` of edges and vertices lie in a disc, a hull of these faces
exists, and the ends of the edges in `A` and the vertices in `A` have all their corners in it.

## Main definitions

* `LatticeConjectures.LevinWenNet.innerVerts`: the vertices with all corners in a set of faces.

## Main results

* `LatticeConjectures.LevinWenNet.exists_meetingHull`
-/

namespace LatticeConjectures.LevinWenNet

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [DecidableEq F]
  (Γ : CombinatorialMapB D V E F)

/-- The vertices of a region all of whose corners lie in its faces. -/
def innerVerts (H : Finset F) : Finset V :=
  (regionVerts Γ H).filter fun v => ∀ d, Γ.vert d = v → Γ.face d ∈ H

variable {Γ}

omit [Fintype V] [DecidableEq D] in
/-- An inner vertex belongs to the region. -/
theorem innerVerts_subset (H : Finset F) : innerVerts Γ H ⊆ regionVerts Γ H :=
  Finset.filter_subset _ _

omit [Fintype V] [DecidableEq D] in
/-- A corner at an inner vertex lies in the faces of the region. -/
theorem face_mem_of_mem_innerVerts {H : Finset F} {d : D} (hd : Γ.vert d ∈ innerVerts Γ H) :
    Γ.face d ∈ H :=
  (Finset.mem_filter.1 hd).2 d rfl

omit [Fintype V] [DecidableEq D] in
/-- **The hull of a set of sites in a disc**, with the sites at inner vertices. -/
theorem exists_meetingHull [Fintype F] (hΓ : Γ.IsTrivalent) (A : Set (E ⊕ V))
    (hA : Γ.LiesInDisc {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
      (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)}) :
    ∃ H : Finset F,
      (∀ d, Γ.face d ∈ (H : Set F) →
        ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ (H : Set F)) ∧
      (∀ z : D → ZMod 2, (∀ d, z (Γ.flip d) = z d) →
        (∀ d, z d ≠ 0 → Γ.face d ∈ (H : Set F) ∨ Γ.face (Γ.flip d) ∈ (H : Set F)) →
        (∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) →
        ∃ m : F → ZMod 2, (∀ p, p ∉ (H : Set F) → m p = 0) ∧
          ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d))) ∧
      (∀ d, Sum.inl (Γ.edge d) ∈ A → Γ.vert d ∈ innerVerts Γ H) ∧
      ∀ v, Sum.inr v ∈ A → v ∈ innerVerts Γ H := by
  classical
  obtain ⟨H₀, hS, hout, -, hcyc⟩ := Surface.exists_hull hΓ hA
  refine ⟨H₀.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.coe_toFinset] using hout
  · simpa only [Set.coe_toFinset] using hcyc
  have key : ∀ d, (Sum.inl (Γ.edge d) ∈ A ∨ Sum.inr (Γ.vert d) ∈ A) →
      Γ.vert d ∈ innerVerts Γ H₀.toFinset := by
    intro d hd
    have hcorner : ∀ x, Γ.vert x = Γ.vert d → Γ.face x ∈ H₀ := fun x hx =>
      hS ⟨x, d, rfl, hx.symm, hx.symm ▸ hd⟩
    refine Finset.mem_filter.2 ⟨?_, fun x hx => Set.mem_toFinset.2 (hcorner x hx)⟩
    exact Finset.mem_image.2
      ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.mem_toFinset.2 (hcorner d rfl)⟩, rfl⟩
  refine ⟨fun d hd => key d (Or.inl hd), fun v hv => ?_⟩
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  exact key d (Or.inr hv)

end LatticeConjectures.LevinWenNet
