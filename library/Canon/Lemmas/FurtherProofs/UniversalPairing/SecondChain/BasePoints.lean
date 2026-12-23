/-
The subgroups that belong to a subspace, at different base points.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Extension

/-!
# The subgroups of a subspace at different base points

The subgroups of the fundamental group of a space `P` that belong to a map to `P` do not depend on
the base point, up to the isomorphism along a path.  So if the path classes of two spaces between
points of a surface correspond, and the subgroups of two maps correspond at one point of the
surface, then they do so at all points of the same component.  In the same way a correspondence of
path classes extends one for smaller spaces, if it does so at one point of each component.

## Main results

* `UniversalPairing.map_mem_arcSubgroups_iff`: the change of the base point.
* `UniversalPairing.ArcEquiv.map_mem_arcSubgroups_iff_of_path`: corresponding subgroups.
* `UniversalPairing.ArcEquiv.extends_of_forall`: extensions.
-/

open CategoryTheory Function

noncomputable section

namespace UniversalPairing

section Point

variable {E P : Type*} [TopologicalSpace E] [TopologicalSpace P] {e : C(E, P)} {x y : P}

/-- The isomorphism along a path, with arrows of the fundamental groupoid. -/
theorem peripheral_id (γ : Path x y) (c : FundamentalGroup P y) :
    peripheral (.id P) (s := y) γ c = pathArrow γ ≫ c ≫ pathArrow γ.symm := by
  obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  rfl

/-- The isomorphism along a path, and back. -/
theorem peripheral_symm_peripheral (γ : Path x y) (c : FundamentalGroup P y) :
    peripheral (.id P) (s := x) γ.symm (peripheral (.id P) (s := y) γ c) = c := by
  have h : pathArrow γ.symm = inv (pathArrow γ) := Groupoid.inv_eq_inv (pathArrow γ)
  rw [peripheral_id, peripheral_id, γ.symm_symm, h]
  simp

/-- The subgroups that belong to a map, at another base point. -/
theorem map_mem_arcSubgroups_of_path (γ : Path x y) {D : Subgroup (FundamentalGroup P y)}
    (hD : D ∈ arcSubgroups e y) :
    D.map (peripheral (.id P) (s := y) γ) ∈ arcSubgroups e x := by
  obtain ⟨z, δ, rfl⟩ := hD
  refine ⟨z, γ.trans δ, ?_⟩
  rw [MonoidHom.map_range]
  exact congrArg MonoidHom.range (MonoidHom.ext fun c => peripheral_peripheral e (.id P) γ δ c)

/-- **The subgroups that belong to a map do not depend on the base point.** -/
theorem map_mem_arcSubgroups_iff (γ : Path x y) {D : Subgroup (FundamentalGroup P y)} :
    D.map (peripheral (.id P) (s := y) γ) ∈ arcSubgroups e x ↔ D ∈ arcSubgroups e y := by
  refine ⟨fun h => ?_, map_mem_arcSubgroups_of_path γ⟩
  have h1 := map_mem_arcSubgroups_of_path γ.symm h
  rwa [Subgroup.map_map, show (peripheral (.id P) (s := x) γ.symm).comp
    (peripheral (.id P) (s := y) γ) = .id _ from
      MonoidHom.ext (peripheral_symm_peripheral γ), Subgroup.map_id] at h1

end Point

namespace ArcEquiv

variable {S O O' E E' : Type} [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace O']
  [TopologicalSpace E] [TopologicalSpace E'] {σ : C(S, O)} {σ' : C(S, O')} (φ : ArcEquiv σ σ')

/-- The correspondence of the loops at different points. -/
theorem groupEquiv_peripheral {s t : S} (β : Path s t) (c : FundamentalGroup O (σ t)) :
    φ.groupEquiv s (peripheral (.id O) (s := σ t) (β.map σ.continuous) c) =
      peripheral (.id O') (s := σ' t) (β.map σ'.continuous) (φ.groupEquiv t c) := by
  rw [peripheral_id, peripheral_id]
  have h1 : φ.toEquiv s s (pathArrow (β.map σ.continuous) ≫ c ≫
      pathArrow (β.symm.map σ.continuous)) = pathArrow (β.map σ'.continuous) ≫
        φ.toEquiv t t c ≫ pathArrow (β.symm.map σ'.continuous) := by
    rw [φ.map_comp, φ.map_comp, φ.map_boundary, φ.map_boundary]
  exact h1

/-- **Corresponding subgroups at different points.** -/
theorem map_mem_arcSubgroups_iff_of_path {e : C(E, O)} {e' : C(E', O')} {s t : S} (β : Path s t)
    (h : ∀ D, D.map (φ.groupEquiv s).toMonoidHom ∈ arcSubgroups e' (σ' s) ↔
      D ∈ arcSubgroups e (σ s)) (D : Subgroup (FundamentalGroup O (σ t))) :
    D.map (φ.groupEquiv t).toMonoidHom ∈ arcSubgroups e' (σ' t) ↔ D ∈ arcSubgroups e (σ t) := by
  rw [← map_mem_arcSubgroups_iff (β.map σ.continuous),
    ← map_mem_arcSubgroups_iff (β.map σ'.continuous), ← h, Subgroup.map_map, Subgroup.map_map]
  exact iff_of_eq (congrArg (fun f => D.map f ∈ arcSubgroups e' (σ' s))
    (MonoidHom.ext fun c => (φ.groupEquiv_peripheral β c).symm))

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {ε : C(O, P)} {ε' : C(O', P')}

/-- **Extensions** are determined at one point of each component of the surface. -/
theorem extends_of_forall {I : Type*} {o : I → S} (ho : ∀ s, ∃ k, Joined (o k) s)
    {ψ : ArcEquiv (ε.comp σ) (ε'.comp σ')}
    (h : ∀ k l (p : Path (σ (o k)) (σ (o l))) (p' : Path (σ' (o k)) (σ' (o l))),
      φ.toEquiv (o k) (o l) (pathArrow p) = pathArrow p' →
        ψ.toEquiv (o k) (o l) (pathArrow (p.map ε.continuous)) =
          pathArrow (p'.map ε'.continuous)) : ψ.Extends φ := by
  intro s t p p' hp
  obtain ⟨k, ⟨β⟩⟩ := ho s
  obtain ⟨l, ⟨γ⟩⟩ := ho t
  have h1 := h k l ((β.map σ.continuous).trans (p.trans (γ.symm.map σ.continuous)))
    ((β.map σ'.continuous).trans (p'.trans (γ.symm.map σ'.continuous))) (by
      rw [pathArrow_trans, pathArrow_trans, pathArrow_trans, pathArrow_trans, φ.map_comp,
        φ.map_comp, φ.map_boundary, φ.map_boundary, hp])
  rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans, pathArrow_trans,
    pathArrow_trans, pathArrow_trans, pathArrow_trans] at h1
  have h2 := (ψ.map_comp (pathArrow (β.map (ε.comp σ).continuous))
    (pathArrow (p.map ε.continuous) ≫ pathArrow (γ.symm.map (ε.comp σ).continuous))).symm.trans h1
  rw [ψ.map_comp, ψ.map_boundary, ψ.map_boundary] at h2
  exact (cancel_mono _).1 ((cancel_epi _).1 h2)

end ArcEquiv

end UniversalPairing
