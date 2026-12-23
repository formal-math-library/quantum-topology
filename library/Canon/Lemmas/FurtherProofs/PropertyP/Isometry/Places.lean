/-
Insertions at places on diffeomorphic framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Reindex
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Insertions

/-!
# Places and diffeomorphisms

A diffeomorphism carries insertions at places to insertions at the images of the places.

## Main result

* `FurtherProofs.PropertyP.Insertions.IsAt.push`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Insertions at places** are carried to insertions at the images of the places. -/
theorem Insertions.IsAt.push {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x} {φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y}
    (h : IsFrameDiffeo G e' Y.frame φ)
    (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ)
    {l : List (Place X)} {l' : List (Place Y)} (σ : Fin l'.length ≃ Fin l.length)
    (hσ : ∀ i, Place.IsImage φ (l.get (σ i)) (l'.get i)) {κ : Type}
    {C : Insertions X.frame G (Fin l.length) κ ℂ} (hC : C.IsAt l) :
    ((C.push h X.isLocalFrameOn he').reindex σ).IsAt l' where
  smul_mem_region := fun i g (x : Y) hx => by
    show φ.symm (g • x) ∈ C.region (σ i)
    rw [h.symm_smul]
    exact hC.smul_mem_region _ g hx
  smul_mem_domain := fun i g (x : Y) hx => by
    show φ.symm (g • x) ∈ C.domain (σ i)
    rw [h.symm_smul]
    exact hC.smul_mem_domain _ g hx
  domain_subset := fun i (x : Y) hx => by
    rw [(hσ i).region_eq]
    exact ⟨φ.symm x, hC.domain_subset _ hx, φ.apply_symm_apply x⟩
  zeros_subset := fun i (x : Y) ⟨h1, h2⟩ => by
    rw [(hσ i).region_eq] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    have h3 : y ∈ C.domain (σ i) := hC.zeros_subset _ ⟨hy, ((hσ i).apply_eq y hy).symm.trans h2⟩
    exact (congrArg (· ∈ C.domain (σ i)) (φ.symm_apply_apply y)).mpr h3
  apply_smul := fun i g (x : Y) hx => by
    show C.place (σ i) (φ.symm (g • x)) = C.place (σ i) (φ.symm x)
    rw [h.symm_smul]
    exact hC.apply_smul _ g hx
  isCompact := fun i => by
    have h1 : {z : ℝ × Y | z.1 ∈ Icc 0 1 ∧ φ.symm z.2 ∈ C.domain (σ i) ∧
        (1 - z.1) • (l'.get i).toFun z.2 + z.1 • C.place (σ i) (φ.symm z.2) = 0} =
        Prod.map id φ '' {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ C.domain (σ i) ∧
          (1 - z.1) • (l.get (σ i)).toFun z.2 + z.1 • C.place (σ i) z.2 = 0} := by
      refine Subset.antisymm (fun z hz => ⟨(z.1, φ.symm z.2), ⟨hz.1, hz.2.1, ?_⟩,
        Prod.ext rfl (φ.apply_symm_apply z.2)⟩) ?_
      · rw [← (hσ i).apply_eq (φ.symm z.2) (hC.domain_subset _ hz.2.1), φ.apply_symm_apply]
        exact hz.2.2
      · rintro _ ⟨⟨t, x⟩, ⟨h2, h3, h4⟩, rfl⟩
        refine ⟨h2, by simpa using h3, ?_⟩
        simp only [Prod.map_apply, id_eq, φ.symm_apply_apply,
          (hσ i).apply_eq x (hC.domain_subset _ h3)]
        exact h4
    exact h1 ▸ (hC.isCompact (σ i)).image (continuous_id.prodMap φ.continuous)
  disjoint_domain := fun hij => (hC.disjoint_domain (σ.injective.ne hij)).preimage _
  disjoint_region := fun hij => (hC.disjoint_region (σ.injective.ne hij)).preimage _

end FurtherProofs.PropertyP
