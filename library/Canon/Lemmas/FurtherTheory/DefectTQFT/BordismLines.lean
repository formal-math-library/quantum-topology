import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.StateSum.EndTriangles

/-!
# The state sum of graded lines on a triangulated bordism

* `FurtherTheory.BordismStateSum.existsUnique_iso_family`: the lines are the simple objects.
* `FurtherTheory.BordismStateSum.rank_relativeStateSum_sphere`: a bordism between 2-spheres has rank
  one.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
  DefectTQFT.Lines

universe u v

noncomputable section

namespace FurtherTheory.BordismStateSum

variable {k : Type u} [Field k] {G : Type v} [Group G] {n : ℕ} (f : Fin n ≃ G)

/-- Every simple object is one of the lines, once. -/
theorem existsUnique_iso_family (Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (hY : IsSimpleObject k Y) :
    ∃! i, Nonempty (Y ≅ (family k f i : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) := by
  obtain ⟨g, hg, hu⟩ := VecG.existsUnique_iso_single hY
  refine ⟨f.symm g, ?_, fun i hi => f.injective ((hu _ hi).trans (f.apply_symm_apply g).symm)⟩
  change Nonempty (Y ≅ VecG.single k _ (f (f.symm g)))
  rwa [f.apply_symm_apply]

/-- The squared dimensions of the lines add up to the order of the group. -/
theorem colourDim_family : colourDim k (family k f) Finset.univ = Nat.card G := by
  have h (i : Fin n) : PivotalCategoryB.scalarDim k (family k f i :
      VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) = 1 := by
    rw [VecG.scalarDim_eq]
    simp
  rw [colourDim_univ, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp [h, ← Nat.card_congr f]

variable [Finite G]

/-- **Bordisms between 2-spheres.**  Between two 2-spheres, each the boundary of a tetrahedron, the
state sum of a triangulated bordism has rank one. -/
theorem rank_relativeStateSum_sphere [CharZero k]
    {W : BordismB (BordismB.ClosedOrientedManifold.sphere 2)
      (BordismB.ClosedOrientedManifold.sphere 2)}
    (t : BordismTriangulation W SphereModel.surface SphereModel.surface) :
    (relativeStateSum k (family k f) Finset.univ
      t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      (t.toTriangulation.signedOrderings fun s => -t.sign s)
      SphereModel.surface.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) t.inVertex
      SphereModel.surface.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) t.outVertex).rank = 1 := by
  have hz : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1).1 0 = 0 := rfl
  have hcone : IsConeVertex
    SphereModel.surface.toTriangulation.complex.toPreAbstractSimplicialComplex
      (⟨0, Nat.succ_pos 3⟩ : Fin SphereModel.surface.toTriangulation.numVertices) := fun e he => by
    refine ⟨lt_of_le_of_ne (Fin.le_def.2 (Nat.zero_le _)) (Ne.symm he), ?_⟩
    refine ⟨Finset.insert_nonempty _ _, fun hu => ?_⟩
    exact absurd ((Finset.card_univ.symm.trans_le ((congrArg Finset.card hu).symm.trans_le
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))))) (by decide)
  exact rank_relativeStateSum_of_cobordism f
    ((colourDim_family f).trans_ne (Nat.cast_ne_zero.2 Nat.card_pos.ne')) t.isFundamentalCycle
    (f₀ := fun y => W.inCollar (⟨0, le_rfl⟩, y))
    (f₁ := fun y => W.outCollar (⟨0, le_rfl⟩, y))
    (fun z hz' => by
      rw [W.boundary_eq] at hz'
      rcases hz' with ⟨⟨r, y⟩, hr, rfl⟩ | ⟨⟨r, y⟩, hr, rfl⟩
      · refine Or.inl ⟨y, congrArg (fun r => W.inCollar (r, y)) ?_⟩
        exact Subtype.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact hr.symm)
      · refine Or.inr ⟨y, congrArg (fun r => W.outCollar (r, y)) ?_⟩
        exact Subtype.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact hr.symm))
    (W.disjoint_range.mono (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _))
    ⟨t.strictMono_inVertex.injective, fun _ _ h _ => t.strictMono_inVertex h, t.inVertex_mem⟩
    (fun y y' hy => t.inVertex_apply y y' _ hz hy)
    ⟨t.strictMono_outVertex.injective, fun _ _ h _ => t.strictMono_outVertex h, t.outVertex_mem⟩
    (fun y y' hy => t.outVertex_apply y y' _ hz hy) hcone hcone

end FurtherTheory.BordismStateSum

end
