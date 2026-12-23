/-
Triangulated cylinders over X-surfaces.
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarEnds
import Canon.Lemmas.Manifold.FundamentalCycleRigid

/-!
# Triangulated cylinders

* `Published3.exists_cylinderTriangulation`: a triangulation of a surface extends to one of its
  cylinder that is the same at both ends.
-/

open DefectTQFT HQFT HQFT.StateSum PreAbstractSimplicialComplex.CollarVertex
open scoped Manifold

universe u v

namespace Published3

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- A triangulation of class `C¹` of a surface extends to one of the cylinder over it that is the
same at both ends. -/
theorem exists_cylinderTriangulation (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) :
    ∃ F : CobordismTriangulation M.cylinderCobordism
        (T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph),
      F.T.IsOfClass (𝓡∂ 3) 1 := by
  let N : XManifold.{u} PUnit.{1} PUnit.unit 2 :=
    { M with
      charMap := ⟨fun _ => PUnit.unit, continuous_const⟩
      charMap_basepoint := fun _ _ => rfl }
  let m : Mark PUnit.unit N := ⟨T, hT, fun _ => Path.refl _⟩
  have h := m.isOfClass_collarTriangulation
  obtain ⟨ε, hε⟩ := h.exists_signedChain_isFundamentalCycle
    (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation (d := 2)
    finrank_euclideanSpace_fin
  have h₀ := m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom
  have h₁ := m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop
  exact ⟨⟨m.collarTriangulation, ε, hε, m.collarBottom, m.collarTop,
    ⟨h₀.injective, fun _ _ h _ => h₀ h, fun _ => m.image_collarEnd_mem (e := bottom)
      (fun _ => rfl) (fun _ _ h => by simp at h) (.inl fun _ _ h => by simp at h)
      m.collarVertex_collarBottom, m.apply_collarBottom⟩,
    ⟨h₁.injective, fun _ _ h _ => h₁ h, fun _ => m.image_collarEnd_mem (e := top)
      (fun _ => rfl) (fun _ _ h => by simp at h) (.inr fun _ _ h => by simp at h)
      m.collarVertex_collarTop, m.apply_collarTop⟩⟩, h⟩

end Published3
