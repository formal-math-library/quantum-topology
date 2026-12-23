import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Values
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnulusValue

/-!
# The space of a triangulated sphere with discs

A triangulated surface which, closed by discs, is a sphere has as its space the morphisms of the
Drinfeld centre from the unit to the product of the colours of the discs.

## Main results

* `FurtherNotions.SphereDiscs.nonempty_sphereValue`: the isomorphism.
-/

universe w v u

namespace FurtherNotions.SphereDiscs

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat TuraevViro
open ShortProofs.TuraevViroExtended

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {p : ι → Fin n}

/-- The closure of a surface by discs is a decomposition with these discs. -/
theorem isDiscSphere_toMap (S : DiscClosure K P p) (hS : S.toMap.HasGenus 0) :
    IsDiscSphere S.toMap fun j => S.base.1 (Sum.inr j) := by
  have hside : ∀ z, IsSide S.toMap (fun j => S.base.1 (Sum.inr j)) z →
      ∃ j, S.face z = Sum.inr j := fun z ⟨j, hj⟩ => ⟨j, hj.trans (S.base.2 _)⟩
  refine ⟨hS, fun i j e => Sum.inr_injective (α := K.OrdTriangle) ?_, fun z hz hz' => ?_,
    fun z z' hz hz' hv => ?_⟩
  · exact (S.base.2 _).symm.trans (e.trans (S.base.2 _))
  · obtain ⟨j, hj⟩ := hside z hz
    obtain ⟨j', hj'⟩ := hside _ hz'
    obtain ⟨t, ht⟩ := S.disc_opposite z j hj
    exact Sum.inl_ne_inr (ht.symm.trans hj')
  · obtain ⟨j, hj⟩ := hside z hz
    obtain ⟨j', hj'⟩ := hside z' hz'
    exact S.disc_vertex_inj z z' j j' hj hj' hv

/-- **The value of a triangulated sphere with discs.** When the closure of a surface by discs is a
sphere, its space is that of the morphisms of the centre from the unit to the product of the colours
of the discs, in any order. -/
theorem nonempty_sphereValue {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (S : DiscClosure K P p) (hS : S.toMap.HasGenus 0) (Y : ι → DrinfeldCenter C) {l : List ι}
    (hl : l.Nodup) (hl' : ∀ j, j ∈ l) :
    Nonempty (LinearMap.range (S.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ listObj Y l)) := by
  obtain ⟨T, -⟩ := exists_range_equiv_fixedNets k S hdim r
  have hY : IsColouring S.toMap (fun j => S.base.1 (Sum.inr j))
      (fun j => (ᘁ(Y j) : DrinfeldCenter C)) S.base.1 (netColours Y) :=
    ⟨S.base.2, fun j => by rw [S.base.2], fun j => by rw [S.base.2]; rfl, fun f hf =>
      match f with
      | .inl _ => rfl
      | .inr j => absurd (S.base.2 _) (hf j)⟩
  obtain ⟨e⟩ := (isDiscSphere_toMap S hS).hasValue k hdim hl hl' S.orientation _ _ hY
  exact ⟨((T Y).trans e).trans (Linear.homCongr k (Iso.refl _)
    (listIso (fun j => leafIso (F := K.OrdTriangle) Y (x := Sum.inr j) rfl) l))⟩

end FurtherNotions.SphereDiscs
