/-
Every triangulation with tubes comes from a relative complex.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.RelativeTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence

/-!
# The relative complex of a triangulation with tubes

A triangulation of a cobordism that restricts to those of its two surfaces is a combinatorial
manifold with the two surfaces as boundary, oriented by the cobordism.

## Main results

* `RelativeTriangulation.induction_on`: every triangulation with tubes is that of a relative
  complex.
* `RelativeTriangulation.exists_value_eq`: its state sum is that of the relative complex, followed
  by the operator of the cylinder over the target.

All names are in the namespace `FurtherNotions.TuraevViro`.
-/

universe w v u

namespace FurtherNotions.TuraevViro.RelativeTriangulation

open FurtherNotions _root_.TuraevViro
open BordismB CategoryTheory MonoidalCategory TensorCat

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)}

/-- **Every triangulation of a cobordism comes from a relative complex**: what holds for the
triangulations of relative complexes holds for all. -/
theorem induction_on {P : ∀ {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
      {Q : Set (Fin 4 → Fin m)}, RelativeTriangulation W T T' L Q → Prop}
    (K : RelativeTriangulation W T T' L Q)
    (relative : ∀ K' : CobordismTriangulation W T T', P K'.toRelativeTriangulation) : P K := by
  classical
  have hs := K.image_source_mem
  have ht := K.image_target_mem
  obtain ⟨e, ⟨hU, rfl⟩, source, target, hsource, htarget, hsp, htp, hd⟩ := K
  obtain ⟨R, rfl, rfl⟩ := ShortProofs.TuraevViroExtended.exists_relativeComplex_of_points W
    (TriangulationB.ofHomeomorph L e) hU source target hsource htarget
    (fun s h ↦ by convert hs s h) (fun s h ↦ by convert ht s h)
    (fun x hx _ ↦ (hsp x hx).2) fun x hx _ ↦ (htp x hx).2
  exact relative ⟨_, R, fun x hx _ ↦ (hsp x hx).2, fun x hx _ ↦ (htp x hx).2⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The state sum of a triangulation with tubes is that of a relative complex on the same
triangulation, followed by the operator of the cylinder over the target. -/
theorem exists_value_eq (K : RelativeTriangulation W T T' L Q) (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    ∃ K' : CobordismTriangulation W T T',
      K'.triangulation = TriangulationB.ofHomeomorph L K.toHomeomorph ∧
        K.value k Y r D = K'.value k Y r D := by
  induction K using induction_on with
  | relative K => exact ⟨K, rfl, K.value_toRelativeTriangulation k Y r D⟩

end FurtherNotions.TuraevViro.RelativeTriangulation
