/-
The composition of the state sums of two triangulated cobordisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The composition of two state sums

The value of a triangulated cobordism is the map of its relative complex followed by the operator of
the cylinder over the target.  That operator commutes with the maps of relative complexes, so in a
composition of two values only the last operator is needed.

## Main results

* `FurtherNotions.TuraevViro.value_comp_value`: the composition of two values.
-/

namespace FurtherNotions.TuraevViro

universe w v u

open _root_.TuraevViro BordismB ShortProofs.TuraevViroExtended
open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' S'' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} [Fintype ι]
  {p : ι → N.carrier} {W : TwoBordism S S'} {W' : TwoBordism S' S''}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T'' : SurfaceTriangulation reversed S'' p}

omit [IsAlgClosed k] in
/-- Two maps, each followed by an operator, when the second map commutes with the operators and the
last operator is idempotent. -/
private theorem comp_comp_comp_of_comm {X X' X'' : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup X'] [Module k X'] [AddCommGroup X''] [Module k X''] {P' : X' →ₗ[k] X'}
    {P'' : X'' →ₗ[k] X''} {M' : X' →ₗ[k] X''} (h : P'' ∘ₗ M' = M' ∘ₗ P') (h' : P'' ∘ₗ P'' = P'')
    (M : X →ₗ[k] X') : (P'' ∘ₗ M') ∘ₗ P' ∘ₗ M = P'' ∘ₗ M' ∘ₗ M := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc M P' M', ← h, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc _ P'' P'', h']

/-- The composition of the values of two triangulated cobordisms is the composition of the maps of
their relative complexes followed by the operator of the cylinder over the last surface. -/
theorem value_comp_value (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0) :
    K'.value k Y r D ∘ₗ K.value k Y r D =
      T''.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K'.relative.map k Y r D ∘ₗ
        K.relative.map k Y r D := by
  exact comp_comp_comp_of_comm k (projector_comp_map k K'.relative Y r D hD₀)
    (projector_comp_self k T''.closure ⟨r.1, r.2.1⟩ (categoryDim_ne_zero k D.2 hD₀) Y)
    (K.relative.map k Y r D)

end FurtherNotions.TuraevViro
