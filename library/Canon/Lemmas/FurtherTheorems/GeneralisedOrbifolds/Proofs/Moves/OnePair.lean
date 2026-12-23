/-
The pairs of linear maps of one coloured system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.StrandWeights

/-!
# The pairs of one coloured system

The colours in `C_A` of a glued system determine its map, and all weightings give one map of the
system with strands. So every choice of colours has exactly one pair.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair`: the pair of a coloured system.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isStrandPair`,
  `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair.eq`: there is exactly one.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory

/-- A tetrahedron has one label with strands. -/
theorem IsStrandArrow.eq {p : Bool} {m : Fin 4 → Fin 4 → ℕ} {X : Fin 4 → D.CrossingObject}
    {g : Arrow D.CrossingObject} {b b' : Arrow C} (h : IsStrandArrow p m X g b)
    (h' : IsStrandArrow p m X g b') : b = b' := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨f', hf, rfl⟩ := h'
  rw [Arrow.mk_injective _ _ hf]

end Labels

section Pair

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **Strands keep smooth ends.** -/
theorem hasSmoothEnds_strandData {d : T.DualData D.CrossingObject} (hd : HasSmoothEnds d)
    (w : Fin T.card → Fin 4 → Fin 4 → ℕ) :
    HasSmoothEnds (S := strandSurface D S) (S' := strandSurface D S') (V := V)
      (strandData d w) := by
  refine ⟨hd.free_smooth, ⟨fun a ha => ?_, ?_, ?_⟩⟩
  · rcases hd.marksMatch.free a ha with ⟨p, hp, h₁, h₂, h₃⟩ | ⟨p, hp, h₁, h₂, h₃⟩
    exacts [Or.inl ⟨_, ⟨p, hp, rfl⟩, congrArg (strandLine D).obj h₁, h₂, h₃⟩,
      Or.inr ⟨_, ⟨p, hp, rfl⟩, congrArg (strandLine D).obj h₁, h₂, h₃⟩]
  · rintro _ ⟨p, hp, rfl⟩
    exact hd.marksMatch.bottom p hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hd.marksMatch.top p hp

variable (n) in
/-- `p` is the pair of a coloured system, for some weighting. -/
def IsStrandPair (d : T.DualData D.CrossingObject)
    (p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')) :
    Prop :=
  ∃ w : Fin T.card → Fin 4 → Fin 4 → ℕ, IsCentreWeighting T w ∧
    HasSmoothEnds (S := S) (S' := S') (V := V) d ∧
      d.IsGraphMap (S := S) (S' := S') Z'.map n p.2 ∧
      ∃ g, (strandData d w).IsGraphMap (S := strandSurface D S) (S' := strandSurface D S') Z.map n
        g ∧ p.1 = systemFactor D T • g

/-- **A coloured system with smooth ends has a pair.** -/
theorem exists_isStrandPair (hor : T.IsOriented V.orientation) {d : T.DualData D.CrossingObject}
    (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d) (n : ℤ) :
    ∃ p, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p := by
  obtain ⟨w, hw⟩ := exists_isCentreWeighting T
  obtain ⟨f, hf⟩ := HasSmoothEnds.exists_isGraphMap (S := S) (S' := S') (V := V) Z'.map hor hd n
  obtain ⟨g, hg⟩ := HasSmoothEnds.exists_isGraphMap (S := strandSurface D S)
    (S' := strandSurface D S') (V := V) Z.map hor (hasSmoothEnds_strandData hd w) n
  exact ⟨(systemFactor D T • g, f), w, hw, hd, hf, g, hg, rfl⟩

end Pair

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **A coloured glued system has one pair.** -/
theorem IsStrandPair.eq (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) {Z : RTTheory k θ r}
    {Z' : RTTheory k (orbifoldTwist D) r'} {S S' : DecoratedSurface D.CrossingObject}
    {V : BordismB S.surface S'.surface} {n : ℤ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hglue : T.IsGlued)
    {d : T.DualData D.CrossingObject}
    {p p' : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (h : IsStrandPair Z Z' n d p) (h' : IsStrandPair Z Z' n d p') : p = p' := by
  obtain ⟨w, hw, -, h₂, g, hg, h₁⟩ := h
  obtain ⟨w', hw', -, h₂', g', hg', h₁'⟩ := h'
  refine Prod.ext ?_ (h₂.eq Z'.isGraphTQFT.1 h₂')
  rw [h₁, h₁', (isGraphMap_strandData hθ hr Z hglue hw hw' hg).eq Z.isGraphTQFT.1 hg']

end FurtherTheorems.GeneralisedOrbifolds

end
