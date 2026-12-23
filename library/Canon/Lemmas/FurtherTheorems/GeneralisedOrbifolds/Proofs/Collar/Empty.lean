/-
Inner faces of a coloured system can get the colour `𝟙`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Ring

/-!
# Empty faces

An inner face of a coloured system can get the colour `𝟙` when its lowest edge is not in the
boundary. The pair stays, and so do the colours of all faces off this edge.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_emptied`: the colours with an empty face.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hθ hr hD hθ' hr' in
/-- **An inner face can get the colour `𝟙`** if its lowest edge is not in the boundary. -/
theorem exists_emptied (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    (hinj : ∀ t, Injective (T.cell t)) {a : Fin T.card × Fin 4}
    (ha : faceMapping T a (cellCentre {2}ᶜ) ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    {d : T.DualData D.CrossingObject} {p}
    (hp : IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p) :
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧
      d'.obj a = 𝟙_ _ ∧ ∀ b, faceMapping T a (cellCentre {2}ᶜ) ∉ range (faceMapping T b) →
        d'.obj b = d.obj b := by
  obtain ⟨m, k', L, hm, hk', hnd, hL, hw⟩ :=
    exists_isWalk (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) hinj a ha
  rw [List.nodup_cons] at hnd
  obtain ⟨T₁, s, hor₁, hglue₁, hs, hsT, hs3, hss, hstay₁, hsame₁⟩ :=
    exists_star_hasSamePairs (S := S) (S' := S') (V := V) hθ hr hD hθ' hr' Z Z' n hor hglue
      (mem_range_self a.1)
  obtain ⟨T₂, u, hor₂, hglue₂, hu, huT, hu3, huu, hstay₂, hsame₂⟩ :=
    exists_star_hasSamePairs (S := S) (S' := S') (V := V) hθ hr hD hθ' hr' Z Z' n hor₁ hglue₁
      (hsT (mem_range_self a.2))
  have hsm := hstay₂ (s m) (hsT (mem_range_self m)) fun e =>
    Fin.succAbove_ne a.2 2 (hm.trans (hs e))
  have hstay : ∀ σ ∈ L, σ ∈ range T₂.cell ∧ σ ∉ range u ∧ σ ∉ range s := fun σ hσ => by
    obtain ⟨a₁, b₁⟩ := hstay₁ σ (hL σ hσ) fun e => hnd.1 (e ▸ hσ)
    obtain ⟨a₂, b₂⟩ := hstay₂ σ a₁ fun e => b₁ ⟨_, e.symm⟩
    exact ⟨a₂, b₂, b₁⟩
  have h₁ : cellFace (u 3) 3 = faceMapping T a := (hu3 3).trans (hs3 a.2)
  have key := canEmpty_of_ring (S := S) (S' := S') (V := V) (Z := Z) (Z' := Z') (n := n) hθ hr hD
    hθ' hr' L hor₂ hglue₂ (c₁ := u 3) (c₂ := u 2) (c₃ := s m) (j := k') ?_ ?_ ?_ ?_ ?_
  · rw [h₁] at key
    obtain ⟨d', hd', hempty, hkeep⟩ := (hsame₁ _).canEmpty ((hsame₂ _).canEmpty key) p d hp
    refine ⟨d', hd', hempty a rfl, fun b hb => ?_⟩
    obtain ⟨b', hb', e⟩ := hkeep b hb
    rw [← e, obj_eq_of_faceMapping_eq d' hb']
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun e => absurd (hu e) (by decide), fun e => hsm.2 ⟨3, e⟩,
      fun h => (hstay _ h).2.1 ⟨3, rfl⟩⟩, ⟨fun e => hsm.2 ⟨2, e⟩,
        fun h => (hstay _ h).2.1 ⟨2, rfl⟩⟩, fun h => (hstay _ h).2.2 ⟨m, rfl⟩, hnd.2⟩
  · simp only [List.forall_mem_cons]
    exact ⟨huT ⟨3, rfl⟩, huT ⟨2, rfl⟩, hsm.1, fun σ h => (hstay σ h).1⟩
  · exact huu 3 2 2 2 (by decide) (by decide)
  · exact (hu3 2).trans (hss a.2 m 2 k' hm hk')
  · rw [h₁, hs3 m]
    exact hw

end FurtherTheorems.GeneralisedOrbifolds

end
