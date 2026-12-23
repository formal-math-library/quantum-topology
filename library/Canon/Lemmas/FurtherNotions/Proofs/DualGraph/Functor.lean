/-
The orbifold of a Reshetikhin–Turaev theory takes glued bordisms to composites.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev.Proofs.Existence
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Independence

/-!
# Orbifold theories are functors

The values of dual graphs compose when bordisms are glued.  They are those of the dual foams, so the
maps of an orbifold theory, which are these values on the spaces of the surfaces, compose as well.

## Main results

* `FurtherNotions.DualGraph.map_gluing`: the map of a glued bordism is the composite.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}

/-- **An orbifold theory is a functor**: the map of a glued extended bordism is the composite of
the maps of its two parts. -/
theorem map_gluing (hr : r ^ 2 = TensorCat.premodularDim k θ) (O : OrbifoldRTTheory D Z)
    {S₁ S₂ S₃ : BordismB.ExtendedSurface} {W₁ : BordismB.ExtendedBordismB S₁ S₂}
    {W₂ : BordismB.ExtendedBordismB S₂ S₃} {W : BordismB.ExtendedBordismB S₁ S₃}
    {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
    (h : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂) :
    O.map W = O.map W₁ ≫ O.map W₂ := by
  have hθ := O.isModular
  have hG {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W τ τ') (_ : t.IsFull) :
      ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
        D.IsDualGraph t G := Dual.exists_isDualGraph D t
  obtain ⟨Θ, hΘ⟩ := exists_readsSystem D Z (Rigidity.hasFigures Z hθ hr)
  obtain ⟨V, hV⟩ := exists_values (Z := Z) hG fun W τ τ' t t' G G' h h' =>
    volumeFactor_smul_map_eq hθ hr Z h h'
  obtain ⟨i, hi, e⟩ : ∃ i : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
      O.obj S ⟶ Z.obj (D.dualSurface S τ), (∀ S τ, Mono (i S τ)) ∧
        ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S') τ τ',
          O.map W ≫ i S' τ' = i S τ ≫ V W τ τ' := by
    refine ⟨O.incl, O.mono_incl, fun W τ τ' => ?_⟩
    obtain ⟨⟨t, R, hR⟩, hW⟩ := O.map_incl W τ τ'
    obtain ⟨t', G, hd, h⟩ := reducesFoams hθ hr Z W τ τ' t R hR
    exact (hW t R hR).trans (congrArg (O.incl _ τ ≫ ·) (h.trans (hV W τ τ' t' G hd)))
  obtain ⟨τ₁⟩ := nonempty_orderedTriangulation S₁.surface
  obtain ⟨τ₂⟩ := nonempty_orderedTriangulation S₂.surface
  obtain ⟨τ₃⟩ := nonempty_orderedTriangulation S₃.surface
  have := hi S₃ τ₃
  rw [← cancel_mono (i S₃ τ₃), Category.assoc, e W₂ τ₂ τ₃, ← Category.assoc, e W₁ τ₁ τ₂,
    Category.assoc, e W τ₁ τ₃, value_comp hG hΘ
      (ignoresExponents_of_isWeightFree (isWeightFree hθ hr Z D)) V hV h τ₁ τ₂ τ₃]

end FurtherNotions.DualGraph

end
