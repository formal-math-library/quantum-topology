import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal

/-!
# Compact objects of a compactly generated stable infinity-category

In a compactly generated stable infinity-category an object is compact exactly when it is compact
in the triangulated homotopy category, that is, when every map from it into a coproduct meets
finitely many summands: such an object lies in the thick subcategory of the compact generators
(Neeman).

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `InfinityCat.IsCompactlyGenerated.isCardinalCompact_iff_factorsFiniteSums`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory
  InfinityFoundations CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace InfinityCat

variable {C : SSet.{u}} [UnivLE.{w, u}] [HasShift (hoFunctor.obj C) ℤ]
  [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  [CategoryTheory.IsTriangulated (hoFunctor.obj C)]

/-- In a compactly generated stable infinity-category compactness is seen in the homotopy
category. -/
theorem IsCompactlyGenerated.isCardinalCompact_iff_factorsFiniteSums
    (hcg : IsCompactlyGenerated.{w} C) (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (x : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔ factorsFiniteSums.{w} _ (hoObj x) := by
  have := hC.quasicategory
  let : Preadditive ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj C))
  have : HasZeroObject ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (HasZeroObject (hoFunctor.obj C))
  obtain ⟨-, hco, hloc, S, _, hS, hgen⟩ := hcg
  have hcoc : SSet.IsCocomplete.{w} C := hco
  refine ⟨fun hx => StableGeneration.factorsFiniteSums_of_isCardinalCompact hcoc hx, fun hx => ?_⟩
  have := locallySmall_hoFunctor hloc
  have hcop : HasCoproducts.{w} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts hcoc
  have hgen' : ∀ y : C _⦋0⦌, ∃ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C),
      IsColimitCocone h y ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ S := fun y => by
    obtain ⟨K, -, p, c, -, hp, hc, hy⟩ := hgen y
    refine ⟨K, coconeCylinder c, hy ▸ isColimitCocone_of_sset hc, fun k => ?_⟩
    rw [ι₀_coconeCylinder]
    exact hp k
  have hne : ∃ a : C _⦋0⦌, SSet.IsCardinalCompact.{w} Cardinal.aleph0 a := by
    obtain ⟨K, -, p, c, hK, hp, -, -⟩ := hgen x
    obtain ⟨k⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK
    exact ⟨_, hS _ (hp k)⟩
  let P : ObjectProperty (hoFunctor.obj C) :=
    fun X => SSet.IsCardinalCompact.{w} Cardinal.aleph0 X.as.as
  obtain ⟨_, _⟩ := isTriangulated_of_iff_isCardinalCompact φ hdist hC
    (hasColimitsOfShape_of_isCocomplete hcoc fun _ => inferInstance) hne P fun _ => Iff.rfl
  have : P.IsStableUnderRetracts := ⟨fun r h => isCardinalCompact_of_retract r h⟩
  let G : Shrink.{w} S → hoFunctor.obj C := fun s => hoObj ((equivShrink S).symm s).1
  have hfac : ∀ s, factorsFiniteSums.{w} (hoFunctor.obj C) (G s) := fun s =>
    StableGeneration.factorsFiniteSums_of_isCardinalCompact hcoc
      (hS _ ((equivShrink S).symm s).2)
  have hmem : ∀ s, P (G s) := fun s => hS _ ((equivShrink S).symm s).2
  have hdet : ∀ X : hoFunctor.obj C, (∀ (i) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X := 
      fun X hX => by
    have hX' : ∀ s' ∈ S, ∀ (n : ℤ) (f : (hoObj s')⟦n⟧ ⟶ X), f = 0 := fun s' hs n => by
      have h := hX (equivShrink S ⟨s', hs⟩) n
      rw [show G (equivShrink S ⟨s', hs⟩) = hoObj s' by simp [G]] at h
      exact h
    obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) X
    exact isZero_of_forall_hom_eq_zero_of_generates φ hC hgen' (N := N) hX'
  have hPx := prop_of_factorsFiniteSums G P hfac hmem hdet hx
  exact hPx

end InfinityCat
