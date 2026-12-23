/-
The pairs of a ring of tetrahedra.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.ReductionSides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Ring

/-!
# The pairs of a ring of tetrahedra

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsRing.exists_dualData`: the common faces have any colours.
* `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair.mem_span_ring`: simple colours span.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Colours

variable {W : Type} [TopologicalSpace W] {B : Set W} {R : TetraSystem W B} {n : ℕ}
  {t : Fin (n + 1) ≃ Fin R.card} {i o : Fin (n + 1) → Fin 4}

theorem IsRing.mate_in (hR : IsRing R t i o) (x : Fin (n + 1)) :
    R.mate (t (x + 1), i (x + 1)) = some (t x, o x) :=
  R.mate_symm _ _ (hR.mate_out x)

/-- **The colours of the common faces of a ring** are arbitrary. -/
theorem IsRing.exists_dualData (hR : IsRing R t i o) {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] (d : R.DualData C) (A : Fin (n + 1) → C) :
    ∃ d' : R.DualData C, (∀ x, d'.obj (t x, i x) = A x ∧ d'.obj (t x, o x) = A (x + 1)) ∧
      ∀ a, R.mate a = none → d'.obj a = d.obj a := by
  let X : Fin R.card × Fin 4 → C := fun a =>
    if a.2 = i (t.symm a.1) then A (t.symm a.1) else
      if a.2 = o (t.symm a.1) then A (t.symm a.1 + 1) else d.obj a
  have hi (x : Fin (n + 1)) : X (t x, i x) = A x := by simp [X]
  have ho (x : Fin (n + 1)) : X (t x, o x) = A (x + 1) := by simp [X, (hR.ne x).symm]
  refine ⟨⟨X, fun a b hab => ?_, fun _ => 0⟩, fun x => ⟨hi x, ho x⟩, fun a ha => ?_⟩
  · obtain ⟨c, j⟩ := a
    obtain ⟨x, rfl⟩ := t.surjective c
    by_cases hj : j = i x
    · subst hj
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, (sub_add_cancel _ _).symm⟩
      obtain rfl := Option.some.inj ((hR.mate_in y).symm.trans hab)
      rw [hi, ho]
    · by_cases hj' : j = o x
      · subst hj'
        obtain rfl := Option.some.inj ((hR.mate_out x).symm.trans hab)
        rw [hi, ho]
      · simp [hR.mate_eq_none x j hj hj'] at hab
  · obtain ⟨c, j⟩ := a
    obtain ⟨x, rfl⟩ := t.surjective c
    have hj : j ≠ i x := by
      rintro rfl
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, (sub_add_cancel _ _).symm⟩
      simp [hR.mate_in] at ha
    have hj' : j ≠ o x := by
      rintro rfl
      simp [hR.mate_out] at ha
    simp [X, hj, hj']

end Colours

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
    {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hr hr' in
/-- **The pairs with simple colours at all common faces span**. -/
theorem IsStrandPair.mem_span_ring (h₀₁ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 0 1)
    (h₃₄ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 3 4) (h₁₄ : ∀ σ, HasReduction hθ.1.2 hθ'.1.2 σ 1 4)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {N : ℕ} (hN : N ≠ 0)
    {t : Fin (N + 1) ≃ Fin T.card} {i o : Fin (N + 1) → Fin 4} (hT : IsRing T t i o)
    (hside : ∀ x, (o x, i (x + 1)) ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)))
    {d : T.DualData D.CrossingObject}
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : IsStrandPair Z Z' n d p) :
    p ∈ Submodule.span k {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
      ∀ x, ∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj (t x, o x) = s.out} := by
  suffices h : ∀ s : Finset (Fin (N + 1)), p ∈ Submodule.span k
      {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
        ∀ x ∈ s, ∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj (t x, o x) = s.out} by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨d, hp, by simp⟩
  | insert x s hx ih =>
    refine Submodule.span_le.2 ?_ ih
    rintro q ⟨d', hd', hs⟩
    refine Submodule.span_mono ?_ (hd'.mem_span_face hθ hr hθ' hr' h₀₁ h₃₄ h₁₄ hor hglue
      (hT.mate_out x) (by simpa using hN) (hside x))
    rintro q' ⟨d'', hd'', hs', hc⟩
    refine ⟨d'', hd'', fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hs'
    · rw [hc (t y, o y) (fun h => ?_) fun h => ?_]
      · exact hs y hy'
      · obtain rfl : y = x := t.injective (congrArg Prod.fst h)
        exact hx hy'
      · obtain rfl : y = x + 1 := t.injective (congrArg Prod.fst h)
        exact hT.ne _ (congrArg Prod.snd h).symm

end FurtherTheorems.GeneralisedOrbifolds

end
