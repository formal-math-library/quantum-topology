/-
Simple colours for a common face of two tetrahedra.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Reduction

/-!
# Simple colours for common faces

Two tetrahedra with a common face are one side of a pattern, given by the numbers of the face in
both.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair.mem_span_face`: simple colours of the face span,
  for the numbers in the patterns `{0, 1}`, `{3, 4}` and `{1, 4}`.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.MoveBall (cellSign)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Two tetrahedra with a common face are a pattern. -/
theorem exists_isPattern {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {a b : Fin T.card × Fin 4} (hab : T.mate a = some b) (hne : a.1 ≠ b.1) {l m : Fin 5}
    (hlm : l ≠ m) (ha : a.2 = place l m) (hb : b.2 = place m l) :
    ∃ old : Fin 5 → Fin T.card, T.IsPattern {l, m} old ∧ old l = a.1 ∧ old m = b.1 := by
  refine ⟨fun c => if c = l then a.1 else b.1, ⟨?_, ?_⟩, if_pos rfl, if_neg hlm.symm⟩
  · simp [injOn_insert, hlm, hlm.symm, hne]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl) q (rfl | rfl) h
    · exact absurd rfl h
    · rw [if_pos rfl, if_neg hlm.symm, ← ha, ← hb]
      exact hab
    · rw [if_pos rfl, if_neg hlm.symm, ← ha, ← hb]
      exact T.mate_symm _ _ hab
    · exact absurd rfl h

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
/-- **The pairs with simple colours at a common face span**, when its place in both tetrahedra is
that of the common face in one of the patterns `{0, 1}`, `{3, 4}` and `{1, 4}`. -/
theorem IsStrandPair.mem_span_face (h₀₁ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 0 1)
    (h₃₄ : ∃ σ, HasReduction hθ.1.2 hθ'.1.2 σ 3 4) (h₁₄ : ∀ σ, HasReduction hθ.1.2 hθ'.1.2 σ 1 4)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {a b : Fin T.card × Fin 4}
    (hab : T.mate a = some b) (hne : a.1 ≠ b.1)
    (hside : (a.2, b.2) ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)))
    {d : T.DualData D.CrossingObject}
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : IsStrandPair Z Z' n d p) :
    p ∈ Submodule.span k {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
      (∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj a = s.out) ∧
        ∀ c, c ≠ a → c ≠ b → d'.obj c = d.obj c} := by
  have key {a b : Fin T.card × Fin 4} (hab : T.mate a = some b) (hne : a.1 ≠ b.1) {σ : Bool}
      {l m : Fin 5} (hlm : l ≠ m) (hQ : HasReduction hθ.1.2 hθ'.1.2 σ l m) (ha : a.2 = place l m)
      (hb : b.2 = place m l) (hσ : T.positive a.1 = cellSign σ false l)
      (hσ' : T.positive b.1 = cellSign σ false m) :
      p ∈ Submodule.span k {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
        (∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj a = s.out) ∧
          ∀ c, c ≠ a → c ≠ b → d'.obj c = d.obj c} := by
    obtain ⟨old, hpat, hl, hm⟩ := exists_isPattern hab hne hlm ha hb
    have h := hp.mem_span_simple hθ hr hθ' hr' hlm hQ hor hglue hpat (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro c (rfl | rfl)
      exacts [hl ▸ hσ, hm ▸ hσ'])
    rw [hl, hm, ← ha, ← hb] at h
    exact h
  have swap {σ : Bool} {l m : Fin 5} (hlm : l ≠ m) (hQ : HasReduction hθ.1.2 hθ'.1.2 σ l m)
      (ha : a.2 = place m l) (hb : b.2 = place l m) (hσ : T.positive a.1 = cellSign σ false m)
      (hσ' : T.positive b.1 = cellSign σ false l) :
      p ∈ Submodule.span k {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
        (∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj a = s.out) ∧
          ∀ c, c ≠ a → c ≠ b → d'.obj c = d.obj c} := by
    refine Submodule.span_mono ?_ (key (T.mate_symm _ _ hab) hne.symm hlm hQ hb ha hσ' hσ)
    rintro q ⟨d', hd', hs, hc⟩
    exact ⟨d', hd', by rwa [d'.obj_mate a b hab], fun c ha hb => hc c hb ha⟩
  have hup : ∀ x ∈ ({(0, 0), (3, 3), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)),
      DualModel.isUpper x.1 = DualModel.isUpper x.2 := by decide
  have hpos : T.positive b.1 = !T.positive a.1 := by
    have hdir := T.direction a b hab
    rw [show DualModel.isUpper a.2 = DualModel.isUpper b.2 from hup _ hside] at hdir
    revert hdir
    generalize T.positive a.1 = x, T.positive b.1 = y, DualModel.isUpper b.2 = z
    revert x y z
    decide
  have hsign (σ : Bool) : cellSign σ false 1 = (!cellSign σ false 0) ∧
      cellSign σ false 4 = (!cellSign σ false 3) ∧ cellSign σ false 1 = σ ∧
        cellSign σ false 4 = !σ := by
    cases σ <;> decide
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hside
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨σ, hQ⟩ := h₀₁
    by_cases h : T.positive a₁ = cellSign σ false 0
    · exact key hab hne (by decide) hQ rfl rfl h (by rw [hpos, h, (hsign σ).1])
    · have h := Bool.eq_not_of_ne h
      exact swap (by decide) hQ rfl rfl (by rw [h, (hsign σ).1]) (by rw [hpos, h, Bool.not_not])
  · obtain ⟨σ, hQ⟩ := h₃₄
    by_cases h : T.positive a₁ = cellSign σ false 3
    · exact key hab hne (by decide) hQ rfl rfl h (by rw [hpos, h, (hsign σ).2.1])
    · have h := Bool.eq_not_of_ne h
      exact swap (by decide) hQ rfl rfl (by rw [h, (hsign σ).2.1]) (by rw [hpos, h, Bool.not_not])
  · exact swap (by decide) (h₁₄ (T.positive b₁)) rfl rfl
      (by rw [(hsign _).2.2.2, hpos, Bool.not_not]) (hsign _).2.2.1.symm
  · exact key hab hne (by decide) (h₁₄ (T.positive a₁)) rfl rfl (hsign _).2.2.1.symm
      (by rw [(hsign _).2.2.2, hpos])

end FurtherTheorems.GeneralisedOrbifolds

end
