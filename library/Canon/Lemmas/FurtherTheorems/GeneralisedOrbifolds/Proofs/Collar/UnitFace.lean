/-
Unit colours at faces around an edge.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Balls
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Tracked
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedBalls

/-!
# Unit colours at faces around an edge

Three tetrahedra around an edge give way to two, and these to the same three with the unit colour at
one of the triangles at the edge. So the colours of a system can be changed such that this triangle
has the unit colour, with the same pair and the same colours elsewhere.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isStrandPair_unitFace`: the new colours.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

variable {hθ : TensorCat.IsRibbon θ} {hθ' : TensorCat.IsRibbon (orbifoldTwist D)}
  {σ : Bool} {E P : Finset (Fin 5)} {Q : PatternBall σ P} {X : Fin 5 → Fin 4 → D.CrossingObject}
  {g : Fin 5 → Arrow D.CrossingObject}

/-- Colours with a value read backwards. -/
theorem IsStrandValue.swap (h : IsStrandValue hθ hθ' E Q X g) :
    IsStrandValue hθ hθ' E Q.swap X g := by
  refine ⟨h.matching, h.value.swap, fun m₀ => ?_⟩
  obtain ⟨m, b, h₁, h₂, h₃, h₄⟩ := h.strands m₀
  exact ⟨m, b, h₁, h₂.compl, fun l => cellPositive_compl σ P l ▸ h₃ l, h₄.swap⟩

/-- Colours with a value fit together. -/
theorem IsStrandValue.isSide (h : IsStrandValue hθ hθ' E Q X g) (R : Finset (Fin 5)) :
    IsSide σ P R X g := by
  obtain ⟨m, b, -, -, h₃, -⟩ := h.strands 0
  refine ⟨fun l _ m _ => h.matching l m, fun l _ => ?_⟩
  obtain ⟨f, hf, -⟩ := h₃ l
  rw [hf]
  exact ⟨rfl, rfl⟩

end Values

section Pairs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)

variable (hD : D.IsSimple) {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hθ hr hD hθ' hr' in
/-- **Three tetrahedra around an edge** that is lowest in all of them have colours with `𝟙` at one
of the three triangles at the edge, with the same pair and the same colours of all other
triangles. -/
theorem exists_isStrandPair_unitFace (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    {old : Fin 5 → Fin T.card} (hpat : T.IsPattern {2, 3, 4} old)
    {d : T.DualData D.CrossingObject} {p}
    (hp : IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p) :
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧
      d'.obj (old 3, 3) = 𝟙_ _ ∧
      ∀ a, (∀ l ∈ ({2, 3, 4} : Finset (Fin 5)), ∀ m ∈ ({2, 3, 4} : Finset (Fin 5)), l ≠ m →
        a ≠ (old l, TetraSystem.place l m)) → d'.obj a = d.obj a := by
  have : TensorCat.IsFusion k C := hθ.1.1
  have hc : ({2, 3, 4} : Finset (Fin 5)) = {0, 1}ᶜ := by decide
  rw [hc] at hpat ⊢
  obtain ⟨σ, hσ⟩ := hpat.exists_sign (by decide)
  obtain ⟨σ, rfl⟩ : ∃ τ, (!τ) = σ := ⟨!σ, Bool.not_not σ⟩
  obtain ⟨Q, hQ, hQ'⟩ := exists_isStrandBall_zeroOne hθ.1.2 hθ'.1.2 hD σ
  obtain ⟨DA⟩ := hQ.swap.nonempty_picture
  obtain ⟨T', new, outside, -, -, -, -, -, htrack⟩ := exists_labelledExchange hθ hr hθ' hr' Z Z' n
    DA (by decide) (by decide) hpat hor hglue hσ
  have hE : sideSet ({0, 1} : Finset (Fin 5))ᶜ true = {0, 1} := compl_compl _
  -- the colours of the three tetrahedra, and of the two
  obtain ⟨X, g, hX, hval⟩ := hQ.swap _ (Or.inl rfl) _ _ (isSide_of_isPattern hpat hσ d)
  obtain ⟨d₁, hd₁, hout₁, hp₁⟩ := (htrack true X g (by rw [hE]; exact hval) p).1 d
    (fun l hl => ⟨fun j => (congrFun (hX l hl).1 j).symm, (hX l hl).2.symm⟩) hp
  -- the new colours
  have hside := hval.isSide {0, 1}
  obtain ⟨X', g', hX', hunit, hval'⟩ := hQ' X g
    ⟨hside.matching, fun l hl => cellPositive_compl σ {0, 1} l ▸ hside.ends l hl⟩
  obtain ⟨d₂, hd₂, hout₂, hp₂⟩ := (htrack true X' g' (by rw [hE]; exact hval'.swap) p).2 d₁
    (fun l hl => by
      obtain ⟨h₁, h₂⟩ := hX' l ((compl_compl ({0, 1} : Finset (Fin 5))).subset hl)
      rw [h₁, h₂]
      exact hd₁ l hl) hp₁
  refine ⟨d₂, hp₂, ((hd₂ 3 (by decide)).1 3).trans hunit, ?_⟩
  rintro ⟨t, j⟩ ha
  by_cases ht : t ∈ old '' ↑({0, 1} : Finset (Fin 5))ᶜ
  · obtain ⟨l, hl, rfl⟩ := ht
    have e := place_succAbove l j
    have hne := (Fin.succAbove_ne l j).symm
    have hm : l.succAbove j ∈ ({0, 1} : Finset (Fin 5)) := not_not.1 fun hm =>
      ha l hl _ (Finset.mem_compl.2 hm) hne (by rw [e])
    rw [(hd₂ l hl).1, ← e, hval'.matching l _ hne, (hX' _ hm).1, ← hval.matching l _ hne, e,
      (hX l hl).1]
  · rw [← (hout₂ t ht).1, (hout₁ t ht).1]

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
