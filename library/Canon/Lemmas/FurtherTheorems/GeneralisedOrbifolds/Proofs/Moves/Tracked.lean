/-
Exchanges of tetrahedra that carry the colours.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Copies
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Pattern

/-!
# Exchanges that carry the colours

In a glued system the tetrahedra of one side of a pattern give way to those of the other.  If the
colours of both sides have one value, also with strands, the new system has the pair of the old one,
and all other tetrahedra keep their colours.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.HasLabels`: the colours and coupons of some tetrahedra.
* `FurtherTheorems.GeneralisedOrbifolds.AgreesOutside`: colours that agree at the other tetrahedra.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_labelledExchange`: the exchange with its colours.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : Type} [TopologicalSpace W]
  {B : Set W} {T T' : TetraSystem W B}

/-- The tetrahedra `cell p` for `p` in `P` have the colours `X p` and the coupons `g p`. -/
def HasLabels (P : Finset (Fin 5)) (cell : Fin 5 → Fin T.card) (X : Fin 5 → Fin 4 → C)
    (g : Fin 5 → Arrow C) (d : T.DualData C) : Prop :=
  ∀ p ∈ P, (∀ j, d.obj (cell p, j) = X p j) ∧ Arrow.mk (d.coupon (cell p)) = g p

/-- The colours of two systems agree at the tetrahedra that an exchange keeps. -/
def AgreesOutside (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card)
    (outside : Fin T.card → Fin T'.card) (d : T.DualData C) (d' : T'.DualData C) : Prop :=
  ∀ t, t ∉ old '' ↑P → (∀ j, d'.obj (outside t, j) = d.obj (t, j)) ∧
    Arrow.mk (d'.coupon (outside t)) = Arrow.mk (d.coupon t)

/-- **The colours of a pattern in a system** fit together. -/
theorem isSide_of_isPattern {σ : Bool} {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card}
    (h : T.IsPattern P old) (hσ : ∀ p ∈ P, T.positive (old p) = cellSign σ false p)
    (d : T.DualData C) :
    IsSide σ P P (fun l j => d.obj (old l, j)) fun l => Arrow.mk (d.coupon (old l)) :=
  ⟨fun l hl m hm hlm => d.obj_mate _ _ (h.mate_old l hl m hm hlm), fun l hl => by
    rw [show cellPositive σ P l = T.positive (old l) from
      (cellPositive_eq_cellSign (i := false) hl).trans (hσ l hl).symm]
    exact ⟨rfl, rfl⟩⟩

end Labels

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

include hθ hr hθ' hr' in
/-- **The exchange of a pattern with its colours**: when the colours of all five tetrahedra have one
value, those of each side belong to colours of the other with the same pair. -/
theorem exists_labelledExchange {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P}
    (DA : Q.ball.Picture D.CrossingObject) (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {old : Fin 5 → Fin T.card}
    (hpat : T.IsPattern P old) (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    (hσ : ∀ p ∈ P, T.positive (old p) = cellSign σ false p) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card),
      (∃ (Y : Type) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Y) (F : Y → V.carrier),
        T.IsReplacement c F T' P old new outside) ∧
      T'.IsOriented V.orientation ∧ T'.IsGlued ∧ freeFaces T' = freeFaces T ∧
      (∀ q ∉ P, T'.positive (new q) = cellSign σ true q) ∧
      ∀ (i : Bool) X g, IsStrandValue hθ.1.2 hθ'.1.2 (sideSet P i) Q X g → ∀ p,
        (∀ d, HasLabels P old X g d → IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p →
          ∃ d', HasLabels Pᶜ new X g d' ∧ AgreesOutside P old outside d d' ∧
            IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p) ∧
        ∀ d', HasLabels Pᶜ new X g d' → IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p →
          ∃ d, HasLabels P old X g d ∧ AgreesOutside P old outside d d' ∧
            IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p := by
  obtain ⟨T', new, outside, c, m, R, hR, hrep, hc, hor', hglue', hF'⟩ :=
    exists_copies DA (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) hpat hor hglue hσ
  have hR₀ : R.system false = T := hR false
  have hR₁ : R.system true = T' := hR true
  subst hR₀ hR₁
  have hold : ∀ t, old (Q.miss false t) = R.inner false t := fun t =>
    eq_of_cellPoint_univ hglue (by
      rw [cellPoint, cellPoint, hrep.cell_old _ ((Q.range_miss false).subset ⟨t, rfl⟩), hc,
        R.cell_inner])
  have hnew : ∀ t, new (Q.miss true t) = R.inner true t := fun t =>
    eq_of_cellPoint_univ hglue' (by
      rw [cellPoint, cellPoint, hrep.cell_new _
        (Finset.mem_compl.1 ((Q.range_miss true).subset ⟨t, rfl⟩)), hc, R.cell_inner])
  have hrange : old '' ↑P = range (R.inner false) := by
    rw [← funext hold, range_comp' old, Q.range_miss false]
    rfl
  have hout : ∀ t, t ∉ old '' ↑P → ∃ o, R.outside false o = t ∧ R.outside true o = outside t :=
    fun t ht => by
      obtain ⟨o, rfl⟩ : t ∈ range (R.outside false) := by rwa [R.range_outside, ← hrange]
      exact ⟨o, rfl, eq_of_cellPoint_univ hglue' (by
        rw [cellPoint, cellPoint, hrep.cell_outside _ ht, R.cell_outside true false])⟩
  refine ⟨_, new, outside, ⟨_, c, R.embed, hrep⟩, hor', hglue', hF', fun q hq => ?_,
    fun i X g hval p => ?_⟩
  · obtain ⟨t, rfl⟩ := (Q.range_miss true).symm.subset (Finset.mem_compl.2 hq)
    rw [hnew, R.positive_inner, Q.positive]
  have key : ∀ (i : Bool) (d₀ : (R.system i).DualData D.CrossingObject),
      (∀ t j, d₀.obj (R.inner i t, j) = X (Q.miss i t) j) →
      (∀ t, Arrow.mk (d₀.coupon (R.inner i t)) = g (Q.miss i t)) →
      IsStrandPair (S := S) (S' := S') Z Z' n d₀ p →
        ∃ d : ∀ i, (R.system i).DualData D.CrossingObject, d i = d₀ ∧
          HasLabels P old X g (d false) ∧ HasLabels Pᶜ new X g (d true) ∧
          AgreesOutside P old outside (d false) (d true) ∧
            ∀ i, IsStrandPair (S := S) (S' := S') Z Z' n (d i) p := by
    intro i d₀ hX hg hp
    obtain ⟨d, DA', hd₀, hd, hobj, hcoupon, hpair⟩ := exists_isStrandPair_copies hθ hr hθ' hr' Z Z'
      hP hPc hval R (fun i => by cases i; exacts [hor, hor'])
      (fun i => by cases i; exacts [hglue, hglue']) hX hg hp
    refine ⟨d, hd₀, fun l hl => ?_, fun l hl => ?_, fun t ht => ?_, hpair⟩
    · obtain ⟨t, rfl⟩ := (Q.range_miss false).symm.subset hl
      rw [hold]
      exact ⟨fun j => (hd.obj_inner _ _ _).trans (hobj _ _ _),
        (hd.coupon_inner _ _).trans (hcoupon _ _)⟩
    · obtain ⟨t, rfl⟩ := (Q.range_miss true).symm.subset hl
      rw [hnew]
      exact ⟨fun j => (hd.obj_inner _ _ _).trans (hobj _ _ _),
        (hd.coupon_inner _ _).trans (hcoupon _ _)⟩
    · obtain ⟨o, rfl, ho⟩ := hout t ht
      rw [← ho]
      exact ⟨hd.obj_outside true false o, hd.coupon_outside true false o⟩
  refine ⟨fun d hd hp => ?_, fun d hd hp => ?_⟩
  · have h := fun t => hold t ▸ hd _ ((Q.range_miss false).subset ⟨t, rfl⟩)
    obtain ⟨d, rfl, -, h₁, h₂, h₃⟩ := key false d (fun t => (h t).1) (fun t => (h t).2) hp
    exact ⟨d true, h₁, h₂, h₃ true⟩
  · have h := fun t => hnew t ▸ hd _ ((Q.range_miss true).subset ⟨t, rfl⟩)
    obtain ⟨d, rfl, h₁, -, h₂, h₃⟩ := key true d (fun t => (h t).1) (fun t => (h t).2) hp
    exact ⟨d false, h₁, h₂, h₃ false⟩

end FurtherTheorems.GeneralisedOrbifolds

end
