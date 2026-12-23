/-
Simple colours for the common face of two tetrahedra of a pattern.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Tracked
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairLinear

/-!
# Simple colours for glued faces

Two tetrahedra with a common face are one side of a pattern.  If the morphism at one of them is a
sum of morphisms for each of which the colour of the face can be exchanged for a simple object, the
pairs with simple colours of the face span all pairs.

## Main definitions and results

* `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair.exists_exchange`: colours with one value.
* `FurtherTheorems.GeneralisedOrbifolds.HasReduction`: the colour can be exchanged.
* `FurtherTheorems.GeneralisedOrbifolds.IsStrandPair.mem_span_simple`: simple colours span.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.MoveBall (cellSign)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Pattern

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

/-- **Simple colours for the common face of two cells**: for all colours of the cells `l` and `m` of
a pattern, the coupon of `l` is a sum of coupons each of which may be exchanged, together with the
coupon of `m`, for coupons with a simple colour of the common face. -/
def HasReduction (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (σ : Bool) (l m : Fin 5) : Prop :=
  ∃ Q : PatternBall σ {l, m}, ∀ (X : Fin 5 → Fin 4 → D.CrossingObject)
    (g : Fin 5 → Arrow D.CrossingObject), IsSide σ {l, m} {l, m} X g →
      ∃ (N : ℕ) (A B : D.CrossingObject) (f : Fin N → (A ⟶ B)), g l = Arrow.mk (∑ i, f i) ∧
        ∀ i, ∃ (Y Y' : Fin 5 → Fin 4 → D.CrossingObject) (h h' : Fin 5 → Arrow D.CrossingObject)
          (s : TensorCat.SimpleClass D.CrossingObject),
          IsStrandValue hθ hθ' {l, m} Q Y h ∧ IsStrandValue hθ hθ' {l, m} Q Y' h' ∧
            (∀ c ∉ ({l, m} : Finset (Fin 5)), Y c = Y' c ∧ h c = h' c) ∧ Y l = X l ∧ Y m = X m ∧
              h l = Arrow.mk (f i) ∧ h m = g m ∧ Y' l = update (X l) (place l m) s.out ∧
                Y' m = update (X m) (place m l) s.out

end Pattern

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **Colours of the tetrahedra of `P` may be exchanged** if they have one value with the same
colours of the other tetrahedra. -/
theorem IsStrandPair.exists_exchange (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
    {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {σ : Bool} {P : Finset (Fin 5)} {Q : PatternBall σ P} (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card)
    {X X' : Fin 5 → Fin 4 → D.CrossingObject} {g g' : Fin 5 → Arrow D.CrossingObject}
    (h : IsStrandValue hθ.1.2 hθ'.1.2 P Q X g) (h' : IsStrandValue hθ.1.2 hθ'.1.2 P Q X' g')
    (hXX' : ∀ l ∉ P, X l = X' l ∧ g l = g' l)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    (hglue : T.IsGlued) {old : Fin 5 → Fin T.card} (hpat : T.IsPattern P old)
    (hσ : ∀ l ∈ P, T.positive (old l) = cellSign σ false l) {d : T.DualData D.CrossingObject}
    (hd : HasLabels P old X g d)
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : IsStrandPair Z Z' n d p) :
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' p ∧ HasLabels P old X' g' d' ∧
      ∀ t, t ∉ old '' ↑P → ∀ j, d'.obj (t, j) = d.obj (t, j) := by
  obtain ⟨DA, -⟩ := h.value
  obtain ⟨T', new, outside, -, -, -, -, -, hex⟩ := exists_labelledExchange hθ hr hθ' hr' Z Z' n DA
    hP hPc hpat hor hglue hσ
  obtain ⟨d₁, hd₁, hout, hp₁⟩ := (hex false X g h p).1 d hd hp
  obtain ⟨d', hd', hout', hp'⟩ := (hex false X' g' h' p).2 d₁ (fun l hl => by
    obtain ⟨hX, hg⟩ := hXX' l (Finset.mem_compl.1 hl)
    exact hX ▸ hg ▸ hd₁ l hl) hp₁
  exact ⟨d', hp', hd', fun t ht j => ((hout' t ht).1 j).symm.trans ((hout t ht).1 j)⟩

/-- **The pairs with simple colours at a glued face span.** -/
theorem IsStrandPair.mem_span_simple (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
    {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {σ : Bool} {l m : Fin 5} (hlm : l ≠ m) (hQ : HasReduction hθ.1.2 hθ'.1.2 σ l m)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    (hglue : T.IsGlued) {old : Fin 5 → Fin T.card} (hpat : T.IsPattern {l, m} old)
    (hσ : ∀ c ∈ ({l, m} : Finset (Fin 5)), T.positive (old c) = cellSign σ false c)
    {d : T.DualData D.CrossingObject}
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')}
    (hp : IsStrandPair Z Z' n d p) :
    p ∈ Submodule.span k {q | ∃ d' : T.DualData D.CrossingObject, IsStrandPair Z Z' n d' q ∧
      (∃ s : TensorCat.SimpleClass D.CrossingObject, d'.obj (old l, place l m) = s.out) ∧
        ∀ a, a ≠ (old l, place l m) → a ≠ (old m, place m l) → d'.obj a = d.obj a} := by
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨N, A, B, f, hf, hex⟩ := hQ _ _ (isSide_of_isPattern hpat hσ d)
  obtain ⟨F, hF, hlin⟩ := RT.exists_castFamily (k := k) hf (Option.elim · (∑ i, f i) f)
  have hnone : F none = d.coupon (old l) := Arrow.mk_injective _ _ ((hF none).trans hf.symm)
  have hsum := hlin (Option.elim · (-1) fun _ => 1) (by simp)
  obtain ⟨-, -, hends, -⟩ := id hp
  choose q hq using fun i => exists_isStrandPair (S := S) (S' := S') (V := V) Z Z' hor
    (d := d.withCoupon (old l) (F i)) ⟨hends.free_smooth, hends.marksMatch.free,
      hends.marksMatch.bottom, hends.marksMatch.top⟩ n
  have hq₀ : q none = p := (hq none).eq hθ hr hglue (by rwa [hnone, DualData.withCoupon_self])
  have hsum' := sum_smul_isStrandPair hθ hr hglue hsum hq
  rw [Fintype.sum_option, hq₀] at hsum'
  have hpq : p = ∑ i, q (some i) := by
    simpa [neg_add_eq_zero] using hsum'
  rw [hpq]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  obtain ⟨Y, Y', h, h', s, hY, hY', hYY', hl, hm, hgl, hgm, hl', hm'⟩ := hex i
  have hne : old m ≠ old l := fun e => hlm (hpat.injOn (by simp) (by simp) e).symm
  obtain ⟨d', hd', hobj, hout⟩ := (hq (some i)).exists_exchange hθ hr hθ' hr'
    (Finset.card_pair hlm).ge (by rw [Finset.card_compl, Finset.card_pair hlm]; decide) hY hY' hYY'
    hor hglue hpat hσ (fun c hc => by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ⟨fun j => (congrFun hl j).symm,
          (congrArg Arrow.mk (DualData.coupon_withCoupon_self ..)).trans ((hF _).trans hgl.symm)⟩
      · obtain rfl := Finset.mem_singleton.1 hc
        exact ⟨fun j => (congrFun hm j).symm,
          (congrArg Arrow.mk (DualData.coupon_withCoupon_ne _ _ _ hne)).trans hgm.symm⟩)
  refine ⟨d', hd', ⟨s, ?_⟩, fun a ha ha' => ?_⟩
  · rw [(hobj l (by simp)).1, hl', update_self]
  obtain ⟨t, j⟩ := a
  by_cases ht : t = old l
  · subst ht
    rw [(hobj l (by simp)).1, hl', update_of_ne fun e => ha (by rw [e])]
  by_cases ht' : t = old m
  · subst ht'
    rw [(hobj m (by simp)).1, hm', update_of_ne fun e => ha' (by rw [e])]
  · exact hout t (by simp [image_pair, ht, ht']) j

end FurtherTheorems.GeneralisedOrbifolds

end
