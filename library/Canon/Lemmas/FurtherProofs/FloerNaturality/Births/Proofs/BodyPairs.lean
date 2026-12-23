/-
The theory of pairs of handlebodies with a Chern class.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LabelMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PairTheory

/-!
# The theory of pairs of handlebodies

Pairs of handlebodies with a common boundary and the values of a Chern class form a theory of
pairs: they are carried by based diffeomorphisms, and a circle with a dual circle gives one more
handle on both sides.

## Main definitions

* `FurtherProofs.FloerNaturality.bodyPairs`.
-/

noncomputable section

open Set Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- Complete systems of the handlebodies with one more handle. -/
theorem Cut.exists_isCompleteSystem (K : Cut F) {V : Body K.base}
    (h : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) K.base), V.IsCompleteSystem a) :
    (∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), (K.addCut V).IsCompleteSystem a) ∧
      ∀ e : K.Dual, ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F),
        (K.addDual e V).IsCompleteSystem a := by
  obtain ⟨g, a, h⟩ := h
  have h1 := (IsExchangeSystem.refl (V := V) h).exists_handle h.isOfSystem.2.2.2.1
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨c, c', h2⟩ := (h1 e).1
  exact ⟨⟨_, c, h2.left⟩, fun e => let ⟨c, _, h2⟩ := (h1 e).2.1; ⟨_, c, h2.left⟩⟩

namespace BodyPair

/-- The first handlebody is a normal subgroup. -/
theorem normal_lower (P : BodyPair F) : P.lower.Normal :=
  let ⟨_, _, h⟩ := P.exists_lower
  h.isOfSystem.2.2.2.1

/-- The second handlebody is a normal subgroup. -/
theorem normal_upper (P : BodyPair F) : P.upper.Normal :=
  let ⟨_, _, h⟩ := P.exists_upper
  h.isOfSystem.2.2.2.1

/-- Complete systems of the image of a handlebody. -/
private theorem exists_isCompleteSystem_map (f : Diffeo F F') {V : Body F}
    (h : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a) :
    ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F'),
      Body.IsCompleteSystem (V.map f.loops) a :=
  let ⟨g, a, h⟩ := h
  ⟨g, fun i => (a i).mapDiffeomorph f.toDiffeomorph,
    h.map f fun i => ((a i).range_mapDiffeomorph _).symm⟩

/-- The image of a pair of handlebodies. -/
def move (g : Diffeo F F') (P : BodyPair F) : BodyPair F' where
  lower := P.lower.map g.loops
  upper := P.upper.map g.loops
  label := g.label P.label
  exists_lower := exists_isCompleteSystem_map g P.exists_lower
  exists_upper := exists_isCompleteSystem_map g P.exists_upper
  exists_label := by
    obtain ⟨κ, hκ⟩ := P.exists_label
    obtain ⟨κ', rfl⟩ := g.pullback_surjective κ
    exact ⟨κ', by rw [hκ, g.label_chernLabel]⟩

/-- The pair with one more handle on both sides, over which the circle of the cut bounds. -/
def sum (K : Cut F) (P : BodyPair K.base) : BodyPair F where
  lower := K.addCut P.lower
  upper := K.addCut P.upper
  label := K.label K.curve.range P.label
  exists_lower := (K.exists_isCompleteSystem P.exists_lower).1
  exists_upper := (K.exists_isCompleteSystem P.exists_upper).1
  exists_label := by
    obtain ⟨κ, hκ⟩ := P.exists_label
    obtain ⟨κ', h⟩ := K.exists_liftsClass κ
    exact ⟨κ', by rw [hκ, Cut.label_chernLabel h]⟩

/-- The pair with one more handle on both sides, over which the circle of the cut and a dual circle
bound. -/
def bend (K : Cut F) (e : K.Dual) (P : BodyPair K.base) : BodyPair F where
  lower := K.addCut P.lower
  upper := K.addDual e P.upper
  label := K.label (K.curve.range ∪ e.curve.range) P.label
  exists_lower := (K.exists_isCompleteSystem P.exists_lower).1
  exists_upper := (K.exists_isCompleteSystem P.exists_upper).2 e
  exists_label := by
    obtain ⟨κ, hκ⟩ := P.exists_label
    obtain ⟨κ', h⟩ := K.exists_liftsClass κ
    exact ⟨κ', by rw [hκ, Cut.label_chernLabel_dual h]⟩

/-- The class of a pair on the surface without two circles lifts to one and the same class in both
orders. -/
theorem exists_liftsClass {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (P : BodyPair L'.base) (hK : K.IsSquare K' L' L h) :
    ∃ κ κ₁ κ₂ κ', P.label = chernLabel P.lower P.upper (h.pullback κ) ∧
      L'.LiftsClass (h.pullback κ) κ₁ ∧ K.LiftsClass κ₁ κ' ∧ L.LiftsClass κ κ₂ ∧
        K'.LiftsClass κ₂ κ' := by
  obtain ⟨κ₀, hκ₀⟩ := P.exists_label
  obtain ⟨κ, rfl⟩ := h.pullback_surjective κ₀
  obtain ⟨κ₁, κ₂, κ', h₁⟩ := hK.exists_liftsClass κ
  exact ⟨κ, κ₁, κ₂, κ', hκ₀, h₁⟩

end BodyPair

open BodyPair

/-- **The theory of pairs of handlebodies** with a Chern class. -/
def bodyPairs : PairTheory where
  Pair := BodyPair
  lower := lower
  upper := upper
  exists_system P := let ⟨g, a, h⟩ := P.exists_upper; ⟨g, a, h.isOfSystem⟩
  move := move
  lower_move g P := rfl
  upper_move g P := rfl
  move_trans {F _ _} g g' P := by
    have h1 (V : Body F) : V.map (g.trans g').loops = (V.map g.loops).map g'.loops := by
      rw [g.loops_trans, Subgroup.map_map]
    exact BodyPair.ext (h1 _) (h1 _) (g.label_trans g')
  move_of_isTrivial {F} g hg P := by
    have h1 (V : Body F) : V.map g.loops = V := by
      rw [Diffeo.loops_of_isTrivial hg, Subgroup.map_id]
    exact BodyPair.ext (h1 _) (h1 _) (Diffeo.label_of_isTrivial hg)
  sum := sum
  bend := bend
  adds_lower_sum K P := Cut.adds_addCut P.normal_lower
  adds_upper_sum K P := Cut.adds_addCut P.normal_upper
  lower_bend K e P := show K.addCut P.lower = K.addCut P.lower from rfl
  adds_upper_bend K e P := Cut.adds_addDual e P.normal_upper
  bend_congr K e e' P h := by
    obtain ⟨κ, hκ⟩ := P.exists_label
    obtain ⟨κ', hκ'⟩ := K.exists_liftsClass κ
    refine BodyPair.ext rfl h ?_
    show K.label _ P.label = K.label _ P.label
    rw [hκ, Cut.label_chernLabel_dual hκ',
      Cut.label_chernLabel_dual hκ']
    exact congrArg (chernLabel _ · κ') h
  move_sum {F F' K K' g h} hK P := by
    refine BodyPair.ext (Cut.map_addCut hK _) (Cut.map_addCut hK _) ?_
    show g.label (K.label _ _) = K'.label _ (h.label _)
    rw [hK.label_eq subset_rfl, hK.image_curve]
  move_bend {F F' K K' g h} hK {e e'} he P := by
    refine BodyPair.ext (Cut.map_addCut hK _) (Cut.map_addDual hK he _) ?_
    show g.label (K.label _ _) = K'.label _ (h.label _)
    rw [hK.label_eq subset_union_left, image_union, hK.image_curve, he]
  sum_sum {_ K K' L' L h} hK P := by
    refine BodyPair.ext (Cut.addCut_addCut hK _) (Cut.addCut_addCut hK _) ?_
    obtain ⟨κ, κ₁, κ₂, κ', hκ, h₁, h₁', h₂, h₂'⟩ := P.exists_liftsClass hK
    show K.label _ (L'.label _ P.label) = K'.label _ (L.label _ (h.label P.label))
    rw [hκ, h.label_chernLabel, Cut.label_chernLabel h₁, Cut.label_chernLabel h₁',
      Cut.label_chernLabel h₂, Cut.label_chernLabel h₂', Cut.addCut_addCut hK,
      Cut.addCut_addCut hK]
  bend_sum {_ K K' L' L h} hK {_ _} he P := by
    refine BodyPair.ext (Cut.addCut_addCut hK _) (Cut.addDual_addCut hK he _) ?_
    obtain ⟨κ, κ₁, κ₂, κ', hκ, h₁, h₁', h₂, h₂'⟩ := P.exists_liftsClass hK
    show K.label _ (L'.label _ P.label) = K'.label _ (L.label _ (h.label P.label))
    rw [hκ, h.label_chernLabel, Cut.label_chernLabel h₁, Cut.label_chernLabel_dual h₁',
      Cut.label_chernLabel_dual h₂, Cut.label_chernLabel h₂', Cut.addCut_addCut hK,
      Cut.addDual_addCut hK he]
  bend_bend {_ K K' L' L h} hK {_ _ _ _} he he' hd P := by
    refine BodyPair.ext (Cut.addCut_addCut hK _) (Cut.addDual_addDual hK he he' hd _) ?_
    obtain ⟨κ, κ₁, κ₂, κ', hκ, h₁, h₁', h₂, h₂'⟩ := P.exists_liftsClass hK
    show K.label _ (L'.label _ P.label) = K'.label _ (L.label _ (h.label P.label))
    rw [hκ, h.label_chernLabel, Cut.label_chernLabel_dual h₁, Cut.label_chernLabel_dual h₁',
      Cut.label_chernLabel_dual h₂, Cut.label_chernLabel_dual h₂', Cut.addCut_addCut hK,
      Cut.addDual_addDual hK he he' hd]
  Exchange := IsExchange
  exchange_refl P := let ⟨g, b, h⟩ := P.exists_upper; ⟨rfl, subset_rfl, g, b, b, .refl h⟩
  exchange_move g P Q h := let ⟨n, b, b', hb⟩ := h.exists_system
    ⟨congrArg (Subgroup.map g.loops) h.lower_eq, image_mono h.label_subset, n, _, _,
      hb.map P.normal_lower g⟩
  exchange_sum K P Q h := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle P.normal_lower K.nonempty_dual.some).1
    exact ⟨congrArg K.addCut h.lower_eq, Cut.label_mono subset_rfl h.label_subset, _, c, c', hc⟩
  exchange_bend K e P Q h := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle P.normal_lower e).2.1
    exact ⟨congrArg K.addCut h.lower_eq, Cut.label_mono subset_rfl h.label_subset, _, c, c', hc⟩
  exchange_bend_sum K e P Q h := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle P.normal_lower e).2.2
    exact ⟨congrArg K.addCut h.lower_eq, Cut.label_mono subset_union_left h.label_subset, _, c, c',
      hc⟩

end FurtherProofs.FloerNaturality

end
