/-
Relations between a Morita context and another linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Second

/-!
# Relations of Morita contexts

Let a Morita context be related to another linear Gray category, so that all 1-morphisms between
first members of pairs belong to pairs.  Then the pairs are a model of the context, if there are
enough of them.

## Main definitions

* `GrayRelation.HasDuals R`: first members of pairs have first members of pairs as duals.

## Main results

* `GrayRelation.isWeakEquivalence_fst`: the first members of pairs are a weak equivalence.
* `GrayRelation.hasDuals_gray`: pairs have duals.
-/

universe w u

open CategoryTheory HigherFusion Limits TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)

namespace FurtherProofs.MultifusionClassification.GrayRelation

open ShortProofs.HigherFusion

/-- First members of pairs have first members of pairs as duals. -/
def HasDuals {k : Type w} [Field k] {ι : Type} {X Y : LinearGrayCat.{w, u} k ι}
    (R : GrayRelation X Y) : Prop :=
  ∀ {i j : ι} (a : R.P.Obj i j), (∃ b : R.P.Obj j i, X.IsDualPair a.fst b.fst) ∧
    ∃ b : R.P.Obj j i, X.IsDualPair b.fst a.fst

variable {k : Type u} [Field k] {n : ℕ} {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
  {Y : LinearGrayCat.{u, u} k (Fin (n + 1))} {R : GrayRelation X.toGrayCat Y}

variable (hX : InvertibleContext k X) (hR : R.HasDuals) {o : Fin (n + 1)}
  (h : ∀ i, ∃ a : R.P.Obj i o, ¬ IsZero (𝟙 a.fst))

include hX hR h

/-- There are pairs of objects that are not zero between any two objects. -/
theorem exists_not_isZero (i j : Fin (n + 1)) : ∃ a : R.P.Obj i j, ¬ IsZero (𝟙 a.fst) := by
  obtain ⟨a, ha⟩ := h i
  obtain ⟨b, hb⟩ := h j
  obtain ⟨c, hc⟩ := (hR b).2
  obtain ⟨y, hy⟩ := (hX.isConnectedAt i).exists_isCondensate ha
  exact ⟨tensorObj a c, not_isZero_tensor hy (FurtherNotions.WittBimodule.not_isZero_id_leftDual hc hb)⟩

/-- **The first members of pairs** are a weak equivalence. -/
theorem isWeakEquivalence_fst (h' : ∀ {i j : Fin (n + 1)} {a b : R.P.Obj i j} (p : a.fst ⟶ b.fst),
    ∃ q : a.snd ⟶ b.snd, R.one p q) : IsWeakEquivalence R.fstFunctor := by
  refine R.isWeakEquivalence_fstFunctor (fun f => ?_) fun i j => ?_
  · obtain ⟨g, hg⟩ := h' f
    exact ⟨⟨f, g, hg⟩, ⟨Iso.refl f⟩⟩
  · obtain ⟨a, ha⟩ := exists_not_isZero hX hR h i j
    intro y
    obtain ⟨l, _, f, g, s, r, h⟩ := WittInvertible.generates_single hX a.fst ha y
    exact ⟨l, fun _ => a, f, g, s, r, h⟩

omit hX h in
/-- **Pairs have duals.** -/
theorem hasDuals_gray (h : IsWeakEquivalence R.fstFunctor) : R.gray.HasDuals := fun a => by
  obtain ⟨⟨b, hb⟩, c, hc⟩ := hR a
  exact ⟨⟨b, isDualPair_of_map _ h.isEquivalence hb⟩, c, isDualPair_of_map _ h.isEquivalence hc⟩

end FurtherProofs.MultifusionClassification.GrayRelation
