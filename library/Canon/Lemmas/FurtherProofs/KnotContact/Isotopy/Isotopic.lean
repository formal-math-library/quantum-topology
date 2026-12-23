/-
Invariance of objects attached to isotopic knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.GenericIsotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Folds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StructurePath

/-!
# Isotopic knots

Isotopic knots with points off them are joined by a generic isotopy.  So objects made from a knot,
a point and an admissible structure are equivalent for isotopic knots, if small changes of the data
and simple folds of the chords do not matter.

## Main results

* `KnotContact.rel_of_isotopicB`: invariance under isotopy.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **Invariance for isotopic knots**, given regular structures near every structure, small steps at
nondegenerate data, and one step over each simple fold. -/
theorem rel_of_isotopicB {D : Type*} {rel : D → D → Prop}
    (symm : ∀ {x y}, rel x y → rel y x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    {IsDatum : D → SpaceKnot → Space → (Phase → Phase →L[ℝ] Phase) → Prop}
    (hadm : ∀ {x K p J}, IsDatum x K p J → IsAdmissible J)
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ x, IsDatum x K p (J' n)) ∧ StructureTendsto R J' J)
    (hlocal : ∀ (R : ℝ) (K₀ : SpaceKnot) (p₀ : Space) (J₀ : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K₀ p₀ → IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (p p' : ℕ → Space) (J J' : ℕ → Phase → Phase →L[ℝ] Phase)
        (x x' : ℕ → D), KnotTendsto K K₀ → KnotTendsto K' K₀ → Tendsto p atTop (𝓝 p₀) →
        Tendsto p' atTop (𝓝 p₀) → StructureTendsto R J J₀ → StructureTendsto R J' J₀ →
        (∀ n, IsDatum (x n) (K n) (p n) (J n)) → (∀ n, IsDatum (x' n) (K' n) (p' n) (J' n)) →
        ∃ n, rel (x n) (x' n))
    (hfold : ∀ (F : ℝ → SpaceKnot) (P : ℝ → Space) (t₀ : ℝ),
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.1 0 x.2) → ContDiff ℝ ∞ P → HasSimpleFolds F P t₀ →
      ¬ HasMorseLinkChords (F t₀) (P t₀) →
      HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀)) → ∀ ε > 0,
      ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (x x' : D)
        (J J' : Phase → Phase →L[ℝ] Phase), IsDatum x (F t) (P t) J ∧
          IsDatum x' (F t') (P t') J' ∧ rel x x')
    {K K' : SpaceKnot} (h : K.IsotopicB K') {p p' : Space} (hp : HasMorseLinkChords K p)
    (hp' : HasMorseLinkChords K' p') {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}
    (hx : IsDatum x K p J) (hx' : IsDatum x' K' p' J') : rel x x' := by
  obtain ⟨F, P, hF, hP, rfl, rfl, rfl, rfl, -, -, h1, h2⟩ := exists_generic_isotopy h hp hp'
  refine rel_of_isGenericIsotopy_of_fold (rel := rel) symm trans hadm exists_isStructurePath hdense
    (fun R t _ => hlocal R (F t) (P t))
    ⟨hF, hP.continuous, (h2.union (toFinite {0, 1})).subset fun t ht => ?_⟩ hp hp'
    (fun t ht hb => hfold F P t hF hP (h1 t ht).1 hb (h1 t ht).2) hx hx'
  by_cases h3 : t = 0 ∨ t = 1
  · exact .inr h3
  · rw [not_or] at h3
    exact .inl ⟨ht.1, fun h4 => ht.2 ⟨h4, (h1 t ⟨ht.1.1.lt_of_ne' h3.1, ht.1.2.lt_of_ne h3.2⟩).2⟩⟩

end KnotContact

end
