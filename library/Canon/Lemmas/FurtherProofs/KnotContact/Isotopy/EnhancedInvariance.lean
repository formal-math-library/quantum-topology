/-
Invariance of the enhanced triple of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Isomorphic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Isotopic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleMap

/-!
# The enhanced triple is invariant

If the triples of small changes of nondegenerate data are isomorphic, and so are those before and
after a simple fold of the chords, then so are the triples of all data for isotopic knots.

## Main results

* `KnotContact.LinkChoices.isomorphicFixingTorus_of_isotopicB`: invariance under isotopy.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

namespace LinkChoices

/-- **The enhanced triple is invariant.** -/
theorem isomorphicFixingTorus_of_isotopicB
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ D : LinkChoices K, D.point = p ∧ D.acs = J' n) ∧ StructureTendsto R J' J)
    (hlocal : ∀ (R : ℝ) (K₀ : SpaceKnot) (p₀ : Space) (J₀ : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K₀ p₀ → IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (D : ∀ n, LinkChoices (K n)) (D' : ∀ n, LinkChoices (K' n)),
        KnotTendsto K K₀ → KnotTendsto K' K₀ → Tendsto (fun n => (D n).point) atTop (𝓝 p₀) →
        Tendsto (fun n => (D' n).point) atTop (𝓝 p₀) →
        StructureTendsto R (fun n => (D n).acs) J₀ → StructureTendsto R (fun n => (D' n).acs) J₀ →
        ∃ n, (D n).IsomorphicFixingTorus (D' n))
    (hfold : ∀ (F : ℝ → SpaceKnot) (P : ℝ → Space) (t₀ : ℝ),
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.1 0 x.2) → ContDiff ℝ ∞ P → HasSimpleFolds F P t₀ →
      ¬ HasMorseLinkChords (F t₀) (P t₀) →
      HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀)) → ∀ ε > 0,
      ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (D : LinkChoices (F t))
        (D' : LinkChoices (F t')),
          D.point = P t ∧ D'.point = P t' ∧ D.IsomorphicFixingTorus D')
    {K K' : SpaceKnot} (h : K.IsotopicB K') (D : LinkChoices K) (D' : LinkChoices K') :
    D.IsomorphicFixingTorus D' := by
  refine rel_of_isotopicB (D := Σ K : SpaceKnot, LinkChoices K)
    (rel := fun x y => x.2.IsomorphicFixingTorus y.2)
    (IsDatum := fun x K p J => x.1 = K ∧ x.2.point = p ∧ x.2.acs = J)
    IsomorphicFixingTorus.symm IsomorphicFixingTorus.trans ?_
    (fun R K p J h1 h2 h3 h4 h5 => ?_)
    (fun R K₀ p₀ J₀ h1 h2 K K' p p' J J' x x' h3 h4 h5 h6 h7 h8 hx hx' => ?_)
    (fun F P t₀ h1 h2 h3 h4 h5 ε hε => ?_) h D.isRegular.nondegenerate.hasMorseLinkChords
    D'.isRegular.nondegenerate.hasMorseLinkChords (x := ⟨K, D⟩) (x' := ⟨K', D'⟩) ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩
  · rintro ⟨K, D⟩ _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨D.isRegular.cylindrical, D.isRegular.standard_at_infinity⟩
  · obtain ⟨J', h6, h7⟩ := hdense R K p J h1 h2 h3 h4 h5
    exact ⟨J', fun n => (h6 n).imp' (fun D => ⟨K, D⟩) fun D hD => ⟨rfl, hD⟩, h7⟩
  · obtain rfl : K = fun n => (x n).1 := funext fun n => (hx n).1.symm
    obtain rfl : K' = fun n => (x' n).1 := funext fun n => (hx' n).1.symm
    obtain rfl : p = fun n => (x n).2.point := funext fun n => (hx n).2.1.symm
    obtain rfl : p' = fun n => (x' n).2.point := funext fun n => (hx' n).2.1.symm
    obtain rfl : J = fun n => (x n).2.acs := funext fun n => (hx n).2.2.symm
    obtain rfl : J' = fun n => (x' n).2.acs := funext fun n => (hx' n).2.2.symm
    exact hlocal R K₀ p₀ J₀ h1 h2 _ _ _ _ h3 h4 h5 h6 h7 h8
  · obtain ⟨t, ht, t', ht', D, D', hD, hD', h6⟩ := hfold F P t₀ h1 h2 h3 h4 h5 ε hε
    exact ⟨t, ht, t', ht', ⟨_, D⟩, ⟨_, D'⟩, _, _, ⟨rfl, hD, rfl⟩, ⟨rfl, hD', rfl⟩, h6⟩

end LinkChoices

end KnotContact

end
