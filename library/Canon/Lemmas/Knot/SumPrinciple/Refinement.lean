/-
The refinement lemma for two splittings of a knot, by induction over surgeries of the cutting
sphere, and the uniqueness of prime decompositions.
-/
import Canon.Lemmas.Knot.SumPrinciple.EvenStep
import Canon.Lemmas.Knot.SumPrinciple.Reduction
import Canon.Lemmas.Knot.SumPrinciple.RefinementHalfTurn

/-!
# The refinement lemma

Let `(k₁, k₂, k)` be knots in sum position: the sum `k` is `k₁` on the left of the plane `x = 0`
and `k₂` on its right.  Let a smooth sphere `S`, transverse to the plane and off the two points
of `k` on it, cut `k` into the types `X` and `Y` (`Knot.SplitsAlong`).  Then the splittings
`(k₁, k₂)` and `(X, Y)` of `k` have a common refinement (`Knot.HasCommonRefinement`), provided
the knots of smaller genus have the refinement property.  The proof is an induction on the number
of curves in which `S` meets the plane:

* if there is none, `S` lies on one side of the plane and cuts one of the summands
  (`Knot.hasCommonRefinement_of_forall_ne`);
* otherwise some curve of the cut has a side on the plane that is free of `S`
  (`Knot.IsSmoothSphere.exists_free_circle_level`).  If the knot does not cross the disc bounded
  there, a surgery along it gives a sphere with fewer curves that cuts `k` into the same types
  (`Knot.exists_fewer_of_free`, the even step).  If the knot crosses the disc once, the surgery
  gives two spheres with fewer curves that cut `k` into `(C', C'' # Y)` and `(C'', C' # Y)` with
  `X = C' # C''`, or the same with `X` and `Y` exchanged (the odd step), and the refinement
  property of the knots of smaller genus combines the refinements for the two spheres
  (`Knot.hasCommonRefinement_of_forall_step`).

Every two splittings of a knot can be brought into this position
(`Knot.hasSplittingRefinement_of_forall_genus_lt`), so every knot has the refinement property,
which gives Schubert's lemma on a prime summand and the uniqueness of the decomposition of a knot
into prime knots.

The odd step enters the statements of this file as the hypothesis `hodd`.

## Main statements

* `Knot.hasCommonRefinement_of_splitsAlong`: the refinement lemma for a sum position and a
  smooth sphere.
* `Knot.hasSplittingRefinement_of_oddStep`: every knot has the refinement property.
* `Knot.exists_unique_prime_decomposition_of_oddStep`: Schubert's theorem on prime
  decompositions.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable
  (hodd : ∀ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ)
    (X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (γ : Circle → ℂ),
    IsSumPosition (k₁ 0) (k₂ 0) (k 0) → IsSmoothSphere S → IsRegularLevel ∅ S 0 →
    levelPoint 0 1 ∉ S → levelPoint 0 (-1) ∉ S → Continuous γ → Function.Injective γ →
    (∀ z ∈ range γ, levelPoint 0 z ∈ S) → (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) →
    IsClosed (levelPoint 0 ⁻¹' S \ range γ) →
    (∀ z ∈ Jordan.inside (range γ), levelPoint 0 z ∉ S) →
    ((1 : ℂ) ∈ Jordan.inside (range γ) ∨ (-1 : ℂ) ∈ Jordan.inside (range γ)) →
    ¬((1 : ℂ) ∈ Jordan.inside (range γ) ∧ (-1 : ℂ) ∈ Jordan.inside (range γ)) →
    SplitsAlong S k a b X Y →
    ∃ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))) (a₁ b₁ a₂ b₂ : ℝ)
      (C' C'' R' R'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (IsSmoothSphere S₁ ∧ IsRegularLevel ∅ S₁ 0 ∧ levelPoint 0 1 ∉ S₁ ∧
        levelPoint 0 (-1) ∉ S₁) ∧
      (IsSmoothSphere S₂ ∧ IsRegularLevel ∅ S₂ 0 ∧ levelPoint 0 1 ∉ S₂ ∧
        levelPoint 0 (-1) ∉ S₂) ∧
      Nat.card (ConnectedComponents ↥(S₁ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      Nat.card (ConnectedComponents ↥(S₂ ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) <
        Nat.card (ConnectedComponents ↥(S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})) ∧
      SplitsAlong S₁ k a₁ b₁ C' R' ∧ SplitsAlong S₂ k a₂ b₂ C'' R'' ∧
      ((IsConnectedSum C' C'' X ∧ IsConnectedSum C'' Y R' ∧ IsConnectedSum C' Y R'') ∨
        (IsConnectedSum C' C'' Y ∧ IsConnectedSum C'' X R' ∧ IsConnectedSum C' X R'')))
include hodd

/-- **The refinement lemma for a sum position and a smooth sphere.**  Let `(k₁, k₂, k)` be knots
in sum position and let a smooth sphere `S`, transverse to the plane `x = 0` and off the two
points of `k` on the plane, cut `k` at the parameters `a` and `b` into the types `X` and `Y`.  If
the knots of smaller genus than `k` have the refinement property, the splittings `(k₁, k₂)` and
`(X, Y)` of `k` have a common refinement.  The odd step of the induction on the number of curves
of `S` on the plane is the hypothesis `hodd`. -/
theorem hasCommonRefinement_of_splitsAlong {S : Set (EuclideanSpace ℝ (Fin 3))}
    {k₁ k₂ k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}
    (hk : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S 0) (h₁ : levelPoint 0 1 ∉ S) (h₂ : levelPoint 0 (-1) ∉ S)
    (h : SplitsAlong S k a b X Y)
    (hgen : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, genus M < genus k →
      HasSplittingRefinement M) : HasCommonRefinement k₁ k₂ X Y := by
  refine hasCommonRefinement_of_forall_step (K := k)
    (ι := Set (EuclideanSpace ℝ (Fin 3)) × ℝ × ℝ)
    (fun i => Nat.card (ConnectedComponents ↥(i.1 ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0})))
    (fun i X Y => (IsSmoothSphere i.1 ∧ IsRegularLevel ∅ i.1 0 ∧ levelPoint 0 1 ∉ i.1 ∧
      levelPoint 0 (-1) ∉ i.1) ∧ SplitsAlong i.1 k i.2.1 i.2.2 X Y) hgen ?_ ?_ (S, a, b)
    ⟨⟨hS, hreg, h₁, h₂⟩, h⟩
  · rintro ⟨S, a, b⟩ X Y ⟨⟨hS, -⟩, h⟩
    exact h.isConnectedSum hS.hasFramedSumPrinciple
  · rintro ⟨S, a, b⟩ X Y ⟨⟨hS, hreg, h₁, h₂⟩, h⟩
    by_cases h0 : ∀ p ∈ S, p 0 ≠ 0
    · exact Or.inl (hasCommonRefinement_of_forall_ne hk hS h0 h)
    have hne : (levelPoint 0 ⁻¹' S).Nonempty := by
      push Not at h0
      obtain ⟨p, hp, hp0⟩ := h0
      have hmem : p ∈ S ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0} := ⟨hp, hp0⟩
      rw [IsSmoothSphere.inter_level_eq_image] at hmem
      obtain ⟨z, hz, -⟩ := hmem
      exact ⟨z, hz⟩
    obtain ⟨γ, hγ, hinj, hγS, hsm, hcl, hfree⟩ := hS.exists_free_circle_level hreg hne 1 (-1)
    rcases hfree with ⟨hin, hnot⟩ | hout
    · by_cases hone : (1 : ℂ) ∈ Jordan.inside (range γ) ∨ (-1 : ℂ) ∈ Jordan.inside (range γ)
      · obtain ⟨S₁, S₂, a₁, b₁, a₂, b₂, C', C'', R', R'', hg₁, hg₂, hc₁, hc₂, hs₁, hs₂, hsum⟩ :=
          hodd k₁ k₂ k S a b X Y γ hk hS hreg h₁ h₂ hγ hinj hγS hsm hcl hin hone hnot h
        rcases hsum with ⟨hX, hR', hR''⟩ | ⟨hY, hR', hR''⟩
        · exact Or.inr (Or.inr (Or.inl ⟨(S₁, a₁, b₁), (S₂, a₂, b₂), C', C'', R', R'', hc₁, hc₂,
            ⟨hg₁, hs₁⟩, ⟨hg₂, hs₂⟩, hX, hR', hR''⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨(S₁, a₁, b₁), (S₂, a₂, b₂), C', C'', R', R'', hc₁, hc₂,
            ⟨hg₁, hs₁⟩, ⟨hg₂, hs₂⟩, hY, hR', hR''⟩))
      · push Not at hone
        obtain ⟨S', hS', hreg', h₁', h₂', hc, hs⟩ :=
          exists_fewer_of_free hk hS hreg h₁ h₂ hγ hinj hγS hsm hcl
            (Or.inl ⟨hin, hone.1, hone.2⟩) h
        exact Or.inr (Or.inl ⟨(S', a, b), hc, ⟨hS', hreg', h₁', h₂'⟩, hs⟩)
    · obtain ⟨S', hS', hreg', h₁', h₂', hc, hs⟩ :=
        exists_fewer_of_free hk hS hreg h₁ h₂ hγ hinj hγS hsm hcl (Or.inr hout) h
      exact Or.inr (Or.inl ⟨(S', a, b), hc, ⟨hS', hreg', h₁', h₂'⟩, hs⟩)

/-- **The refinement property of every knot**: two splittings of a knot of `ℝ³` into two
summands have a common refinement.  The odd step of the induction over surgeries is the
hypothesis `hodd`. -/
theorem hasSplittingRefinement_of_oddStep (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    HasSplittingRefinement K :=
  hasSplittingRefinement_of_forall_genus_lt
    (fun _ _ _ _ _ _ _ _ hk hS hreg h₁ h₂ h hgen =>
      hasCommonRefinement_of_splitsAlong hodd hk hS hreg h₁ h₂ h hgen) K

/-- **Schubert's theorem on prime decompositions.**  Every knot `K` of `ℝ³` is a connected sum of
a list of nontrivial prime knots, any other such list agrees with it up to order and isotopy, and
a trivial knot is not a connected sum of two nontrivial knots.  The odd step of the induction
over surgeries is the hypothesis `hodd`. -/
theorem exists_unique_prime_decomposition_of_oddStep
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ Ps : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ps, IsPrime P ∧ ¬P.IsotopicB unknot) ∧ IsIteratedConnectedSum Ps K ∧
          ∀ Qs : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            (∀ Q ∈ Qs, IsPrime Q ∧ ¬Q.IsotopicB unknot) → IsIteratedConnectedSum Qs K →
              ∃ Qs' : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
                Qs'.Perm Qs ∧ List.Forall₂ Link.IsotopicB Qs' Ps) ∧
      (K.IsotopicB unknot →
        ∀ K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          ¬K₁.IsotopicB unknot → ¬K₂.IsotopicB unknot → ¬IsConnectedSum K₁ K₂ K) :=
  exists_unique_prime_decomposition_of_primeSummandSplits
    (fun M => (hasSplittingRefinement_of_oddStep hodd M).primeSummandSplits) K

end Knot
