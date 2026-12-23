import Canon.Lemmas.KTheory.GradedKaroubi

/-!
# The class of a graded twisted bundle as a difference

If no element of the group is odd, a graded twisted bundle over a compact Hausdorff space is the sum
of an even and an odd one, and its class in Karoubi's group is the difference of the classes of the
even and the odd part.
-/

namespace KTheory.KaroubiK

open GradedTwistedBundle

/-- **The class of a graded twisted bundle is that of its even part minus that of its odd part** if
no element of the group is odd: over a compact Hausdorff space the bundle has the two parts `Q` and
`R`, and for any such parts the class is the difference of the classes of `Q` and `R`, both with the
even gradation. -/
theorem ofGraded_eq_sub {τ : EquivariantTwist} (hc : τ.paritySign = 1)
    [CompactSpace τ.space] [T2Space τ.space] [τ.kernel.FiniteIndex]
    (P : GradedTwistedBundle τ (.trivial τ)) :
    (∃ Q R : TwistedBundle τ, P.IsDirectSum (even hc Q) (odd hc R)) ∧
      ∀ Q R : TwistedBundle τ, P.IsDirectSum (even hc Q) (odd hc R) →
        ofGraded P = ofGraded (even hc Q) - ofGraded (even hc R) := by
  have := Fintype.ofFinite (τ.sym ⧸ τ.kernel)
  refine ⟨exists_even_odd hc P, fun Q R ⟨f, hf, hg, _⟩ => ?_⟩
  have h : GradationTriple.IsDirectSum ⟨P.toTwistedBundle, P.grading, -P.grading⟩
      ⟨Q, Q.constGradation hc 1, -Q.constGradation hc 1⟩
      ⟨R, R.constGradation hc (-1), -R.constGradation hc (-1)⟩ :=
    ⟨f, hf, hg, fun x v => (map_neg (f x) _).trans (congrArg _ (hg x v))⟩
  refine (mk_of_isDirectSum h).trans ((congrArg _ ?_).trans (sub_eq_add_neg _ _).symm)
  rw [neg_constGradation, neg_neg, ofGraded, ← mk_swap]
  exact congrArg (fun η => mk ⟨R, η, R.constGradation hc 1⟩) (neg_constGradation hc R 1).symm

end KTheory.KaroubiK
