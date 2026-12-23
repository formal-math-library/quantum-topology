import Canon.Lemmas.Braid.DualSummit
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# Left-weighted pairs of canonical factors by the length

* `Braid.isLeftWeighted_bandGenerators_iff`: a pair of canonical factors of a braid group is
  left-weighted if its first factor is as long as possible.
-/

namespace Braid

open Garside

/-- **Left-weighted pairs, in the form of Birman, Ko and Lee**: among all decompositions `A' * B'` of
the product `A * B` into two canonical factors, the first factor `A` has the greatest length in the
band generators. -/
theorem isLeftWeighted_bandGenerators_iff {n : ℕ} (hn : 2 ≤ n) {A B : BraidGroup n}
    (hA : A ∈ simples (bandGenerators n) (dualGarside n))
    (hB : B ∈ simples (bandGenerators n) (dualGarside n)) :
    IsLeftWeighted (bandGenerators n) (dualGarside n) A B ↔
      ∀ A' ∈ simples (bandGenerators n) (dualGarside n),
        ∀ B' ∈ simples (bandGenerators n) (dualGarside n), A' * B' = A * B →
          positiveLength (bandGenerators n) A' ≤ positiveLength (bandGenerators n) A :=
  ((dualSummitHyp n hn).isLeftWeighted_iff_forall_positiveLength_le hA hB).trans
    ⟨fun h A' hA' B' => h A' B' hA', fun h A' B' hA' => h A' hA' B'⟩

end Braid
