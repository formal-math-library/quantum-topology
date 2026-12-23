/-
Shells over isotopic cobordisms have the same map.
-/
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Core
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Transport
import Canon.Lemmas.Lasagna.Twist.Shells.Ends

/-!
# Shells over isotopic cobordisms

When the framings of all links are ignored, any two shells over isotopic link cobordisms whose
surfaces have angles relative to their level ends have the same map.

## Main results

* `Lasagna.Theory.totalMap_eq_of_isShellOver`: two shells over one cobordism.
* `Lasagna.Theory.totalMap_eq_of_isotopicB`: shells over isotopic cobordisms.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {K K' : SphereLink} {m m' : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S S' : Knot.LinkCobordism L L'}
  {E E' : Diagram (fun _ : Unit => K) K'}

/-- **Two shells over one cobordism.** -/
theorem Theory.totalMap_eq_of_isShellOver (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hE : E.IsShellOver S) (hE' : E'.IsShellOver S)
    (hang : HasAngles S.surface (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1})) :
    A.totalMap E = A.totalMap E' :=
  A.totalMap_eq_of_collars hI E E' (r := 1 / 2) (by norm_num) (by norm_num) hE.1 hE'.1
    (hE.2.trans hE'.2.symm) (hE.hasAngles hang) hE.exists_collar.1 hE.exists_collar.2

/-- **Shells over isotopic cobordisms.** -/
theorem Theory.totalMap_eq_of_isotopicB (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hE : E.IsShellOver S) (hE' : E'.IsShellOver S') (h : S.IsotopicB S')
    (hang : HasAngles S.surface (S.surface ∩ {q | q.2 = 0 ∨ q.2 = 1})) :
    A.totalMap E = A.totalMap E' := by
  obtain ⟨E₁, hE₁, he⟩ := A.exists_isShellOver_of_isotopicB hE h
  rw [← he]
  exact Theory.totalMap_eq_of_isShellOver hI hE₁ hE' (hasAngles_of_isotopicB h hang)

end Lasagna

end
