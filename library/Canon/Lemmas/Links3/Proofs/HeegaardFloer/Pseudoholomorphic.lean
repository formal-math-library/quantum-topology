import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Published3.Manifold.Pseudoholomorphic

/-!
# Diffeomorphisms that carry one almost complex structure to another

`HeegaardFloer.ModuliTransport.Intertwines` says that a diffeomorphism carries a path of almost
complex structures to another one.  This means that at every time the diffeomorphism is holomorphic
in the official sense, `Published3.IsPseudoholomorphic`.

## Main results

* `Published3.Links.intertwines_iff_isPseudoholomorphic`: the two notions agree.
-/

namespace Published3.Links

open scoped Manifold ContDiff

/-- **Paths of almost complex structures**: a diffeomorphism carries the path `J` to the path `J'`
if and only if at every time `s` it is `(J s, J' s)`-holomorphic. -/
theorem intertwines_iff_isPseudoholomorphic {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H X'] (Φ : X ≃ₘ^∞⟮I, I⟯ X')
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p) :
    HeegaardFloer.ModuliTransport.Intertwines Φ J J' ↔
      ∀ s, IsPseudoholomorphic (J s) (J' s) Φ :=
  forall_congr' fun _ => (and_iff_right Φ.contMDiff).symm

end Published3.Links
