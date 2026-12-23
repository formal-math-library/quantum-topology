import Canon.Lemmas.InstantonFloer.Proofs.SharpIndependence

/-!
# Two-good data for the group `J♯` of a web

The instanton homology of the 3-sphere with a web and the Hopf link in a small ball is formed with
an atlas, a metric and a perturbation, a finite sum of cylinder functions, which is only asked to be
good up to the index two.  All such data give isomorphic groups.

## Main results

* `InstantonWeb.FloerData.nonempty_sharpHomology_equiv`
-/

open scoped Manifold

namespace InstantonWeb

/-- **The homology does not depend on the data**, which are good up to the index two only: for a
web `K` in the 3-sphere with the Hopf link in a ball at infinity, any two atlases, metrics and
perturbations give isomorphic groups. -/
theorem FloerData.nonempty_sharpHomology_equiv {K : Web} {r r' : ℝ} (hr : IsBallRadius K r)
    (hr' : IsBallRadius K r')
    (a : FloerData (𝓡 3) (sharpSet K r) (markedBall r) (hopfArc r))
    (b : FloerData (𝓡 3) (sharpSet K r') (markedBall r') (hopfArc r'))
    (ha : IsPositiveAtlas a.atlas ∧ ∀ p ∈ sharpSet K r, a.atlas.IsConicalAt p)
    (hb : IsPositiveAtlas b.atlas ∧ ∀ p ∈ sharpSet K r', b.atlas.IsConicalAt p) :
    Nonempty (a.homology ≃ₗ[ZMod 2] b.homology) :=
  have ⟨Φ, _⟩ := SharpData.exists_homology_equiv K
  ⟨Φ ⟨⟨r, hr⟩, a, ha⟩ ⟨⟨r', hr'⟩, b, hb⟩⟩

end InstantonWeb
