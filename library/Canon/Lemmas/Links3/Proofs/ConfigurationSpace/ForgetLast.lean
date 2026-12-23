/-
Forgetting the last point of a configuration in the plane.
-/
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Published3.ConfigurationSpace.FadellNeuwirth

/-!
# Forgetting the last point of a configuration

The proof that the configurations of points of the plane have trivial higher homotopy groups uses
its own map `ConfigurationSpace.init`, the first `n` points of a configuration of `n + 1` points of
`ℂ`, and its bundled form `ConfigurationSpace.initMap`. They are the projection of Fadell and
Neuwirth for the plane.

## Main results

* `Published3.Links.ForgetLast.forgetLast_apply`: as a function.
* `Published3.Links.ForgetLast.forgetLast_eq_initMap`: as a continuous map.
-/

namespace Published3.Links.ForgetLast

/-- The projection of Fadell and Neuwirth sends a configuration in the plane to its first `n`
points, in the sense of the proof. -/
theorem forgetLast_apply {n : ℕ} (q : _root_.ConfigurationSpace.Tuples (n + 1)) :
    ConfigurationSpace.forgetLast ℂ n q = _root_.ConfigurationSpace.init q := rfl

/-- The projection of Fadell and Neuwirth for the plane is the map of the proof that forgets the
last point. -/
theorem forgetLast_eq_initMap (n : ℕ) :
    ConfigurationSpace.forgetLast ℂ n = _root_.ConfigurationSpace.initMap n := rfl

end Published3.Links.ForgetLast
