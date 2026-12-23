import Canon.Other.Proofs.Manifold.Slope
import Canon.Skein.Torus.Basic

/-!
# Linear curves on the torus, with the winding numbers in two orders

For two integers there is a closed curve on `S¹ × S¹` that winds around the two factors so many
times. The library has it twice. `torusCurve p q` is `z ↦ (z ^ p, z ^ q)`, with the winding number
around the first factor first. `Canon.torusCurve p q` is the curve `p μ + q λ` on the boundary of
the solid torus `S¹ × D²`, whose meridian `μ` is the second factor, so it is
`z ↦ (z ^ q, z ^ p)`. The two are the same family of curves, with the two integers exchanged.

## Main results

* `Published.Links.TorusCurve.torusCurve_eq`: the two agree after the integers are exchanged.
* `Published.Links.TorusCurve.prodSwap_comp_torusCurve`: equivalently, after the two factors of the
  torus are exchanged.
* `Published.Links.TorusCurve.torusCurve_eq_same_iff`: for the same pair of integers in the same
  order they agree only on the diagonal.
-/

namespace Published.Links.TorusCurve

/-- The curve `Canon.torusCurve p q`, that is `p μ + q λ`, is the curve `torusCurve q p`, which
winds `q` times around the first factor of the torus and `p` times around the second. -/
theorem torusCurve_eq (p q : ℤ) : Canon.torusCurve p q = _root_.torusCurve q p := rfl

/-- The exchange of the two factors of the torus carries `torusCurve p q` to
`Canon.torusCurve p q`. -/
theorem prodSwap_comp_torusCurve (p q : ℤ) :
    ContinuousMap.prodSwap.comp (_root_.torusCurve p q) = Canon.torusCurve p q := rfl

/-- For the same integers in the same order, `Canon.torusCurve` and `torusCurve` are the same curve
only when the two integers are equal. -/
theorem torusCurve_eq_same_iff {p q : ℤ} :
    Canon.torusCurve p q = _root_.torusCurve p q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  exact Circle.eq_of_homotopic_zpow (f := ContinuousMap.snd.comp (Canon.torusCurve p q))
    (fun _ => rfl) (fun z => congrArg Prod.snd (DFunLike.congr_fun h z)) (.refl _)

end Published.Links.TorusCurve
