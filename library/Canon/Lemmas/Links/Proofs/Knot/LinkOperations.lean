import Canon.Bridge.Proofs.Knot.Unoriented

/-!
# Unknots, mirror images and reverses of links in two parametrisations

A link of `ℝ³` is written in the library in two ways: as `Knot.Link`, with components of period
`2π` and the number of components in the type, and as `Canon.Link`, with components of period one
and the number of components as a field. The change of parameter `t ↦ 2πt`, which is
`Knot.Link.toPeriodOne`, identifies the two (`linkEquiv`). Under it the unknots, the mirror images
and the reverses of the two kinds of link are the same.

## Main results

* `Published.Links.Knot.linkEquiv`: the two kinds of link are in bijection.
* `Published.Links.Knot.isUnknot_linkEquiv_iff`: the unknots correspond.
* `Published.Links.Knot.linkEquiv_mirror`: the mirror images correspond.
* `Published.Links.Knot.linkEquiv_reverse`: the reverses correspond.
-/

noncomputable section

open scoped Manifold
open Real

namespace Published.Links.Knot

variable {n : ℕ}

/-- Links `Knot.Link` of `ℝ³`, with any number of components of period `2π`, are in bijection with
links `Canon.Link`, with components of period one, by the change of parameter `t ↦ 2πt`. -/
def linkEquiv :
    (Σ n : ℕ, _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) ≃
      Canon.Link where
  toFun L := L.2.toPeriodOne
  invFun M := ⟨M.numComponents, _root_.Knot.Link.ofPeriodOne M (Equiv.refl _)⟩
  left_inv L := Sigma.ext rfl (heq_of_eq (_root_.Knot.Link.ofPeriodOne_toPeriodOne L.2))
  right_inv M := _root_.Knot.Link.toPeriodOne_ofPeriodOne M

/-- The bijection `linkEquiv` keeps the number of components. -/
theorem numComponents_linkEquiv
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (linkEquiv ⟨n, L⟩).numComponents = n := rfl

/-- The bijection `linkEquiv` runs every component at `2π` times the speed. -/
theorem linkEquiv_curve
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : (linkEquiv ⟨n, L⟩).curve i t = L i (2 * π * t) := rfl

/-- The unknots `Canon.Link.IsUnknot` are the unknots `Knot.Link.IsUnknot`: under the bijection
`linkEquiv` of the two kinds of link, a link corresponds to an unknot of period one exactly when
it has one component and is, as a knot of period `2π`, isotopic to the plane circle. -/
theorem isUnknot_linkEquiv_iff (L : Σ n : ℕ,
    _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.Link.IsUnknot (linkEquiv L) ↔
      ∃ K : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        L = ⟨1, K⟩ ∧ K.IsUnknot := by
  constructor
  · intro h
    obtain ⟨n, L⟩ := L
    obtain ⟨_, e, _⟩ := id h
    obtain rfl : n = 1 := Fin.equiv_iff_eq.1 ⟨e⟩
    exact ⟨L, rfl, _root_.Knot.Link.isUnknot_toPeriodOne_iff.1 h⟩
  · rintro ⟨K, rfl, hK⟩
    exact _root_.Knot.Link.isUnknot_toPeriodOne_iff.2 hK

/-- The mirror image `Knot.Link.mirror` is the mirror image `Canon.Link.mirror`: the bijection
`linkEquiv` of the two kinds of link carries one to the other. -/
theorem linkEquiv_mirror
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    linkEquiv ⟨n, L.mirror⟩ = (linkEquiv ⟨n, L⟩).mirror :=
  Canon.Link.mk_congr (fun _ _ => rfl) ..

/-- The reverse `Knot.Link.reverse` is the reverse `Canon.Link.reverse`: the bijection `linkEquiv`
of the two kinds of link carries one to the other. -/
theorem linkEquiv_reverse
    (L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    linkEquiv ⟨n, L.reverse⟩ = (linkEquiv ⟨n, L⟩).reverse :=
  _root_.Knot.Link.toPeriodOne_reverse L

end Published.Links.Knot
