/-
A component of a framed link, as a framed knot.
-/
import Canon.Lemmas.Knot.Framed

/-!
# The components of a framed link

* `Knot.FramedLink.component K i`: the `i`-th component of the framed link `K`, with its field,
  as a framed link with one component.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The `i`-th component of a framed link, as a framed knot: the `i`-th curve of the link with
the field along it. -/
noncomputable def component (K : FramedLink F n) (i : Fin n) : FramedLink F 1 where
  toLink := K.toLink.component i
  framing _ := K.framing i
  contDiff_framing' _ := K.contDiff_framing i
  periodic_framing' _ := K.periodic_framing i
  not_tangent' _ t c := K.not_tangent i t c

/-- The curve of a component. -/
@[simp] theorem component_toFun (K : FramedLink F n) (i : Fin n) (j : Fin 1) (t : ℝ) :
    (K.component i).toFun j t = K.toFun i t := rfl

/-- The field of a component. -/
@[simp] theorem component_framing (K : FramedLink F n) (i : Fin n) (j : Fin 1) (t : ℝ) :
    (K.component i).framing j t = K.framing i t := rfl

/-- The link under a component is the component of the link. -/
@[simp] theorem component_toLink (K : FramedLink F n) (i : Fin n) :
    (K.component i).toLink = K.toLink.component i := rfl

/-- A framed knot is its only component. -/
theorem component_zero (K : FramedLink F 1) : K.component 0 = K :=
  ext' (fun j t => by rw [Fin.fin_one_eq_zero j]; rfl)
    (fun j t => by rw [Fin.fin_one_eq_zero j]; rfl)

end FramedLink

end Knot
