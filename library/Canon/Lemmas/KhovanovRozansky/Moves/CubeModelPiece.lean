import Canon.Lemmas.KhovanovRozansky.Moves.CubeHomogeneous
import Canon.Lemmas.KhovanovRozansky.Moves.CubeModelTransfer
import Canon.Lemmas.Soergel.Internal

/-!
# The parts of a complex modelled by a cube of quotients

A model of a complex of graded bimodules by a cube of quotients of a polynomial ring takes an
element of bidegree `(a, b)` to a family of classes of homogeneous polynomials at the vertices of
one cohomological degree.  When the comparison map is injective and the ideals of the cube are
homogeneous, this property of the values characterises the elements of bidegree `(a, b)`.

* `KhovanovRozansky.CubeModel.component_Θ`: the part of bidegree `(a + a₀, b + b₀)` of the value
  of a model is the value on the part of bidegree `(a, b)`.
* `KhovanovRozansky.CubeModel.mem_piece_iff`: the parts of the complex are detected by the values
  of an injective model over a homogeneous cube.
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

namespace CubeModel

variable {m : ℕ} {ι T : Type} [Fintype T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ}

/-- Over a cube with homogeneous ideals, the part of bidegree `(a + a₀, b + b₀)` of the value of
a model at `u` is the value of the model at the part of `u` of bidegree `(a, b)`. -/
theorem component_Θ (M : CubeModel Y C top bot a₀ b₀) (hC : C.IsHomogeneous) (a b : ℤ)
    (u : Y.carrier) :
    C.component (a + a₀) (b + b₀) (M.Θ u) =
      M.Θ (Internal.proj (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal (a, b) u) := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal
    (motive := fun u => C.component (a + a₀) (b + b₀) (M.Θ u) =
      M.Θ (Internal.proj (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal (a, b) u))
    ?_ ?_ ?_ u
  · rw [map_zero, map_zero, map_zero, C.component_zero hC]
  · rintro ⟨a', b'⟩ v hv
    rw [M.component_Θ_of_mem hC hv]
    by_cases h : a + a₀ = a' + a₀ ∧ b + b₀ = b' + b₀
    · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [if_pos h, Internal.proj_of_mem (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal
        (i := (a, b)) hv]
    · have hne : ((a, b) : ℤ × ℤ) ≠ (a', b') := fun e =>
        h ⟨by rw [(Prod.mk.inj e).1], by rw [(Prod.mk.inj e).2]⟩
      rw [if_neg h, Internal.proj_of_mem_ne (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal
        (j := (a', b')) hne hv, map_zero]
  · intro v w hv hw
    rw [map_add, C.component_add hC, hv, hw, map_add, map_add]

/-- **The parts of a complex are detected by an injective model.**  For an injective model of a
complex of graded bimodules over a cube of quotients with homogeneous ideals, an element lies in
the part of bidegree `(a, b)` exactly when its values vanish off the vertices of degree `b + b₀`
and are classes of homogeneous polynomials of degree `a + a₀` minus the shift of the vertex. -/
theorem mem_piece_iff (M : CubeModel Y C top bot a₀ b₀)
    (hM : Function.Injective M.Θ) (hC : C.IsHomogeneous) (a b : ℤ) (u : Y.carrier) :
    u ∈ Y.piece a b ↔ ∀ t, (C.deg t ≠ b + b₀ → M.Θ u t = 0) ∧
      ∃ q, HasDegree q (a + a₀ - C.shift t) ∧ M.Θ u t = Ideal.Quotient.mk (C.I t) q := by
  refine ⟨M.Θ_piece a b u, fun H => ?_⟩
  have hcomp : C.component (a + a₀) (b + b₀) (M.Θ u) = M.Θ u := by
    funext t
    obtain ⟨h0, q, hq, hq'⟩ := H t
    simp only [QuotientCube.component]
    by_cases hB : C.deg t = b + b₀
    · rw [if_pos hB, hq', quotComponent_mk_same (hC t) hq]
    · rw [if_neg hB, h0 hB]
  have hu : u = Internal.proj (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal (a, b) u :=
    hM (hcomp.symm.trans (M.component_Θ hC a b u))
  rw [hu]
  exact Internal.proj_mem (fun p : ℤ × ℤ => Y.piece p.1 p.2) Y.isInternal (a, b) u

end CubeModel

end KhovanovRozansky
