/-
The points of a fibre of the multiplicative moment map of a quiver over any algebra.
-/
import Canon.QuantumGroup.QuantumQuiver.MomentMap

/-!
# The functor of points of a fibre of the moment map

The ideal of the fibre over the scalar matrices `g` has the right scheme structure: over every
commutative algebra `B` a point of the framed representations kills it exactly when its moment map
is `g`.
-/

namespace QuantumGroup.FramedCoordinateRing

universe u v w

variable {k : Type w} [CommRing k] {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- **The fibre of the moment map as a scheme.** Over every commutative algebra `B`, a point of the
framed representations lies in the closed subscheme of `FramedCoordinateRing.fibreIdeal` exactly
when the multiplicative moment map sends it to the scalar matrices `g`. -/
theorem forall_mem_fibreIdeal_iff_map_momentMap {B : Type*} [CommRing B] [Algebra k B]
    (x : FramedCoordinateRing k Q d →ₐ[k] B) (g : Q.I₀ → k) :
    (∀ y ∈ FramedCoordinateRing.fibreIdeal k Q d g, x y = 0) ↔
      ∀ v, (FramedCoordinateRing.momentMap k Q d v).map x =
        g v • (1 : Matrix (Fin (d v)) (Fin (d v)) B) := by
  have h (v i j) : x ((momentMap k Q d v -
      g v • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing k Q d))) i j) =
      ((momentMap k Q d v).map x - g v • (1 : Matrix (Fin (d v)) (Fin (d v)) B)) i j := by
    simp only [Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.smul_apply, map_smul,
      Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨fun hx v => ?_, fun hx y hy => ?_⟩
  · ext i j
    rw [← sub_eq_zero, ← Matrix.sub_apply, ← h]
    exact hx _ (Ideal.subset_span ⟨v, i, j, rfl⟩)
  · have hle : fibreIdeal k Q d g ≤ RingHom.ker x.toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨v, i, j, rfl⟩
      exact (h v i j).trans (by rw [hx, sub_self, Matrix.zero_apply])
    exact hle hy

end QuantumGroup.FramedCoordinateRing
