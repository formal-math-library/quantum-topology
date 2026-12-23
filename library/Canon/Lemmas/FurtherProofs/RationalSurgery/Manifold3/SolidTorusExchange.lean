/-
Exchange of the two solid tori in a surgery on a knot whose complement is a solid torus.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Exchange of the two solid tori

The 3-sphere is the union of two solid tori: the standard tube `T` of the great circle and the
standard tube `T'` of the complementary great circle, whose image is the complement of the great
circle.  Off the two cores they parametrize the same points, with the two angular coordinates
exchanged and the radius inverted:
`T (a, exp (u + b i)) = T' (b, exp (-u + a i))`.

A surgery on the great circle replaces the first solid torus by a new one, so the result is
again a union of two solid tori, and either of them can be taken for the new one.  For gluing
data `e`, `h` with matrix entries `p`, `q`, `r`, `s` this gives gluing data with the entries
`p`, `-r`, `-q`, `s`: the surgery with coefficient `p / q` is also the surgery with coefficient
`p / -r`, where `q r ≡ -1` modulo `p`.  As `r` may be changed by multiples of `p`, the
surgeries on the great circle with coefficients `p / q` and `p / q'` agree whenever
`q q' ≡ 1` modulo `p`; these are the homeomorphisms `L(p, q) ≅ L(p, q')` of lens spaces, with
their orientations.

The file works with the bare maps and does not depend on any definition of surgery.

## Main results

* `Manifold3.SurgeryData.exists_add_mul`: the completing integers `r`, `s` of gluing data can
  be changed to `r + k p`, `s + k q`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3.SurgeryData

open _root_.Manifold3

section AddMul

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q r s : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {e : L.complement → M} {h : Fin n → ℝ × ℂ → M}

/-- The twist of `ℝ × ℂ` in polar coordinates of the plane: the angle `θ` at the parameter `t`
becomes `θ + k t`. -/
theorem twistMap_exp (k : ℤ) (t u θ : ℝ) :
    Knot.Tube.twistMap k (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      (t, Complex.exp ((u : ℂ) + ((θ + (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  unfold Knot.Tube.twistMap
  refine Prod.ext rfl ?_
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The twist of `ℝ × ℂ` is surjective. -/
theorem surjective_twistMap (k : ℤ) : Function.Surjective (Knot.Tube.twistMap k) := fun x =>
  ⟨Knot.Tube.twistMap (-k) x, by
    have h := Knot.Tube.twistMap_neg_twistMap (-k) x
    rwa [neg_neg] at h⟩

/-- **The completing integers of a surgery can be changed.**  Gluing data whose matrices have
the entries `p i`, `q i`, `r i`, `s i` give, for any integers `k i`, gluing data with the entries
`p i`, `q i`, `r i + k i p i`, `s i + k i q i`: the new solid tori are reparametrized by the
twists `(t, w) ↦ (t, e^{i k t} w)`, which preserve orientation. -/
theorem exists_add_mul (k : Fin n → ℤ)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hho : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oM (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ h' : Fin n → ℝ × ℂ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i)) ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oM (h' i)) ∧
      (range e ∪ ⋃ i, range (h' i)) = univ ∧
      ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i ((q i : ℝ) * θ + ((s i + k i * q i : ℤ) : ℝ) * t,
          Complex.exp ((u : ℂ) +
            (((p i : ℝ) * θ + ((r i + k i * p i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hts : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Knot.Tube.twistMap (k i)) := fun i =>
    (Knot.Tube.contDiff_twistMap (k i)).contMDiff
  refine ⟨fun i => h i ∘ Knot.Tube.twistMap (k i), fun i => (hhs i).comp (hts i), fun i x => ?_,
    ?_, fun i y t u θ hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hho i _)
      (Knot.Tube.preservesAt_twistMap (k i) x) ((hhs i).mdifferentiableAt (by simp))
      ((hts i).mdifferentiableAt (by simp))
  · rw [← hcov]
    congr 2
    funext i
    exact (surjective_twistMap (k i)).range_comp (h i)
  · change e y = h i (Knot.Tube.twistMap (k i) _)
    rw [twistMap_exp]
    have h1 : (q i : ℝ) * θ + ((s i + k i * q i : ℤ) : ℝ) * t =
        (q i : ℝ) * (θ + (k i : ℝ) * t) + (s i : ℝ) * t := by
      push_cast
      ring
    have h2 : (p i : ℝ) * θ + ((r i + k i * p i : ℤ) : ℝ) * t =
        (p i : ℝ) * (θ + (k i : ℝ) * t) + (r i : ℝ) * t := by
      push_cast
      ring
    refine hglue i y t u (θ + (k i : ℝ) * t) ?_
    rw [hy, h1, h2]

end AddMul

end FurtherProofs.RationalSurgery.Manifold3.SurgeryData
