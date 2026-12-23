/-
Branched covers which are given by square roots.
-/
import Canon.Lemmas.Manifold.NullZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverOrientation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Branched covers

Let `p : N → M` be a map of manifolds of the same dimension, and let `r` be a square root on `N` of
a function `f` on `M` with simple zeros.  Near a zero of `r` the map `p` is a square in one complex
coordinate.  Therefore the zeros are a null set, and an orientation of `M` gives one of `N`.

## Main definition

* `FurtherProofs.Orbifold.IsSimpleRoot I p r f`: the square root.

## Main results

* `FurtherProofs.Orbifold.IsSimpleRoot.addHaar_zeros`: the zeros are a null set.
* `FurtherProofs.Orbifold.exists_preservesAt_of_isSimpleRoot`: the orientation.
-/

open Function Module Manifold

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p : N → M} {r : N → ℂ} {f : M → ℂ}

variable (I) in
/-- The function `r` is a square root of the function `f`, the zeros of which are simple, and at the
zeros the root is a coordinate in the directions which `p` contracts. -/
structure IsSimpleRoot (p : N → M) (r : N → ℂ) (f : M → ℂ) : Prop where
  contMDiff_root : ContMDiff I 𝓘(ℝ, ℂ) 1 r
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) 1 f
  sq_eq (y : N) : r y ^ 2 = f (p y)
  surjective {y : N} : r y = 0 → Surjective (mvfderiv I f (p y))
  eq_zero {y : N} {v : TangentSpace I y} : r y = 0 → mfderiv I I p y v = 0 → mvfderiv I r y v = 0 →
    v = 0

/-- The differential of the root. -/
theorem IsSimpleRoot.mvfderiv_eq (h : IsSimpleRoot I p r f) (hp : ContMDiff I I 1 p) (y : N)
    (v : TangentSpace I y) : mvfderiv I f (p y) (mfderiv I I p y v) = 2 * r y * mvfderiv I r y v :=
  mvfderiv_eq_of_sq (hp.mdifferentiable one_ne_zero y)
    (h.contMDiff_root.mdifferentiable one_ne_zero y) (h.contMDiff.mdifferentiable one_ne_zero _)
    (.of_forall h.sq_eq) v

variable [FiniteDimensional ℝ E]

/-- At its zeros the root is not critical. -/
theorem IsSimpleRoot.mvfderiv_ne_zero (h : IsSimpleRoot I p r f) (hp : ContMDiff I I 1 p) {y : N}
    (hy : r y = 0) : mvfderiv I r y ≠ 0 := by
  intro h0
  let D : E →L[ℝ] E := mfderiv I I p y
  have h1 : Surjective D.toLinearMap :=
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun v hv =>
      h.eq_zero hy hv (by rw [h0]; rfl))
  obtain ⟨w, hw⟩ := h.surjective hy 1
  obtain ⟨v, rfl⟩ := h1 w
  have h2 := h.mvfderiv_eq hp y v
  rw [hy, mul_zero, zero_mul] at h2
  exact one_ne_zero (hw.symm.trans h2)

/-- **The zeros are a null set** in the charts. -/
theorem IsSimpleRoot.addHaar_zeros [IsManifold I 1 N] [I.Boundaryless] [MeasurableSpace E]
    [BorelSpace E] (h : IsSimpleRoot I p r f) (hp : ContMDiff I I 1 p) (c : N) :
    (finBasis ℝ E).addHaar
      {z ∈ (extChartAt I c).target | r ((extChartAt I c).symm z) = 0} = 0 :=
  Manifold.addHaar_zeros _ h.contMDiff_root (fun _ => h.mvfderiv_ne_zero hp) c

variable [IsManifold I 1 M]

/-- **The orientation of a branched cover.** -/
theorem exists_preservesAt_of_isSimpleRoot [IsManifold I 1 N] (o : Manifold.Orientation I M)
    (hp : ContMDiff I I 1 p) {R : Set N} (hR : Dense R) (hb : ∀ y ∈ R, Injective (mfderiv I I p y))
    (h : ∀ x ∉ R, ∃ r f, IsSimpleRoot I p r f ∧ r x = 0 ∧ ∀ y ∈ R, r y ≠ 0) :
    ∃ o' : Manifold.Orientation I N, ∀ y ∈ R, o'.PreservesAt o p y :=
  exists_preservesAt_of_sq o hp hR hb fun x hx => by
    by_contra hG
    obtain ⟨r, f, h1, h2, h3⟩ := h x hx
    exact hG ⟨r, f, .of_forall h1.contMDiff_root, .of_forall h1.contMDiff, .of_forall h1.sq_eq,
      h1.surjective h2, fun v => h1.eq_zero h2, h2, .of_forall h3⟩

end FurtherProofs.Orbifold
