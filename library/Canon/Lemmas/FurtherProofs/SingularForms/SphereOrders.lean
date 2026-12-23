/-
The derivatives of sections over the three-sphere and the iterates of the extended Hessian.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Orders
import Canon.Lemmas.FurtherProofs.SingularForms.Hessian
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# Derivatives over the three-sphere with a cone metric

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  Bounds of the
covariant derivatives of a section over it are bounds of the iterates of the extended Hessian at the
model connection on the complement of the link.

## Main results

* `FurtherProofs.Orbifold.IsSphere.norm_iterate`: the iterates on the manifold over the orbifold.
* `FurtherProofs.Orbifold.IsSphere.exists_hasHessianBound`: covariant derivatives bound the
  iterates.
-/

open scoped Quaternion Topology NNReal
open SingularInstanton Filter
open FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]} {u : Pair}
  {f : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- **The iterates of the extended Hessian** on the manifold over the orbifold. -/
theorem norm_iterate (h : IsSphere V G A₀ R F r) (h1 : SmoothOn u.1 V)
    (h2 : ∀ a, SmoothOn (u.2 a) V) (hf : ∀ x, r x ∈ V → f x = readPair R r u x) (l : ℕ)
    {y : Cover I X} (hy : r (proj y) ∈ V) :
    ‖((F.onCover.prod F.onCover.forms).symbolOperator (hessianSymbol ℍ[ℝ]))^[l] (f ∘ proj) y‖ =
      pairNorm G ((extendedHessian G A₀)^[l] u) (r (proj y)) := by
  obtain ⟨k, hk, hT⟩ := h.isReading.exists_gauge hy
  have h3 : f ∘ proj =ᶠ[𝓝 y] readPair R (r ∘ proj) u := by
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using hf _ (hT z hz).1
  rw [(InstantonKnot.MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds,
    h.isReading.iterate_symbolOperator_readPair h.smoothOn h1 h2 l hy,
    h.isReading.norm_readPair _ hy]
  rfl

/-- **Covariant derivatives bound the iterates** of the extended Hessian. -/
theorem exists_hasHessianBound (h : IsSphere V G A₀ R F r) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ f, (F.prod F.forms).IsSmooth f → ∀ u : Pair, SmoothOn u.1 V → (∀ a, SmoothOn (u.2 a) V) →
      (∀ x, r x ∈ V → f x = readPair R r u x) → ∀ K : ℝ≥0,
        (∀ x, (F.prod F.forms).orderSize m f x ≤ K) → HasHessianBound V G A₀ m (C * K) u := by
  choose C hC using InstantonKnot.MetricBundle.exists_iterate_symbolOperator_le _
    (isParallelSymbol_hessianSymbol F.onCover.toMetricBundle)
  refine ⟨∑ l ∈ Finset.range (m + 1), C l, fun f hf u h1 h2 hfu K hK l hl q hq => ?_⟩
  obtain ⟨x, rfl⟩ := h.subset_range hq
  have hx : r (proj (lift x : Cover I X)) = r x := congrArg r (proj_lift x)
  rw [← hx, ← h.norm_iterate h1 h2 hfu l (hx ▸ hq), ← NNReal.coe_mul]
  refine enorm_le_coe.1 (((hC l _ hf (lift x)).trans (mul_le_mul' (ENNReal.coe_le_coe.2
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))))
      ?_)).trans_eq (ENNReal.coe_mul _ _).symm)
  exact (hf.orderSize_eq l x).symm.trans_le ((MetricBundle.orderSize_le_orderSize hl).trans (hK x))

end FurtherProofs.Orbifold.IsSphere
