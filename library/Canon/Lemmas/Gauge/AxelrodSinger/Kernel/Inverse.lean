/-
The propagator kernel inverts the twisted derivative.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian

/-!
# The propagator kernel as an inverse

Let `Θ` be an acyclic flat connection on a closed three-manifold.  The part of second order of
the Chern–Simons functional at `Θ` is, up to a factor, the bilinear form `∫ ⟨a ∧ d b⟩` of one-forms
`a`, `b` with values in `ad P`, and `d` is the operator of this form.  On the forms with `d* a = 0`
it is injective, and integration against the propagator kernel `L` is its inverse: the
integral over `y` of `L(x, y) ∧ (d a)(y)` is `a(x)`.

## Main results

* `Gauge.AxelrodSinger.isIntegralOverConfigurations_kernelPairing_deriv`: the kernel is the
  inverse of the derivative.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n d : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {K : FlatFrames d M}

/-- If `d + δ` has no kernel and `(d + δ)² p = (d + δ) q`, where the degree of `p` is by one above
that of `q`, then `q = δ p`. -/
theorem flatCodiff_eq_of_flatOperator_sq
    (hker : ∀ p : (flatCharts g o K).sections, flatOperator g o K p = 0 → p = 0) {k : ℕ}
    {p q : (flatCharts g o K).sections} (hp : flatDegree g o K (k + 1 + 1) p = p)
    (hq : flatDegree g o K (k + 1) q = q)
    (h : flatOperator g o K (flatOperator g o K p) = flatOperator g o K q) :
    flatCodiff g o K p = q := by
  have h1 := congrArg (flatDegree g o K (k + 1)) (flatOperator_injective hker h)
  have h2 : flatDegree g o K k p = 0 :=
    flatTuple_injective <| funext fun x => funext fun i => by
      rw [← hp, flatTuple_flatDegree, flatTuple_flatDegree, Pi.single_eq_of_ne (by omega),
        Pi.single_zero]
      rfl
  rwa [hq, flatOperator_apply, map_add, ← flatDeriv_flatDegree, h2, map_zero, zero_add,
    ← flatCodiff_flatDegree, hp] at h1

end Manifold

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {k : ℕ}
  {a : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
  {b φ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1 + 1)]→L[ℝ] E}

omit [CompactSpace M] [T2Space G] [CompactSpace G] in
/-- The coordinates of a form have its degree. -/
theorem AdjointFrames.flatDegree_toTuple (F : AdjointFrames Θ B) (ha : IsAdjointForm Θ a) :
    flatDegree g o F.flatFrames (k + 1) (flatSection g o _ (F.isSmoothTuple_toTuple g o ha)) =
      flatSection g o _ (F.isSmoothTuple_toTuple g o ha) :=
  flatTuple_injective <| funext fun x => funext fun i => by
    rw [flatTuple_flatDegree, flatTuple_flatSection]
    simp only [AdjointFrames.toTuple, formSingle, Pi.single_eq_same]

/-- A form `a` with `d* a = 0` is the codifferential of the solution of `Δ φ = d a`. -/
theorem isTwistedCodiff_of_isTwistedLaplacian_deriv
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ) (ha : IsAdjointForm Θ a) (h0 : IsTwistedCodiff Θ g o a 0)
    (hb : IsTwistedDeriv Θ a b) (hφ : IsAdjointForm Θ φ) (h : IsTwistedLaplacian Θ g o φ b) :
    IsTwistedCodiff Θ g o φ a := by
  obtain ⟨F⟩ := nonempty_adjointFrames (Θ := Θ) (B := B) hB
  set A := flatSection g o _ (F.isSmoothTuple_toTuple g o ha)
  set Φ := flatSection g o _ (F.isSmoothTuple_toTuple g o hφ)
  have hAco : flatCodiff g o F.flatFrames A = 0 := flatTuple_injective <| by
    show F.flatFrames.twistOp (totalCodiff g o) (F.toTuple a) = 0
    rw [F.twistOp_totalCodiff_toTuple g o ha, ← eq_twistedCodiff g o ha h0, F.toTuple_zero]
  have hD : flatOperator g o F.flatFrames (flatOperator g o F.flatFrames Φ) =
      flatOperator g o F.flatFrames A := by
    have h1 : flatTuple (flatDeriv g o F.flatFrames A) = F.toTuple b := by
      rw [eq_twistedDeriv ha hb]
      exact F.twistOp_totalD_toTuple ha
    rw [flatOperator_apply A, hAco, add_zero]
    exact flatTuple_injective ((F.flatOperator_sq_toTuple hφ h).trans h1.symm)
  have hco : flatCodiff g o F.flatFrames Φ = A :=
    flatCodiff_eq_of_flatOperator_sq (F.eq_zero_of_isAcyclic hΘ (g := g) (o := o))
      (F.flatDegree_toTuple hφ) (F.flatDegree_toTuple ha) hD
  have he : a = twistedCodiff g o Θ φ := by
    refine F.toTuple_injective ha.1 (isAdjointForm_twistedCodiff g o hφ).1 ?_
    rw [← F.twistOp_totalCodiff_toTuple g o hφ]
    exact (congrArg flatTuple hco).symm
  exact he ▸ isTwistedCodiff_twistedCodiff g o hφ

/-- **`Gauge.IsPropagatorKernel` is the inverse of the form of the Chern–Simons functional.**  For
an acyclic flat connection and a form `a` with `d* a = 0` the integral over `y` of
`L(x, y) ∧ (d a)(y)` is `a(x)`. -/
theorem isIntegralOverConfigurations_kernelPairing_deriv
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hΘ : IsAcyclic Θ) (hL : IsPropagatorKernel Θ g o B L) (ha : IsAdjointForm Θ a)
    (h0 : IsTwistedCodiff Θ g o a 0) (hb : IsTwistedDeriv Θ a b) (p : P.E) (ξ : E)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) {q : M → P.E} (hq : ∀ y, P.proj (q y) = y) :
    Jacobi.Diagram.IsIntegralOverConfigurations o
      (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
        kernelPairing L b p (q (y 0)) ξ v fun i => u (0, i)) (B (a p v) ξ) := by
  have hb' := isAdjointForm_of_isTwistedDeriv ha hb
  have hB := LinearMap.BilinForm.isSymm_iff.2 hL.1.1
  obtain ⟨φ, ⟨hφ, h⟩, -⟩ :=
    existsUnique_isTwistedLaplacian (g := g) (o := o) ⟨hB, hL.1.2⟩ hΘ hb'
  exact hL.2.2.2 (k + 1) φ b a hφ hb' h
    (isTwistedCodiff_of_isTwistedLaplacian_deriv ⟨hB, hL.1.2⟩ hΘ ha h0 hb hφ h) p ξ v q hq

end Gauge.AxelrodSinger

end
