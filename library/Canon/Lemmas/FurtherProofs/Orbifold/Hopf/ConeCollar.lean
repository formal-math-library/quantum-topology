/-
Collars of the orbifolds of two complex functions.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OrientedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.RootAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignChange

/-!
# Collars in orbifolds with cone angle `π`

A closed manifold with two complex functions is an orbifold along the zeros of the functions.  A
collar whose equations are multiples of the first function is a collar of orbifolds.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOver.det_derivMatrix_pos`: frames over an oriented
  manifold.
* `FurtherProofs.Orbifold.IsHopfSpace.exists_isPositive`: the collar.
-/

open scoped Manifold ContDiff Topology
open Function Manifold Module Set
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace H Z] [IsManifold I ∞ Z] [OrbifoldSpace I Z] {n : ℕ}

/-- The frames of an orbifold over an oriented manifold are positive multiples of those of the
manifold. -/
theorem MetricFrame.IsOver.det_derivMatrix_pos {T : MetricFrame I Z n}
    {o : Manifold.Orientation I Z} (hT : T.IsOver o) {S : InstantonKnot.MetricFrame I Z n}
    (hS : S.IsOriented o) {y : Cover I Z} (hy : y ∈ regular) :
    0 < (T.cover.derivMatrix S proj y).det := by
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨hn', h2⟩ := hS
  subst hn
  obtain ⟨B, hB, h3⟩ := InstantonKnot.exists_matrix_of_frameSign (h1 y hy) (h2 (proj y))
  rwa [S.eq_of_sum_smul_frame_eq (x := proj y) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover S proj y i).symm.trans (h3 i)]

variable [I.Boundaryless] [T2Space Z] [SigmaCompactSpace Z]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K' M] [IsManifold J' ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J' M} {ψ : Z → ℂ × ℂ}

/-- **A collar of the orbifold of two functions** whose second one has no zeros. -/
theorem IsHopfSpace.exists_isPositive (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
    (h2 : ∀ x, (ψ x).2 ≠ 0) {T : MetricFrame I Z n} {o : Manifold.Orientation I Z}
    (hT : T.IsOver o) {R : MetricFrame 𝓘(ℝ, F') (ConeManifold D) (n + 1)}
    {S : InstantonKnot.MetricFrame J' M (n + 1)} (hR : R.IsPositiveOver S)
    {o' : Manifold.Orientation J' M} (hS : S.IsOriented o') [Nonempty Z] {P : ℝ × Z → M}
    {U : Set (ℝ × Z)} (hU : IsOpen U) (hi : InjOn P U) (hP : ∀ p ∈ U,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) J' ∞ P p ∧ (realLine.prod o).PreservesAt o' P p)
    (hc : ∀ p ∈ U, ∀ l, P p ∈ D.source l →
      IsConformalAt (𝓘(ℝ, ℝ).prod I) (D.equation l ∘ P) (fun p => (ψ p.2).1) p) :
    ∃ c : OpenPartialHomeomorph (ℝ × Z) (ConeManifold D), c.source = U ∧ (∀ p, c p = P p) ∧
      T.cylinder.IsPositive R c := by
  obtain ⟨g, rfl, hgP⟩ := MetricBundle.exists_openPartialHomeomorph hU hi fun p hp => by
    obtain ⟨Φ, hp', hΦ⟩ := (hP p hp).1
    exact ⟨Φ.toOpenPartialHomeomorph, hp', Filter.eventually_of_mem (Φ.open_source.mem_nhds hp')
      fun z hz => (hΦ hz).symm⟩
  obtain rfl : P = g := funext fun p => (hgP p).symm
  let c : OpenPartialHomeomorph (ℝ × Z) (ConeManifold D) := g
  have hE : finrank ℝ E = n := hT.choose
  have hn : finrank ℝ (ℝ × E) = n + 1 := by rw [finrank_prod, finrank_self, hE, add_comm]
  obtain ⟨S₀, hS₀⟩ := InstantonKnot.MetricFrame.exists_isOriented (I := 𝓘(ℝ, ℝ).prod I)
    (M := ℝ × Z) (realLine.prod o) hn n.succ_pos
  refine ⟨c, rfl, hgP, MetricFrame.isPositive_of_map (X := ℝ × Z) (X' := ConeManifold D)
    (M := ℝ × Z) (M' := M) (S := S₀) (S' := S) (r := id) (r' := (id : M → M)) (g := g)
    (h.cylinder.contMDiff_proj.mdifferentiable (by simp))
    ((ConeManifold.contMDiff_proj (D := D)).mdifferentiable (by simp))
    (fun y hy => hT.cylinder.det_derivMatrix_pos hS₀ hy) hR (hS₀.isPositive hS
      (fun p hp => (hP p hp).1.contMDiffAt.contMDiffWithinAt)
      (contMDiffOn_symm_of_isLocalDiffeomorphAt fun p hp => (hP p hp).1) fun p hp => (hP p hp).2)
    (fun x hx => ⟨hx, rfl⟩) fun p hp => ?_⟩
  obtain ⟨l, hl⟩ := D.exists_mem_source (g p)
  obtain ⟨w, hw⟩ := h.exists_isRootAt_of_ne_zero hψ (c := .fst ℝ ℂ ℂ) (c' := .snd ℝ ℂ ℂ)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ h h' => Prod.ext h h') (y := lift p.2)
    (h2 _)
  exact ConeManifold.isLocalDiffeomorphAt_cylinder (M := M) (ψ := g) (h.isSharp hψ) (.refl Z) hw
    rfl (hP p hp).1 hl (hc p hp l hl)

end FurtherProofs.Orbifold
