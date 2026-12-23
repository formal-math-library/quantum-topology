/-
The twisted Laplacian of an acyclic connection is bijective on smooth forms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Kernel
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Solve

/-!
# The twisted Laplacian

In orthonormal parallel frames the twisted Laplacian is the square of `d + δ`.  For an acyclic
connection the latter has no kernel, so it is bijective and keeps the degree.

## Main results

* `Gauge.AxelrodSinger.AdjointFrames.flatOperator_sq_toTuple`: the Laplacian in frames.
* `Gauge.AxelrodSinger.existsUnique_isTwistedLaplacian`: unique solvability.
-/

open MulOpposite Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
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
  {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}

omit [T2Space M] in
/-- The Laplacian of a smooth form is a smooth form. -/
theorem isAdjointForm_of_isTwistedLaplacian (hφ : IsAdjointForm Θ φ)
    (h : IsTwistedLaplacian Θ g o φ ψ) : IsAdjointForm Θ ψ :=
  match k, φ, ψ, hφ, h with
  | 0, _, _, hφ, ⟨_, hb, hψ⟩ =>
    isAdjointForm_of_isTwistedCodiff g o (isAdjointForm_of_isTwistedDeriv hφ hb) hψ
  | _ + 1, _, _, hφ, ⟨_, _, _, _, ha, hb, hc, hd, hψ⟩ =>
    hψ ▸ isAdjointForm_add
      (isAdjointForm_of_isTwistedDeriv (isAdjointForm_of_isTwistedCodiff g o hφ ha) hc)
      (isAdjointForm_of_isTwistedCodiff g o (isAdjointForm_of_isTwistedDeriv hφ hb) hd)

omit [T2Space M] [T2Space G] [CompactSpace G] in
variable (g o) in
/-- A smooth form has a Laplacian. -/
theorem exists_isTwistedLaplacian (hφ : IsAdjointForm Θ φ) :
    ∃ χ, IsTwistedLaplacian Θ g o φ χ :=
  match k, φ, hφ with
  | 0, _, hφ => ⟨_, _, isTwistedDeriv_twistedDeriv hφ,
      isTwistedCodiff_twistedCodiff g o (isAdjointForm_twistedDeriv hφ)⟩
  | _ + 1, _, hφ => ⟨_, _, _, _, _, isTwistedCodiff_twistedCodiff g o hφ,
      isTwistedDeriv_twistedDeriv hφ,
      isTwistedDeriv_twistedDeriv (isAdjointForm_twistedCodiff g o hφ),
      isTwistedCodiff_twistedCodiff g o (isAdjointForm_twistedDeriv hφ), rfl⟩

/-- **The Laplacian in frames is the square of `d + δ`.** -/
theorem AdjointFrames.flatOperator_sq_toTuple (F : AdjointFrames Θ B) (hφ : IsAdjointForm Θ φ)
    (h : IsTwistedLaplacian Θ g o φ ψ) :
    flatTuple (flatOperator g o F.flatFrames (flatOperator g o F.flatFrames
      (flatSection g o _ (F.isSmoothTuple_toTuple g o hφ)))) = F.toTuple ψ := by
  rw [flatOperator_flatOperator]
  show F.flatFrames.twistOp totalD (F.flatFrames.twistOp (totalCodiff g o) (F.toTuple φ)) +
    F.flatFrames.twistOp (totalCodiff g o) (F.flatFrames.twistOp totalD (F.toTuple φ)) = _
  rw [F.twistOp_totalD_toTuple hφ,
    F.twistOp_totalCodiff_toTuple g o (isAdjointForm_twistedDeriv hφ)]
  match k, φ, ψ, hφ, h with
  | 0, φ, ψ, hφ, ⟨b, hb, hψ⟩ =>
    rw [F.twistOp_totalCodiff_toTuple_zero g o hφ,
      eq_twistedCodiff g o (isAdjointForm_of_isTwistedDeriv hφ hb) hψ, eq_twistedDeriv hφ hb]
    refine (congrArg (· + _) (funext fun x => funext fun a => ?_)).trans (zero_add _)
    exact congrFun (congrFun (congrArg flatTuple
      (map_zero (flatDeriv g o F.flatFrames))) x) a
  | j + 1, φ, ψ, hφ, ⟨a, b, c, d, ha, hb, hc, hd, hψ⟩ =>
    rw [F.twistOp_totalCodiff_toTuple g o hφ,
      F.twistOp_totalD_toTuple (isAdjointForm_twistedCodiff g o hφ), hψ, F.toTuple_add,
      eq_twistedCodiff g o (isAdjointForm_of_isTwistedDeriv hφ hb) hd, eq_twistedDeriv hφ hb,
      eq_twistedDeriv (isAdjointForm_of_isTwistedCodiff g o hφ ha) hc,
      eq_twistedCodiff g o hφ ha]

/-- **The twisted Laplacian of an acyclic connection is bijective on smooth forms.** -/
theorem existsUnique_isTwistedLaplacian [CompactSpace M]
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hΘ : IsAcyclic Θ) (hψ : IsAdjointForm Θ ψ) :
    ∃! φ, IsAdjointForm Θ φ ∧ IsTwistedLaplacian Θ g o φ ψ := by
  obtain ⟨F⟩ := nonempty_adjointFrames (Θ := Θ) (B := B) hB
  set p := flatSection g o _ (F.isSmoothTuple_toTuple g o hψ) with hp
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_flatOperator_sq (F.eq_zero_of_isAcyclic hΘ (g := g) (o := o)) p
  have hpk : flatDegree g o F.flatFrames k p = p :=
    flatTuple_injective <| funext fun x => funext fun a => by
      rw [flatTuple_flatDegree, hp, flatTuple_flatSection]
      simp only [AdjointFrames.toTuple, formSingle, Pi.single_eq_same]
  obtain ⟨φ, hφ, hφu⟩ := F.exists_toTuple_eq
    (flatDegree_solution (F.eq_zero_of_isAcyclic hΘ (g := g) (o := o)) hpk hu)
  refine ⟨φ, ⟨hφ, ?_⟩, fun φ' hφ' => ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_isTwistedLaplacian g o hφ
    have he : χ = ψ := by
      refine F.toTuple_injective (isAdjointForm_of_isTwistedLaplacian hφ hχ).1 hψ.1 ?_
      rw [← F.flatOperator_sq_toTuple hφ hχ,
        show flatSection g o _ (F.isSmoothTuple_toTuple g o hφ) = u from flatTuple_injective hφu,
        hu]
      rfl
    exact he ▸ hχ
  · have hu' : flatSection g o _ (F.isSmoothTuple_toTuple g o hφ'.1) = u := by
      exact huniq _ (flatTuple_injective ((F.flatOperator_sq_toTuple hφ'.1 hφ'.2).trans rfl))
    refine F.toTuple_injective hφ'.1.1 hφ.1 ?_
    exact (congrArg flatTuple hu').trans hφu.symm

end Gauge.AxelrodSinger

end
