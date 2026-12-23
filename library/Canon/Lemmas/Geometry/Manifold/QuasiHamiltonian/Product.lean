import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Criterion

/-!
# Quasi-Hamiltonian data for product groups and product manifolds

The Maurer–Cartan forms and generating fields of a product group are those of the factors;
generating fields of a product action are pairs.

## Main results

* `LieGroup.momentDeriv_prodMk`: `θ ∘ d(Φ, Ψ)` is the pair of `θ ∘ dΦ` and `θ ∘ dΨ`.
* `LieGroup.generatingVectorField_compHom`: generating fields of an action through a homomorphism.
* `LieGroup.mfderiv_orbitMap_prod`: generating fields on a product manifold.
-/

open Set Function
open scoped Manifold ContDiff

universe u v v' w w'

noncomputable section

namespace LieGroup

variable {E H G E' H' G' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace G'] [ChartedSpace H' G']
  [Group G'] [LieGroup I' ∞ G']
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]

/-- For a map to a product group, `a` is the pair of the maps of the components. -/
theorem momentDeriv_prodMk {Φ : M → G} {Ψ : M → G'} {x : M}
    (hΦ : MDifferentiableAt J I Φ x) (hΨ : MDifferentiableAt J I' Ψ x) (v : TangentSpace J x) :
    momentDeriv (I.prod I') J (fun y => (Φ y, Ψ y)) x v =
      (momentDeriv I J Φ x v, momentDeriv I' J Ψ x v) := by
  have h1 : (fun q : G × G' => (Φ x, Ψ x)⁻¹ * q) =
      Prod.map (fun h : G => (Φ x)⁻¹ * h) fun h : G' => (Ψ x)⁻¹ * h := rfl
  simp only [momentDeriv]
  rw [h1, mfderiv_prodMap (mdifferentiableAt_const_mul _ _) (mdifferentiableAt_const_mul _ _),
    (hΦ.hasMFDerivAt.prodMk hΨ.hasMFDerivAt).mfderiv]
  rfl

/-- The adjoint action of a product group, factor by factor. -/
theorem adjointEquiv_prod (p : G × G') (X : E × E') :
    adjointEquiv (I.prod I') p X = (adjointEquiv I p.1 X.1, adjointEquiv I' p.2 X.2) :=
  adjointRep_prod p X

/-- The orthogonal sum of two forms on a pair of vectors. -/
theorem OrthogonalStructure.bilin_prod (m : OrthogonalStructure I G)
    (m' : OrthogonalStructure I' G') (X Y : E × E') :
    (m.prod m').bilin X Y = m.bilin X.1 Y.1 + m'.bilin X.2 Y.2 :=
  rfl

/-- An orthogonal sum of positive forms is positive. -/
theorem OrthogonalStructure.prod_pos (m : OrthogonalStructure I G)
    (m' : OrthogonalStructure I' G') (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hm' : ∀ X, X ≠ 0 → 0 < m'.form X X) (X : GroupLieAlgebra (I.prod I') (G × G'))
    (hX : X ≠ 0) : 0 < (m.prod m').form X X := by
  obtain ⟨a, b⟩ := X
  show 0 < m.bilin a a + m'.bilin b b
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b ≠ 0 := fun hb => hX (by rw [hb]; rfl)
    simp only [map_zero, zero_add]
    exact hm' b hb
  · refine add_pos_of_pos_of_nonneg (hm a ha) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · exact (hm' b hb).le

variable [MulAction G' M]

omit [LieGroup I ∞ G] [LieGroup I' ∞ G'] in
/-- The generating fields of an action through a smooth homomorphism `φ` are those of the images
under `dφ`. -/
theorem generatingVectorField_compHom [ContMDiffSMul I' J ∞ G' M] (φ : G →* G')
    (hφ : MDifferentiableAt I I' φ 1) (ξ : E) (x : M) :
    letI : MulAction G M := MulAction.compHom M φ
    generatingVectorField I J (G := G) ξ x =
      generatingVectorField I' J (G := G') (mfderiv I I' φ 1 ξ) x :=
  mfderiv_comp_apply_of_eq (I'' := J) (g := fun k : G' => k • x) (f := φ) 1
    (mdifferentiableAt_orbitMap x 1) hφ (map_one φ) ξ

variable [MulAction G M] {F' K' : Type w'} {N : Type v'} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace N] [ChartedSpace K' N]
  [MulAction G N]

omit [LieGroup I ∞ G] [MulAction G' M] in
/-- The generating fields of a product action are the pairs of those of the factors. -/
theorem mfderiv_orbitMap_prod [ContMDiffSMul I J ∞ G M] [ContMDiffSMul I J' ∞ G N] (p : M × N)
    (ξ : E) :
    @id (F × F') (mfderiv I (J.prod J') (fun g : G => g • p) 1 ξ) =
      (generatingVectorField I J (G := G) ξ p.1, generatingVectorField I J' (G := G) ξ p.2) := by
  have h : (fun g : G => g • p) = fun g : G => (g • p.1, g • p.2) := rfl
  rw [h, ((mdifferentiableAt_orbitMap p.1 1).hasMFDerivAt.prodMk
    (mdifferentiableAt_orbitMap p.2 1).hasMFDerivAt).mfderiv]
  rfl

end LieGroup

end
