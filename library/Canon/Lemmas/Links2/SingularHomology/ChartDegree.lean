/-
The local degree of a chain in a chart, read off from any positively oriented simplex.
-/
import Canon.Lemmas.Duality.OrientationCycle
import Canon.Lemmas.Links2.SingularHomology.IntegralChains
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Published2.SingularHomology.ChartDegree

/-!
# Positively oriented simplices of a chart

All positively oriented affine simplices around a point of a chart have the same class in the local
homology group, so the local degree of a chain can be read off from any one of them.

## Main results

* `Published2.SingularHomology.exists_isPositiveSimplex`: there is one around every point.
* `Published2.SingularHomology.hasChartDegree_iff`: the local degree is read off from any of them.
-/

noncomputable section

universe u

namespace Published2.SingularHomology

open CategoryTheory Simplicial Opposite AlgebraicTopology Module
open scoped Topology

variable {n : ℕ}

/-- Vectors with a positive determinant form a basis, of positive determinant. -/
theorem exists_basis_of_det_pos {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv : 0 < (Matrix.of fun i j : Fin n => v i j).det) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), (∀ i, b i = v i) ∧
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b := by
  have he : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v =
      (Matrix.of fun i j : Fin n => v i j).det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    rfl
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det _).2 (he ▸ hv.ne'.isUnit)
  refine ⟨Basis.mk hli hsp.ge, fun i => Basis.mk_apply _ _ i, ?_⟩
  rwa [Basis.coe_mk, he]

variable {X : Type u} [TopologicalSpace X] {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
  {y : X} {τ τ' : C(stdSimplex ℝ (Fin (n + 1)), X)} {z : singularChain X n} {k : ℤ}

/-- A positively oriented affine simplex is an affine simplex read through the inverse of the chart,
with a basis of edge vectors of positive determinant. -/
theorem IsPositiveSimplex.exists_affineSimplexOn (h : IsPositiveSimplex φ y τ) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (ha : ∀ s : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a s ∈ φ.target)
      (t : stdSimplex ℝ (Fin (n + 1))) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
      y ∈ φ.source ∧ (∀ i, 0 < t i) ∧ SingularSimplex.affine a t = φ y ∧
        (∀ i, b i = a i.succ - a 0) ∧ 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b ∧
        SingularSimplex.ofMap τ = affineSimplexOn φ.continuousOn_symm a ha := by
  obtain ⟨a, t, hτ, hdet, hy, ht, hyt⟩ := h
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_det_pos hdet
  exact ⟨a, fun s => (hτ s).1, t, b, hy, ht, hyt.symm, hb, hbo,
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => (hτ s).2)⟩

/-- Two positively oriented affine simplices around a point are homologous relative to its
complement. -/
theorem IsPositiveSimplex.homologousRel (h : IsPositiveSimplex φ y τ)
    (h' : IsPositiveSimplex φ y τ') :
    HomologousRel {y}ᶜ (Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap τ') 1) := by
  obtain ⟨a, ha, t, b, hy, ht, hyt, hb, hbo, e⟩ := h.exists_affineSimplexOn
  obtain ⟨a', ha', t', b', -, ht', hyt', hb', hbo', e'⟩ := h'.exists_affineSimplexOn
  rw [e, e']
  exact (homologousRel_affineSimplexOn φ.continuousOn_symm
    (φ.open_target.mem_nhds (φ.map_source hy)) (fun q hq h => by rw [← h, φ.right_inv hq]) a a' ha
    ha' t t' ht ht' hyt hyt' b b' hb hb').1 (orientation_eq_of_det_pos hbo hbo')

/-- An affine simplex in the image of a chart, with a basis of edge vectors of positive determinant,
is a positively oriented simplex of the chart. -/
theorem isPositiveSimplex_of_basis (hy : y ∈ φ.source)
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} {t : stdSimplex ℝ (Fin (n + 1))}
    {b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (hb : ∀ i, b i = a i.succ - a 0)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) (ht : ∀ i, 0 < t i)
    (h : SingularSimplex.affine a t = φ y)
    (hτ : ∀ s, SingularSimplex.affine a s ∈ φ.target ∧ τ s = φ.symm (SingularSimplex.affine a s)) :
    IsPositiveSimplex φ y τ := by
  refine ⟨a, t, hτ, ?_, hy, ht, h.symm⟩
  rw [Basis.det_apply, ← Matrix.det_transpose] at hdet
  simp only [← hb]
  exact hdet

/-- There is a positively oriented affine simplex around every point of the domain of a chart. -/
theorem exists_isPositiveSimplex (hy : y ∈ φ.source) : ∃ τ, IsPositiveSimplex φ y τ := by
  obtain ⟨a, b, N, ha, hb, hdet, -, hpN, hN, -⟩ :=
    exists_affine_simplex_mem_nhds (φ.open_target.mem_nhds (φ.map_source hy))
  obtain ⟨t, ht, h⟩ := hN _ hpN
  exact ⟨⟨fun s => φ.symm (SingularSimplex.affine a s), φ.continuousOn_symm.comp_continuous
    (SingularSimplex.affine a).continuous ha⟩,
    isPositiveSimplex_of_basis hy hb hdet ht h fun s => ⟨ha s, rfl⟩⟩

/-- The local degree is read off from any positively oriented affine simplex around the point. -/
theorem hasChartDegree_iff (hτ : IsPositiveSimplex φ y τ) :
    HasChartDegree φ y z k ↔
      HomologousRel {y}ᶜ z (Finsupp.single (SingularSimplex.ofMap τ) k) := by
  refine ⟨fun ⟨τ', hτ', h⟩ => ?_, fun h => ⟨τ, hτ, sub_mem_relativeBoundaries_int.2 h⟩⟩
  have h1 := (hτ'.homologousRel hτ).zsmul k
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one] at h1
  exact (sub_mem_relativeBoundaries_int.1 h).trans h1

/-- A chain with a local degree at a point is read in a chart around this point. -/
theorem HasChartDegree.mem_source (h : HasChartDegree φ y z k) : y ∈ φ.source := by
  obtain ⟨-, ⟨-, -, -, -, hy, -⟩, -⟩ := h
  exact hy

/-- The local degree for an atlas is the integer given by one chart around the point, when no chart
gives another one. -/
theorem atlasDegree_eq_of_forall {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))}
    (hφ : φ ∈ A) (h : HasChartDegree φ y z k) (hA : ∀ ψ ∈ A, ∀ m, HasChartDegree ψ y z m → m = k) :
    atlasDegree A y z = k := by
  have h1 : ∃! m, ∃ ψ ∈ A, HasChartDegree ψ y z m :=
    ⟨k, ⟨φ, hφ, h⟩, fun m ⟨ψ, hψ, hm⟩ => hA ψ hψ m hm⟩
  rw [atlasDegree, dif_pos h1]
  exact (h1.choose_spec.2 k ⟨φ, hφ, h⟩).symm

/-- Two charts around a point whose coordinate change preserves the orientation have positively
oriented simplices which are homologous relative to the complement of the point. -/
theorem exists_homologousRel_of_isOrientationPreservingAt
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} (hφ : y ∈ φ.source) (hψ : y ∈ ψ.source)
    (h : IsOrientationPreservingAt (ψ ∘ φ.symm) (φ y)) :
    ∃ τ τ', IsPositiveSimplex φ y τ ∧ IsPositiveSimplex ψ y τ' ∧
      HomologousRel {y}ᶜ (Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ))
        (Finsupp.single (SingularSimplex.ofMap τ') 1) := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := h.exists_ball_homotopy
  rw [Function.comp_apply, φ.left_inv hφ] at hK01
  -- the homotopy stays in the image of the second chart over a neighbourhood of the point
  let Q : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun v t =>
    ψ y + K (Set.projIcc 0 1 zero_le_one t, v)
  have hQc : ∀ t : ℝ, ∀ v ∈ Metric.ball (φ y) ε,
      ContinuousAt (fun z : _ × ℝ => Q z.1 z.2) (v, t) := fun t v hv => by
    have h1 := hK.comp (s := Metric.ball (φ y) ε ×ˢ Set.univ)
      (f := fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        ((Set.projIcc (0 : ℝ) 1 zero_le_one z.2 : ℝ), z.1))
      (by fun_prop) fun z hz => ⟨(Set.projIcc (0 : ℝ) 1 zero_le_one z.2).2, hz.1⟩
    exact continuousAt_const.add
      (h1.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hv, trivial⟩))
  have hQy : ∀ t, Q (φ y) t = ψ y := fun t => by
    simp [Q, (hK0 _ (Set.projIcc 0 1 zero_le_one t).2 _ (Metric.mem_ball_self hε)).2 rfl]
  have hD : ∀ᶠ v in 𝓝 (φ y), v ∈ Metric.ball (φ y) ε ∧ v ∈ φ.target ∧ φ.symm v ∈ ψ.source ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Q v t ∈ ψ.target := by
    refine .and (Metric.ball_mem_nhds _ hε) (.and (φ.open_target.mem_nhds (φ.map_source hφ))
      (.and ?_ (isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_)))
    · refine (φ.continuousAt_symm (φ.map_source hφ)).preimage_mem_nhds ?_
      rw [φ.left_inv hφ]
      exact ψ.open_source.mem_nhds hψ
    · refine (hQc t _ (Metric.mem_ball_self hε)).preimage_mem_nhds ?_
      rw [hQy]
      exact ψ.open_target.mem_nhds (ψ.map_source hψ)
  obtain ⟨a, b, N, ha, hb, hdet, -, hpN, hN, hN'⟩ := exists_affine_simplex_mem_nhds hD
  obtain ⟨t, ht, hat⟩ := hN _ hpN
  -- the simplex with the same edge vectors in the second chart
  let a' : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k => ψ y + (a k - φ y)
  have ha' : ∀ s, SingularSimplex.affine a' s = Q (SingularSimplex.affine a s) 1 := fun s => by
    have h1 : (∑ k, s k) = 1 := s.2.2
    simp only [Q, Set.projIcc_right, (hK01 _ (ha s).1).2]
    simp only [a', SingularSimplex.affine_apply, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  have hQt : ∀ z : stdSimplex ℝ (Fin (n + 1)) × unitInterval,
      Q (SingularSimplex.affine a z.1) z.2 ∈ ψ.target := fun z => (ha z.1).2.2.2 _ z.2.2
  refine ⟨⟨fun s => φ.symm (SingularSimplex.affine a s), φ.continuousOn_symm.comp_continuous
      (SingularSimplex.affine a).continuous fun s => (ha s).2.1⟩,
    ⟨fun s => ψ.symm (SingularSimplex.affine a' s), ψ.continuousOn_symm.comp_continuous
      (SingularSimplex.affine a').continuous fun s => ha' s ▸ hQt (s, 1)⟩,
    isPositiveSimplex_of_basis hφ hb hdet ht hat fun s => ⟨(ha s).2.1, rfl⟩,
    isPositiveSimplex_of_basis hψ (b := b) (fun i => ?_) hdet ht ?_ fun s =>
      ⟨ha' s ▸ hQt (s, 1), rfl⟩,
    Manifold.homologousRel_single_ofMap_of_homotopy {y}ᶜ
      ⟨fun z => ψ.symm (Q (SingularSimplex.affine a z.1) z.2),
        ψ.continuousOn_symm.comp_continuous (continuous_iff_continuousAt.2 fun z => ?_) hQt⟩
      (fun s ⟨i, hi⟩ u hu => ?_) (fun s => ?_) fun s => ?_⟩
  · rw [hb]
    simp [a']
  · rw [ha', hat, hQy]
  · exact ContinuousAt.comp (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ => Q z.1 z.2)
      (f := fun z : stdSimplex ℝ (Fin (n + 1)) × unitInterval =>
        (SingularSimplex.affine a z.1, (z.2 : ℝ))) (hQc _ _ (ha _).1) (by fun_prop)
  · have h1 : Q (SingularSimplex.affine a s) u = ψ y := by
      rw [← ψ.right_inv (hQt (s, u))]
      exact congrArg ψ hu
    rw [add_eq_left] at h1
    have h2 := (hK0 _ (Set.projIcc 0 1 zero_le_one (u : ℝ)).2 _ (ha s).1).1 h1
    exact (hN' _ hpN s h2 i).ne' hi
  · show φ.symm _ = ψ.symm _
    simp only [Q, Set.Icc.coe_zero, Set.projIcc_left]
    rw [(hK01 _ (ha s).1).1, add_sub_cancel]
    exact (ψ.left_inv (ha s).2.2.1).symm
  · exact congrArg ψ.symm (ha' s)

/-- Two charts around a point whose coordinate change preserves the orientation give the same local
degrees. -/
theorem hasChartDegree_iff_of_isOrientationPreservingAt
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} (hφ : y ∈ φ.source) (hψ : y ∈ ψ.source)
    (h : IsOrientationPreservingAt (ψ ∘ φ.symm) (φ y)) :
    HasChartDegree φ y z k ↔ HasChartDegree ψ y z k := by
  obtain ⟨τ, τ', hτ, hτ', h⟩ := exists_homologousRel_of_isOrientationPreservingAt hφ hψ h
  have h1 := h.zsmul k
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one] at h1
  rw [hasChartDegree_iff hτ, hasChartDegree_iff hτ']
  exact ⟨fun hz => hz.trans h1, fun hz => hz.trans h1.symm⟩

end Published2.SingularHomology

namespace Published2.SingularHomology

open CategoryTheory Simplicial Opposite AlgebraicTopology Module

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} {y : X} {z σ : singularChain X n} {k : ℤ}

/-- A positively oriented affine simplex represents the orientation of the chart. -/
theorem IsPositiveSimplex.isOrientationCycleAt {τ : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (h : IsPositiveSimplex φ y τ) :
    IsOrientationCycleAt φ (Finsupp.single (SingularSimplex.ofMap τ) (1 : ℤ)) y := by
  obtain ⟨a, ha, t, b, hy, ht, hyt, hb, hbo, e⟩ := h.exists_affineSimplexOn
  exact ⟨φ, a, ha, t, b, hy, fun _ _ => rfl, ht, hyt, hb, hbo, e ▸ HomologousRel.refl _ _⟩

/-- The local degree is read off from any chain which represents the orientation of the chart. -/
theorem hasChartDegree_iff_homologousRel (hy : y ∈ φ.source) (hσ : IsOrientationCycleAt φ σ y) :
    HasChartDegree φ y z k ↔ HomologousRel {y}ᶜ z (k • σ) := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex hy
  have h := (hτ.isOrientationCycleAt.homologousRel hσ).zsmul k
  rw [Finsupp.smul_single_one] at h
  rw [hasChartDegree_iff hτ]
  exact ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩

end Published2.SingularHomology

end
