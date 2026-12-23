/-
The projection to a smooth quotient of representations: continuity, families, global sections.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth families and sections of a smooth quotient

The projection to a smooth quotient of representations is continuous and sends smooth families to
smooth maps.  For a group with a countable basis the quotient has one, and a smooth local section
at a class gives, after a shrinking of the coordinates and a conjugation, a section over a
coordinate of the whole model space through a given representation of the class.

## Main results

* `Goldman.IsSmoothQuotient.contMDiff_proj`: classes of smooth families.
* `Goldman.IsSmoothQuotient.secondCountableTopology`
* `Goldman.IsSmoothQuotient.exists_coordinate_section`
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  {U : Set (π →* G)} {p : U → M}
  (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)

omit [FiniteDimensional ℝ E] in
include hp in
/-- Every point of the set is in a parametrisation with values in the set. -/
theorem IsSmoothQuotient.exists_parametrization_through (φ : U) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) (ψ : V → U) (x : V),
      IsLocalParametrization 𝓘(ℝ, E) (fun y => (ψ y).1) ∧ ψ x = φ := by
  obtain ⟨n, V, ψ, hψ, x, hx, -⟩ := hp.isSmoothPoint φ.1 φ.2
  obtain ⟨V', ψ', x', hψ', hx'⟩ := hψ.exists_restrict hp.isOpen x (hx.symm ▸ φ.2)
  exact ⟨n, V', ψ', x', hψ', Subtype.ext (hx'.trans hx)⟩

omit [FiniteDimensional ℝ E] in
include hp in
/-- The projection is continuous. -/
theorem IsSmoothQuotient.continuous_proj :
    letI := homTopology π G
    Continuous p := by
  let _ := homTopology π G
  refine continuous_iff_continuousAt.2 fun φ => ?_
  obtain ⟨n, V, ψ, x, hψ, rfl⟩ := hp.exists_parametrization_through φ
  have hemb : Topology.IsOpenEmbedding ψ :=
    Topology.IsOpenEmbedding.of_comp _ hp.isOpen.isOpenEmbedding_subtypeVal
      ⟨hψ.isEmbedding, hψ.isOpen_range⟩
  exact hemb.continuousAt_iff.1 (hp.submersion n V ψ hψ).1.continuous.continuousAt

variable {g : ℕ} (e : π ≃* SurfaceGroup g)

include hp e in
/-- **The classes of a smooth family form a smooth map.** -/
theorem IsSmoothQuotient.contMDiff_proj {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ρ : P → U} (hρ : ∀ γ, ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ fun q => (ρ q).1 γ) :
    ContMDiff 𝓘(ℝ, P) (𝓡 d) ∞ fun q => p (ρ q) := fun q => by
  obtain ⟨n, V, ψ, x, hψ, hx⟩ := hp.exists_parametrization_through (ρ q)
  exact (hp.mfderiv_proj_eq e hψ (fun γ => hρ γ q) x hx.symm).1

omit [FiniteDimensional ℝ E] in
include hp e in
/-- For a group with a countable basis the quotient has one. -/
theorem IsSmoothQuotient.secondCountableTopology [SecondCountableTopology G] :
    SecondCountableTopology M := by
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := (isInducing_genValues (G := G) e).secondCountableTopology
  have hL : IsLindelof (univ : Set M) := by
    rw [← hp.surjective.range_eq, ← image_univ]
    exact isLindelof_univ.image hp.continuous_proj
  obtain ⟨s, hs, hcov⟩ := hL.elim_countable_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x => (chartAt _ x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  exact ChartedSpace.secondCountable_of_countable_cover (H := EuclideanSpace ℝ (Fin d))
    (univ_subset_iff.1 hcov) hs

omit [FiniteDimensional ℝ E] in
include hp in
/-- A local section through a coordinate gives a section over a coordinate of the whole model
space through a given representation of the class. -/
theorem IsSmoothQuotient.exists_coordinate_section (φ : U)
    (hsec : ∃ s : EuclideanSpace ℝ (Fin d) → U,
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 d) (p φ) (p φ)),
        (∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun z => (s z).1 γ) y) ∧
          p (s y) = (extChartAt (𝓡 d) (p φ)).symm y) :
    ∃ (W : Set M) (κ : M → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin d) → U),
      IsOpen W ∧ p φ ∈ W ∧ ContMDiffOn (𝓡 d) (𝓡 d) ∞ κ W ∧
      (∀ γ, ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ fun z => (s z).1 γ) ∧ s (κ (p φ)) = φ ∧
      ∀ x ∈ W, p (s (κ x)) = x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨s, hs⟩ := hsec
  set c := chartAt (EuclideanSpace ℝ (Fin d)) (p φ) with hc
  have hext : ∀ x, extChartAt (𝓡 d) (p φ) x = c x := fun x => by simp [hc]
  have hext' : ∀ y, (extChartAt (𝓡 d) (p φ)).symm y = c.symm y := fun y => by simp [hc]
  simp only [hext, hext'] at hs
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.and (c.open_target.eventually_mem (c.map_source (mem_chart_source _ _))))
  set u := OpenPartialHomeomorph.univBall (c (p φ)) r with hu
  have hut : u.target = Metric.ball (c (p φ)) r := OpenPartialHomeomorph.univBall_target _ hr
  have hum : ∀ v, u v ∈ Metric.ball (c (p φ)) r := fun v => hut ▸ u.map_source (by simp [hu])
  -- conjugate the value at the centre to the given representation
  obtain ⟨k, hk⟩ := (hp.eq_iff (s (c (p φ))) φ).1 (by
    rw [(hball _ (Metric.mem_ball_self hr)).1.2, c.left_inv (mem_chart_source _ _)])
  let σ : EuclideanSpace ℝ (Fin d) → U := fun v =>
    ⟨conjHom k (s (u v)).1, hp.conj_mem k _ (s (u v)).2⟩
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c (p φ)) r, fun x => u.symm (c x), σ,
    c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨mem_chart_source _ _, Metric.mem_ball_self hr⟩,
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      ((contMDiffOn_chart (x := p φ)).mono inter_subset_left) fun x hx => hx.2, fun γ v => ?_, ?_,
    fun x hx => ?_⟩
  · exact (contMDiffAt_const.mul (((hball _ (hum v)).1.1 γ).comp v
      (OpenPartialHomeomorph.contDiff_univBall.contMDiff v))).mul contMDiffAt_const
  · refine Subtype.ext ?_
    show conjHom k (s (u (u.symm (c (p φ))))).1 = φ.1
    rw [u.right_inv (hut ▸ Metric.mem_ball_self hr)]
    exact hk
  · have h1 : u (u.symm (c x)) = c x := u.right_inv (hut ▸ hx.2)
    have h2 : p (σ (u.symm (c x))) = p (s (c x)) :=
      ((hp.eq_iff _ _).2 ⟨k, by simp only [σ, h1]⟩).symm
    rw [h2, (hball _ hx.2).1.2, c.left_inv hx.1]

end Goldman

end
