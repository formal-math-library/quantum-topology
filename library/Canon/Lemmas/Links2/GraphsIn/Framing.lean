/-
Continuous framings of the ribbon graphs of a 3-manifold.
-/
import Canon.Lemmas.RibbonGraph.InManifoldFigure

/-!
# Continuous framings of ribbon graphs

The framing vectors of a ribbon graph of a manifold are recorded up to positive multiples and up to
multiples of the tangent vector.  A continuous vector field along the cores chooses one of them at
every point.

## Main results

* `Published2.GraphsIn.continuousOn_range`: continuity on the image of a compact space.
* `Published2.GraphsIn.exists_framing`: a ribbon graph has a continuous field of framing vectors.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

/-- A map is continuous on the image of a compact space under a continuous map `σ` into a Hausdorff
space if its composite with `σ` is continuous. -/
theorem continuousOn_range {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] {σ : X → Y} (hσ : Continuous σ) {g : Y → Z}
    (hg : Continuous (g ∘ σ)) : ContinuousOn g (range σ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (Topology.IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
    hσ.rangeFactorization).continuous_iff.2 hg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A ribbon graph of a Hausdorff manifold has a continuous field of framing vectors along its
cores. -/
theorem exists_framing [T2Space M] (T : InManifold C o) : ∃ n : ∀ x : M, TangentSpace I x,
    ContinuousOn (fun x ↦ (⟨x, n x⟩ : TangentBundle I M)) (Sigma.fst '' T.strands) ∧
      ∀ z ∈ T.strands, (⟨z.1, z.2.1, n z.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
  classical
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨fun _ ↦ 0, by simp [InManifold.void], by simp [InManifold.void]⟩
  have hmem : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand r s ∈ P.nhd := fun r s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  let σ : Fin P.diagram.graph.ribbons × Icc (0 : ℝ) 1 → M := fun p ↦
    P.chart (P.diagram.strand p.1 p.2)
  let μ : Fin P.diagram.graph.ribbons × Icc (0 : ℝ) 1 → E := fun p ↦
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand p.1 p.2) (P.diagram.framing p.1 p.2)
  have hσ : Continuous σ := by
    refine continuous_prod_of_discrete_left.2 fun r ↦ ?_
    exact P.continuousOn_chart.comp_continuous
      ((P.diagram.strand_contDiff r).continuous.comp continuous_subtype_val) fun s ↦ hmem r s s.2
  have hν : Continuous fun p ↦ (⟨σ p, μ p⟩ : TangentBundle I M) := by
    refine continuous_prod_of_discrete_left.2 fun r ↦ ?_
    have h1 := P.contMDiffOn_chart.continuousOn_tangentMapWithin (by simp)
      P.isOpen_nhd.uniqueMDiffOn
    have h2 : Continuous fun s : Icc (0 : ℝ) 1 ↦ (⟨P.diagram.strand r s, P.diagram.framing r s⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
        (((P.diagram.strand_contDiff r).continuous.comp continuous_subtype_val).prodMk
          ((P.diagram.framing_contDiff r).continuous.comp continuous_subtype_val))
    refine (h1.comp_continuous h2 fun s ↦ hmem r s s.2).congr fun s ↦ ?_
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] E ↦
      (⟨P.chart (P.diagram.strand r s), L (P.diagram.framing r s)⟩ : TangentBundle I M))
      (mfderivWithin_of_isOpen P.isOpen_nhd (hmem r s s.2))
  have hfib : ∀ p q, σ p = σ q → μ p = μ q := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    have hp := P.injOn_chart (hmem r s s.2) (hmem r' s' s'.2) h
    obtain ⟨rfl, hs⟩ := P.diagram.strand_injective r r' s s' s.2 s'.2 hp
    have hf : P.diagram.framing r s = P.diagram.framing r s' := by
      rcases hs with hs | ⟨hr, hs⟩
      · rw [hs]
      · have hper := (P.diagram.annular_periodic r hr).2
        rcases (abs_eq zero_le_one).1 hs with h1 | h1
        · rw [← hper s', show (s' : ℝ) + 1 = s by linarith]
        · rw [← hper s, show (s : ℝ) + 1 = s' by linarith]
    simp only [μ]
    rw [hp, hf]
  let n : M → E := fun x ↦ if h : ∃ p, σ p = x then μ h.choose else 0
  have hn : ∀ p, n (σ p) = μ p := fun p ↦ by
    have h : ∃ q, σ q = σ p := ⟨p, rfl⟩
    simp only [n, dif_pos h]
    exact hfib _ _ h.choose_spec
  refine ⟨n, (continuousOn_range hσ (g := fun x ↦ (⟨x, n x⟩ : TangentBundle I M)) ?_).mono ?_, ?_⟩
  · refine hν.congr fun p ↦ ?_
    simp only [Function.comp, hn]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
    exact ⟨(r, ⟨s, hs⟩), rfl⟩
  · intro z hz
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
    refine P.mem_strands_graph_iff.2 ⟨r, s, hs, a, ha, 1, one_pos, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    exact sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext (hn (r, ⟨s, hs⟩)) rfl))

/-- The framing vectors of a ribbon graph at a point are determined up to positive multiples and up
to multiples of the tangent vector. -/
theorem framing_eq_of_mem_strands (T : InManifold C o) {x : M} {τ n τ' n' : TangentSpace I x}
    {X X' : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    (h' : (⟨x, τ', n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    ∃ a > (0 : ℝ), ∃ b : ℝ, n' = a • n + b • τ := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h
  obtain ⟨r', s', hs', a', ha', b', hb', c', hz'⟩ := P.mem_strands_graph_iff.1 h'
  have hmem : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand r s ∈ P.nhd := fun r s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  have hp : P.diagram.strand r s = P.diagram.strand r' s' :=
    P.injOn_chart (hmem r s hs) (hmem r' s' hs')
      ((congrArg Sigma.fst hz).symm.trans (congrArg Sigma.fst hz'))
  obtain ⟨rfl, hss⟩ := P.diagram.strand_injective r r' s s' hs hs' hp
  -- the velocities and the framing vectors at the two parameters agree
  obtain ⟨hd, hf⟩ : deriv (P.diagram.strand r) s' = deriv (P.diagram.strand r) s ∧
      P.diagram.framing r s' = P.diagram.framing r s := by
    rcases hss with rfl | ⟨hr, hs1⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hper, hper'⟩ := P.diagram.annular_periodic r hr
      have hstep : Function.Periodic (deriv (P.diagram.strand r)) 1 := fun y => by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · y) (funext hper)
      rcases (abs_eq zero_le_one).1 hs1 with h1 | h1
      · rw [← hstep s', ← hper' s', show s' + 1 = s by linarith]
        exact ⟨rfl, rfl⟩
      · rw [← hstep s, ← hper' s, show s + 1 = s' by linarith]
        exact ⟨rfl, rfl⟩
  set L : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] E := fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p
  have e1 : (τ : E) = L (P.diagram.strand r s)
      ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.1 : E)) hz
  have e2 : (n : E) = L (P.diagram.strand r s)
      (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s) :=
    congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.2.1 : E)) hz
  have e3 : (n' : E) = L (P.diagram.strand r s)
      (b' • P.diagram.framing r s + c' • deriv (P.diagram.strand r) s) := by
    rw [← hd, ← hf, hp]
    exact congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C => (z.2.2.1 : E)) hz'
  have hout : outward (P.diagram.graph.dir r) ≠ 0 := by
    cases P.diagram.graph.dir r <;> simp [outward]
  have key : ∀ u v v' : E,
      u = L (P.diagram.strand r s)
        ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) →
      v = L (P.diagram.strand r s)
        (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s) →
      v' = L (P.diagram.strand r s)
        (b' • P.diagram.framing r s + c' • deriv (P.diagram.strand r) s) →
      v' = (b' / b) • v + ((c' - b' / b * c) / (a * outward (P.diagram.graph.dir r))) • u := by
    rintro u v v' rfl rfl rfl
    rw [← map_smul, ← map_smul, ← map_add, smul_smul, smul_add, smul_smul,
      div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ (mul_ne_zero ha.ne' hout)]
    congr 1
    module
  exact ⟨b' / b, div_pos hb' hb, _, key τ n n' e1 e2 e3⟩

/-- A field of framing vectors determines the framing of a ribbon graph. -/
theorem strands_eq_of_framing (T : InManifold C o) {n : ∀ x : M, TangentSpace I x}
    (hn : ∀ z ∈ T.strands, (⟨z.1, z.2.1, n z.1, z.2.2.2⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    T.strands = {z | (∃ ν, (⟨z.1, z.2.1, ν, z.2.2.2⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) ∧
        ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • n z.1 + b • z.2.1} := by
  ext ⟨x, τ, m, X⟩
  constructor
  · intro hz
    exact ⟨⟨m, hz⟩, framing_eq_of_mem_strands T (hn _ hz) hz⟩
  · rintro ⟨⟨ν, hν⟩, a, ha, b, hm⟩
    obtain rfl : m = a • n x + b • τ := hm
    exact T.add_framing_mem_strands (hn _ hν) ha b

end Published2.GraphsIn
