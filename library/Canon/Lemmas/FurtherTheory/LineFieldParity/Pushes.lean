/-
Line fields as continuous families of pairs.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.PairFamily
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Pushes as families of pairs

Over a compact part of the surface without singular points the pairs of a line field are, for one
and the same short time, a continuous family of pairs of distinct points.

## Main results

* `LineFieldParity.exists_isPairFamilyOn`: the uniform time.
-/

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace LineFieldParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
  {W X : Set E} {C B A : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E}

/-- Pairs that are push-offs at each point of a compact set are a continuous family for short
times. -/
theorem exists_isPairFamilyOn (hA : IsCompact A) (hAC : A ⊆ C)
    (h : ∀ x ∈ A, IsPushOffAt W X C B f P x) :
    ∃ ε > (0 : ℝ), IsPairFamilyOn (fun z : (Fin k → ℝ) × ℝ => P z.1 z.2) (A ×ˢ Ioc 0 ε) := by
  have hloc : ∀ x ∈ A, ∃ N ∈ 𝓝[A] x, ∃ ε > (0 : ℝ), ∃ a b : (Fin k → ℝ) × ℝ → E,
      ContinuousOn a (N ×ˢ Ioc 0 ε) ∧ ContinuousOn b (N ×ˢ Ioc 0 ε) ∧
        ∀ z ∈ N ×ˢ Ioc 0 ε, P z.1 z.2 = s(a z, b z) ∧ a z ≠ b z := by
    intro x hx
    obtain ⟨g, N, ε, a, b, ⟨hg, -, -, -, -, hN, -⟩, -, hε, hc, -, hab⟩ := h x hx
    have hc' := hc.mono (Set.prod_mono (subset_refl N) Ioc_subset_Icc_self)
    refine ⟨N, nhdsWithin_mono _ hAC hN, ε, hε, fun z => g (a z.1 z.2), fun z => g (b z.1 z.2),
      hg.continuousOn.comp hc'.fst fun z hz => (hab z.1 hz.1 z.2 hz.2).1,
      hg.continuousOn.comp hc'.snd fun z hz => (hab z.1 hz.1 z.2 hz.2).2.1, fun z hz => ?_⟩
    obtain ⟨ha, hb, hP, -, -, hB, hB'⟩ := hab z.1 hz.1 z.2 hz.2
    refine ⟨hP, fun e => ?_⟩
    have e' := hg.1 ha hb e
    by_cases hz' : z.1 ∈ B
    · have := (hB hz').2.2
      rw [e'] at this
      exact absurd this (not_lt.2 (mul_self_nonneg _))
    · exact (hB' hz').2.2 e'
  choose! N hN ε hε a b ha hb hab using hloc
  obtain ⟨t, htA, hcov⟩ := hA.elim_nhdsWithin_subcover (fun x => {y | N x ∈ 𝓝[A] y})
    fun x hx => eventually_eventually_nhdsWithin.2 (hN x hx)
  obtain ⟨ε₀, hle, hpos⟩ := (((eventually_all_finset t).2 fun x hx =>
    Ioc_mem_nhdsGT (hε x (htA x hx)) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ t, s ∈ Ioc 0 (ε x)).and
      self_mem_nhdsWithin).exists
  refine ⟨ε₀, hpos, fun ⟨y, s⟩ ⟨hy, hs⟩ => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
  have hsub : N x ×ˢ Ioc 0 ε₀ ⊆ N x ×ˢ Ioc 0 (ε x) :=
    prod_mono_right (Ioc_subset_Ioc_right (hle x hx).2)
  refine ⟨N x ×ˢ Ioc 0 ε₀, ?_, a x, b x, (ha x (htA x hx)).mono hsub, (hb x (htA x hx)).mono hsub,
    fun z hz => hab x (htA x hx) z (hsub hz)⟩
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hxy self_mem_nhdsWithin

end LineFieldParity
