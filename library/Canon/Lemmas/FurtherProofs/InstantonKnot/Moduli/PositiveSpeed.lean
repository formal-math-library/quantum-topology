/-
Families of solutions which move at least as fast as their parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveNear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple

/-!
# Families of solutions with a lower bound for the speed

On a closed four-manifold let every solution belong to a positive family.  Then a smooth family of
solutions, which parametrises an open part of them up to gauge equivalence, is positive for one of
the two orientations, if the distances of the orbits are at least a multiple of the distances of the
parameters.

## Main result

* `FurtherProofs.InstantonKnot.Family.Signs.exists_isPositiveFamily_of_le`
-/

open scoped Manifold ContDiff NNReal ENNReal
open Set Manifold MeasureTheory Module Filter Topology Asymptotics
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of a map which shortens distances at most by a factor. -/
private theorem injective_of_isBigO {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {θ : U → U}
    {θ' : U →L[ℝ] U} {s : U} (h : HasFDerivAt θ θ' s)
    (hO : (fun u => u - s) =O[𝓝 s] fun u => θ u - θ s) : Function.Injective θ' := by
  refine (injective_iff_map_eq_zero θ').2 fun v hv => ?_
  have h1 : Tendsto (fun r : ℝ => s + r • v) (𝓝[≠] 0) (𝓝 s) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : (fun r : ℝ => θ (s + r • v) - θ s) =o[𝓝[≠] 0] fun r => θ (s + r • v) - θ s :=
    ((h.isLittleO.trans_isBigO hO).comp_tendsto h1).congr_left fun r => by simp [hv]
  have h3 : ∀ᶠ r : ℝ in 𝓝[≠] 0, θ (s + r • v) - θ s = 0 :=
    (not_frequently.1 fun h => isLittleO_irrefl h h2).mono fun _ => not_not.1
  obtain ⟨r, hr, h4, h5⟩ := ((hO.comp_tendsto h1).eq_zero_imp.and
    (h3.and self_mem_nhdsWithin)).exists
  simpa [show r ≠ 0 from h5] using hr h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))}
  [(P.problem fun _ _ => ()).IsInvariant K] {V : Set U}
  {γ : U → (P.problem fun _ _ => ()).SolutionSpace K} {S : Set (M → FormSpace)} {o : P.Signs S}
  {k : ℕ} {e : Basis (Fin k) ℝ U}

/-- **Families with a lower bound for the speed** are positive, up to a sign. -/
theorem Family.Signs.exists_isPositiveFamily_of_le
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ C, F.HasGap z.field C)
    (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K,
      ∃ (V' : Set U) (γ' : U → (P.problem fun _ _ => ()).SolutionSpace K),
        o.IsPositiveFamily e V' γ' ∧ ∃ s ∈ V', γ' s = z)
    (hV : IsOpen V) (hV' : IsPreconnected V)
    (hγ : IsOpenEmbedding (V.domRestrict fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)))
    (hf : F.forms.IsSmoothFamily V fun s => (γ s).field)
    (hp : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V)
    (hle : ∀ s ∈ V, ∃ C : ℝ≥0, ∀ᶠ u in 𝓝 s, ∀ g : F.boundedGaugeGroup,
      edist u s ≤ C * edist (g • γ u) (γ s)) :
    ∃ ε : ℤˣ, (ε • o).IsPositiveFamily e V γ := by
  have h1 (s) (hs : s ∈ V) : (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (e i)).IsInvertible := by
    obtain ⟨V₁, γ', h', t, ht, hst⟩ := hcov (γ s)
    obtain ⟨C, hC⟩ := hgap (γ s)
    obtain ⟨θ, θ', hθs, hθ, hmk, h2⟩ := h'.exists_hasFDerivAt hV hγ hf hp hs ht hst.symm hC
    have hi := h'.isInvertible t ht
    rw [hst] at hi
    refine isInvertible_withVectors_of_injective hi (injective_of_isBigO hθ ?_) h2
    obtain ⟨B, hB⟩ := hle s hs
    obtain ⟨B', N, hN, hB'⟩ := Problem.SolutionSpace.locallyLipschitzOn h'.isOpen h'.isSmoothFamily
      h'.contDiffOn_parameter ht
    rw [h'.isOpen.nhdsWithin_eq ht, ← hθs] at hN
    refine .of_bound (B * B') ?_
    filter_upwards [hB, hmk, hθ.continuousAt hN] with u a1 a2 a3
    obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 a2.symm
    have a4 := a1 g
    rw [hg, ← hst, ← hθs] at a4
    have a5 := a4.trans (mul_le_mul_right (hB' a3 (mem_of_mem_nhds hN)) _)
    simp only [edist_nndist, nndist_eq_nnnorm] at a5
    rw [mul_assoc]
    exact_mod_cast a5
  let f (s : U) : ℤ := o.sgn ((γ s).parameter, (γ s).field)
    (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (e i))
  have h2 : ContinuousOn f V := fun s hs => (tendsto_const_nhds.congr' ((o.eventually_sgn_eq hS hV
    hf hp hs (h1 s hs)).mono fun u hu => hu.2.symm)).mono_left nhdsWithin_le_nhds
  have h3 (s) (hs : s ∈ V) : f s = 1 ∨ f s = -1 := by
    obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
    obtain ⟨L, hL⟩ := P.exists_isLinearization (z := ((γ s).parameter, (γ s).field))
      (F.theory.isCondition_of_subsingleton fun _ _ => ()) (γ s).isSolution.isField hD
    have h4 := Family.fst_comp_eq_fieldOperator hL (γ s).isSolution.isField
    rw [← hL.linearization_eq] at h4
    have h5 : f s = o.signOf (⟨_, hS (γ s)⟩ : T.FieldSpace {z | z.2 ∈ S}) _ := dif_pos (hS (γ s))
    rw [h5]
    exact o.sign_eq_one_or ((corner_bordered _).trans h4) (isInvertible_bordered (h1 s hs))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ s ∈ V, f s = ε := by
    rcases V.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact ⟨1, fun s hs => hs.elim⟩
    · rcases h3 s hs with h | h
      exacts [⟨1, fun u hu => (hV'.constant h2 hu hs).trans h⟩,
        ⟨-1, fun u hu => (hV'.constant h2 hu hs).trans h⟩]
  refine ⟨ε, hV, hγ, hf, hp, h1, fun s hs => ?_⟩
  exact (Problem.Signs.smul_sgn o ε _ _).trans
    ((congrArg ((ε : ℤ) * ·) (hε s hs)).trans (Int.units_coe_mul_self ε))

end FurtherProofs.InstantonKnot
