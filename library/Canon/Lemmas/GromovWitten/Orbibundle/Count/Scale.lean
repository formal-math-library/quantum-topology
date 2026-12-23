/-
Relative cycles of an orbibundle scaled off a compact set.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane

/-!
# Scaling off a compact set

The boundary of a chain off the zero section of an orbibundle is moved off any given compact set
by a large scalar.  So a cocycle vanishing off the zero section which kills the cycles relative to
the complement of the zero section and a compact set kills those relative to the complement of the
zero section.

## Main results

* `GromovWitten.Orbibundle.exists_scale_notMem`: a compact set is scaled off a closed one.
* `GromovWitten.Orbibundle.killsRelCycles_of_union`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- **A compact set is scaled off a closed one** which avoids the zero section. -/
theorem exists_scale_notMem {K C : Set E.Total} (hK : IsCompact K) (hC : IsClosed C)
    (hC0 : Disjoint C (range E.zero)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ C, E.scale (t : ℂ) x ∉ K := by
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, E.scale (t : ℂ) x ∉ C := by
    have hf : Continuous fun p : ℝ × E.Total => E.scale (p.1 : ℂ) p.2 :=
      E.continuous_scale.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        continuous_snd)
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    refine (hf.tendsto ((0 : ℝ), x)).eventually (hC.isOpen_compl.mem_nhds fun h => ?_)
    rw [Complex.ofReal_zero] at h
    exact disjoint_left.1 hC0 h ⟨_, (E.zero_scale x).symm⟩
  obtain ⟨t, ht, htpos⟩ := ((h0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have htpos' : (0 : ℝ) < t := htpos
  refine ⟨t⁻¹, inv_pos.2 htpos', fun x hx hxK => ht _ hxK ?_⟩
  rwa [← E.mul_scale, ← Complex.ofReal_mul, mul_inv_cancel₀ htpos'.ne', Complex.ofReal_one,
    E.one_scale]

variable {E}

/-- **Scaling off a compact set.**  A cocycle vanishing off the zero section may be tested on the
chains with boundary off the zero section and a compact set. -/
theorem killsRelCycles_of_union [T2Space B] {K : Set E.Total} (hK : IsCompact K) {k : ℕ}
    {T : singularCochain E.Total ℂ k} (hT : IsRelCocycleOn (range E.zero) univ T)
    (h : KillsRelCycles (range E.zero ∪ K) univ T) : KillsRelCycles (range E.zero) univ T := by
  intro z hz hdz
  have := E.t2Space
  -- the compact set which carries the boundary
  set C : Set E.Total := ⋃ σ ∈ (singularChainBoundary E.Total k z).support,
    range (SingularSimplex.toMap σ) with hC
  have hCc : IsCompact C := (singularChainBoundary E.Total k z).support.isCompact_biUnion
    fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  have hdC : singularChainBoundary E.Total k z ∈ singularChainsIn E.Total C (k - 1) :=
    (mem_singularChainsIn_iff _).2 fun σ hσ t => mem_biUnion hσ (mem_range_self t)
  have hC0 : Disjoint C (range E.zero) := disjoint_left.2 fun x hx h0 => by
    obtain ⟨σ, hσ, t, rfl⟩ := mem_iUnion₂.1 hx
    exact ((mem_singularChainsIn_iff _).1 hdz σ hσ t).2 h0
  obtain ⟨t, ht, htK⟩ := E.exists_scale_notMem hK hCc.isClosed hC0
  let H : C(unitInterval × E.Total, E.Total) :=
    ⟨fun p => E.scale (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * t : ℝ) : ℂ) p.2,
      E.continuous_scale.comp ((Complex.continuous_ofReal.comp (by fun_prop)).prodMk
        continuous_snd)⟩
  have hpos : ∀ s : unitInterval, ((((1 - (s : ℝ)) + (s : ℝ) * t : ℝ)) : ℂ) ≠ 0 := fun s => by
    refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    rcases eq_or_lt_of_le (unitInterval.nonneg s) with hs | hs
    · rw [← hs]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (mul_pos hs ht)
  have hval := hT.value_eq_of_homotopy H (A := (range E.zero)ᶜ) (fun _ => mem_univ _)
    (fun x hx s hs => hx ((E.scale_mem_range_zero (hpos s)).1 hs))
    (singularChainsIn_mono (fun x hx => hx.2) _ hdz)
  have e0 : homotopySlice H 0 = ContinuousMap.id E.Total :=
    ContinuousMap.ext fun x => by simp [homotopySlice, H, E.one_scale]
  have e1 : ∀ x, homotopySlice H 1 x = E.scale (t : ℂ) x := fun x => by simp [homotopySlice, H]
  rw [e0, ← linearCombination_singularCochainMap_eq (R := ℂ) _ (ContinuousMap.id _),
    singularCochainMap_id, LinearMap.id_apply] at hval
  refine hval.symm.trans (h _ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) ?_)
  rw [singularChainBoundary_singularChainPush]
  refine singularChainPush_mem_singularChainsIn _ _ (S := C) (T := univ \ (range E.zero ∪ K))
    (fun x hx => ⟨mem_univ _, ?_⟩) hdC
  rw [e1]
  rintro (h0 | h0)
  · exact disjoint_left.1 hC0 hx ((E.scale_mem_range_zero
      (Complex.ofReal_ne_zero.2 ht.ne')).1 h0)
  · exact htK x hx h0

end GromovWitten.Orbibundle
