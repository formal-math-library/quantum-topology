/-
Comparisons along curves in a space of markings.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Coefficients
import Canon.Lemmas.FurtherProofs.LaszloRoute.ComparisonFamilies

/-!
# Curves in a space of markings

A family of comparisons over a space of markings gives one along every smooth curve in the space.

## Main result

* `LaszloRoute.IsComparisonFamily.comp_curve`
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {W : Set T} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ t, IsTeichmullerPoint (h t)} {κ : T → Q.Total → List (RootFactor N) → ℂ}

/-- **Comparisons along a smooth curve** in a space of markings. -/
theorem IsComparisonFamily.comp_curve (hκ : IsComparisonFamily Q hN h hh W κ)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (h t) x).1 i j)
    {γ : ℝ → T} (hγ : ContDiff ℝ ∞ γ) :
    IsComparisonFamily Q hN (fun τ => h (γ τ)) (fun τ => hh (γ τ)) (γ ⁻¹' W)
      fun τ => κ (γ τ) where
  isOpen := hκ.isOpen.preimage hγ.continuous
  ne_zero τ hτ := hκ.ne_zero _ hτ
  exists_section k U φ hU hUW hφ hφs := by
    -- the sections near each time
    have key : ∀ τ₀ ∈ U, ∃ (O : Set ℝ) (G : ℝ → Q.Total → ℂ), IsOpen O ∧ τ₀ ∈ O ∧ O ⊆ U ∧
        (∀ τ ∈ O, G τ ∈ Q.globalSections k (h (γ τ)) (hh (γ τ))) ∧
        (∀ τ ∈ O, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues (h (γ τ)) ρ w →
          Q.proj p = ρ.toModuli → G τ p = κ (γ τ) p w ^ (k : ℕ) * φ τ (loopOrbitVector hN k w)) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × IrrTotal Q => G q.1 q.2.1) (O ×ˢ univ) ∧
        ∀ τ ∈ O, ∀ e : ℝ, HasContinuousExtension (fun p : IrrTotal Q => p.1)
          fun p => deriv (fun r : ℝ => G (τ + r • e) p.1) 0 := by
      intro τ₀ hτ₀
      obtain ⟨U', d, F, ht', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (t₀ := γ τ₀)
        (.of_forall hh) (.of_forall fun t x i j => (hs x i j).contDiffAt)
      have hWU := hκ.isOpen.inter hF.isOpen
      choose G hG hGF hGs hGd using fun i => hκ.exists_section k (W ∩ U') (F i) hWU
        inter_subset_left (fun t ht => hF.span_eq t ht.2 ▸ Submodule.subset_span ⟨i, rfl⟩)
        fun u => (hF.contDiffOn i u).mono inter_subset_right
      have hV : IsOpen (U ∩ γ ⁻¹' U') := hU.inter (hF.isOpen.preimage hγ.continuous)
      obtain ⟨O, x, m, hO, hτO, hOV, hm, hmF⟩ := exists_coefficients_dual
        (F := fun i τ => F i (γ τ)) hV ⟨hτ₀, ht'⟩ (fun i u => (hF.contDiffOn i u).comp
          hγ.contDiffOn fun τ hτ => hτ.2) (hF.linearIndependent _ ht')
      let f (i : Fin d) (τ : ℝ) : ℂ := ∑ j, m i j τ * φ τ (x j)
      have hf : ∀ i, ContDiffOn ℝ ∞ (f i) O := fun i => ContDiffOn.sum fun j _ =>
        (hm i j).mul ((hφs _).mono fun τ hτ => (hOV hτ).1)
      have hfF : ∀ τ ∈ O, φ τ = ∑ i, f i τ • F i (γ τ) := fun τ hτ =>
        hmF τ hτ _ ((hF.span_eq _ (hOV hτ).2).symm ▸ hφ τ (hOV hτ).1)
      have hmem : ∀ τ ∈ O, γ τ ∈ W ∩ U' := fun τ hτ => ⟨hUW (hOV hτ).1, (hOV hτ).2⟩
      refine ⟨O, fun τ p => ∑ i, f i τ * G i (γ τ) p, hO, hτO, hOV.trans inter_subset_left,
        fun τ hτ => ⟨?_, ?_⟩,
        fun τ hτ ρ w p hw hp => ?_, ?_, fun τ hτ e => ?_⟩
      · exact continuous_finsetSum _ fun i _ => continuous_const.mul (hG i _ (hmem τ hτ)).1
      · have h1 := Submodule.sum_mem (Q.verlindeFibre k (h (γ τ)) (hh (γ τ)))
          fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (f i τ) (hG i _ (hmem τ hτ)).2
        change (fun p : IrrTotal Q => ∑ i, f i τ * G i (γ τ) p.1) ∈ Q.verlindeFibre k _ _
        rwa [show (fun p : IrrTotal Q => ∑ i, f i τ * G i (γ τ) p.1) =
          ∑ i, f i τ • G i (γ τ) ∘ fun q => q.1 from funext fun p => by simp]
      · simp only [hGF _ _ (hmem τ hτ) ρ w p hw hp, hfF τ hτ,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · refine contMDiffOn_finsetSum fun i _ => ?_
        have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
            (fun q : ℝ × IrrTotal Q => f i q.1) (O ×ˢ univ) :=
          (hf i).contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1
        have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
            (fun q : ℝ × IrrTotal Q => G i (γ q.1) q.2.1) (O ×ˢ univ) :=
          (hGs i).comp (f := fun q : ℝ × IrrTotal Q => (γ q.1, q.2)) ((hγ.contMDiff.comp
            contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun q hq => ⟨hmem _ hq.1, trivial⟩
        exact contDiff_mul.contMDiff.comp_contMDiffOn (h1.prodMk_space h2)
      · choose H hH hHG using fun i => hGd i _ (hmem τ hτ) (e • deriv γ τ)
        refine ⟨fun x => ∑ i, (e • deriv (f i) τ * G i (γ τ) x + f i τ * H i x),
          continuous_finsetSum _ fun i _ => (continuous_const.mul (hG i _ (hmem τ hτ)).1).add
            (continuous_const.mul (hH i)), fun p => (HasDerivAt.deriv ?_).symm⟩
        have h1 : HasDerivAt (fun r : ℝ => τ + r • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add τ
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h2 : HasDerivAt (fun r : ℝ => f i (τ + r • e)) (e • deriv (f i) τ) 0 := by
          refine HasDerivAt.scomp (g₁ := f i) (0 : ℝ) ?_ h1
          rw [zero_smul, add_zero]
          exact (((hf i).contDiffAt (hO.mem_nhds hτ)).differentiableAt (by simp)).hasDerivAt
        have h3 : HasDerivAt (fun r : ℝ => γ (τ + r • e)) (e • deriv γ τ) 0 := by
          refine HasDerivAt.scomp (g₁ := γ) (0 : ℝ) ?_ h1
          rw [zero_smul, add_zero]
          exact (hγ.differentiable (by simp) τ).hasDerivAt
        have h4 : DifferentiableAt ℝ (fun t => G i t p.1) (γ τ) := by
          have h5 : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, ℂ) ∞ (fun t => G i t p.1) (γ τ) :=
            ContMDiffAt.comp (g := fun q : T × IrrTotal Q => G i q.1 q.2.1) (γ τ)
              ((hGs i).contMDiffAt (prod_mem_nhds (hWU.mem_nhds (hmem τ hτ)) univ_mem))
              (contMDiffAt_id.prodMk (contMDiffAt_const (c := p)))
          exact h5.contDiffAt.differentiableAt (by simp)
        have h5 : HasDerivAt (fun r : ℝ => G i (γ (τ + r • e)) p.1) (H i p.1) 0 := by
          rw [hHG]
          refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun t => G i t p.1) ?_ h3).congr_deriv
            h4.lineDeriv_eq_fderiv.symm
          rw [zero_smul, add_zero]
          exact h4.hasFDerivAt
        simpa using h2.fun_mul h5
    choose ρ hρ using fun p : Q.Total => Quotient.exists_rep (Q.proj p)
    have : NeZero N := ⟨Q.rank_pos.ne'⟩
    choose w hw using fun τ => exists_glues (N := N) Q.two_le_genus (hh (γ τ))
    choose! O G hO hτO hOU hG hGφ hGs hGd using key
    let F (τ : ℝ) (p : Q.Total) : ℂ :=
      κ (γ τ) p (w τ (ρ p)) ^ (k : ℕ) * φ τ (loopOrbitVector hN k (w τ (ρ p)))
    have hF : ∀ τ₀ ∈ U, ∀ τ ∈ O τ₀, F τ = G τ₀ τ := fun τ₀ hτ₀ τ hτ => funext fun p =>
      (hGφ τ₀ hτ₀ τ hτ _ _ p (hw τ (ρ p)) (hρ p).symm).symm
    refine ⟨F, fun τ hτ => ?_, fun τ hτ => ?_, fun q hq => ?_, fun τ hτ e => ?_⟩
    · rw [hF τ hτ τ (hτO τ hτ)]
      exact hG τ hτ τ (hτO τ hτ)
    · rw [hF τ hτ τ (hτO τ hτ)]
      exact hGφ τ hτ τ (hτO τ hτ)
    · have h1 := (hO q.1 hq.1).mem_nhds (hτO q.1 hq.1)
      refine (((hGs q.1 hq.1).contMDiffAt (prod_mem_nhds h1 univ_mem)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [prod_mem_nhds h1 univ_mem] with q' hq'
      rw [hF q.1 hq.1 q'.1 hq'.1]
    · have h1 : ∀ᶠ r : ℝ in 𝓝 0, τ + r • e ∈ O τ := by
        have h2 : ContinuousAt (fun r : ℝ => τ + r • e) 0 := by fun_prop
        exact h2.eventually ((hO τ hτ).mem_nhds (by simpa using hτO τ hτ))
      convert hGd τ hτ τ (hτO τ hτ) e using 2 with p
      exact Filter.EventuallyEq.deriv_eq (h1.mono fun r hr => congrFun (hF τ hτ _ hr) p.1)

end LaszloRoute

end
