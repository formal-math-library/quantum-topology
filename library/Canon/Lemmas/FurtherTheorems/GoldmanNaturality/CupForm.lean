/-
The cup product of cocycles at all representations of a group in a Lie group.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientForm

/-!
# The cup product at singular representations

The cup product of cocycles, paired by an invariant form on the Lie algebra and evaluated on a
two-cycle, is a closed 2-form on smooth families of representations.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_bilinForm_H1`: a skew pairing of cocycles whose radical is
  the space of coboundaries is a nondegenerate form on first cohomology.
* `FurtherTheorems.GoldmanNaturality.exists_closed_cupForm`: the cup product on smooth families.
-/

open Goldman LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.GoldmanNaturality

/-- A skew pairing of cocycles that vanishes on coboundaries is an alternating form on first
cohomology.  It is nondegenerate if only coboundaries pair to zero with all cocycles. -/
theorem exists_bilinForm_H1 {π : Type} [Group π] (A : Rep ℝ π)
    (b : cocycles₁ A →ₗ[ℝ] cocycles₁ A →ₗ[ℝ] ℝ) (hb : ∀ u v, b u v = -b v u)
    (h0 : ∀ u, H1π A u = 0 ↔ ∀ v, b u v = 0) :
    ∃ β : LinearMap.BilinForm ℝ (H1 A), β.IsAlt ∧ β.Nondegenerate ∧
      ∀ u v, β (H1π A u) (H1π A v) = b u v := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (H1π A).hom
    (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance))
  have hπ (ξ : H1 A) : H1π A (R ξ) = ξ := LinearMap.congr_fun hR ξ
  have hleft (u v : cocycles₁ A) : b (R (H1π A u)) v = b u v := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    exact (h0 _).1 (by rw [map_sub, hπ, sub_self]) v
  have hβ (u v : cocycles₁ A) : b (R (H1π A u)) (R (H1π A v)) = b u v := by
    rw [hleft, hb, hleft, ← hb]
  have hnd (ξ : H1 A) (h : ∀ ζ, b (R ξ) (R ζ) = 0) : ξ = 0 := by
    rw [← hπ ξ]
    exact (h0 _).2 fun v => (hβ (R ξ) v).symm.trans (by rw [hπ]; exact h _)
  exact ⟨b.compl₁₂ R R, fun ξ => self_eq_neg.1 (hb _ _),
    ⟨hnd, fun ξ h => hnd ξ fun ζ => (hb _ _).trans (neg_eq_zero.2 (h ζ))⟩, hβ⟩

/-- The exterior derivative of a field of 2-forms is the cyclic sum of its derivatives. -/
theorem extDeriv_apply_cyclic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {η : P → P [⋀^Fin 2]→L[ℝ] ℝ} {p : P} (hη : DifferentiableAt ℝ η p) (z : Fin 3 → P) :
    extDeriv η p z = fderiv ℝ (fun q => η q ![z 1, z 2]) p (z 0) +
      fderiv ℝ (fun q => η q ![z 2, z 0]) p (z 1) +
        fderiv ℝ (fun q => η q ![z 0, z 1]) p (z 2) := by
  have hswap : fderiv ℝ (fun q => η q ![z 0, z 2]) p =
      -fderiv ℝ (fun q => η q ![z 2, z 0]) p := by
    rw [← fderiv_neg]
    refine congrArg (fun f => fderiv ℝ f p) (funext fun q => ?_)
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      ((η q).toAlternatingMap.map_swap ![z 2, z 0] (show (0 : Fin 2) ≠ 1 by decide))
    fin_cases i <;> simp
  have e0 : (fun q => η q ((0 : Fin 3).removeNth z)) = fun q => η q ![z 1, z 2] :=
    funext fun q => congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have e1 : (fun q => η q ((1 : Fin 3).removeNth z)) = fun q => η q ![z 0, z 2] :=
    funext fun q => congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have e2 : (fun q => η q ((2 : Fin 3).removeNth z)) = fun q => η q ![z 0, z 1] :=
    funext fun q => congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [extDeriv_apply hη, Fin.sum_univ_three, e0, e1, e2, hswap]
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The velocity of a family along a line is its right logarithmic derivative. -/
theorem velocity_line {π : Type*} [Group π] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ψ : P → π →* G} {y : P} {γ : π} (hψ : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ψ q γ) y)
    (v : P) : velocity 𝓘(ℝ, E) (fun t : ℝ => ψ (y + t • v)) γ =
      rightLogDeriv 𝓘(ℝ, E) (fun q => ψ q γ) y v := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hs : ContDiff ℝ ∞ fun t : ℝ => y + t • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hψ0 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ψ q γ) (y + (0 : ℝ) • v) := by simpa using hψ
  refine (velocity_eq_rightLogDeriv (c := fun t : ℝ => ψ (y + t • v)) γ
    (hψ0.comp (0 : ℝ) hs.contMDiff.contMDiffAt)).trans ?_
  rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => ψ q γ) (f := fun t : ℝ => y + t • v) hψ0
    hl.differentiableAt, ContinuousLinearMap.comp_apply, hl.hasFDerivAt.fderiv]
  exact congrArg₂ (fun z w => rightLogDeriv 𝓘(ℝ, E) (fun q => ψ q γ) z w) (by simp) (by simp)

variable {π : Type} [Group π] {B : E →L[ℝ] E →L[ℝ] ℝ} {c : π × π →₀ ℤ}

/-- On a smooth family of representations the cup product on a cycle is a smooth closed 2-form. -/
theorem exists_closed_cupForm
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a)
    (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Set P}
    (hV : IsOpen V) {ψ : P → π →* G}
    (hψ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun y => ψ y γ) V) :
    ∃ η : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η V ∧ (∀ y ∈ V, extDeriv η y = 0) ∧
      ∀ y ∈ V, ∀ v w, η y ![v, w] =
        ∑ ab ∈ c.support, (c ab : ℝ) * cupForm 𝓘(ℝ, E) B ψ ab.1 ab.2 y v w := by
  have hψ' : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ψ q γ) y := fun y hy γ =>
    (hψ γ).contMDiffAt (hV.mem_nhds hy)
  have hpt : ∀ y, ∃ Ω : P [⋀^Fin 2]→L[ℝ] ℝ, y ∈ V → ∀ v w, Ω ![v, w] =
      ∑ ab ∈ c.support, (c ab : ℝ) * cupForm 𝓘(ℝ, E) B ψ ab.1 ab.2 y v w := fun y => by
    by_cases hy : y ∈ V
    · obtain ⟨Ω, hΩ⟩ := exists_twoForm (𝕜 := ℝ) (P := P) (LinearMap.mk₂ ℝ
        (fun v w => ∑ ab ∈ c.support, (c ab : ℝ) * cupForm 𝓘(ℝ, E) B ψ ab.1 ab.2 y v w)
        (fun v v' w => by simp [cupForm, mul_add, Finset.sum_add_distrib])
        (fun t v w => by simp [cupForm, Finset.mul_sum, mul_left_comm])
        (fun v w w' => by simp [cupForm, mul_add, Finset.sum_add_distrib])
        (fun t v w => by simp [cupForm, Finset.mul_sum, mul_left_comm]))
        fun v w => sum_cupForm_swap 𝓘(ℝ, E) B hB hsym c.support (fun ab => (c ab : ℝ)) Prod.fst
          Prod.snd hcyc (hψ' y hy) v w
      exact ⟨Ω, fun _ => hΩ⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose η hη using hpt
  have hsm : ∀ y ∈ V, ContDiffAt ℝ ∞ η y := fun y hy => contDiffAt_twoForm fun v w => by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (hV.mem_nhds hy)
      fun z hz => hη z hz v w)
    refine ContDiffAt.sum fun ab _ => contDiffAt_const.mul ?_
    exact (B.contDiff.contDiffAt.comp _ ((contDiffAt_rightLogDeriv 𝓘(ℝ, E)
      (hψ' y hy ab.1)).clm_apply contDiffAt_const)).clm_apply
        ((contDiffAt_chartAd 𝓘(ℝ, E) (hψ' y hy ab.1)).clm_apply
          ((contDiffAt_rightLogDeriv 𝓘(ℝ, E) (hψ' y hy ab.2)).clm_apply contDiffAt_const))
  refine ⟨η, fun y hy => (hsm y hy).contDiffWithinAt, fun y hy => ?_, hη⟩
  refine ContinuousAlternatingMap.ext fun z => ?_
  have hf (v w : P) : fderiv ℝ (fun q => η q ![v, w]) y = fderiv ℝ (fun q =>
      ∑ ab ∈ c.support, (c ab : ℝ) * cupForm 𝓘(ℝ, E) B ψ ab.1 ab.2 q v w) y :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hy)
      fun z hz => hη z hz v w)
  rw [extDeriv_apply_cyclic ((hsm y hy).differentiableAt (by simp)), hf, hf, hf]
  exact cyclic_fderiv_sum_cupForm_eq_zero 𝓘(ℝ, E) B hB hsym c.support (fun ab => (c ab : ℝ))
    Prod.fst Prod.snd hcyc (Filter.eventually_of_mem (hV.mem_nhds hy) hψ') (z 0) (z 1) (z 2)

end FurtherTheorems.GoldmanNaturality
