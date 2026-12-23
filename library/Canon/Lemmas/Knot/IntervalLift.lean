/-
Lifting an arc that runs on a link to the parameters of the link.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.CurveFamily

/-!
# An arc on a link is an arc of its parameters

A smooth curve that stays on the image of a link during an interval of time is a component after
a change of parameter, continuous on the interval and differentiable inside.  When the velocity
of the curve agrees in direction with that of the link, the change of parameter increases, and
when it is opposite, it decreases.

## Main results

* `Knot.Link.exists_lift_Icc`: the change of parameter.
* `Knot.Link.exists_monotone_lift_Icc`: it is strictly monotone when the directions agree all
  along, and strictly antitone when they are opposite all along.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A smooth curve on the image of a link during `[a, b]` runs on one component, along a change
of parameter that is continuous on `[a, b]` and differentiable inside. -/
theorem exists_lift_Icc (L : Link 𝓘(ℝ, F) F n) {α : ℝ → F} (hα : ContDiff ℝ ∞ α) {a b : ℝ}
    (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, α t ∈ L.carrier) :
    ∃ (i : Fin n) (ψ : ℝ → ℝ), Continuous ψ ∧ (∀ t ∈ Icc a b, α t = L i (ψ t)) ∧
      ∀ t ∈ Ioo a b, ∃ c, HasDerivAt ψ c t ∧ deriv α t = c • deriv (L i) (ψ t) := by
  set γ' : ℝ → F := fun t => α (projIcc a b hab t) with hγ'
  have hc' : Continuous γ' := hα.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have hsub : range γ' ⊆ L.carrier := by
    rintro _ ⟨t, rfl⟩
    exact hmem _ (projIcc a b hab t).2
  obtain ⟨i, hi⟩ := L.exists_subset_range_of_subset_carrier (isPreconnected_range hc')
    (range_nonempty _) hsub
  obtain ⟨ψ, hψ, hψe⟩ := exists_continuous_lift_of_range_subset (L.contDiff i).continuous
    (L.periodic i) (fun _ _ h => (L.injective h).2) hc' hi
  have hval : ∀ t ∈ Icc a b, α t = L i (ψ t) := fun t ht => by
    rw [← hψe, hγ']
    simp only [projIcc_of_mem hab ht]
  refine ⟨i, ψ, hψ, hval, fun t ht => ?_⟩
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (L i) (ψ t))
    (norm_ne_zero_iff.2 (L.deriv_ne_zero i _))
  have hℓv : ℓ (deriv (L i) (ψ t)) ≠ 0 := by
    rw [hℓ]
    simpa using L.deriv_ne_zero i (ψ t)
  have hh : HasStrictDerivAt (fun s => ℓ (L i s)) (ℓ (deriv (L i) (ψ t))) (ψ t) :=
    ℓ.hasStrictFDerivAt.comp_hasStrictDerivAt (ψ t) ((L.contDiff i).hasStrictDerivAt (by simp))
  have hinv := hh.to_localInverse hℓv
  have hleft : ∀ᶠ s in 𝓝 (ψ t), hh.localInverse _ _ _ hℓv (ℓ (L i s)) = s :=
    (hh.hasStrictFDerivAt_equiv hℓv).eventually_left_inverse
  have hev : ψ =ᶠ[𝓝 t] fun u => hh.localInverse _ _ _ hℓv (ℓ (α u)) := by
    filter_upwards [hψ.continuousAt.eventually hleft, Ioo_mem_nhds ht.1 ht.2] with u hu hu'
    rw [hval u (Ioo_subset_Icc_self hu'), hu]
  have hg : HasDerivAt (fun u => ℓ (α u)) (ℓ (deriv α t)) t :=
    ℓ.hasFDerivAt.comp_hasDerivAt t (hα.differentiable (by simp) t).hasDerivAt
  have hψd : HasDerivAt ψ ((ℓ (deriv (L i) (ψ t)))⁻¹ * ℓ (deriv α t)) t := by
    have hinv' : HasDerivAt (hh.localInverse _ _ _ hℓv) ((ℓ (deriv (L i) (ψ t)))⁻¹)
        (ℓ (α t)) := by
      rw [hval t (Ioo_subset_Icc_self ht)]
      exact hinv.hasDerivAt
    exact (hinv'.comp t hg).congr_of_eventuallyEq hev
  obtain ⟨q, hq⟩ : ∃ q, HasDerivAt ψ q t := ⟨_, hψd⟩
  refine ⟨q, hq, ?_⟩
  have heq : α =ᶠ[𝓝 t] fun u => L i (ψ u) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hval u (Ioo_subset_Icc_self hu)
  rw [heq.deriv_eq]
  exact HasDerivAt.deriv ((((L.contDiff i).differentiable (by simp) (ψ t)).hasDerivAt).scomp t hq)

/-- An arc on a link along which the velocity of the link is a positive multiple of that of the
arc, or along which it is a negative multiple, is run through monotonically. -/
theorem exists_monotone_lift_Icc (L : Link 𝓘(ℝ, F) F n) {α : ℝ → F} (hα : ContDiff ℝ ∞ α)
    {a b : ℝ} (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, α t ∈ L.carrier) (rev : Bool)
    (hdir : ∀ t ∈ Ioo a b, ∀ j u, L j u = α t →
      ∃ c : ℝ, 0 < c ∧ deriv (L j) u = (if rev then -c else c) • deriv α t) :
    ∃ (i : Fin n) (ψ : ℝ → ℝ), Continuous ψ ∧ (∀ t ∈ Icc a b, α t = L i (ψ t)) ∧
      (if rev then StrictAntiOn ψ (Icc a b) else StrictMonoOn ψ (Icc a b)) := by
  obtain ⟨i, ψ, hψ, hval, hder⟩ := L.exists_lift_Icc hα hab hmem
  refine ⟨i, ψ, hψ, hval, ?_⟩
  have key : ∀ t ∈ Ioo a b, if rev then deriv ψ t < 0 else 0 < deriv ψ t := by
    intro t ht
    obtain ⟨c, hc, hc'⟩ := hder t ht
    obtain ⟨e, he, he'⟩ := hdir t ht i (ψ t) (hval t (Ioo_subset_Icc_self ht)).symm
    rw [hc', smul_smul] at he'
    have h1 : (if rev then -e else e) * c = 1 := by
      have h0 : (1 - (if rev then -e else e) * c) • deriv (L i) (ψ t) = 0 := by
        rw [sub_smul, one_smul, ← he', sub_self]
      rcases smul_eq_zero.1 h0 with h0 | h0
      · exact le_antisymm (sub_nonneg.1 h0.ge) (sub_nonpos.1 h0.le)
      · exact absurd h0 (L.deriv_ne_zero i _)
    rw [hc.deriv]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_contra hneg
      nlinarith
    · simp only [↓reduceIte] at h1 ⊢
      by_contra hneg
      nlinarith
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte] at key ⊢
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hψ.continuousOn
      (by rw [interior_Icc]; exact key)
  · simp only [↓reduceIte] at key ⊢
    exact strictAntiOn_of_deriv_neg (convex_Icc a b) hψ.continuousOn
      (by rw [interior_Icc]; exact key)

end Link

end Knot
