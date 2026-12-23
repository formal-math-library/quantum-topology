/-
Two links with common points outside a closed set.
-/
import Canon.Lemmas.Knot.Transport

/-!
# Two links with common points outside a closed set

A link whose points outside a closed set are points of another link runs along that link there,
locally in one direction.

## Main result

* `Knot.Link.exists_deriv_eq_smul_of_carrier_diff_subset`
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Knot

namespace Link

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

/-- **A link inside another link outside a closed set.**  Let the points of the link `K'` outside
the closed set `B` be points of the link `K`.  Then near every parameter of a point of `K'`
outside `B`, the link `K'` runs along one component of `K` in one direction: the velocities of
the two links at the common points are proportional, by factors of one sign `σ`. -/
theorem exists_deriv_eq_smul_of_carrier_diff_subset (K : Link 𝓘(ℝ, F) F n)
    (K' : Link 𝓘(ℝ, F) F m) {B : Set F} (hB : IsClosed B) (hsub : K'.carrier \ B ⊆ K.carrier)
    {k : Fin m} {u₀ : ℝ} (hu₀ : K' k u₀ ∉ B) :
    ∃ (i : Fin n) (σ ρ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < ρ ∧ ∀ u, |u - u₀| < ρ →
      ∃ s c : ℝ, 0 < c ∧ K' k u = K i s ∧ deriv (K' k) u = (σ * c) • deriv (K i) s := by
  have hopen : IsOpen {u : ℝ | K' k u ∉ B} :=
    hB.isOpen_compl.preimage (K'.contDiff k).continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen u₀ hu₀
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = r / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hout : ∀ x ∈ Icc (-ρ) ρ, K' k (u₀ + x) ∉ B := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have h0mem : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ.le⟩
  have hγ : ContDiff ℝ ∞ fun x => K' k (u₀ + x) :=
    (K'.contDiff k).comp (contDiff_const.add contDiff_id)
  have hγ' : ∀ x, deriv (fun x => K' k (u₀ + x)) x = deriv (K' k) (u₀ + x) := fun x =>
    deriv_comp_const_add _ _ _
  have hγd : ∀ x, deriv (fun x => K' k (u₀ + x)) x ≠ 0 := fun x => by
    rw [hγ']
    exact K'.deriv_ne_zero k _
  -- the run lies in one component of `K`
  have hpre : IsPreconnected ((fun x => K' k (u₀ + x)) '' Icc (-ρ) ρ) :=
    isPreconnected_Icc.image _ hγ.continuous.continuousOn
  have hcar : (fun x => K' k (u₀ + x)) '' Icc (-ρ) ρ ⊆ K.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub ⟨apply_mem_carrier K' k _, hout x hx⟩
  obtain ⟨i, hi⟩ := K.exists_subset_range_of_subset_carrier hpre ⟨_, 0, h0mem, rfl⟩ hcar
  obtain ⟨θ, hθ⟩ := hi ⟨0, h0mem, rfl⟩
  obtain ⟨σ, ψ, hσ, -, -, -, hψ, hder⟩ := exists_transport hγ hγd (K.contDiff i) (K.periodic i)
    (K.deriv_ne_zero i) (fun s t h => (K.injective h).2) (a := -ρ) (b := ρ) (θ := θ)
    (by linarith) hρ.le (by linarith) hθ.symm fun x hx => hi ⟨x, hx, rfl⟩
  refine ⟨i, σ, ρ, hσ, hρ, fun u hu => ?_⟩
  have hx : u - u₀ ∈ Ioo (-ρ) ρ := abs_lt.1 hu
  have hu' : u₀ + (u - u₀) = u := by ring
  obtain ⟨c, hc, hcd⟩ := hder _ hx
  refine ⟨θ + σ * ψ (u - u₀), c⁻¹, inv_pos.2 hc, ?_, ?_⟩
  · have h := hψ _ (Ioo_subset_Icc_self hx)
    simp only [hu'] at h
    exact h
  · have h1 : σ * c⁻¹ * (σ * c) = 1 := by
      rcases hσ with rfl | rfl <;> field_simp
    rw [hcd, hγ', smul_smul, h1, one_smul, hu']

end Transport

end Link

end Knot
