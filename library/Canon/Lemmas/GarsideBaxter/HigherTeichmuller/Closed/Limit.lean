import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Transversal

/-!
# Positive representations form a closed set

Let `ρ₀` be discrete, faithful and cocompact.  A limit of positive representations along an
ultrafilter has a limit map, since the flags form a compact space; it is equivariant, transversal
along every axis, hence at every pair of endpoints, and so positive.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_tendsto_positiveMap`: the limit map.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_of_mem_closure`
* `GarsideBaxter.HigherTeichmuller.isClosed_setOf_isPositiveRep`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- Members of a positively ordered tuple are distinct. -/
theorem ne_of_isInPositiveOrder {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) {i j : Fin n} (hij : i ≠ j) : x i ≠ x j := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  intro he
  obtain ⟨hi, ei⟩ := hw i
  obtain ⟨hj, ej⟩ := hw j
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ (w i) (w j) hi hj).1 (ei.symm.trans (he.trans ej))
  have hlt := hdet i j h
  rw [← hc] at hlt
  simp only [crossValue, Pi.smul_apply, smul_eq_mul] at hlt
  linarith

/-- **The limit map.**  Positive equivariant maps of converging representations converge along an
ultrafilter to a positive equivariant map of the limit. -/
theorem exists_tendsto_positiveMap (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {ι : Type*} (U : Ultrafilter ι) {ρs : ι → Γ →* RealPGL m} {ρ : Γ →* RealPGL m}
    {Ψ : ι → ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hequiv : ∀ i (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρs i γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ i (M • x) = A • Ψ i x)
    (hpos : ∀ i (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ j, x j ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ i ∘ x))
    (hρ : ∀ γ, Tendsto (fun i => ρs i γ) U (𝓝 (ρ γ))) :
    ∃ ξ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m, (∀ x, Tendsto (fun i => Ψ i x) U (𝓝 (ξ x))) ∧
      (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, ξ (M • x) = A • ξ x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n → (∀ j, x j ∈ geodesicEndpoints ρ₀) →
        IsInPositiveOrder x → IsPositiveTuple (ξ ∘ x) := by
  choose ξ hξ using fun x => (⟨_, isCompact_univ.ultrafilter_le_nhds' (U.map fun i => Ψ i x)
    Filter.univ_mem |>.choose_spec.2⟩ : ∃ F, Tendsto (fun i => Ψ i x) U (𝓝 F))
  -- any two endpoints have transversal flags
  have htr : ∀ x ∈ geodesicEndpoints ρ₀, ∀ y ∈ geodesicEndpoints ρ₀, x ≠ y →
      IsTransverse (ξ x) (ξ y) := by
    intro x hx y hy hxy
    obtain ⟨η, M, P, lam, hM, h, rfl⟩ := exists_isAxisFrame_of_mem hx
    by_cases hyb : y = P • slopePoint 0
    · obtain ⟨γ, N, -, z, hz, hbz, -⟩ := h.exists_linking h₀ hC hcov
      exact hyb ▸ (h.isTransverse_limit h₀ hC hcov hequiv hpos hρ hξ hM hz hbz).1
    rcases isInPositiveOrder_axis_or (Ne.symm hxy) hyb with harc | harc
    · exact (h.isTransverse_limit h₀ hC hcov hequiv hpos hρ hξ hM hy harc).2.1
    · obtain ⟨W, hW, hinf, hzero⟩ := h.inv
      rw [← hinf, ← hzero] at harc
      have := (hW.isTransverse_limit h₀ hC hcov hequiv hpos hρ hξ (η := η⁻¹)
        (by rw [map_inv, ← hM]; rfl) hy harc).2.2
      rw [hzero] at this
      exact this.symm
  refine ⟨ξ, hξ, fun γ M A hM hA x hx => ?_, fun n x hn hx hord => ?_⟩
  · obtain ⟨B, hB, hlim⟩ := exists_lifts_tendsto (A := A) (hA ▸ hρ γ)
    exact tendsto_nhds_unique (hξ (M • x)) ((hlim.smul (hξ x)).congr fun i =>
      (hequiv i γ M _ hM (hB i) x hx).symm)
  · exact isPositiveTuple_of_tendsto U (fun i => hpos i n x hn hx hord) (fun k => hξ (x k))
      fun j k hjk => htr _ (hx j) _ (hx k) (ne_of_isInPositiveOrder hord hjk)

/-- **A limit of positive representations is positive.** -/
theorem isPositiveRep_of_tendsto (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {ι : Type*} (U : Ultrafilter ι) {ρs : ι → Γ →* RealPGL m} {ρ : Γ →* RealPGL m}
    (hs : ∀ i, IsPositiveRep ρ₀ (ρs i)) (hρ : ∀ γ, Tendsto (fun i => ρs i γ) U (𝓝 (ρ γ))) :
    IsPositiveRep ρ₀ ρ := by
  choose Ψ hequiv hpos using fun i => isPositiveRep_iff.1 (hs i)
  obtain ⟨ξ, -, he, hp⟩ := exists_tendsto_positiveMap h₀ hC hcov U hequiv hpos hρ
  exact isPositiveRep_iff.2 ⟨ξ, he, hp⟩

/-- **The closure of the positive representations consists of positive representations.** -/
theorem isPositiveRep_of_mem_closure (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {ρ : Γ →* RealPGL m}
    (hρ : (⇑ρ : Γ → RealPGL m) ∈ closure
      ((DFunLike.coe : (Γ →* RealPGL m) → Γ → RealPGL m) '' {σ | IsPositiveRep ρ₀ σ})) :
    IsPositiveRep ρ₀ ρ := by
  rw [Set.image_eq_range] at hρ
  obtain ⟨u, hu, hle⟩ := mem_closure_iff_ultrafilter.1 hρ
  refine isPositiveRep_of_tendsto h₀ hC hcov
    (u.comap (fun σ τ h => Subtype.ext (DFunLike.coe_injective h)) hu)
    (ρs := fun σ : {σ : Γ →* RealPGL m | IsPositiveRep ρ₀ σ} => σ.1) (fun σ => σ.2) fun γ => ?_
  have : Tendsto (fun f : Γ → RealPGL m => f γ) u (𝓝 (ρ γ)) :=
    ((continuous_apply γ).tendsto _).mono_left hle
  exact this.comp (Filter.tendsto_iff_comap.2 (Ultrafilter.coe_comap _ _ _).le)

/-- **The positive representations are closed** in the space of all homomorphisms. -/
theorem isClosed_setOf_isPositiveRep (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    IsClosed {f : RepSubspace (fun _ : Γ →* RealPGL m => True) |
      ∃ ρ, IsPositiveRep ρ₀ ρ ∧ ⇑ρ = f.1} := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨σ, -, hσ⟩ := f.2
  refine ⟨σ, isPositiveRep_of_mem_closure h₀ hC hcov ?_, hσ⟩
  rw [closure_subtype, ← hσ] at hf
  refine closure_mono ?_ hf
  rintro _ ⟨⟨g, hg⟩, ⟨ρ, hρ, he⟩, rfl⟩
  exact ⟨ρ, hρ, he⟩

end GarsideBaxter.HigherTeichmuller
