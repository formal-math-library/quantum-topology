/-
Positive representations do not depend on the hyperbolic structure.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.EndMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Equivariant
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Unlinked
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# Positive representations of a surface

A representation of the group of a compact surface, with or without boundary, is positive for one
hyperbolic structure of the surface exactly when it is for every other.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsDeckRep.mem_iff`: the cusps and the endpoints of the closed
  geodesics are the attracting points of the deck transformations.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_iff_of_isHyperbolicHolonomy`
-/

open Set Topology Teichmuller Matrix FockGoncharov Projectivization FurtherNotions
open scoped UpperHalfPlane MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ ρ₀ ρ₁ : Γ →* PSL(2, ℝ)} {γ δ : Γ} {v w : Fin 2 → ℝ}
  {x y : ℙ ℝ (Fin 2 → ℝ)}

/-- Points of the projective line agree when their vectors span no area. -/
theorem crossValue_rep_eq_zero_iff : crossValue x.rep y.rep = 0 ↔ x = y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_crossValue_eq_zero x.rep_nonzero h
    rw [← mk_rep x, ← mk_rep y]
    exact (mk_eq_of_eq_smul _ _ c hc).symm
  · rintro rfl
    rw [crossValue]
    ring

/-- The attracting point in the projective line. -/
theorem isEnd_rep_iff (hv : v ≠ 0) : IsEnd ρ γ (mk ℝ v hv).rep ↔ IsEnd ρ γ v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  rw [← ha, Units.smul_def]
  refine ⟨fun h => ?_, fun h => h.smul a.ne_zero⟩
  simpa [smul_smul] using h.smul (inv_ne_zero a.ne_zero)

/-- A conjugate attracts to the translate, on the projective line. -/
theorem IsEnd.smul_rep (h : IsEnd ρ γ x.rep) {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ δ) :
    IsEnd ρ (δ * γ * δ⁻¹) (N • x).rep := by
  have h1 := h.conj hN
  rw [← isEnd_rep_iff h1.1] at h1
  rwa [← mk_rep x, smul_mk_eq]

namespace IsDeckRep

variable {X : Type*} [TopologicalSpace X] {Δ Δ₀ Δ₁ : Subgroup SL(2, ℝ)} {p p₀ p₁ : ℍ → X}
  {f : ℍ ≃ₜ ℍ}

/-- **The points at infinity.**  The cusps and the endpoints of the lifts of the closed geodesics
are the attracting points of the deck transformations other than `1`. -/
theorem mem_iff (h : IsDeckRep ρ Δ p) :
    x ∈ fareySet ρ ∪ geodesicEndpoints ρ ↔ ∃ γ, IsEnd ρ γ x.rep := by
  have hscalar : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) = 1 ↔
      (M : Matrix (Fin 2) (Fin 2) ℝ) ∈ range (scalar (Fin 2)) := fun M => by
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    refine exists_congr fun c => and_iff_right_of_imp fun hc => ?_
    simpa [← hc] using M.det_coe
  constructor
  · rintro (⟨γ, M, hM, ⟨hs, hd⟩, hx⟩ | ⟨γ, hγ, M, lam, v, hv, hM, hlam, hMv, rfl⟩)
    · have hv := x.rep_nonzero
      rw [← mk_rep x, smul_mk_eq, mk_eq_mk_iff'] at hx
      obtain ⟨t, ht⟩ := hx
      have h1 := eigenvalue_sq_add_one hv ht.symm
      rw [discr_fin_two, Matrix.SpecialLinearGroup.det_coe] at hd
      have h2 : (t ^ 2 - 1) ^ 2 = 0 := by
        linear_combination (t ^ 2 + 1 + (M : Matrix (Fin 2) (Fin 2) ℝ).trace * t) * h1 + t ^ 2 * hd
      exact ⟨γ, hv, fun h0 => hs ((hscalar M).1 (hM.trans h0)), M, t, hM,
        (one_le_sq_iff_one_le_abs t).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).ge,
        ht.symm⟩
    · exact ⟨γ, (isEnd_rep_iff hv).2 ⟨hv, fun h1 => hγ (h.injective (h1.trans (map_one ρ).symm)),
        M, lam, hM, hlam.le, hMv⟩⟩
  · rintro ⟨γ, hv, h1, M, lam, hM, hlam, hMv⟩
    rcases hlam.eq_or_lt with hlam | hlam
    · have h2 := eigenvalue_sq_add_one hv hMv
      have h3 : lam ^ 2 = 1 := by rw [← sq_abs, ← hlam, one_pow]
      refine .inl ⟨γ, M, hM, ⟨fun hs => h1 (hM.symm.trans ((hscalar M).2 hs)), ?_⟩, ?_⟩
      · rw [discr_fin_two, Matrix.SpecialLinearGroup.det_coe]
        linear_combination (-lam ^ 2 - 1 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace * lam) * h2 +
          (lam ^ 2 + 3 - (M : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) * h3
      · rw [← mk_rep x, smul_mk_eq]
        exact mk_eq_of_eq_smul _ _ lam hMv
    · exact .inr ⟨γ, fun h0 => h1 (by rw [h0, map_one]), M, lam, _, hv, hM, hlam, hMv, mk_rep x⟩

/-- The attracting point on the projective line is unique. -/
theorem eq_of_isEnd_rep (h : IsDeckRep ρ Δ p) (hx : IsEnd ρ γ x.rep) (hy : IsEnd ρ γ y.rep) :
    x = y :=
  crossValue_rep_eq_zero_iff.1 (h.crossValue_eq_zero hx hy)

/-- **The map of the points at infinity.**  For two structures whose universal coverings correspond
by an equivariant homeomorphism, the attracting points correspond, equivariantly and up to
orientation with their cyclic order. -/
theorem exists_endMap (h₀ : IsDeckRep ρ₀ Δ₀ p₀) (h₁ : IsDeckRep ρ₁ Δ₁ p₁)
    (hf : ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
      ∀ z, f (M • z) = N • f z) :
    ∃ k : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ),
      (∀ x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀, k x ∈ fareySet ρ₁ ∪ geodesicEndpoints ρ₁) ∧
      (∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
        ∀ x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀, k (M • x) = N • k x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)),
        (∀ i, x i ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀) → IsInPositiveOrder x →
          IsCyclicallyOrdered (k ∘ x) := by
  have hne : ∀ {ρ : Γ →* PSL(2, ℝ)} {γ v}, IsEnd ρ γ v → γ ≠ 1 := fun h h1 =>
    h.2.1 (by rw [h1, map_one])
  have hk : ∀ x : ℙ ℝ (Fin 2 → ℝ), ∃ y : ℙ ℝ (Fin 2 → ℝ), ∀ γ, IsEnd ρ₀ γ x.rep →
      IsEnd ρ₁ γ y.rep := by
    intro x
    by_cases h : ∃ γ, IsEnd ρ₀ γ x.rep
    · obtain ⟨γ, hγ⟩ := h
      obtain ⟨w, hw⟩ := h₁.exists_isEnd (hne hγ)
      refine ⟨Projectivization.mk ℝ w hw.1, fun δ hδ => (isEnd_rep_iff _).2 ?_⟩
      obtain ⟨w', hw'⟩ := h₁.exists_isEnd (hne hδ)
      obtain ⟨c, rfl⟩ := exists_eq_smul_of_crossValue_eq_zero hw'.1
        (h₀.crossValue_eq_zero_of_isEnd h₁.toIsFreeRep f.continuous f.injective hf hδ hγ hw' hw
          fun h => ⟨h₁.hasSideEnd hw' hw h, h₁.hasSideEnd hw hw' (by
            rw [crossValue_swap]
            exact neg_ne_zero.2 h)⟩)
      exact hw'.smul fun hc => hw.1 (by rw [hc, zero_smul])
    · exact ⟨x, fun γ hγ => (h ⟨γ, hγ⟩).elim⟩
  choose k hk using hk
  refine ⟨k, fun x hx => ?_, fun γ M N hM hN x hx => ?_, fun n x hx hord => ?_⟩
  · obtain ⟨γ, hγ⟩ := h₀.mem_iff.1 hx
    exact h₁.mem_iff.2 ⟨γ, hk x γ hγ⟩
  · obtain ⟨δ, hδ⟩ := h₀.mem_iff.1 hx
    exact h₁.eq_of_isEnd_rep (hk _ _ (hδ.smul_rep hM)) ((hk x δ hδ).smul_rep hN)
  · obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hord
    choose γ hγ using fun i => h₀.mem_iff.1 (hx i)
    have hw' : ∀ i, IsEnd ρ₀ (γ i) (w i) := fun i => by
      obtain ⟨hwi, e⟩ := hw i
      exact (isEnd_rep_iff hwi).1 (e ▸ hγ i)
    have hu : ∀ i, IsEnd ρ₁ (γ i) (k (x i)).rep := fun i => hk _ _ (hγ i)
    have hf' : ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₁ γ → (N : PSL(2, ℝ)) = ρ₀ γ →
        ∀ z, f.symm (M • z) = N • f.symm z := fun γ M N hM hN z => by
      rw [f.symm_apply_eq, hf γ N M hN hM, f.apply_symm_apply]
    refine isInPositiveOrder_or_rev_of_unlinked (fun i => ⟨_, (mk_rep _).symm⟩) hdet
      (fun i j hij h0 => ?_) fun a b c d h => ?_
    · have hj : IsEnd ρ₁ (γ j) (k (x i)).rep := by
        obtain ⟨c, hc⟩ := exists_eq_smul_of_crossValue_eq_zero (hu j).1
          ((crossValue_swap _ _).trans (neg_eq_zero.2 h0))
        exact hc ▸ (hu j).smul fun h => (hu i).1 (hc.trans (by rw [h, zero_smul]))
      have h1 := h₁.crossValue_eq_zero_of_isEnd h₀.toIsFreeRep f.symm.continuous f.symm.injective
        hf' (hu i) hj (hw' i) (hw' j) fun h => ⟨h₀.hasSideEnd (hw' i) (hw' j) h,
          h₀.hasSideEnd (hw' j) (hw' i) (by
            rw [crossValue_swap]
            exact neg_ne_zero.2 h)⟩
      rcases hij.lt_or_gt with hij | hij
      · exact (hdet i j hij).ne h1
      · exact (hdet j i hij).ne (by rw [crossValue_swap, h1, neg_zero])
    · have := h₀.mul_crossValue_nonneg h₁.toIsFreeRep f.continuous f.injective hf
        (γ := ![γ a, γ b, γ c, γ d]) (a := ![w a, w b, w c, w d])
        (b := ![(k (x a)).rep, (k (x b)).rep, (k (x c)).rep, (k (x d)).rep])
        (by simp [Fin.forall_fin_succ, *]) (by simp [Fin.forall_fin_succ, *]) h
      exact this

end IsDeckRep

variable {S : Type*} [TopologicalSpace S] {x₀ : S} {m : ℕ}

/-- **Positivity does not depend on the hyperbolic structure.**  A representation of the group of a
compact surface is positive exactly when it has an equivariant positive map for a given hyperbolic
structure. -/
theorem isPositiveRep_iff_of_isHyperbolicHolonomy [CompactSpace S]
    (hS : TopManifold.IsTopologicalManifold 2 S) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)}
    (h₀ : IsHyperbolicHolonomy ρ₀) {ρ : FundamentalGroup S x₀ →* RealPGL m} :
    FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m,
      (∀ (γ : FundamentalGroup S x₀) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = ρ γ → ∀ x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), (∀ i, x i ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀) →
        IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x) := by
  refine ⟨fun ⟨ρ₁, h₁, Ψ, hΨ, hpos⟩ => ?_, fun ⟨Ψ, hΨ⟩ => ⟨ρ₀, h₀, Ψ, hΨ⟩⟩
  obtain ⟨hi₀, p₀, Δ₀, -, -, hp₀, hΔ₀, hr₀, -⟩ := h₀.exists_deck hS
  obtain ⟨hi₁, p₁, Δ₁, -, -, hp₁, hΔ₁, hr₁, -⟩ := h₁.exists_deck hS
  obtain ⟨f, hf⟩ := h₀.exists_equivariant hS h₁
  have d₀ : IsDeckRep ρ₀ Δ₀ p₀ := .of_isUniformization hi₀ hr₀ hΔ₀ hp₀
  have d₁ : IsDeckRep ρ₁ Δ₁ p₁ := .of_isUniformization hi₁ hr₁ hΔ₁ hp₁
  obtain ⟨k, hk, hkM, hkx⟩ := d₀.exists_endMap d₁ hf
  refine ⟨Ψ ∘ k, fun γ M A hM hA x hx => ?_, fun n x hx hord => ?_⟩
  · obtain ⟨N, -, hN⟩ := d₁.exists_mem γ
    rw [Function.comp_apply, hkM γ M N hM hN x hx]
    exact hΨ γ N A hN hA _ (hk x hx)
  · rcases hkx n x hx hord with h | h
    · exact hpos n _ (fun i => hk _ (hx i)) h
    · simpa [Function.comp_def] using
        IsPositiveTuple.reverse (hpos n _ (fun i => hk _ (hx i.rev)) h)

end GarsideBaxter.HigherTeichmuller
