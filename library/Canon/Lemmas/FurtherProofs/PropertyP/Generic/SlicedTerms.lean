/-
Perturbations along the slices of necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Continuation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Sums of perturbations along slices

Perturbations which vanish off the necks, and whose values on the necks only depend on the
connection on the slices, satisfy the hypotheses of unique continuation, and so do their sums.

## Main results

* `FurtherProofs.PropertyP.IsNeckSystem.inter`: smaller open sets.
* `FurtherProofs.PropertyP.Perturbation.isSliced_of_majorant`: a criterion.
* `FurtherProofs.PropertyP.Perturbation.IsSliced.addTerms`: sums.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {Ω Ω' : Set M} {t : κ → M → ℝ} {N : κ → Set M} {T : κ → Set ℝ}
  {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] in
/-- **The intersection of two open sets** with the same necks. -/
theorem IsNeckSystem.inter (h : IsNeckSystem G he Ω t N T) (h' : IsNeckSystem G he Ω' t N T) :
    IsNeckSystem G he (Ω ∩ Ω') t N T where
  isOpen := h.isOpen.inter h'.isOpen
  isNeck := h.isNeck
  mem_or_exists_mem x := (h.mem_or_exists_mem x).elim (fun hx =>
    (h'.mem_or_exists_mem x).imp_left fun hx' => ⟨hx, hx'⟩) .inr
  eq_of_mem := h.eq_of_mem
  smul_mem g x hx := ⟨h.smul_mem g x hx.1, h'.smul_mem g x hx.2⟩
  smul_mem_neck := h.smul_mem_neck
  exists_inter_eq k := by
    obtain ⟨O, hO, h1⟩ := h.exists_inter_eq k
    obtain ⟨O', hO', h2⟩ := h'.exists_inter_eq k
    exact ⟨O ∩ O', hO.inter hO', Subset.antisymm
      (fun x hx => ⟨hx.1, (h1.subset ⟨hx.1, hx.2.1⟩).2, (h2.subset ⟨hx.1, hx.2.2⟩).2⟩)
      fun x hx => ⟨hx.1, (h1.superset ⟨hx.1, hx.2.1⟩).2, (h2.superset ⟨hx.1, hx.2.2⟩).2⟩⟩
  isPreconnected := h.isPreconnected

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

namespace Perturbation

variable {P Q : Perturbation (I := I) e q}

theorem IsSliced.mono (hP : P.IsSliced Ω t N) (h : Ω' ⊆ Ω) : P.IsSliced Ω' t N where
  deriv_eq_zero hA ha h0 := hP.deriv_eq_zero hA ha fun i x hx => h0 i x fun hx' => hx (h hx')
  deriv_smul := hP.deriv_smul

/-- Further necks do not matter. -/
theorem IsSliced.sumElim (hP : P.IsSliced Ω t N) {ν : Type*} (t' : ν → M → ℝ) (N' : ν → Set M) :
    P.IsSliced Ω (Sum.elim t t') (Sum.elim N N') where
  deriv_eq_zero := hP.deriv_eq_zero
  deriv_smul hA ha hφ :=
    hP.deriv_smul hA ha ⟨hφ.contMDiff, hφ.smul, fun k => hφ.eq_of_mem (.inl k)⟩

theorem IsSliced.add (hP : P.IsSliced Ω t N) (hQ : Q.IsSliced Ω t N) : (P + Q).IsSliced Ω t N where
  deriv_eq_zero hA ha h0 := by
    rw [add_deriv, hP.deriv_eq_zero hA ha h0, hQ.deriv_eq_zero hA ha h0, add_zero]
  deriv_smul hA ha hφ := by
    rw [add_deriv, add_deriv, hP.deriv_smul hA ha hφ, hQ.deriv_smul hA ha hφ]
    exact funext₂ fun i x => (smul_add _ _ _).symm

theorem IsSliced.smul (hP : P.IsSliced Ω t N) (c : ℝ) : (c • P).IsSliced Ω t N where
  deriv_eq_zero hA ha h0 := by rw [smul_deriv, hP.deriv_eq_zero hA ha h0, smul_zero]
  deriv_smul hA ha hφ := by
    rw [smul_deriv, smul_deriv, hP.deriv_smul hA ha hφ]
    exact funext₂ fun i x => smul_comm c _ (P.deriv _ _ i x)

/-- **Perturbations with further terms** along the slices. -/
theorem IsSliced.addTerms {ν : Type*} [Fintype ν] {R : ν → Perturbation (I := I) e q}
    (hP : P.IsSliced Ω t N) (hR : ∀ m, (R m).IsSliced Ω t N) (w : ν → ℝ) :
    (P.addTerms R w).IsSliced Ω t N :=
  addTerms_induction (p := fun P' => P'.IsSliced Ω t N) hP fun m c _ h => ((hR m).smul c).add h

theorem IsQuietOn.mono (hP : P.IsQuietOn Ω) (h : Ω' ⊆ Ω) : P.IsQuietOn Ω' := fun _ _ hA ha h0 =>
  hP hA ha fun i x hx => h0 i x fun hx' => hx (h hx')

/-- **Perturbations with further terms** which do not see an open set. -/
theorem IsQuietOn.addTerms {ν : Type*} [Fintype ν] {R : ν → Perturbation (I := I) e q}
    (hP : P.IsQuietOn Ω) (hR : ∀ m, (R m).IsQuietOn Ω) (w : ν → ℝ) :
    (P.addTerms R w).IsQuietOn Ω :=
  addTerms_induction (p := fun P' => P'.IsQuietOn Ω) hP fun m c _ h A a hA ha h0 => by
    rw [add_deriv, smul_deriv, hR m hA ha h0, h hA ha h0, smul_zero, add_zero]

/-- Where the averages of a form vanish, the derivative in its direction vanishes. -/
theorem deriv_eq_zero_of_majorant {A a : Fin 4 → M → ℍ[ℝ]} {x : M} (hA : IsConnection I q A)
    (ha : IsConnection I q a) (hx : P.majorant.toFun (formSize a) x = 0) (i : Fin 3) :
    P.deriv A a i x = 0 := by
  have h := P.formSize_deriv_le x hA ha
  rw [hx, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h
  simpa using h i (Finset.mem_univ i)

/-- **A criterion**: the averages vanish on the open set and only depend on the values on the slices
of the necks. -/
theorem isSliced_of_majorant (hS : IsNeckSystem G he Ω t N T)
    (h0 : ∀ f, ∀ x ∈ Ω, P.majorant.toFun f x = 0)
    (h1 : ∀ k (f h : M → ℝ≥0∞), ∀ x ∈ N k, (∀ y ∈ N k, t k y = t k x → f y = h y) →
      P.majorant.toFun f x = P.majorant.toFun h x) : P.IsSliced Ω t N := by
  have h3 : ∀ {a : Fin 4 → M → ℍ[ℝ]} {k : κ} {x : M}, x ∈ N k →
      (∀ y ∈ N k, t k y = t k x → ∀ i, a i y = 0) → P.majorant.toFun (formSize a) x = 0 :=
    fun {a k x} hx ha => by
      rw [h1 k _ 0 x hx fun y hy hyx => by simp [formSize, ha y hy hyx], P.majorant.toFun_zero,
        Pi.zero_apply]
  refine ⟨fun {A a} hA ha ha0 => funext₂ fun i x => deriv_eq_zero_of_majorant hA ha ?_ i,
    fun {A a φ} hA ha hφ => funext₂ fun i x => ?_⟩
  · by_cases hx : x ∈ Ω
    · exact h0 _ x hx
    · obtain ⟨k, hk⟩ := (hS.mem_or_exists_mem x).resolve_left hx
      obtain ⟨O, -, hO⟩ := hS.exists_inter_eq k
      refine h3 hk fun y hy hyx j => ha0 j y fun hyΩ => hx ?_
      have h4 : t k y ∈ O := (hO.subset ⟨hy, hyΩ⟩).2
      rw [hyx] at h4
      exact (hO.superset ⟨hk, h4⟩).2
  · by_cases hx : x ∈ Ω
    · rw [deriv_eq_zero_of_majorant hA (ha.fun_smul hφ.contMDiff hφ.smul) (h0 _ x hx),
        deriv_eq_zero_of_majorant hA ha (h0 _ x hx), smul_zero]
    · obtain ⟨k, hk⟩ := (hS.mem_or_exists_mem x).resolve_left hx
      have hb := ha.fun_smul hφ.contMDiff hφ.smul
      have hc : IsConnection I q (-φ x • a) :=
        ha.fun_smul (φ := fun _ => -φ x) contMDiff_const fun _ _ => rfl
      have h4 : P.deriv A ((fun i x => φ x • a i x) + -φ x • a) i x = 0 := by
        refine deriv_eq_zero_of_majorant hA (hb.add hc) (h3 hk fun y hy hyx j => ?_) i
        have h5 := hφ.eq_of_mem k y x hy hk hyx
        simp [h5]
      rw [P.deriv_add hA hb hc, P.deriv_smul _ hA ha] at h4
      have h5 : P.deriv A (fun i x => φ x • a i x) i x + -φ x • P.deriv A a i x = 0 := h4
      rwa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h5

end Perturbation

end FurtherProofs.PropertyP
