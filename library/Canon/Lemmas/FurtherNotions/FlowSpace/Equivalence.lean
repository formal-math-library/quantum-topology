/-
Anosov representations over a flow space and singular value gaps.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.FlagGaps
import Canon.Lemmas.FurtherNotions.FlowSpace.FlagMembers
import Canon.Lemmas.FurtherNotions.FlowSpace.FlowFlags
import Canon.Lemmas.FurtherNotions.FlowSpace.OrbitGaps
import Canon.Lemmas.FurtherNotions.FlowSpace.Orbits

/-!
# Contraction over a flow space and singular value gaps

A homomorphism of a word-hyperbolic group to `PGL_m(ℝ)` is Anosov over a flow space of the group
exactly when its singular value gaps grow at least linearly in the word length.

## Main results

* `FurtherNotions.FlowSpace.isBorelAnosov_of_contraction`: from the contraction of the lines, in either
  order, to the gaps.
* `FurtherNotions.FlowSpace.isBorelAnosov_iff`
-/

open Matrix FockGoncharov FurtherNotions.Anosov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G} {Φ : FurtherNotions.FlowSpace S} {m : ℕ}
  {ρ : G →* RealPGL m} {ξ : GromovBoundary S → RealFlag m}

theorem ends_flow (t : ℝ) (u : Φ.Point) : Φ.ends (Φ.flow t u) = Φ.ends u :=
  ((Φ.ends_eq_ends_iff u (Φ.flow t u)).2 ⟨t, rfl⟩).symm

theorem mem_line_iff (hξ : ∀ x y, x ≠ y → HasRelativePosition (ξ x) (ξ y) Fin.revPerm) {u : Φ.Point}
    {i : Fin m} {v : Fin m → ℝ} :
    v ∈ Φ.line ξ u i ↔ pairLine (ξ (Φ.ends u).1.1) (ξ (Φ.ends u).1.2) i *ᵥ v = v :=
  (pairLine_mulVec_eq_self_iff (hasRelativePosition_revPerm_iff.1 (hξ _ _ (Φ.ends u).2))).symm

/-- **From contracted lines to gaps.**  The order of the lines does not matter. -/
theorem isBorelAnosov_of_contraction (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (hξ : Continuous ξ)
    (hξρ : ∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ x, ξ (g • x) = A • ξ x)
    (hξt : ∀ x y, x ≠ y → HasRelativePosition (ξ x) (ξ y) Fin.revPerm)
    {N : Φ.Point → Seminorm ℝ (Fin m → ℝ)} (hN : Φ.IsEquivariantMetric ρ N) {c C : ℝ} (hc : 0 < c)
    (h : (∀ u t, 0 ≤ t → ∀ i, i + 1 < m → ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
        N (Φ.flow t u) v * N u w ≤ C * Real.exp (-c * t) * (N u v * N (Φ.flow t u) w)) ∨
      ∀ u t, 0 ≤ t → ∀ i, i + 1 < m → ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
        N (Φ.flow t u) w * N u v ≤ C * Real.exp (-c * t) * (N u w * N (Φ.flow t u) v)) :
    FockGoncharov.IsBorelAnosov S ρ := by
  rcases finite_or_infinite G with hG' | hG'
  · exact isBorelAnosov_of_finite hgen
  obtain ⟨D, hflow, hhol⟩ := exists_cocompactFlow Φ
  obtain ⟨⟨a, ha, hspeed⟩, hmeet⟩ := exists_orbits hG hS hgen hflow hhol
  obtain ⟨E, hE, hmeet⟩ := hmeet hG'
  have hends : Continuous fun u => (Φ.ends u).1 :=
    continuous_subtype_val.comp Φ.isQuotientMap_ends.continuous
  have hρ (g) (A : GL (Fin m) ℝ) (hA : (A : RealPGL m) = ρ g) (u : Φ.Point) :
      ξ (Φ.ends (D.hol g u)).1.1 = A • ξ (Φ.ends u).1.1 ∧
        ξ (Φ.ends (D.hol g u)).1.2 = A • ξ (Φ.ends u).1.2 := by
    rw [hhol, Φ.ends_smul, ← hξρ g A hA, ← hξρ g A hA]
    exact ⟨rfl, rfl⟩
  obtain ⟨C', hC'⟩ := exists_ratio_le_of_flags D (ξ := fun u => ξ (Φ.ends u).1.1)
    (η := fun u => ξ (Φ.ends u).1.2) (N := fun u => N u) (hξ.comp (continuous_fst.comp hends))
    (hξ.comp (continuous_snd.comp hends))
    (fun u => hasRelativePosition_revPerm_iff.1 (hξt _ _ (Φ.ends u).2))
    (fun t u => by rw [hflow, ends_flow]) (fun t u => by rw [hflow, ends_flow])
    (fun g A hA u => (hρ g A hA u).1) (fun g A hA u => (hρ g A hA u).2) hN.2.1
    (fun u v hv => (apply_nonneg (N u) v).lt_of_ne fun h0 => hv (hN.1 u v h0.symm))
    (fun u r v => map_smul_eq_mul (N u) r v) (fun g A hA hA' u v => by rw [hhol, hN.2.2 g A hA hA'])
    hc.le (by
      rw [hflow]
      refine h.imp (fun h u t ht i j hij v w hv hw => ?_) fun h u t ht i j hij v w hv hw => ?_
      all_goals
        rw [← mem_line_iff hξt] at hv hw
        rw [← hij] at hw
        exact h u t ht i (hij ▸ j.2) v hv w hw)
  exact isBorelAnosov_of_ratio_le hS hgen ha (fun x hx t γ ht hγ => (hspeed x hx t γ ht hγ).1) hE
    hmeet hc hC'

/-- The norm of a positive semidefinite form. -/
noncomputable def formSeminorm (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosSemidef) :
    Seminorm ℝ (Fin m → ℝ) :=
  Seminorm.of (fun v => √(v ⬝ᵥ M *ᵥ v))
    (fun v w => by
      have h (u : Fin m → ℝ) :
          @norm _ (M.toSeminormedAddCommGroup hM).toNorm u = √(u ⬝ᵥ M *ᵥ u) := by
        rw [dotProduct_comm]
        rfl
      rw [← h, ← h, ← h]
      exact @norm_add_le _ (M.toSeminormedAddCommGroup hM).toSeminormedAddGroup v w)
    fun r v => by
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]

/-- **From gaps to contracted lines.** -/
theorem isBorelAnosov_of_gaps (hG : Group.IsWordHyperbolic G)
    (h : FockGoncharov.IsBorelAnosov S ρ) : Φ.IsBorelAnosov ρ := by
  obtain ⟨D, hflow, hhol⟩ := exists_cocompactFlow Φ
  obtain ⟨⟨a, ha, hspeed⟩, -⟩ := exists_orbits hG h.1 h.2.1 hflow hhol
  obtain ⟨h1, Q, c, C, hc, hQc, hQp, hQ, hC⟩ := exists_contraction_pairLine (F := D) hG h
    (L := a + 1) (M := a) (by positivity) (fun u hu t ht g hg => by
      have h1 := (hspeed u hu t g ht hg).2
      have h2 : (0 : ℝ) ≤ wordLength S g := Nat.cast_nonneg _
      linarith) (e := fun u => (Φ.ends u).1)
    (fun u r hr => (exists_dist_ray_le hG h.1 h.2.1 hflow hhol u r).1 hr)
    (fun u r hr => (exists_dist_ray_le hG h.1 h.2.1 hflow hhol u r).2 hr)
  have hξ : ∀ x y, x ≠ y → HasRelativePosition (boundaryFlag S ρ x) (boundaryFlag S ρ y)
      Fin.revPerm := fun x y hxy => by
    obtain ⟨u, hu⟩ := Φ.isQuotientMap_ends.surjective ⟨(x, y), hxy⟩
    have := h1 u
    rw [hu] at this
    exact hasRelativePosition_revPerm_iff.2 this
  refine ⟨boundaryFlag S ρ, continuous_boundaryFlag hG h,
    fun g A hA x => boundaryFlag_smul hG h hA x, hξ,
    fun u => formSeminorm (Q u) (hQp u).posSemidef,
    ⟨fun u v hv => ?_, ?_, fun g A hA hA' u v => ?_⟩, c / 2, √C, by positivity,
    fun u t ht i hi v hv w hw => ?_⟩
  · by_contra hv0
    have h2 := (hQp u).dotProduct_mulVec_pos hv0
    rw [star_trivial] at h2
    exact (Real.sqrt_pos.2 h2).ne' hv
  · exact (continuous_snd.dotProduct ((hQc.comp continuous_fst).matrix_mulVec continuous_snd)).sqrt
  · show √_ = √_
    rw [← hQ g A hA hA' u, hhol, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v,
      vecMul_transpose]
  · have hq (u v) : 0 ≤ v ⬝ᵥ Q u *ᵥ v := by
      simpa using (hQp u).posSemidef.dotProduct_mulVec_nonneg v
    have h2 := Real.sqrt_le_sqrt (hC u t ht ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp) v w
      ((mem_line_iff hξ).1 hv) ((mem_line_iff hξ).1 hw))
    rw [hflow, Real.sqrt_mul (hq _ _), mul_comm C, mul_assoc, Real.sqrt_mul (Real.exp_pos _).le,
      mul_comm C, Real.sqrt_mul (mul_nonneg (hq _ _) (hq _ _)), Real.sqrt_mul (hq _ _),
      ← Real.exp_half, show -c * t / 2 = -(c / 2) * t by ring] at h2
    refine h2.trans_eq ?_
    show _ = √C * Real.exp (-(c / 2) * t) * (√_ * √_)
    ring

/-- **Anosov representations through singular value gaps.** -/
theorem isBorelAnosov_iff (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) : Φ.IsBorelAnosov ρ ↔ FockGoncharov.IsBorelAnosov S ρ :=
  ⟨fun ⟨_, hξ, hξρ, hξt, _, hN, _, _, hc, h⟩ =>
    isBorelAnosov_of_contraction hG hS hgen hξ hξρ hξt hN hc (Or.inl h), isBorelAnosov_of_gaps hG⟩

end FurtherNotions.FlowSpace
