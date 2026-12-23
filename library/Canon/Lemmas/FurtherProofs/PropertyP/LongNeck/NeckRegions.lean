/-
Thin regions on a product end with loops for all solutions of bounded energy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ProductNear
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ThinRegions
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Loops

/-!
# Thin regions with loops on product ends

On a long part of a product end a solution of bounded energy has little energy near one of finitely
many times, so it is close to a flat connection there.  So finitely many loops in a strip of tori
are enough for all these solutions, and they lie in thin regions.

## Main definition

* `FurtherProofs.PropertyP.solutionsAt`: solutions of bounded energy at given times.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isRegionSystem`: thin regions with loops.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The connections which solve the equation at the times in `J` and have energy at most `E₀`
there. -/
def solutionsAt (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q) (τ : M → ℝ)
    (J : Set ℝ) (E₀ : ℝ) : Set (Fin 4 → M → ℍ[ℝ]) :=
  {A | IsConnection I q A ∧ IntegrableOn (energyDensity he A) (τ ⁻¹' J) (frameVolume e) ∧
    ∫ x in τ ⁻¹' J, energyDensity he A x ∂frameVolume e ≤ E₀ ∧
    ∀ x, τ x ∈ J → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0}

variable [BoundarylessManifold I M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Thin regions with loops.**  In a connected open set which contains a strip of tori the regions
contain enough loops for all connections of bounded energy which solve the equation between two
times. -/
theorem IsProductEnd.exists_isRegionSystem [Finite G] (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hτ : Continuous τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    {P : Perturbation (I := I) e q} {S : SliceTerm hf q} {ρ : ℝ → ℝ} (hP : P.IsEndTerm S τ R j ρ)
    (hρ : ∀ t, 1 ≤ t → ρ t = 1) {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} (hx : S.IsQuietSystem x)
    {W : Set M} (hW : IsOpen W) (hWc : IsConnected W) (hWG : ∀ (g : G), ∀ x ∈ W, g • x ∈ W)
    {Φ : TorusStrip e G} (hab : q Φ.first * q Φ.second = -(q Φ.second * q Φ.first))
    (hΦ : ∀ p : Fin 4 → ℝ, 0 < p 0 → τ (Φ.coord p) = p 0 ∧ Φ.coord p ∈ W) {ι : Type*} [Finite ι]
    {L D : ι → Set M} (hL : ∀ i, IsCompact (L i)) (hLD : ∀ i, L i ⊆ D i) (hD : ∀ i, IsOpen (D i))
    (hDW : ∀ i, D i ⊆ W) (hDG : ∀ i (g : G), ∀ x ∈ D i, g • x ∈ D i) (T E₀ : ℝ) :
    ∃ (O : ι → Set M) (T' : ℝ), IsRegionSystem G W L D O ∧ ∀ i, (∀ x ∈ O i, τ x < T') ∧
      HasLoops e q (solutionsAt he P τ (Icc T T') E₀) (O i) := by
  obtain ⟨x₀, -⟩ := hWc.nonempty
  have hE : finrank ℝ E = 4 :=
    (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (Fintype.card_fin 4)
  obtain ⟨η, hη, h1⟩ := Φ.exists_hasLoops he ht hab
  obtain ⟨ε, hε, δ, hδ, K, h2⟩ := h.exists_near_Icc he ht' ht hP hρ hτ.measurable hx
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 ≤ r ∧ K * Real.exp (-δ * r) ≤ η := by
    have h3 : Tendsto (fun r => K * Real.exp (-δ * r)) atTop (𝓝 (K * 0)) := (Real.tendsto_exp_atBot
      |>.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul K
    rw [mul_zero] at h3
    exact ((eventually_ge_atTop 1).and (h3.eventually_le_const hη)).exists
  obtain ⟨m, hm⟩ := exists_nat_gt (E₀ / ε)
  obtain ⟨t, htT, hsep⟩ := exists_pairwise_lt_abs_sub (ι × Fin m) (max T 0 + r + 1) (2 * r)
  obtain ⟨T₂, hT₂⟩ := (finite_range t).bddAbove
  have h5 : ∀ a, 1 ≤ t a - r ∧ T ≤ t a - r ∧ 2 ≤ t a := fun a => by
    have h3 := le_max_right T 0
    have h4 := le_max_left T 0
    have h6 := htT a
    exact ⟨by linarith, by linarith, by linarith⟩
  set p : ι → Fin m × Fin 3 → ℝ → Fin 4 → ℝ := fun i a s =>
    ![t (i, a.1), 0, 0, 0] + s • TorusStrip.direction a.2 with hp
  have hp0 : ∀ i a s, p i a s 0 = t (i, a.1) := fun i a s =>
    (congrArg (t (i, a.1) + s * ·) (TorusStrip.direction_apply_zero a.2)).trans (by simp)
  have hp1 : ∀ i a s, 0 < p i a s 0 := fun i a s => by
    rw [hp0]
    linarith [(h5 (i, a.1)).2.2]
  obtain ⟨O, hO, hcO⟩ := exists_isRegionSystem_of_curves (I := I) (by omega) ht.contMDiff_smul hW
    hWc hWG hL hLD hD hDW hDG hτG (c := fun i a s => Φ.coord (p i a s))
    (fun i a => Φ.contMDiffOn_coord.comp_contMDiff
      (by fun_prop : ContDiff ℝ ∞ (p i a)).contMDiff (hp1 i a))
    (fun i a s => (hΦ _ (hp1 i a s)).2)
    (fun i a s => exists_eq_smul_fract (c := fun s => Φ.coord (p i a s)) (fun s => by
      rw [← Φ.coord_add_direction (hp1 i a s) a.2]
      simp only [hp, add_smul, one_smul, add_assoc]) s)
    fun i j hij a b s s' h' => by
      have h3 := hsep (i := (i, a.1)) (j := (j, b.1)) fun h => hij (congrArg Prod.fst h)
      rw [(hΦ _ (hp1 i a s)).1, (hΦ _ (hp1 j b s')).1, hp0, hp0] at h'
      rw [h', sub_self, abs_zero] at h3
      linarith
  obtain ⟨T₁, hT₁⟩ := ((isCompact_iUnion hO.isCompact_closure).image hτ).bddAbove
  refine ⟨O, max (T₁ + 1) (T₂ + r), hO, fun i => ⟨fun x hx => lt_max_of_lt_left
    ((hT₁ ⟨x, mem_iUnion.2 ⟨i, subset_closure hx⟩, rfl⟩).trans_lt (lt_add_one _)),
    h1 (t := fun l => t (i, l)) (fun l => (h5 (i, l)).2.2) (fun l a s => hcO i (l, a) s)
      fun A ⟨hA, hint, hAE, hsol⟩ => ⟨hA, ?_⟩⟩⟩
  obtain ⟨l, hl⟩ := exists_setIntegral_le hint (fun x => energyDensity_nonneg he A x)
    (S := fun l => τ ⁻¹' Icc (t (i, l) - r) (t (i, l) + r))
    (fun l => (isClosed_Icc.preimage hτ).measurableSet)
    (fun l l' hll' => disjoint_left.2 fun x hx hx' =>
      (hsep (i := (i, l)) (j := (i, l')) (by simpa using hll')).not_ge
        (abs_le.2 ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩))
    (hAE.trans_lt ((div_lt_iff₀ (NNReal.coe_pos.2 hε)).1 hm))
  have h6 : τ ⁻¹' Icc (t (i, l) - r) (t (i, l) + r) ⊆ τ ⁻¹' Icc T (max (T₁ + 1) (T₂ + r)) :=
    preimage_mono (Icc_subset_Icc (h5 _).2.1
      (le_max_of_le_right (add_le_add_left (hT₂ (mem_range_self _)) r)))
  rw [Measure.restrict_restrict_of_subset h6] at hl
  obtain ⟨k, v, -, hv⟩ := h2 A (t (i, l) - r) (t (i, l) + r) hA (h5 _).1 (by linarith)
    (fun z hz => hsol z (h6 hz)) (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set h6)
        (ae_of_all _ fun x => energyDensity_nonneg he A x)]
      exact (ENNReal.ofReal_le_ofReal hl).trans_eq ENNReal.ofReal_coe_nnreal)
  obtain ⟨X, -, hX⟩ := h.isProductPart.exists_isConnection he ht ht' hτ isOpen_Ioi isClosed_Ici
    (Ici_subset_Ioi.2 one_pos) (hx.isCritical k).1
  refine ⟨l, fun y z => ?_⟩
  have h7 : τ (Φ.coord ![t (i, l), 0, y, z]) = t (i, l) :=
    (hΦ _ (two_pos.trans_le (h5 (i, l)).2.2)).1
  refine ((hv X _ ?_ ?_).2.2.2).trans ?_
  · rw [h7]
    constructor <;> linarith
  · rw [h7]
    exact hX _ (one_le_two.trans (h5 _).2.2)
  · rw [h7, sub_sub_cancel, add_sub_cancel_left, min_self]
    exact hr

end FurtherProofs.PropertyP
