/-
The crossing cocycle of a closed curve is dual to the evaluation at its class.
-/
import Canon.Lemmas.Goldman.Loops.TransversePairs
import Canon.Lemmas.Goldman.Product.Cuts
import Canon.Lemmas.Goldman.Product.Square

/-!
# Duality for the crossing cocycle

On a closed oriented surface the cup product of the crossing cocycle of a closed curve in the
class of `γ` with a cocycle `v`, evaluated on the fundamental class, is the pairing of the weight
at `γ` with `v γ`: the pairing cochain of a potential and of a cut function of `v` is concentrated
at the crossings of the curve with the cuts.  This holds on every chain that represents the
orientation along the curve and has its boundary off it.

* `Goldman.finite_multiplePoints`: a curve of a diagram has finitely many multiple points.
* `Goldman.exists_linearCombination_pairingCochain_eq`: the pairing cochain on such a chain.
* `Goldman.cupProduct_crossingCocycle`: the duality for a curve.
* `Goldman.exists_crossingCocycle`: the cocycle of a class, its duality and its values.
-/

open Set Filter Topology MulOpposite AlgebraicTopology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A curve of a diagram has finitely many multiple points. -/
theorem finite_multiplePoints {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (h : IsDiagram (𝓡 2) fun i => circleCurve (c i)) (i : Fin n) :
    {y : S | ∃ t t', t ≠ t' ∧ c i t = y ∧ c i t' = y}.Finite := by
  refine ((h.finite_meetings i i 0 1).image fun p => circleCurve (c i) p.1).subset ?_
  rintro y ⟨t, t', hne, ht, ht'⟩
  have hex : ∀ t : Circle, ∃ a ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * a) = t := fun t =>
    ⟨Int.fract ((t : ℂ).arg / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
      rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        Circle.exp_sub, Circle.exp_arg, mul_comm (2 * π), Circle.exp_intCast_mul,
        Circle.exp_two_pi, one_zpow, div_one]⟩
  obtain ⟨a, ha, hta⟩ := hex t
  obtain ⟨b, hb, htb⟩ := hex t'
  refine ⟨(a, b), ⟨⟨ha, hb⟩, ?_, ?_⟩, ?_⟩
  · show circleCurve (c i) a = circleCurve (c i) b
    rw [circleCurve, circleCurve, hta, htb, ht, ht']
  · rintro ⟨-, k, hk⟩
    replace hk : b = a + k := hk
    refine hne ?_
    rw [← hta, ← htb, hk, mul_add, Circle.exp_add, mul_comm (2 * π) (k : ℝ),
      Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, mul_one]
  · show circleCurve (c i) a = y
    rw [circleCurve, hta, ht]

variable [PathConnectedSpace S] {x : S} {k : Type} [CommRing k] {V : Type*}
  [AddCommGroup V] [Module k V] {ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V}
  {B : LinearMap.BilinForm k V}

/-- **The crossings of a curve with the cuts of a cocycle.**  Let `P` be the potential of a closed
curve in the class of `γ`.  Every cocycle `v` is the change of a function `H` for which the pairing
cochain of `P` and `H` has the value `B (E γ, v γ)` on a chain that represents the orientation along
the curve and has its boundary off it. -/
theorem exists_linearCombination_pairingCochain_eq (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hfin : {y : S | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y}.Finite)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) {E : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) {P : UniversalCover S x → V}
    {w : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hP : IsPotentialOn o UniversalCover.proj β (crossingWeight β E) univ P)
    (hw : ∀ a b, w (a * b) = w a + ρ a (w b))
    (hPw : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    {γ : (FundamentalGroup S x)ᵐᵒᵖ} (hγ : freeClassOf (loopClassOf γ) = curveClass β)
    {v : (FundamentalGroup S x)ᵐᵒᵖ → V} (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (q : ∀ y, Path x y) {z : singularChain S 2}
    (hz : ∀ y ∈ range β, Manifold.IsLocalCycleAt o z y)
    (hzβ : singularChainBoundary S 2 z ∈ singularChainsIn S (range β)ᶜ 1) :
    ∃ H : UniversalCover S x → V, (∀ δ p, H (deckMap (loopClassOf δ) p) = v δ + ρ δ (H p)) ∧
      Finsupp.linearCombination ℤ (pairingCochain ρ B q P H) z = B (E γ) (v γ) := by
  classical
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨H, D, hD, hH, hHD, hT, hcross⟩ := exists_cutFunction ρ β hfin hv
  refine ⟨H, hH, ?_⟩
  -- a base point of the loop of `β` off the cuts
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Circle, β s₀ ∉ D := by
    have hinf : (range fun u : Ico (0 : ℝ) (2 * π) => Circle.exp u).Infinite := by
      have : Infinite (Ico (0 : ℝ) (2 * π)) := (Ico_infinite Real.two_pi_pos).to_subtype
      exact infinite_range_of_injective fun u u' h => Subtype.ext
        (Circle.exp_injOn_Ico (by simp) u.2 u'.2 h)
    obtain ⟨s₀, -, hs₀⟩ := (hinf.sdiff hT).nonempty
    exact ⟨s₀, hs₀⟩
  obtain ⟨e, he⟩ := exists_conj_of_freeClassOf_eq
    (a := Path.Homotopic.Quotient.mk (loopFrom β s₀)) (a' := loopClassOf γ)
    ((freeClassOf_loopFrom β s₀).trans hγ.symm)
  set ℓ : ℝ → UniversalCover S x := prefixLift (loopFrom β s₀) e with hℓ
  set T : ℝ → Circle := fun τ => s₀ * Circle.exp (2 * π * τ) with hTdef
  have hℓc : Continuous ℓ := continuous_prefixLift _ _
  have hℓp : ∀ τ ∈ Icc (0 : ℝ) 1, (ℓ τ).1 = β (T τ) := fun τ hτ =>
    Path.extend_apply (loopFrom β s₀) hτ
  have hTc : Continuous T :=
    continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hTinj : InjOn T (Ico (0 : ℝ) 1) := fun a ha b hb hab => by
    have h := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      (show 2 * π * a ∈ Ico 0 (2 * π) by constructor <;> nlinarith [Real.pi_pos, ha.1, ha.2])
      (show 2 * π * b ∈ Ico 0 (2 * π) by constructor <;> nlinarith [Real.pi_pos, hb.1, hb.2])
      (mul_left_cancel hab)
    exact mul_left_cancel₀ Real.two_pi_pos.ne' h
  -- the crossings
  have hTfin : (Ioo (0 : ℝ) 1 ∩ T ⁻¹' {t | β t ∈ D}).Finite :=
    Set.Finite.of_finite_image (hT.subset (image_subset_iff.2 fun τ hτ => hτ.2))
      (hTinj.mono fun τ hτ => Ioo_subset_Ico_self hτ.1)
  set R := hTfin.toFinset with hR
  have hmemR : ∀ {τ}, τ ∈ R ↔ τ ∈ Ioo (0 : ℝ) 1 ∧ β (T τ) ∈ D := fun {τ} => by simp [hR]
  have hsurj : ∀ t, β t ∈ D → ∃ τ ∈ R, T τ = t := fun t ht => by
    have hTt : T (Int.fract (((t / s₀ : Circle) : ℂ).arg / (2 * π))) = t := by
      simp only [hTdef]
      rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne',
        Circle.exp_sub, Circle.exp_arg, mul_comm (2 * π), Circle.exp_intCast_mul,
        Circle.exp_two_pi, one_zpow, div_one, mul_div_cancel]
    refine ⟨_, hmemR.2 ⟨⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => hs₀ ?_,
      Int.fract_lt_one _⟩, by rw [hTt]; exact ht⟩, hTt⟩
    rw [← h0] at hTt
    simp only [hTdef, mul_zero, Circle.exp_zero, mul_one] at hTt
    rwa [hTt]
  -- the loop of the weight
  have hη : ∀ τ ∈ Icc (0 : ℝ) 1, crossingWeight β E (ℓ τ) (T τ) = E γ := by
    intro τ hτ
    have hloc : IsLocallyConstant fun s : Icc (0 : ℝ) 1 => crossingWeight β E (ℓ s) (T s) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      have hcont : ContinuousAt (fun s' : Icc (0 : ℝ) 1 => (ℓ s', T s')) s :=
        ((hℓc.comp continuous_subtype_val).prodMk (hTc.comp continuous_subtype_val)).continuousAt
      filter_upwards [hcont.eventually ((isWeight_crossingWeight β E).eventually_eq (ℓ s) (T s)
        (hℓp s s.2))] with s' hs'
      exact hs' (hℓp s' s'.2)
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    refine (hloc.apply_eq_of_preconnectedSpace ⟨τ, hτ⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩).trans ?_
    show crossingWeight β E (prefixLift (loopFrom β s₀) e 0) (T 0) = E γ
    rw [prefixLift_zero, show T 0 = s₀ by simp [hTdef], crossingWeight_apply, ← he,
      classElem_loopClassOf]
  -- the jumps of the cut function
  have hjump : ∀ τ, ∃ Δ : V, τ ∈ R →
      ∀ᶠ a in 𝓝[<] τ, ∀ᶠ b in 𝓝[>] τ, H (ℓ b) - H (ℓ a) = Δ := by
    intro τ
    by_cases hτ : τ ∈ R
    swap
    · exact ⟨0, fun h => absurd h hτ⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem (Ioo_mem_nhds (hmemR.1 hτ).1.1 (hmemR.1 hτ).1.2)
        ((R.erase τ).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (fun h => (Finset.mem_erase.1 h).1 rfl)))
    have hgood : ∀ a, |a - τ| < δ → a ≠ τ → a ∈ Ioo (0 : ℝ) 1 ∧ (ℓ a).1 ∉ D := fun a ha hne => by
      obtain ⟨h1, h2⟩ := hball (show a ∈ Metric.ball τ δ by rwa [Metric.mem_ball, Real.dist_eq])
      exact ⟨h1, fun h => h2 (Finset.mem_erase.2
        ⟨hne, hmemR.2 ⟨h1, hℓp a (Ioo_subset_Icc_self h1) ▸ h⟩⟩)⟩
    have hconst : ∀ J : Set ℝ, IsPreconnected J → (∀ a ∈ J, |a - τ| < δ ∧ a ≠ τ) →
        ∀ a ∈ J, ∀ b ∈ J, H (ℓ a) = H (ℓ b) := by
      intro J hJ hsub a ha b hb
      have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
      have hloc : IsLocallyConstant fun s : J => H (ℓ s) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        exact fun s => (hℓc.comp continuous_subtype_val).continuousAt.eventually
          (hHD (ℓ s) (hgood s (hsub s s.2).1 (hsub s s.2).2).2)
      exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨H (ℓ (τ + δ / 2)) - H (ℓ (τ - δ / 2)), fun _ => ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show τ - δ < τ by linarith)] with a ha
    filter_upwards [Ioo_mem_nhdsGT (show τ < τ + δ by linarith)] with b hb
    rw [hconst (Ioo (τ - δ) τ) isPreconnected_Ioo (fun s hs => ⟨by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2], hs.2.ne⟩) a ha (τ - δ / 2)
        ⟨by linarith, by linarith⟩,
      hconst (Ioo τ (τ + δ)) isPreconnected_Ioo (fun s hs => ⟨by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2], hs.1.ne'⟩) b hb (τ + δ / 2)
        ⟨by linarith, by linarith⟩]
  choose Δ hΔ using hjump
  -- localisation
  let loc : ℝ → S := fun τ => β (T τ)
  have hlocinj : ∀ τ ∈ R, ∀ τ' ∈ R, loc τ = loc τ' → τ = τ' := fun τ hτ τ' hτ' h =>
    hTinj (Ioo_subset_Ico_self (hmemR.1 hτ).1) (Ioo_subset_Ico_self (hmemR.1 hτ').1)
      (((hcross _ (hmemR.1 hτ').2).1 _ h))
  rw [linearCombination_eq_sum_local hz hzβ
    (singularCoboundary_pairingCochain q hB hw hv hPw hH)
    (isCompact_range β.contMDiff.continuous).isClosed hD
    (fun τ hτ => pairingCochain_eq_zero_of_fst q (C := range β)
      (fun y hy => hP.eventually_eq y (mem_univ _) hy) τ fun s => by
        obtain ⟨s', hs'⟩ := toMap_δ_mem_range τ 2 (stdSimplexHomeomorphUnitInterval.symm s)
        exact hs' ▸ hτ s')
    (fun τ hτ => pairingCochain_eq_zero_of_snd q (C := D) hHD τ fun s => by
      obtain ⟨s', hs'⟩ := toMap_δ_mem_range τ 0 (stdSimplexHomeomorphUnitInterval.symm s)
      exact hs' ▸ hτ s')
    (R.image loc)
    (fun y hy => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact mem_range_self _)
    (fun y ⟨⟨t, ht⟩, hy⟩ => by
      obtain ⟨τ, hτ, rfl⟩ := hsurj t (ht ▸ hy)
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨τ, hτ, ht⟩))
    (fun y => ∑ τ ∈ R.filter fun τ => loc τ = y, B (E γ) (Δ τ))
    fun y hy W hW => ?_]
  · rw [Finset.sum_fiberwise_of_maps_to (g := loc) (t := R.image loc)
        (fun τ hτ => Finset.mem_image_of_mem loc hτ) fun τ => B (E γ) (Δ τ), ← map_sum,
      ← sub_eq_sum_of_jumps R (f := fun τ => H (ℓ τ)) (J := Δ) (zero_le_one (α := ℝ))
        (fun τ hτ => (hmemR.1 hτ).1) (fun τ hτ hτR => ?_) fun τ hτ => hΔ τ hτ]
    · have hend : ℓ 1 = deckMap (loopClassOf γ) (ℓ 0) := by
        simp only [hℓ]
        rw [prefixLift_one, prefixLift_zero]
        show _ = (⟨β s₀, (loopClassOf γ).trans e⟩ : UniversalCover S x)
        rw [he, Path.Homotopic.Quotient.trans_assoc (e.trans _),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
      have hfix : ρ γ (E γ) = E γ := by rw [← hE, mul_inv_cancel_right]
      rw [hend, hH, map_sub, map_add, add_sub_assoc, add_eq_left, sub_eq_zero]
      conv_lhs => rw [← hfix]
      exact hB γ (E γ) (H (ℓ 0))
    · refine (hℓc.continuousAt.eventually (hHD (ℓ τ) ?_)).filter_mono nhdsWithin_le_nhds
      rw [hℓp τ hτ]
      intro h
      rcases hτ.1.eq_or_lt with h0 | h0
      · subst h0
        exact hs₀ (by simpa [hTdef] using h)
      rcases hτ.2.eq_or_lt with h1 | h1
      · subst h1
        exact hs₀ (by simpa [hTdef, Circle.exp_two_pi] using h)
      exact hτR (hmemR.2 ⟨⟨h0, h1⟩, h⟩)
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hτI, hτD⟩ := hmemR.1 hτ
    have hfilter : R.filter (fun τ' => loc τ' = loc τ) = {τ} := by
      ext τ'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hlocinj τ' h.1 τ hτ h.2, fun h => by rw [h]; exact ⟨hτ, rfl⟩⟩
    rw [hfilter, Finset.sum_singleton]
    obtain ⟨hsimple, ψ, L, hψ, hDψ, hL, hLv⟩ := hcross (T τ) hτD
    have hshift : ContinuousAt (fun u : ℝ => τ + u / (2 * π)) 0 := by fun_prop
    have h0 : τ + 0 / (2 * π) = τ := by simp
    obtain ⟨Q, hQ, hQW, hQe, hQv⟩ := exists_localCycle_pairingCochain_eq q o hB hPw hH hP hHD
      hsimple hψ hDψ hL hLv (g := fun u => ℓ (τ + u / (2 * π))) (hℓc.continuousAt.comp' hshift)
      (by
        filter_upwards [hshift.eventually (Ioo_mem_nhds (h0.symm ▸ hτI.1) (h0.symm ▸ hτI.2))]
          with u hu
        rw [hℓp _ (Ioo_subset_Icc_self hu)]
        show β (s₀ * Circle.exp (2 * π * (τ + u / (2 * π)))) =
          β (s₀ * Circle.exp (2 * π * τ) * Circle.exp u)
        rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add, ← mul_assoc s₀])
      (Δ := Δ τ) (by
        have hl : Tendsto (fun u : ℝ => τ + u / (2 * π)) (𝓝[<] 0) (𝓝[<] τ) :=
          tendsto_nhdsWithin_iff.2 ⟨(h0 ▸ hshift.tendsto).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u (hu : u < 0) => by
              simpa using div_neg_of_neg_of_pos hu Real.two_pi_pos⟩
        have hr : Tendsto (fun u : ℝ => τ + u / (2 * π)) (𝓝[>] 0) (𝓝[>] τ) :=
          tendsto_nhdsWithin_iff.2 ⟨(h0 ▸ hshift.tendsto).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => by
              simpa using div_pos hu Real.two_pi_pos⟩
        filter_upwards [hl.eventually (hΔ τ hτ)] with a ha
        exact hr.eventually ha) hW
    exact ⟨Q, hQ, hQW, hQe, hQv.trans (by rw [h0, hη τ (Ioo_subset_Icc_self hτI)])⟩

/-- **Duality for a curve.**  On a fundamental cycle the cup product of the crossing cocycle of a
closed curve in the class of `γ` with a cocycle `v` is the value of `B` on the weight at `γ` and
`v γ`. -/
theorem cupProduct_crossingCocycle (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hfin : {y : S | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y}.Finite)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) {E : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) {P : UniversalCover S x → V}
    {w : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hP : IsPotentialOn o UniversalCover.proj β (crossingWeight β E) univ P)
    (hw : ∀ a b, w (a * b) = w a + ρ a (w b))
    (hPw : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    {γ : (FundamentalGroup S x)ᵐᵒᵖ} (hγ : freeClassOf (loopClassOf γ) = curveClass β)
    {v : (FundamentalGroup S x)ᵐᵒᵖ → V} (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle o x c) :
    Finsupp.linearCombination ℤ (fun ab => B (w ab.1) (ρ ab.1 (v ab.2))) c = B (E γ) (v γ) := by
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨z, q, hz, hval⟩ := hc.exists_linearCombination_eq o
  obtain ⟨H, hH, hHz⟩ := exists_linearCombination_pairingCochain_eq o hfin hB hE hP hw hPw hγ hv q
    (fun y _ => hz.2.2 y BoundarylessManifold.isInteriorPoint)
    (by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _)
  rw [← hHz, linearCombination_pairingCochain q hB hw hv hPw hH, hz.boundary_eq_zero, map_zero,
    add_zero]
  exact hval (fun a b => B (w a) (ρ a (v b))) (pairing_cup_cocycle hB hw hv)

/-- **The crossing cocycle of a class.**  For an equivariant function `E` and an element `γ`
there is a cocycle whose cup product with every cocycle `v`, evaluated on the fundamental class,
is `B (E γ) (v γ)`, and whose values give the bracket of the classes. -/
theorem exists_crossingCocycle (o : Manifold.Orientation (𝓡 2) S)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) {E : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) (γ : (FundamentalGroup S x)ᵐᵒᵖ) :
    ∃ w : (FundamentalGroup S x)ᵐᵒᵖ → V, (∀ a b, w (a * b) = w a + ρ a (w b)) ∧
      (∀ c, IsFundamentalGroupCycle o x c → ∀ v : (FundamentalGroup S x)ᵐᵒᵖ → V,
        (∀ a b, v (a * b) = v a + ρ a (v b)) →
          Finsupp.linearCombination ℤ (fun ab => B (w ab.1) (ρ ab.1 (v ab.2))) c =
            B (E γ) (v γ)) ∧
      ∀ (γ' : (FundamentalGroup S x)ᵐᵒᵖ) (e : V), ρ γ' e = e →
        ∀ Φ : (FreeLoopClass S →₀ ℤ) →+ k,
          (∀ δ, freeClassOf (loopClassOf δ) = freeClassOf (loopClassOf γ) →
            Φ (Finsupp.single (freeClassOf (loopClassOf (γ' * δ))) 1) = B (E δ) e) →
            Φ (classPairing o (Finsupp.single (freeClassOf (loopClassOf γ')) 1)
              (Finsupp.single (freeClassOf (loopClassOf γ)) 1)) = B (w γ') e := by
  obtain ⟨β, hβc, hd⟩ : ∃ β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯,
      curveClass β = freeClassOf (loopClassOf γ) ∧
        IsDiagram (𝓡 2) (fun _ : Fin 1 => circleCurve β) := by
    obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![freeClassOf (loopClassOf γ)]
    refine ⟨c 0, hcls 0, ?_⟩
    rwa [show (fun _ : Fin 1 => circleCurve (c 0)) = fun i => circleCurve (c i) from
      funext fun i => by rw [Fin.eq_zero i]]
  have hβ : ∀ t, circleVelocity β t ≠ 0 := hd.circleVelocity_ne_zero (c := fun _ => β) 0
  obtain ⟨P, w, hP, hw, hPw⟩ := exists_equivariantPotential ρ o hβ hE
  refine ⟨w, hw, fun c hc v hv => cupProduct_crossingCocycle o
    (finite_multiplePoints (c := fun _ => β) hd 0) hB hE hP hw hPw hβc.symm hv hc,
    fun γ' e he Φ hΦ => ?_⟩
  obtain ⟨α, hαc, -, hα⟩ := exists_transverse_rep o ![β] (freeClassOf (loopClassOf γ'))
  rw [← apply_classBracket_eq ρ hβ hP hPw hB he Φ fun δ hδ => hΦ δ (hδ.trans hβc), ← hαc, ← hβc]
  exact congrArg Φ ((loopBracket_eq_classPairing o hβ (hα 0)).symm.trans
    (classBracket_mk_eq_loopBracket o hβ (hα 0)).symm)

end Goldman

end
