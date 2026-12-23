/-
Radial and bounded parabolic points are inherited by finitely generated subgroups.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Canon.Lemmas.Kleinian.SubgroupTranslates.Translates

/-!
# Radial and bounded parabolic points of subgroups

Let `L` be a connected set of accumulation points of the loxodromic fixed points of a finitely
generated subgroup `H` of the discrete group `G`.  As only finitely many translates of `L` are
large, a point of `L` that is radial for `G` is radial for `H`, and one that is bounded parabolic
for `G` in `L` is bounded parabolic for `H`.

## Main results

* `Kleinian.SubgroupTranslates.isRadialPoint_of_isRadialPoint`: radial points.
* `Kleinian.SubgroupTranslates.isBoundedParabolicPoint_of_isBoundedParabolicPoint`: cusps.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Deformation Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.SubgroupTranslates

variable {G H : Subgroup SL(2, ℂ)} [DiscreteTopology G] {Λ L : Set (OnePoint ℂ)}

/-- A bounded subset of a discrete group is finite. -/
theorem finite_of_bounded {S : Set SL(2, ℂ)} (hS : S ⊆ G) {C : ℝ}
    (hC : ∀ s ∈ S, ∀ i j, ‖s i j‖ ≤ C) : S.Finite := by
  by_contra hinf
  set g := Set.Infinite.natEmbedding S hinf
  rcases exists_mem_forall_eq_or_tendsto (Γ := G) (g := fun n => (g n : SL(2, ℂ)))
    (fun n => hS (g n).2) with ⟨γ, -, φ, hφ, hc⟩ | hesc
  · exact (hφ Nat.zero_lt_one).ne
      (g.injective (Subtype.ext ((hc 0).trans (hc 1).symm)))
  · obtain ⟨M, φ, hφ, hlim⟩ := exists_tendsto_subseq_of_bounded (M := fun n => (g n : SL(2, ℂ)))
      fun n => hC _ (g n).2
    obtain ⟨K, hK, hKM⟩ : ∃ K, IsCompact K ∧ ∀ᶠ n in atTop, (g (φ n) : SL(2, ℂ)) ∈ K :=
      ⟨_, hlim.isCompact_insert_range, Eventually.of_forall fun n => Or.inr ⟨n, rfl⟩⟩
    obtain ⟨n, h1, h2⟩ := (((hesc.comp hφ.tendsto_atTop).eventually
      hK.compl_mem_cocompact).and hKM).exists
    exact h1 h2

/-- **Radial points.** -/
theorem isRadialPoint_of_isRadialPoint (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) (hne : Λ ≠ univ)
    (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) (hL : IsPreconnected L) (hL2 : L.Nontrivial)
    (hLacc : ∀ x ∈ L, AccPt x (𝓟 (loxodromicPoints H))) {x : OnePoint ℂ} (hx : x ∈ L)
    (h : IsRadialPoint G x) : IsRadialPoint H x := by
  obtain ⟨γ, a, b, hab, hγ, hxa, hyb⟩ := h
  obtain ⟨y, hy, hyx⟩ := hL2.exists_ne x
  obtain ⟨O₁, O₂, hO₁, hO₂, ha, hb, hO⟩ := t2_separation hab
  obtain ⟨C₁, hC₁, hC₁cl, hC₁O⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds ha)
  obtain ⟨C₂, hC₂, hC₂cl, hC₂O⟩ := exists_mem_nhds_isClosed_subset (hO₂.mem_nhds hb)
  obtain ⟨F, hF, hF'⟩ := exists_finset_connected hcl hinv hnt hne hHG hH hneg hL hLacc hC₁cl hC₂cl
    (hO.mono hC₁O hC₂O)
  obtain ⟨f, -, hfreq⟩ : ∃ f ∈ F, ∃ᶠ n in atTop, f⁻¹ * γ n ∈ H := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((hxa.eventually_mem hC₁).and ((hyb y hyx).eventually_mem hC₂)).and
      ((Finset.eventually_all F).2 hcon)).exists
    obtain ⟨f, hf, hfn⟩ := hF' (γ n) (hγ n) ⟨_, mem_image_of_mem _ hx, h1⟩
      ⟨_, mem_image_of_mem _ hy, h2⟩
    exact h3 f hf hfn
  obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop hfreq
  have hlim : ∀ z c, Tendsto (fun n => moebiusAtInfinity (γ n) z) atTop (𝓝 c) →
      Tendsto (fun n => moebiusAtInfinity (f⁻¹ * γ (φ n)) z) atTop
        (𝓝 (moebiusAtInfinity f⁻¹ c)) := fun z c hz => by
    simp only [moebiusAtInfinity_mul]
    exact ((moebiusHomeomorph f⁻¹).continuous.tendsto c).comp (hz.comp hφ.tendsto_atTop)
  exact ⟨fun n => f⁻¹ * γ (φ n), _, _, (moebiusHomeomorph f⁻¹).injective.ne hab, hmem,
    hlim x a hxa, fun z hz => hlim z b (hyb z hz)⟩

/-- A set of elements fixing a point, closed under commutators, in a group with a parabolic element
fixing it, is finite or has a parabolic element. -/
theorem exists_isParabolic_of_infinite (hHG : H ≤ G) {τ : SL(2, ℂ)} (hτ : τ ∈ G)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {x : OnePoint ℂ}
    (hfix : moebiusAtInfinity τ x = x) (hinf : {h ∈ H | moebiusAtInfinity h x = x}.Infinite) :
    ∃ h ∈ H, (h : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity h x = x := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g OnePoint.infty = x at hg
  subst hg
  by_contra hno
  push Not at hno
  set S := {h ∈ H | moebiusAtInfinity h (moebiusAtInfinity g OnePoint.infty) =
    moebiusAtInfinity g OnePoint.infty}
  set c : SL(2, ℂ) → SL(2, ℂ) := fun h => g⁻¹ * h * g with hc_def
  have hc10 : ∀ h ∈ S, c h 1 0 = 0 := fun h hh => by
    rw [← moebiusAtInfinity_infty_iff, hc_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hh.2,
      moebiusAtInfinity_inv_apply]
  have hnorm : ∀ h ∈ S, ‖c h 0 0‖ = 1 := fun h hh =>
    norm_apply_zero_zero_eq_one hτ (hHG hh.1) hpar hfix hh.2
  have hdiag : ∀ h ∈ S, c h 0 0 * c h 1 1 = 1 := fun h hh =>
    Hyperbolic.diag_mul_eq_one_of_lower_left_eq_zero (c h) (hc10 h hh)
  have hnotpar : ∀ h ∈ S, c h 0 0 = c h 1 1 → c h 0 1 = 0 := fun h hh hd => by
    by_contra hb
    exact hno h hh.1 ((isParabolic_conj_iff' g h).1
      ((Matrix.isParabolic_iff_of_upperTriangular (hc10 h hh)).2 ⟨hd, hb⟩)) hh.2
  -- commutators of the stabiliser are translations, hence trivial
  have hcomm : ∀ s ∈ S, ∀ t ∈ S, c s 0 1 * (c t 1 1 - c t 0 0) = c t 0 1 * (c s 1 1 - c s 0 0) := by
    intro s hs t ht
    set u := s * t * s⁻¹ * t⁻¹ with hu_def
    have hinvfix : ∀ w ∈ S, moebiusAtInfinity w⁻¹ (moebiusAtInfinity g OnePoint.infty) =
        moebiusAtInfinity g OnePoint.infty := fun w hw => by
      conv_lhs => rw [← hw.2]
      rw [moebiusAtInfinity_inv_apply]
    have hu : u ∈ S := by
      refine ⟨mul_mem (mul_mem (mul_mem hs.1 ht.1) (inv_mem hs.1)) (inv_mem ht.1), ?_⟩
      rw [hu_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
        hinvfix t ht, hinvfix s hs, ht.2, hs.2]
    have hprod : c u * (c t * c s) = c s * c t := by
      simp only [c, hu_def]
      group
    have e00 := congrArg (fun m : SL(2, ℂ) => m 0 0) hprod
    have e01 := congrArg (fun m : SL(2, ℂ) => m 0 1) hprod
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hc10 s hs, hc10 t ht, mul_zero, add_zero] at e00 e01
    have h1 : c u 0 0 = 1 := by
      refine mul_right_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one (hdiag s hs))
        (left_ne_zero_of_mul_eq_one (hdiag t ht))) ?_
      linear_combination e00
    have h2 : c u 0 1 = 0 := hnotpar u hu (by
      have := hdiag u hu
      rw [h1, one_mul] at this
      rw [h1, this])
    rw [h1, h2] at e01
    linear_combination -e01
  have hbdd : ∃ C : ℝ, ∀ s ∈ S, ‖c s 0 1‖ ≤ C := by
    by_cases h : ∃ t ∈ S, c t 0 0 ≠ c t 1 1
    · obtain ⟨t, ht, hne⟩ := h
      refine ⟨‖c t 0 1‖ * 2 / ‖c t 1 1 - c t 0 0‖, fun s hs => ?_⟩
      rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)), ← norm_mul, hcomm s hs t ht,
        norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      have h1 := congrArg norm (hdiag s hs)
      rw [norm_mul, hnorm s hs, one_mul, norm_one] at h1
      rw [h1, hnorm s hs]
      norm_num
    · push Not at h
      exact ⟨0, fun s hs => by rw [hnotpar s hs (h s hs), norm_zero]⟩
  obtain ⟨C, hC⟩ := hbdd
  refine hinf ?_
  set N : ℝ := (∑ i, ∑ j, ‖g i j‖) * (max C 1) * (∑ i, ∑ j, ‖(g⁻¹ : SL(2, ℂ)) i j‖) * 4
  refine finite_of_bounded (G := G) (fun s hs => hHG hs.1) (C := N) fun s hs i j => ?_
  have hentry : ∀ k l, ‖c s k l‖ ≤ max C 1 := by
    intro k l
    fin_cases k <;> fin_cases l
    · exact (hnorm s hs).le.trans (le_max_right _ _)
    · exact (hC s hs).trans (le_max_left _ _)
    · exact le_trans (le_of_eq (norm_eq_zero.2 (hc10 s hs))) (le_trans zero_le_one (le_max_right _ _))
    · have h1 := congrArg norm (hdiag s hs)
      rw [norm_mul, hnorm s hs, one_mul, norm_one] at h1
      exact h1.le.trans (le_max_right _ _)
  have e : s = g * c s * g⁻¹ := by simp only [c]; group
  rw [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hg1 : ∀ i j, ‖g i j‖ ≤ ∑ a, ∑ b, ‖g a b‖ := fun a b =>
    (Finset.single_le_sum (fun l _ => norm_nonneg (g a l)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg (g k l))
        (Finset.mem_univ a))
  have hg2 : ∀ i j, ‖(g⁻¹ : SL(2, ℂ)) i j‖ ≤ ∑ a, ∑ b, ‖(g⁻¹ : SL(2, ℂ)) a b‖ := fun a b =>
    (Finset.single_le_sum (fun l _ => norm_nonneg ((g⁻¹ : SL(2, ℂ)) a l))
      (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
        norm_nonneg ((g⁻¹ : SL(2, ℂ)) k l)) (Finset.mem_univ a))
  have hmax : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  calc ∑ k, ‖((g : Matrix (Fin 2) (Fin 2) ℂ) * (c s : Matrix (Fin 2) (Fin 2) ℂ)) i k *
        (g⁻¹ : SL(2, ℂ)) k j‖
      ≤ ∑ _k : Fin 2, 2 * ((∑ a, ∑ b, ‖g a b‖) * max C 1) *
          (∑ a, ∑ b, ‖(g⁻¹ : SL(2, ℂ)) a b‖) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Matrix.mul_apply, Fin.sum_univ_two]
        gcongr
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, two_mul]
          have hg0 : 0 ≤ ∑ a, ∑ b, ‖g a b‖ :=
            Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
          exact add_le_add (mul_le_mul (hg1 i 0) (hentry 0 k) (norm_nonneg _) hg0)
            (mul_le_mul (hg1 i 1) (hentry 1 k) (norm_nonneg _) hg0)
        · exact hg2 k j
    _ = N := by simp only [N, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **Bounded parabolic points.** -/
theorem isBoundedParabolicPoint_of_isBoundedParabolicPoint (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) (hne : Λ ≠ univ)
    (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) (hL : IsPreconnected L) (hL2 : L.Nontrivial)
    (hLacc : ∀ x ∈ L, AccPt x (𝓟 (loxodromicPoints H))) {x : OnePoint ℂ} (hx : x ∈ L)
    (h : IsBoundedParabolicPoint G L x) : IsBoundedParabolicPoint H L x := by
  classical
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K, hK, hxK, hcov⟩ := h
  obtain ⟨C₁, hC₁, hC₁cl, hC₁K⟩ :=
    exists_mem_nhds_isClosed_subset (hK.isClosed.isOpen_compl.mem_nhds hxK)
  obtain ⟨F, hF, hF'⟩ := exists_finset_connected hcl hinv hnt hne hHG hH hneg hL hLacc hC₁cl
    hK.isClosed (disjoint_left.2 fun z hz hzK => hC₁K hz hzK)
  set P : SL(2, ℂ) → Prop := fun f =>
    ∃ δ ∈ G, f⁻¹ * δ ∈ H ∧ moebiusAtInfinity δ x = x
  choose! d hdG hdH hdx using fun f (hf : P f) => hf
  set K' := ⋃ f ∈ F.filter P, moebiusAtInfinity (d f)⁻¹ '' K
  have hK' : IsCompact K' := (F.filter P).finite_toSet.isCompact_biUnion fun f _ =>
    hK.image (moebiusHomeomorph (d f)⁻¹).continuous
  have hxK' : x ∉ K' := by
    simp only [K', mem_iUnion₂, not_exists]
    rintro f hf ⟨z, hz, e⟩
    have h1 := congrArg (moebiusAtInfinity (d f)) e
    rw [hdx f (Finset.mem_filter.1 hf).2, ← moebiusAtInfinity_mul, mul_inv_cancel,
      moebiusAtInfinity_one] at h1
    exact hxK (h1 ▸ hz)
  set S := {h ∈ H | moebiusAtInfinity h x = x}
  have hcov' : ∀ y ∈ L, y ≠ x → ∃ h ∈ S, moebiusAtInfinity h y ∈ K' := by
    intro y hy hyx
    obtain ⟨δ, hδ, hδx, hδy⟩ := hcov y hy hyx
    obtain ⟨f, hf, hfH⟩ := hF' δ hδ ⟨x, ⟨x, hx, hδx⟩, mem_of_mem_nhds hC₁⟩
      ⟨_, mem_image_of_mem _ hy, hδy⟩
    have hP : P f := ⟨δ, hδ, hfH, hδx⟩
    refine ⟨(d f)⁻¹ * δ, ⟨?_, ?_⟩, mem_iUnion₂.2 ⟨f, Finset.mem_filter.2 ⟨hf, hP⟩, _, hδy,
      (moebiusAtInfinity_mul _ _ _).symm⟩⟩
    · have := mul_mem (inv_mem (hdH f hP)) hfH
      simpa [mul_assoc] using this
    · rw [moebiusAtInfinity_mul, hδx]
      conv_lhs => rw [← hdx f hP]
      rw [moebiusAtInfinity_inv_apply]
  have hinf : S.Infinite := by
    intro hfin
    set T := ⋃ h ∈ S, moebiusAtInfinity h⁻¹ '' K'
    have hT : IsClosed T := (hfin.isCompact_biUnion fun h _ =>
      hK'.image (moebiusHomeomorph h⁻¹).continuous).isClosed
    have hxT : x ∉ T := by
      simp only [T, mem_iUnion₂, not_exists]
      rintro h hh ⟨z, hz, e⟩
      have h1 := congrArg (moebiusAtInfinity h) e
      rw [hh.2, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one] at h1
      exact hxK' (h1 ▸ hz)
    have hsub : L ⊆ {x} ∪ T := fun y hy => by
      rcases eq_or_ne y x with rfl | hyx
      · exact Or.inl rfl
      obtain ⟨h, hh, hmem⟩ := hcov' y hy hyx
      exact Or.inr (mem_iUnion₂.2 ⟨h, hh, _, hmem, moebiusAtInfinity_inv_apply h y⟩)
    obtain ⟨y, hy, hyx⟩ := hL2.exists_ne x
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hL {x} T isClosed_singleton hT hsub
      ⟨x, hx, rfl⟩ ⟨y, hy, (hsub hy).resolve_left hyx⟩
    exact hxT (mem_singleton_iff.1 hz1 ▸ hz2)
  obtain ⟨h', hh', hpar', hfix'⟩ := exists_isParabolic_of_infinite hHG hτ hpar hfix hinf
  exact ⟨⟨h', hh', hpar', hfix'⟩, K', hK', hxK', fun y hy hyx => by
    obtain ⟨h, hh, hmem⟩ := hcov' y hy hyx
    exact ⟨h, hh.1, hh.2, hmem⟩⟩

end Kleinian.SubgroupTranslates
