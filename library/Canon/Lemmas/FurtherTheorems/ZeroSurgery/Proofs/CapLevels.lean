/-
The levels of a straight cap are counted along an arc of the edge.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The levels of a straight cap

A straight cap over one filled suture adds one disc to the sheet for every turn that the sheet makes
along an arc of the edge across the annulus that the filling covers, and it is minus one on the new
part of the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_levels_of_isStraightAngle`
* `FurtherTheorems.ZeroSurgery.hasEulerChar_union_discs`
* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_sheet_of_isStraightCap`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A straight angle that climbs `k` turns from minus one to minus one is one at `k` levels. -/
theorem exists_levels_of_isStraightAngle {θ : ℝ → ℝ} (h : IsStraightAngle θ) {k : ℕ}
    (hl : Circle.exp (θ (-(1 / 2))) = Circle.exp π)
    (hr : θ (1 / 2) = θ (-(1 / 2)) + 2 * π * k) :
    ∃ t : ℕ → ℝ, InjOn t (Iio k) ∧ (∀ j < k, |t j| < 1 / 2) ∧
      ∀ s, Circle.exp (θ s) = 1 ↔ ∃ j < k, t j = s := by
  have hπ := Real.pi_pos
  set a := θ (-(1 / 2))
  have hcont : ContinuousOn θ (Icc (-(1 / 2)) (1 / 2)) := h.contDiff.continuous.continuousOn
  have hmono : StrictMonoOn θ (Icc (-(1 / 2)) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun t ht => by
      rw [interior_Icc] at ht
      exact h.deriv_pos t ht
  have hex : ∀ j < k, ∃ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), θ s = a + π + 2 * π * j := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    refine intermediate_value_Ioo (by norm_num) hcont ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hπ.le (Nat.cast_nonneg (α := ℝ) j)]
    · rw [hr]
      nlinarith
  choose! t ht htθ using hex
  refine ⟨t, fun i hi j hj hij => ?_, fun j hj => abs_lt.2 (ht j hj), fun s => ⟨fun hs => ?_, ?_⟩⟩
  · have := (htθ i hi).symm.trans ((congrArg θ hij).trans (htθ j hj))
    have h1 : (i : ℝ) = j := by
      have h2 : 2 * π * (i : ℝ) = 2 * π * j := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    exact_mod_cast h1
  · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hl
    have hsI : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      refine ⟨not_le.1 fun hle => h.ne_one.1 ?_, not_le.1 fun hle => h.ne_one.2.2 ?_⟩
      · rw [← h.eq_of_le s hle, hs]
      · rw [← h.eq_of_ge s hle, hs]
    have h1 : a < θ s := hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hsI) hsI.1
    have h2 : θ s < a + 2 * π * k := by
      rw [← hr]
      exact hmono (Ioo_subset_Icc_self hsI) (right_mem_Icc.2 (by norm_num)) hsI.2
    have h3 : 0 < n - m := by
      have : (0 : ℝ) < ((n - m : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast this
    have h4 : n - m ≤ k := by
      have : ((n - m : ℤ) : ℝ) < k + 1 := by
        push_cast
        nlinarith
      have : n - m < (k : ℤ) + 1 := by exact_mod_cast this
      omega
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (a := n - m - 1) (by omega)
    have hjk : j < k := by omega
    refine ⟨j, hjk, hmono.injOn (Ioo_subset_Icc_self (ht j hjk)) (Ioo_subset_Icc_self hsI) ?_⟩
    have hj' : (j : ℝ) = n - m - 1 := by exact_mod_cast hj.symm
    rw [htθ j hjk, hj', hn, hm]
    ring
  · rintro ⟨j, hj, rfl⟩
    rw [htθ j hj, Circle.exp_add, Circle.exp_add, hl, ← Circle.exp_add, ← two_mul,
      Circle.exp_two_pi, one_mul]
    exact_mod_cast Circle.exp_two_pi_mul_int j

/-- Disjoint discs that meet a closed set in their rims add their number to the Euler
characteristic. -/
theorem hasEulerChar_union_discs {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsClosed A) {a : ℤ} (ha : HasEulerChar A a) {g : ℕ → ℂ → X} :
    ∀ {k : ℕ}, (∀ j < k, ContinuousOn (g j) (closedBall 0 1)) →
      (∀ j < k, InjOn (g j) (closedBall 0 1)) →
      (∀ j < k, ∀ z ∈ closedBall (0 : ℂ) 1, g j z ∈ A ↔ ‖z‖ = 1) →
      (∀ i < k, ∀ j < k, i ≠ j → Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1)) →
      HasEulerChar ↥(A ∪ ⋃ j < k, g j '' closedBall 0 1) (a + k)
  | 0, _, _, _, _ => by simpa using ha.of_homeomorph (Homeomorph.setCongr (by simp))
  | k + 1, hc, hi, hm, hd => by
    have ih := hasEulerChar_union_discs hA ha (fun j hj => hc j (hj.trans k.lt_succ_self))
      (fun j hj => hi j (hj.trans k.lt_succ_self)) (fun j hj => hm j (hj.trans k.lt_succ_self))
      fun i hi j hj => hd i (hi.trans k.lt_succ_self) j (hj.trans k.lt_succ_self)
    have hcl : IsClosed (A ∪ ⋃ j < k, g j '' closedBall 0 1) :=
      hA.union ((finite_Iio k).isClosed_biUnion fun j hj =>
        ((isCompact_closedBall _ _).image_of_continuousOn
          (hc j (lt_trans hj k.lt_succ_self))).isClosed)
    have := HasEulerChar.union_disc hcl (hc k k.lt_succ_self) (hi k k.lt_succ_self)
      (fun z hz => ⟨fun h => h.elim (hm k k.lt_succ_self z hz).1 fun h => ?_,
        fun h => .inl ((hm k k.lt_succ_self z hz).2 h)⟩) ih
    · rw [union_assoc] at this
      rw [biUnion_lt_succ]
      push_cast
      rwa [← add_assoc]
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact ((disjoint_left.1 (hd j (hj.trans k.lt_succ_self) k k.lt_succ_self hj.ne) hzj)
        (mem_image_of_mem _ hz)).elim

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {φ : N → ℂ} {ψ : M → ℂ}

/-- A straight cap over one filled suture adds one disc to the sheet for every turn of the sheet
along an arc of the edge across the annulus that the filling covers; on the new part of the edge it
is minus one. -/
theorem eulerCharacteristic_sheet_of_isStraightCap (hN : IsOrientableManifold 3 N)
    (h : IsStraightCap ι γ P φ Q ψ) (hf : IsConnected P.filled) {c : ℝ → N} {f : ℝ → ℝ} {k : ℕ}
    (hc : ContinuousOn c (Icc (-1) 1)) (hce : ∀ t ∈ Icc (-1 : ℝ) 1, c t ∈ P.edge)
    (hin : ∀ t ∈ Ioo (-1 : ℝ) 1, ι (c t) ∉ Q.edge) (hl : ι (c (-1)) ∈ Q.edge ∧ P.sign (c (-1)) < 0)
    (hr : ι (c 1) ∈ Q.edge ∧ 0 < P.sign (c 1)) (hfc : ContinuousOn f (Icc (-1) 1))
    (hφ : ∀ t ∈ Icc (-1 : ℝ) 1, φ (c t) = Circle.exp (f t)) (hfl : f (-1) = π)
    (hfr : f 1 = π + 2 * π * k) :
    eulerCharacteristic ↥(Q.sheet ψ) = eulerCharacteristic ↥(P.sheet φ) + k ∧
      ∀ x ∈ Q.edge, x ∉ ι '' P.side → ψ x = -1 := by
  obtain ⟨e, τ, θ, C, hC, hch, hconst, -, hcover, hoff, -⟩ := h.exists_charts
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  have hall {x} (hx : x ∈ P.filled) : e x = e x₀ ∧ τ x = τ x₀ ∧ θ x = θ x₀ :=
    hconst x₀ hx₀ x (hf.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl hx)
  obtain ⟨hE, hα, hEs, hEo, -, hform⟩ := hch x₀ hx₀
  set E := e x₀
  set α := θ x₀
  have hEi : InjOn E wideBox := injOn_iff_injective.2 hEo.injective
  obtain ⟨U, -, hPU, hU, hUs, -⟩ := h.isFilling.exists_nhds
  have hιc : ContinuousOn ι P.side := hUs.continuousOn.mono hPU
  have hιi : InjOn ι P.side := (injOn_iff_injective.2 hU.injective).mono hPU
  have hcP {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : c t ∈ P.side := (hce t ht).ge
  have hpos {p : ℂ × ℝ} (hp : p ∈ wideBox) (hp1 : |p.2| ≤ 1) : 0 < Q.height (E p) := by
    rw [(hform p hp).2.1]
    exact cappedHeight_pos hE.isHandleProfile hp1
  -- the level along the arc
  set s : ℝ → ℝ := fun t => P.sign (c t) / C
  have hs : ContinuousOn s (Icc (-1) 1) :=
    (P.continuous_sign.comp_continuousOn hc).div_const C
  have hlev : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ p ∈ wideBox, E p = ι (c t) ∧ ‖p.1‖ = 1 ∧ p.2 = s t :=
    fun t ht => by
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨x, hx, p, hp, hpt⟩ : ∃ x ∈ P.filled, ι (c t) ∈ e x '' wideBox := by
      by_contra! hne
      exact hin t ht (((hoff _ (hcP htI) hne).1).trans (hce t htI))
    rw [(hall hx).1] at hpt
    obtain ⟨h1, h2⟩ := (hform p hp).2.2.2.2 (c t) (hcP htI) hpt.symm
    rw [hce t htI] at h1
    refine ⟨p, hp, hpt, ?_, ?_⟩
    · have : ‖p.1‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · rw [eq_div_iff hC.ne', h2, mul_comm]
  -- at its ends the level is off the middle
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, ι (c t) ∈ Q.edge → 1 ≤ |s t| := fun t ht htQ => by
    by_contra! hlt
    have hne : (𝓝[Ioo (-1) 1] t).NeBot := by
      rwa [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
    have hmono : 𝓝[Ioo (-1) 1] t ≤ 𝓝[Icc (-1) 1] t := nhdsWithin_mono t Ioo_subset_Icc_self
    have hK : IsClosed (E '' (sphere 0 1 ×ˢ Icc (-1) 1)) :=
      (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
        (hEs.continuousOn.mono (prod_mono (sphere_subset_ball (by norm_num))
          (Icc_subset_Ioo (by norm_num) (by norm_num))))).isClosed
    obtain ⟨p, ⟨hp, hp'⟩, hpt⟩ := hK.mem_of_tendsto
      (((hιc.comp hc fun _ => hcP) t ht).mono_left hmono) (by
        filter_upwards [self_mem_nhdsWithin,
          (((hs t ht).mono_left hmono).abs).eventually_lt_const hlt] with u hu hsu
        obtain ⟨p, -, hpu, h1, h2⟩ := hlev u hu
        exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, abs_le.1 (h2 ▸ hsu.le)⟩, hpu⟩)
    have hpw : p ∈ wideBox := ⟨sphere_subset_ball (by norm_num) hp,
      Icc_subset_Ioo (by norm_num) (by norm_num) hp'⟩
    exact (hpos hpw (abs_le.2 hp')).ne' (hpt ▸ htQ)
  have hs1 : 1 / 2 ≤ s 1 := by
    have h1 := hend 1 (by norm_num) hr.1
    rw [abs_of_pos (div_pos hr.2 hC)] at h1
    linarith
  have hs2 : s (-1) ≤ -(1 / 2) := by
    have h1 := hend (-1) (by norm_num) hl.1
    rw [abs_of_neg (div_neg_of_neg_of_pos hl.2 hC)] at h1
    linarith
  -- the angle of the level is the angle of the arc
  have hαc : Continuous α := hα.contDiff.continuous
  have hαs : EqOn (fun t => Circle.exp (α (s t))) (fun t => Circle.exp (f t)) (Icc (-1) 1) := by
    refine EqOn.of_subset_closure (s := Ioo (-1) 1) (fun t ht => Subtype.ext ?_)
      ((Circle.exp.continuous.comp hαc).comp_continuousOn hs)
      (Circle.exp.continuous.comp_continuousOn hfc) Ioo_subset_Icc_self
      (closure_Ioo (by norm_num)).ge
    obtain ⟨p, hp, hpt, -, h2⟩ := hlev t ht
    rw [← hφ t (Ioo_subset_Icc_self ht), ← h.apply_image _ (hcP (Ioo_subset_Icc_self ht)), ← hpt,
      (hform p hp).2.2.2.1, h2]
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h11 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hαl : α (s (-1)) = α (-(1 / 2)) := hα.eq_of_le _ hs2
  have hαr : α (s 1) = α (1 / 2) := hα.eq_of_ge _ hs1
  have hexpl : Circle.exp (α (-(1 / 2))) = Circle.exp π := by
    rw [← hαl, ← hfl]
    exact hαs hm1
  have hαk : α (1 / 2) = α (-(1 / 2)) + 2 * π * k := by
    have := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
      (hαc.comp_continuousOn hs) (hfc.add_const (α (-(1 / 2)) - π)) (fun t ht => ?_) hm1
      (by simp [hαl, hfl]) h11
    · simp only [Function.comp_apply, hαr, hfr] at this
      linarith
    · simp only [Function.comp_apply, Circle.exp_add, Circle.exp_sub, hexpl, div_self', mul_one]
      exact hαs ht
  have hexpr : Circle.exp (α (1 / 2)) = Circle.exp π := by
    rw [hαk, Circle.exp_add, hexpl]
    simpa using Circle.exp_two_pi_mul_int k
  obtain ⟨t, hti, ht, hlevels⟩ := exists_levels_of_isStraightAngle hα hexpl hαk
  refine ⟨?_, fun x hx hxP => ?_⟩
  · obtain ⟨χ, hχ⟩ := h.isSheet_piece.exists_hasEulerChar hN
    have hPs : P.sheet φ ⊆ P.side := fun y hy => hy.1
    have himg : HasEulerChar ↥(ι '' P.sheet φ) χ := by
      have := isCompact_iff_compactSpace.1 h.isSheet_piece.isCompact_sheet
      exact hχ.of_homeomorph (((continuousOn_iff_continuous_domRestrict.1
        (hιc.mono hPs)).isClosedEmbedding (injOn_iff_injective.1
          (hιi.mono hPs))).isEmbedding.toHomeomorph.trans
            (Homeomorph.setCongr (range_domRestrict _ _)))
    have hw {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {j : ℕ} (hj : j < k) : (z, t j) ∈ wideBox :=
      ⟨closedBall_subset_ball (by norm_num) hz, abs_lt.1 ((ht j hj).trans (by norm_num))⟩
    have := hasEulerChar_union_discs (g := fun j z => E (z, t j)) (k := k)
      ((h.isSheet_piece.isCompact_sheet.image_of_continuousOn (hιc.mono hPs)).isClosed) himg
      (fun j hj => hEs.continuousOn.comp (by fun_prop) fun z hz => hw hz hj)
      (fun j hj z hz w hw' he => congrArg Prod.fst (hEi (hw hz hj) (hw hw' hj) he))
      (fun j hj z hz => ?_) (fun i hi j hj hij => ?_)
    · have hQs : Q.sheet ψ = ι '' P.sheet φ ∪ ⋃ j < k, (fun z => E (z, t j)) '' closedBall 0 1 := by
        refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
        · by_cases hxP : x ∈ ι '' P.side
          · obtain ⟨y, hy, rfl⟩ := hxP
            exact .inl ⟨y, ⟨hy, (h.apply_image y hy).symm.trans hx.2⟩, rfl⟩
          · obtain ⟨y, hy, p, hp, rfl⟩ := hcover x ⟨hx.1, hxP⟩
            rw [(hall hy).1] at hx hxP ⊢
            have hx1 := (hform p hp).2.2.2.1.symm.trans hx.2
            obtain ⟨j, hj, hjp⟩ := (hlevels p.2).1 (Circle.coe_eq_one.1 hx1)
            refine .inr (mem_iUnion₂.2 ⟨j, hj, p.1, mem_closedBall_zero_iff.2 ?_, ?_⟩)
            · exact (not_le.1 fun hle => hxP ((hform p hp).1.2 hle)).le
            · simp only [hjp]
        · rintro (⟨y, hy, rfl⟩ | hx)
          · exact ⟨h.isFilling.subset (mem_image_of_mem ι hy.1), (h.apply_image y hy.1).trans hy.2⟩
          · obtain ⟨j, hj, z, hz, rfl⟩ := mem_iUnion₂.1 hx
            refine ⟨(hpos (hw hz hj) ((ht j hj).le.trans (by norm_num))).le, ?_⟩
            rw [(hform _ (hw hz hj)).2.2.2.1, (hlevels _).2 ⟨j, hj, rfl⟩, Circle.coe_one]
      rw [(this.of_homeomorph (Homeomorph.setCongr hQs.symm)).eulerCharacteristic_eq,
        hχ.eulerCharacteristic_eq]
    · refine ⟨fun ⟨y, hy, hyE⟩ => le_antisymm (mem_closedBall_zero_iff.1 hz)
        ((hform _ (hw hz hj)).1.1 ⟨y, hy.1, hyE⟩), fun h1 => ?_⟩
      obtain ⟨y, hy, hyE⟩ := (hform _ (hw hz hj)).1.2 h1.ge
      refine ⟨y, ⟨hy, ?_⟩, hyE⟩
      rw [← h.apply_image y hy, hyE, (hform _ (hw hz hj)).2.2.2.1, (hlevels _).2 ⟨j, hj, rfl⟩,
        Circle.coe_one]
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw', he⟩
      exact hij (hti hi hj (congrArg Prod.snd (hEi (hw hw' hj) (hw hz hi) he)).symm)
  · obtain ⟨y, hy, p, hp, rfl⟩ := hcover x ⟨(hx : Q.height x = 0).ge, hxP⟩
    rw [(hall hy).1] at hx ⊢
    have hp2 : 1 < |p.2| := not_le.1 fun hle => (hpos hp hle).ne' hx
    have hexp : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [(hform p hp).2.2.2.1, ← hexp]
    obtain hlt | hlt := lt_abs.1 hp2
    · rw [hα.eq_of_ge _ (by linarith), hexpr]
    · rw [hα.eq_of_le _ (by linarith), hexpl]

end FurtherTheorems.ZeroSurgery

end
