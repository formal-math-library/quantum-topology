/-
Circles that cross a closed set of a surface in one point.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Completion
import Canon.Lemmas.Manifold.MovePoints

/-!
# Circles that cross a closed set once

Near a point a closed set of a surface is an arc of a circle, and it does not separate the surface.
A small round circle about a point of the arc crosses the set there twice. A circle off the set,
which passes through both halves of the disc, has an arc from one half to the other. With an arc of
the round circle it gives a circle that crosses the set once.

## Main results

* `FurtherProofs.FloerNaturality.exists_crossing`: the circle.
-/

noncomputable section

open Set Function Filter Metric Real Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band is turned along its core. -/
theorem isAnnularBand_comp_add {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (s : ℝ) :
    IsAnnularBand (𝓡 2) (e ∘ (· + (s, 0))) :=
  he.comp_planeMap (by fun_prop) (fun q => add_right_comm _ _ _) (add_left_injective _) fun q => by
    rw [fderiv_add_const, fderiv_fun_id]
    exact bijective_id

/-- A circle off a closed set which passes through both halves of a small disc and leaves it, and is
transverse to a given circle. -/
private theorem exists_bridge (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {S : Set F} (hS : IsClosed S) (hc : IsPreconnected Sᶜ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 6))
    (hloc : ∀ z : ℝ × ℝ, |z.1| ≤ 2 * ρ → |z.2| ≤ 2 * ρ → e z ∈ S → z.2 = 0)
    (b : SimpleClosedCurve (𝓡 2) F) :
    ∃ c : SimpleClosedCurve (𝓡 2) F, c.range ⊆ Sᶜ ∧ b.IsTransverse c ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 < ρ ^ 2 ∧ 0 < σ * z.2 ∧
        e z ∈ c.range) ∧ ∃ w ∈ c.range, w ∉ e '' {u | u.1 ^ 2 + u.2 ^ 2 ≤ ρ ^ 2} := by
  have hρ0 := hρ.1
  have hρ1 := hρ.2
  have hV := hS.isOpen_compl
  -- a circle in the upper half
  have h0 := he.comp_circleBand (0, ρ) (k := ρ / 4) (by positivity)
    (by rw [abs_of_pos (by positivity)]; linarith)
  set c₀ := h0.parallel 0
  have hc₀ : ∀ t, c₀ t = e (ρ / 2 * cos (2 * π * t), ρ + ρ / 2 * sin (2 * π * t)) := fun t => by
    change e ((0, ρ) + (ρ / 4) • CircleBand.band 2 (t, 0)) = _
    simp [CircleBand.band, CircleBand.radius]
    ring_nf
  have hoff : ∀ x y : ℝ, |x| ≤ 2 * ρ → |y| ≤ 2 * ρ → y ≠ 0 → e (x, y) ∈ Sᶜ := fun x y hx hy h h' =>
    h (hloc (x, y) hx hy h')
  have hc₀V : c₀.range ⊆ Sᶜ := by
    rintro _ ⟨t, rfl⟩
    rw [show c₀.toFun t = _ from hc₀ t]
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * t))
    have h2 := abs_le.1 (abs_sin_le_one (2 * π * t))
    exact hoff _ _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      (by nlinarith)
  -- it is moved through both halves
  let h : Fin 3 → ℝ := ![ρ / 2, -(ρ / 2), 3 * ρ / 2]
  have hh : Injective h := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [h] at hij ⊢ <;> linarith
  have hinj : Injective fun i : Fin 3 => c₀ ((i : ℕ) / 4) := fun i j hij => by
    have h1 : ∀ i : Fin 3, ((i : ℕ) / 4 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := fun i => by
      fin_cases i <;> norm_num
    exact Fin.ext (by exact_mod_cast
      (div_left_inj' (four_ne_zero' ℝ)).1 (c₀.injOn_Ico 0 (h1 i) (h1 j) hij))
  have hy : ∀ i, e (0, h i) ∈ Sᶜ := fun i => by
    refine hoff _ _ (by simp [hρ0.le]) (abs_le.2 ?_) ?_ <;> fin_cases i <;> simp [h] <;>
      first | constructor <;> linarith | linarith
  obtain ⟨φ, hφ, hφS, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by simp) hV hc (fun _ _ => BoundarylessManifold.isInteriorPoint) hinj
    (fun i j hij => hh (he.injective_mod _ _ hij).1) (fun i => hc₀V ⟨_, rfl⟩) hy
  have hφV : (c₀.mapDiffeomorph φ).range ⊆ Sᶜ := by
    rw [SimpleClosedCurve.range_mapDiffeomorph]
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact hc₀V hx (φ.injective (hφS _ fun h => h hx') ▸ hx')
  -- and made transverse
  obtain ⟨e₁, he₁, hpar, heV⟩ := exists_annularBand_subset o hV hφV
  have hnear : ∀ (i : Fin 3) {N : Set F}, IsOpen N → e (0, h i) ∈ N →
      ∀ᶠ r in 𝓝 (0 : ℝ), he₁.parallel r ((i : ℕ) / 4) ∈ N := fun i N hN hi => by
    have h1 : he₁.parallel 0 ((i : ℕ) / 4) = e (0, h i) := by
      rw [hpar, ← hφ i]
      exact SimpleClosedCurve.mapDiffeomorph_apply _ _ _
    rw [← h1] at hi
    exact (he₁.contMDiff.continuous.comp (Continuous.prodMk_right _)).continuousAt (hN.mem_nhds hi)
  have hq : Continuous fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2 := by fun_prop
  have hN : ∀ σ : ℝ, IsOpen (e '' {u | u.1 ^ 2 + u.2 ^ 2 < ρ ^ 2 ∧ 0 < σ * u.2}) := fun σ =>
    he.isLocalDiffeomorph.isOpenMap _ ((isOpen_lt hq continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd)))
  have hD : IsCompact {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ ρ ^ 2} :=
    (isCompact_closedBall 0 ρ).of_isClosed_subset (isClosed_le hq continuous_const) fun u hu =>
      mem_closedBall_zero_iff.2 (max_le
        (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hu) hρ0.le)
        (abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hu) hρ0.le))
  have h2 := hnear 0 (hN 1) ⟨(0, ρ / 2), ⟨by simp; nlinarith, by simp [hρ0]⟩, rfl⟩
  have h3 := hnear 1 (hN (-1)) ⟨(0, -(ρ / 2)), ⟨by simp; nlinarith, by simp [hρ0]⟩, rfl⟩
  have h4 := hnear 2 (hD.image he.contMDiff.continuous).isClosed.isOpen_compl (by
    rintro ⟨u, hu, h5⟩
    have h6 : u.2 = 3 * ρ / 2 := (he.injective_mod _ _ h5).1
    rw [mem_ofPred_eq, h6] at hu
    nlinarith [sq_nonneg u.1])
  obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.1 (h2.and (h3.and h4))
  obtain ⟨r, hrI, -, hrb⟩ := he₁.exists_isTransverse_parallel (fun _ : Unit => b) hδ finite_empty
  obtain ⟨⟨z, hz, hz'⟩, ⟨y, hy, hy'⟩, hw⟩ := hr (y := r) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]
    exact hrI.2)
  refine ⟨he₁.parallel r, ?_, (hrb ()).symm, ?_, _, ⟨_, rfl⟩, hw⟩
  · rintro _ ⟨t, rfl⟩
    exact heV ⟨_, rfl⟩
  · rintro σ (rfl | rfl)
    · exact ⟨z, hz.1, hz.2, _, hz'.symm⟩
    · exact ⟨y, hy.1, hy.2, _, hy'.symm⟩

/-- Two disjoint closed sets of the line with period one have neighbouring points. -/
private theorem exists_neighbours {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hA1 : ∀ t ∈ A, t + 1 ∈ A) (hB1 : ∀ t ∈ B, ∀ n : ℤ, t + n ∈ B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ∃ s ∈ A, ∃ t ∈ B, s < t ∧ t < s + 1 ∧ Disjoint (Ioo s t) (A ∪ B) := by
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨x, hx⟩ := hBn
  -- the first point of `B` after `a`
  have hm : toIocMod one_pos a x ∈ B := by
    rw [toIocMod, zsmul_one, sub_eq_add_neg, ← Int.cast_neg]
    exact hB1 x hx _
  obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc one_pos a x
  obtain ⟨t, ⟨htB, hat, htx⟩, hmin⟩ :=
    (isCompact_Icc.inter_left hB).exists_isLeast ⟨_, hm, h1.le, h2⟩
  -- and the last point of `A` before it
  obtain ⟨s, ⟨hsA, has, hst⟩, hmax⟩ :=
    (isCompact_Icc.inter_left hA).exists_isGreatest ⟨a, ha, le_rfl, hat⟩
  refine ⟨s, hsA, t, htB, hst.lt_of_ne fun h => hAB.ne_of_mem hsA htB h,
    (htx.trans (add_le_add_left has 1)).lt_of_ne fun h => hAB.ne_of_mem (hA1 s hsA) htB h.symm,
    disjoint_left.2 fun u hu => ?_⟩
  rintro (h | h)
  · exact hu.1.not_ge (hmax ⟨h, has.trans hu.1.le, hu.2.le⟩)
  · exact hu.2.not_ge (hmin ⟨h, has.trans hu.1.le, hu.2.le.trans htx⟩)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A circle that meets both halves of another one, but not their common ends, has an arc from one
half to the other which is free of that circle inside. -/
private theorem exists_arc {b c : SimpleClosedCurve (𝓡 2) F} (h0 : b 0 ∉ c.range)
    (h1 : b (1 / 2) ∉ c.range) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hxc : b x ∈ c.range)
    (hy : y ∈ Icc (-(1 / 2) : ℝ) 0) (hyc : b y ∈ c.range) :
    ∃ x ∈ Ioo (0 : ℝ) (1 / 2), ∃ y ∈ Icc (-(1 / 2) : ℝ) 0, ∃ s t, s < t ∧ t < s + 1 ∧ b x = c s ∧
      b y = c t ∧ ∀ u ∈ Ioo s t, c u ∉ b.range := by
  have hb := b.contMDiff_toFun.continuous
  have hc := c.contMDiff_toFun.continuous
  have hp : ∀ (K : Set ℝ), ∀ t ∈ c.toFun ⁻¹' (b.toFun '' K), ∀ n : ℤ,
      t + n ∈ c.toFun ⁻¹' (b.toFun '' K) := fun K t ⟨x, hx, h⟩ n =>
    ⟨x, hx, h.trans (by simpa using (c.periodic.int_mul n t).symm)⟩
  have hin : ∀ {x t}, x ∈ Icc (0 : ℝ) (1 / 2) → b x = c t → x ∈ Ioo (0 : ℝ) (1 / 2) :=
    fun {x t} hx h => ⟨hx.1.lt_of_ne fun h' => h0 ⟨t, by rw [h', h]⟩,
      hx.2.lt_of_ne fun h' => h1 ⟨t, by rw [← h', h]⟩⟩
  obtain ⟨s, ⟨x, hx, hs⟩, t, ⟨y, hy, ht⟩, hst, hts, hfree⟩ := exists_neighbours
    (A := c.toFun ⁻¹' (b.toFun '' Icc 0 (1 / 2))) (B := c.toFun ⁻¹' (b.toFun '' Icc (-(1 / 2)) 0))
    ((isCompact_Icc.image hb).isClosed.preimage hc) ((isCompact_Icc.image hb).isClosed.preimage hc)
    (disjoint_left.2 fun t ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => by
      have h2 := hin hx h
      have h3 := b.injOn_Ico (-(1 / 2)) ⟨by linarith [h2.1], by linarith [h2.2]⟩
        ⟨hy.1, by linarith [hy.2]⟩ (h.trans h'.symm)
      exact (h2.1.trans_le h3.le).not_ge hy.2)
    (fun t ht => by simpa using hp _ t ht 1) (hp _) (hxc.imp fun t ht => ⟨x, hx, ht.symm⟩)
    (hyc.imp fun t ht => ⟨y, hy, ht.symm⟩)
  refine ⟨x, hin hx hs, y, hy, s, t, hst, hts, hs, ht, fun u hu ⟨θ, hθ⟩ => ?_⟩
  refine disjoint_left.1 hfree hu ?_
  have hbp : ∀ n : ℤ, b (θ + n) = c u := fun n => by
    simpa using (b.periodic.int_mul n θ).trans hθ
  rcases le_or_gt (Int.fract θ) (1 / 2) with h | h
  · refine .inl ⟨_, ⟨Int.fract_nonneg θ, h⟩, ?_⟩
    rw [← hbp (-⌊θ⌋), Int.cast_neg, ← sub_eq_add_neg, Int.fract]
  · refine .inr ⟨Int.fract θ - 1, ⟨by linarith, by linarith [Int.fract_lt_one θ]⟩, ?_⟩
    rw [← hbp (-⌊θ⌋ - 1), Int.fract]
    push_cast
    ring_nf

/-- **A circle that crosses a closed set once**, in the coordinates of a band. -/
private theorem exists_crossing_of_band (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {S : Set F} (hS : IsClosed S) (hc : IsPreconnected Sᶜ)
    (hcore : ∀ x, e (x, 0) ∈ S) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 6))
    (hloc : ∀ z : ℝ × ℝ, |z.1| ≤ 2 * ρ → |z.2| ≤ 2 * ρ → e z ∈ S → z.2 = 0) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, (he.parallel 0).IsTransverse d ∧ S ∩ d.range = {e (ρ, 0)} := by
  have hρ0 := hρ.1
  have hb := he.comp_circleBand (0, 0) (k := ρ / 2) (by positivity)
    (by rw [abs_of_pos (by positivity)]; linarith [hρ.2])
  set b := hb.parallel 0
  have hbf : ∀ t, b t = e (ρ * cos (2 * π * t), ρ * sin (2 * π * t)) := fun t => by
    change e ((0, 0) + (ρ / 2) • CircleBand.band 2 (t, 0)) = _
    simp [CircleBand.band, CircleBand.radius]
    ring_nf
  obtain ⟨c, hcV, hbc, hin, w, hw, hwD⟩ := exists_bridge o he hS hc hρ hloc b
  have hba : ∀ t, b t ∈ S ↔ sin (2 * π * t) = 0 := fun t => by
    rw [hbf]
    refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]; exact hcore _⟩
    have hle : ∀ x : ℝ, |x| ≤ 1 → |ρ * x| ≤ 2 * ρ := fun x hx => by
      rw [abs_mul, abs_of_pos hρ0]
      nlinarith
    exact (mul_eq_zero.1 (hloc _ (hle _ (abs_cos_le_one _)) (hle _ (abs_sin_le_one _))
      h)).resolve_left hρ0.ne'
  have hab : (he.parallel 0).IsTransverse b := (he.isTransverse_parallel_iff b 0).2 fun t _ ht => by
    have hd : HasDerivAt (fun u => ρ * sin (2 * π * u)) (ρ * (cos (2 * π * t) * (2 * π))) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul ρ
    simp only [hbf, he.bandHeight_apply] at ht ⊢
    rw [hd.deriv]
    refine mul_ne_zero hρ0.ne' (mul_ne_zero (fun h => ?_) two_pi_pos.ne')
    have := sin_sq_add_cos_sq (2 * π * t)
    simp [h, (mul_eq_zero.1 ht).resolve_left hρ0.ne'] at this
  -- the circle meets both halves of the round one
  have hhit : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ x ∈ Icc (0 : ℝ) (1 / 2), b (σ * x) ∈ c.range := by
    intro σ hσ
    obtain ⟨z, hz, hzσ, hzc⟩ := hin σ hσ
    obtain ⟨θ, hθ, ht⟩ := he.exists_mem_semicircle hρ0.le
      (isPreconnected_range c.contMDiff_toFun.continuous) (fun x h => hcV h (hcore x)) σ hz hzσ hzc
      hw hwD
    rw [← hbf] at ht
    have h1 := fract_mem_Ioo_of_sin_pos (x := σ * θ) (by
      rcases hσ with rfl | rfl <;> simpa using hθ)
    have hbp : ∀ n : ℤ, b (θ + n) = b θ := fun n => by simpa using b.periodic.int_mul n θ
    refine ⟨_, Ioo_subset_Icc_self h1, ?_⟩
    rcases hσ with rfl | rfl
    · rwa [show 1 * Int.fract (1 * θ) = θ + (-⌊1 * θ⌋ : ℤ) by
        push_cast; linarith [Int.fract_add_floor (1 * θ)], hbp]
    · rwa [show -1 * Int.fract (-1 * θ) = θ + ⌊-1 * θ⌋ by
        linarith [Int.fract_add_floor (-1 * θ)], hbp]
  obtain ⟨x, hx, hxc⟩ := hhit 1 (.inl rfl)
  obtain ⟨y, hy, hyc⟩ := hhit (-1) (.inr rfl)
  have hoff : ∀ {x}, sin (2 * π * x) = 0 → b x ∉ c.range := fun h h' => hcV h' ((hba _).2 h)
  obtain ⟨x₁, hx₁, x₀, hx₀, t₀, t₁, h01, h10, e₁, e₀, hfree⟩ := exists_arc (hoff (by simp))
    (hoff (by rw [mul_one_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sin_pi])) hx
    (by rwa [one_mul] at hxc) (y := -y) ⟨neg_le_neg hy.2, neg_nonpos.2 hy.1⟩
    (by rwa [neg_one_mul] at hyc)
  obtain ⟨d, -, hdN, hdt⟩ := exists_surgery o isOpen_univ (subset_univ _) (subset_univ _) hbc
    (x₀ := x₀) (x₁ := x₁) (φ₀ := t₁) (φ₁ := t₀) (hx₀.2.trans_lt hx₁.1)
    (by linarith [hx₀.1, hx₁.2]) h01.ne' (by rw [abs_sub_lt_iff]; constructor <;> linarith) e₀ e₁
    (fun t ht => hfree t (by rwa [uIoo_of_gt h01] at ht)) hS.isOpen_compl
    (e₀ ▸ hcV ⟨t₁, rfl⟩) (e₁ ▸ hcV ⟨t₀, rfl⟩)
  have hpS : (he.parallel 0).range ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact hcore t
  have h0 : b 0 = e (ρ, 0) := by simp [hbf]
  refine ⟨d, (hdt _ (disjoint_compl_right_iff_subset.2 hpS) hab.symm
    (SimpleClosedCurve.isTransverse_of_disjoint (disjoint_left.2 fun x hx hx' =>
      hcV hx (hpS hx')))).symm, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxS, hxd⟩
    obtain ⟨⟨y, hy, rfl⟩ | ⟨y, -, rfl⟩, -⟩ := hdN.le ⟨hxd, fun h => h hxS⟩
    · have h1 := (sin_eq_zero_iff_of_lt_of_lt (x := 2 * π * y)
        (by nlinarith [hy.1, hx₀.1, pi_pos]) (by nlinarith [hy.2, hx₁.2, pi_pos])).1 ((hba y).1 hxS)
      rw [show y = 0 by simpa [pi_ne_zero] using h1]
      exact h0
    · exact absurd hxS (hcV ⟨y, rfl⟩)
  · rintro _ rfl
    refine ⟨hcore ρ, (hdN.ge ⟨.inl ⟨0, ⟨hx₀.2.lt_of_ne fun h => ?_, hx₁.1⟩, h0⟩,
      fun h => h (hcore ρ)⟩).1⟩
    exact hoff (x := x₀) (by simp [h]) ⟨t₁, e₀.symm⟩

/-- **A circle that crosses a closed set once.** When near a point of the circle `a` a closed set
is this circle, and it does not separate the surface, some circle crosses the set in the point
alone. -/
theorem exists_crossing (o : ManifoldOrientation (𝓡 2) F) {S : Set F} (hS : IsClosed S)
    (hc : IsPreconnected Sᶜ) {a : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ S) {s : ℝ}
    (hs : a s ∉ closure (S \ a.range)) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, a.IsTransverse d ∧ S ∩ d.range = {a s} := by
  obtain ⟨e, he, hcore, -⟩ := a.exists_band_subset o isOpen_univ (subset_univ _)
  obtain ⟨ε, hε, hN⟩ := Metric.isOpen_iff.1 (isClosed_closure.isOpen_compl.preimage
    he.contMDiff.continuous) (s, 0) (by rwa [mem_preimage, hcore])
  set ρ := min (1 / 12) (ε / 4)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 12 := min_le_left _ _
  have hρ2 : ρ ≤ ε / 4 := min_le_right _ _
  have he' := isAnnularBand_comp_add he (s - ρ)
  have hpar : a.range = (he'.parallel 0).range := by
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩
    · refine ⟨t - (s - ρ), ?_⟩
      change e ((t - (s - ρ), 0) + (s - ρ, 0)) = a t
      rw [Prod.mk_add_mk, sub_add_cancel, add_zero, hcore]
    · refine ⟨t + (s - ρ), ?_⟩
      change a _ = e ((t, 0) + (s - ρ, 0))
      rw [Prod.mk_add_mk, add_zero, hcore]
  obtain ⟨d, hd, hSd⟩ := exists_crossing_of_band o he' hS hc (fun x => ha (hpar.ge ⟨x, rfl⟩))
    (ρ := ρ) ⟨hρ, by linarith⟩ fun z h1 h2 hz => by
      have h3 : e (z + (s - ρ, 0)) ∈ a.range := by
        refine by_contra fun h => hN ?_ (subset_closure ⟨hz, h⟩)
        rw [mem_ball_iff_norm]
        obtain ⟨h4, h5⟩ := abs_le.1 h1
        refine max_lt (abs_lt.2 ?_) (abs_lt.2 ?_)
        · constructor <;> simp <;> linarith
        · obtain ⟨h4, h5⟩ := abs_le.1 h2
          constructor <;> simp <;> linarith
      obtain ⟨t, ht⟩ := h3
      simpa using (he.injective_mod _ (t, 0) (ht.symm.trans (hcore t).symm)).1
  refine ⟨d, hd.of_range_eq hpar rfl, hSd.trans (congrArg _ ?_)⟩
  change e ((ρ, 0) + (s - ρ, 0)) = a s
  rw [Prod.mk_add_mk, add_sub_cancel, add_zero, hcore]

end FurtherProofs.FloerNaturality

end
