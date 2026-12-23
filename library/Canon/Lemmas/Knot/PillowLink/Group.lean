/-
The group of Schubert's two-bridge link.
-/
import Canon.Knot.Complement
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.FundamentalGroup.UnionRelator
import Canon.Lemmas.Knot.PillowLink.Word
import Canon.Published3.Knot.TwoBridgePair

/-!
# The group of Schubert's two-bridge link

The complement of Schubert's normal form is the union of an upper part, whose group is free on the
meridians of the two bridges, and of a simply connected lower part.  Their overlap has one closed
curve, which runs half way between the two lower arcs.  So the group of the link has two generators
and one relation.

## Main definitions and results

* `Knot.PillowLink.bridgeLoop i`: the loop around a bridge.
* `Knot.PillowLink.presentation_arcs`: the group of the normal form.
* `Knot.IsSchubertTwoBridge.exists_presentation`: the group of the link `b(p, m)`.
* `Knot.IsSchubertTwoBridge.exists_isTwoBridgePair`: for a knot it has the presentation
  `⟨a, b | w a = b w⟩`.
-/

open Real Set Metric Function Knot.TwoBridgeCover FundamentalGroup MulOpposite
open scoped Manifold unitInterval Topology

noncomputable section

namespace Knot.PillowLink

/-! ### The meridians of the bridges -/

/-- The circle through the upper pole around the middle of a bridge. -/
def bridgeCircle (i : Fin 2) : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun s := ⟨!₂[0, sgn i * ((1 - cos s) / 2), (1 + cos s) / 2, sgn i * (sin s / √2)],
    mem_sphere_four (by
      have h := sgn_sq i
      have h2 := sq_sqrt (zero_le_two (α := ℝ))
      rw [mul_pow, mul_pow, h, div_pow (sin s), h2]
      linear_combination sin_sq_add_cos_sq s / 2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    fin_cases j
    exacts [continuous_const, by fun_prop, by fun_prop, by fun_prop]

/-- The circle around a bridge lies in the upper part, except for its farthest point. -/
theorem bridgeCircle_mem (i : Fin 2) (s : ℝ) (hs : cos s ≠ -1) :
    bridgeCircle i s ∈ part 1 (Homeomorph.refl _) := by
  have h1 : 0 < 1 * (bridgeCircle i s).1 2 := by
    have : (bridgeCircle i s).1 2 = (1 + cos s) / 2 := rfl
    rw [this]
    have := (neg_one_le_cos s).lt_of_ne' hs
    linarith
  by_cases h : sin s = 0
  · refine .inl ⟨h1, ?_⟩
    have hc : cos s = 1 := (sin_eq_zero_iff_cos_eq.1 h).resolve_right hs
    have e : shadow (bridgeCircle i s) = 0 := by
      ext j
      fin_cases j <;> simp [shadow, bridgeCircle, hc, h]
    simp [e, TwoBridgeCover.gauge, gaugeSq]
  · refine .inr ⟨fun hw => h ?_, .inl h1⟩
    have h3 : sgn i * (sin s / √2) = 0 := (mem_wall_refl_iff.1 hw).1
    have hi : sgn i ≠ 0 := fun h0 => by simpa [h0] using sgn_sq i
    simpa [hi] using h3

/-- The farthest point of the circle around a bridge lies in the cap beneath it. -/
theorem bridgeCircle_mem_cap (i : Fin 2) {s : ℝ} (hs : cos s = -1) : bridgeCircle i s ∈ cap i := by
  change 1 < √2 * (sgn i * (sgn i * ((1 - cos s) / 2)))
  rw [hs, ← mul_assoc (sgn i), ← sq, sgn_sq]
  simpa using one_lt_sqrt_two

/-- The circle around a bridge runs through the upper part and a cap. -/
theorem bridgeCircle_mem_upper (i : Fin 2) (s : ℝ) : bridgeCircle i s ∈ upper := by
  by_cases hs : cos s = -1
  · exact .inr (mem_iUnion.2 ⟨i, bridgeCircle_mem_cap i hs⟩)
  · exact .inl (bridgeCircle_mem i s hs)

variable {Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ}

/-- The circle around a bridge passes once beneath it. -/
theorem IsCrossing.bridgeCircle_cross (h : IsCrossing Ψ) (i : Fin 2) :
    Ψ _ _ (arcPath (bridgeCircle i) 0 (2 * π)) = op (FreeGroup.of i) := by
  have hi := sgn_sq i
  have e : ∀ s, sgn i * (bridgeCircle i s).1 3 = sin s / √2 := fun s => by
    change sgn i * (sgn i * (sin s / √2)) = _
    rw [← mul_assoc, ← sq, hi, one_mul]
  have := h.arcPath_cross (bridgeCircle_mem_upper i) (a := 0) (b := 2 * π) (k := π) (n := 1) pi_pos
    (by linarith [pi_pos]) (fun s hs hsk => bridgeCircle_mem i s fun hc => ?_)
    (bridgeCircle_mem_cap i cos_pi) (.inl rfl) ?_ ?_
  · rwa [zpow_one] at this
  · obtain ⟨k, hk⟩ := cos_eq_neg_one_iff.1 hc
    have h1 : (k : ℝ) < 1 := by nlinarith [hs.2, pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [hs.1, pi_pos]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    exact hsk (by rw [← hk, (by omega : k = 0), Int.cast_zero, zero_mul, add_zero])
  · filter_upwards [Ioo_mem_nhdsLT pi_pos] with s hs
    rw [e, Int.cast_one, one_mul]
    exact div_pos (sin_pos_of_pos_of_lt_pi hs.1 hs.2) (by positivity)
  · filter_upwards [Ioo_mem_nhdsGT (show π < 2 * π by linarith [pi_pos])] with s hs
    rw [e, Int.cast_one, neg_one_mul, ← neg_div, ← sin_sub_pi]
    exact div_pos (sin_pos_of_pos_of_lt_pi (sub_pos.2 hs.1) (by linarith [hs.2])) (by positivity)

/-- The circle around a bridge starts from the upper pole. -/
theorem bridgeCircle_eq_pole (i : Fin 2) {s : ℝ} (hs : cos s = 1) :
    bridgeCircle i s = pole 1 (one_pow 2) := by
  have h : sin s = 0 := sin_eq_zero_iff_cos_eq.2 (.inl hs)
  refine Subtype.ext ?_
  ext j
  fin_cases j <;> simp [bridgeCircle, pole, hs, h]

/-- The loop at the upper pole that runs once around a bridge. -/
def bridgeLoop (i : Fin 2) : Path (pole 1 (one_pow 2)) (pole 1 (one_pow 2)) where
  toFun t := bridgeCircle i (2 * π * t)
  continuous_toFun := by fun_prop
  source' := bridgeCircle_eq_pole i (by simp)
  target' := bridgeCircle_eq_pole i (by simp)

/-- The loop around a bridge runs through the upper part and a cap. -/
theorem bridgeLoop_mem_upper (i : Fin 2) (t : I) : bridgeLoop i t ∈ upper :=
  bridgeCircle_mem_upper i _

/-- The loop around a bridge is the generator of the bridge. -/
theorem IsCrossing.bridgeLoop_cross (h : IsCrossing Ψ) (i : Fin 2) :
    Ψ _ _ (bridgeLoop i) = op (FreeGroup.of i) := by
  rw [← h.bridgeCircle_cross i]
  refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => congrArg (bridgeCircle i) ?_
  ring

variable {Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {p m : ℕ} {b d : ℤ}

/-- The class of the curve half way between the lower arcs. -/
theorem exists_representsLoop_midline (hΓ : IsExactTorusMap Γ m b p d) (hp : 0 < p) (hm : Odd m)
    (hpm : p.Coprime m) (h : IsCrossing Ψ)
    {ψ : FundamentalGroup ↥upper ⟨pole 1 (one_pow 2), pole_mem_upper⟩ ≃* FreeGroup (Fin 2)}
    (hψ : ∀ (l : Path (pole 1 (one_pow 2)) (pole 1 (one_pow 2))) (hl : ∀ t, l t ∈ upper),
      ψ (VanKampen.loopClass pole_mem_upper l hl) = (Ψ _ _ l).unop)
    (c : C(Circle, ↥upper)) (hc : ∀ s : ℝ, (c (Circle.exp (2 * π * s))).1 =
      midline p m (2 * p * s - 2⁻¹)) :
    ∃ r, RepresentsLoop r c ∧
      ψ r = Published3.twoBridgeWord p m * (FreeGroup.of (side p))⁻¹ *
        (Published3.twoBridgeWord p m)⁻¹ * FreeGroup.of 1 := by
  have h1 : (c 1).1 ∈ part 1 (Homeomorph.refl _) := by
    have := hc 0
    rw [mul_zero, Circle.exp_zero, mul_zero, zero_sub] at this
    rw [this]
    refine midline_mem_part hΓ hp ?_
    rw [mul_neg, sin_neg, ← div_eq_mul_inv, sin_pi_div_two]
    norm_num
  have hj := (isSimplyConnected_part (one_pow 2)).isPathConnected.joinedIn _
    (pole_mem_part (one_pow 2)) _ h1
  let l' : Path (⟨pole 1 (one_pow 2), pole_mem_upper⟩ : ↥upper) (c 1) :=
    hj.somePath.subtypeMk fun t => .inl (hj.somePath_mem t)
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap (l'.trans ((circleLoop c).trans l'.symm))
  refine ⟨_, representsLoop_iff_exists_homotopic.2 ⟨_, ℓ, rfl, fun t => (hℓ t).symm,
    homotopic_of_conj l' (circleLoop c) hℓ fun _ => rfl⟩, ?_⟩
  set A : Path (c 1).1 (c 1).1 := (circleLoop c).map continuous_subtype_val
  have hA : ∀ t, A t ∈ upper := fun t => (circleLoop c t).2
  have hl : ∀ t, hj.somePath t ∈ upper := fun t => .inl (hj.somePath_mem t)
  have e : l'.trans ((circleLoop c).trans l'.symm) =
      (hj.somePath.trans (A.trans hj.somePath.symm)).subtypeMk
        (Path.trans_mem hl (Path.trans_mem hA (Path.symm_mem hl))) := by
    rw [Path.subtypeMk_trans _ _ hl (Path.trans_mem hA (Path.symm_mem hl)),
      Path.subtypeMk_trans _ _ hA (Path.symm_mem hl), Path.subtypeMk_symm _ hl]
    rfl
  have hΨA : Ψ _ _ A = Ψ _ _ (arcPath (midline p m) (-2⁻¹) (2 * p - 2⁻¹)) :=
    VanKampen.congr_of_forall_eq Ψ _ _ fun t => (hc t).trans (congrArg (midline p m) (by ring))
  rw [e]
  refine (hψ _ _).trans ?_
  rw [h.mul _ _ hl (Path.trans_mem hA (Path.symm_mem hl)), h.mul _ _ hA (Path.symm_mem hl),
    h.eq_one _ hj.somePath_mem, h.eq_one _ (Path.symm_mem hj.somePath_mem), one_mul, mul_one, hΨA,
    h.midline_word hΓ hp hm hpm, MulOpposite.unop_op]

/-- The upper part and the caps form an open set. -/
theorem isOpen_upper : IsOpen upper := (isOpen_part 1).union (isOpen_iUnion isOpen_cap)

/-- The upper part and the caps are path connected. -/
theorem isPathConnected_upper : IsPathConnected upper := by
  have hp := (isSimplyConnected_part (Γ := Homeomorph.refl _) (one_pow 2)).isPathConnected
  refine ⟨_, pole_mem_upper, fun {x} hx => ?_⟩
  rcases hx with hx | hx
  · exact (hp.joinedIn _ (pole_mem_part _) _ hx).mono subset_union_left
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨y, hy⟩ := (isSimplyConnected_halfCap (one_pow 2) i).nonempty
    have hy' : y ∈ cap i ∩ part 1 (Homeomorph.refl _) := cap_inter_part i ▸ .inl hy
    exact ((hp.joinedIn _ (pole_mem_part _) _ hy'.2).mono subset_union_left).trans
      (((isSimplyConnected_cap i).isPathConnected.joinedIn _ hy'.1 _ hi).mono
        ((subset_iUnion cap i).trans subset_union_right))

/-- The middle curve is continuous. -/
theorem continuous_core : Continuous (core Γ) :=
  continuous_equator.comp (Γ.continuous.comp (continuous_pillow.comp (Continuous.prodMk_left _)))

/-- The overlap is path connected. -/
theorem isPathConnected_overlap (hΓ : MapsTo Γ.symm corners corners) :
    IsPathConnected {z | z ∉ wall Γ ∧ 1 < gauge (shadow z)} := by
  let c : C(Circle, ↥{z | z ∉ wall Γ ∧ 1 < gauge (shadow z)}) :=
    ⟨fun w => ⟨core Γ w, core_mem hΓ w⟩, continuous_core.subtype_mk _⟩
  refine ⟨_, core_mem hΓ 1, fun {z} hz => ?_⟩
  obtain ⟨β, ⟨H⟩⟩ := exists_homotopic_core hΓ subset_rfl c (fun _ => rfl)
    (ContinuousMap.const Circle ⟨z, hz⟩) fun _ => hz
  have h : Joined (c 1) ⟨z, hz⟩ :=
    .trans ⟨(PathConnectedSpace.somePath 1 (β 1)).map c.continuous⟩ ⟨(H.evalAt 1).symm⟩
  exact (joinedIn_iff_joined _ _).2 h

/-- A word and a conjugate of its inverse have the same normal closure. -/
theorem normalClosure_relator {G : Type*} [Group G] (w x y : G) :
    Subgroup.normalClosure {w * x * (y * w)⁻¹} = Subgroup.normalClosure {w * x⁻¹ * w⁻¹ * y} := by
  refine le_antisymm (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
    (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
  · have e : w * x * (y * w)⁻¹ = y * (w * x⁻¹ * w⁻¹ * y)⁻¹ * y⁻¹ := by group
    rw [e]
    exact Subgroup.normalClosure_normal.conj_mem _
      (inv_mem (Subgroup.subset_normalClosure (mem_singleton _))) y
  · have e : w * x⁻¹ * w⁻¹ * y = y⁻¹ * (w * x * (y * w)⁻¹)⁻¹ * y⁻¹⁻¹ := by group
    rw [e]
    exact Subgroup.normalClosure_normal.conj_mem _
      (inv_mem (Subgroup.subset_normalClosure (mem_singleton _))) y⁻¹

/-- The presentation of the group of a space that is the union of the upper and the lower part. -/
theorem presentation_of_union (hΓ : IsExactTorusMap Γ m b p d) (hp : 0 < p)
    (hm : Odd m) (hpm : p.Coprime m) {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hW : upper ∪ part (-1) Γ = W) (h0 : pole 1 (one_pow 2) ∈ W) (hl : ∀ i t, bridgeLoop i t ∈ W) :
    Surjective (FreeGroup.lift fun i => VanKampen.loopClass h0 (bridgeLoop i) (hl i)) ∧
      (FreeGroup.lift fun i => VanKampen.loopClass h0 (bridgeLoop i) (hl i)).ker =
        Subgroup.normalClosure {Published3.twoBridgeWord p m * FreeGroup.of (side p) *
          (FreeGroup.of 1 * Published3.twoBridgeWord p m)⁻¹} := by
  subst hW
  obtain ⟨ψ, Ψ, hΨ, hψ⟩ := exists_isCrossing
  have hcor := mapsTo_corners_symm hΓ
  have hinter : upper ∩ part (-1) Γ = {z | z ∉ wall Γ ∧ 1 < gauge (shadow z)} := inter_lower
  have hOs := isSimplyConnected_part (Γ := Γ) neg_one_sq
  let j : FundamentalGroup ↥upper ⟨pole 1 (one_pow 2), pole_mem_upper⟩ →*
      FundamentalGroup ↥(upper ∪ part (-1) Γ) ⟨pole 1 (one_pow 2), h0⟩ :=
    map (ContinuousMap.inclusion subset_union_left) _
  have hj : Surjective j := surjective_map_inclusion_union isOpen_upper (isOpen_part _) hOs
    (hinter ▸ isPathConnected_overlap hcor) _
  have hmem : ∀ w, core Γ w ∈ upper ∩ part (-1) Γ := fun w => hinter ▸ core_mem hcor w
  -- the half-way curve, from the height `-1 / 2`
  set ω : Circle := Circle.exp (π * ((-2⁻¹ - d * 2⁻¹) / p)) with hω
  let c : C(Circle, ↥upper) := ⟨fun w => ⟨core Γ (w * ω), (hmem _).1⟩,
    (continuous_core.comp (continuous_mul_const ω)).subtype_mk _⟩
  obtain ⟨r, hr, hψr⟩ := exists_representsLoop_midline hΓ hp hm hpm hΨ hψ c fun s => by
    rw [midline_eq_core hΓ hp]
    change core Γ (Circle.exp _ * ω) = _
    rw [hω, ← Circle.exp_add]
    congr 2
    field_simp
    ring
  have hker : j.ker = Subgroup.normalClosure {r} :=
    ker_map_inclusion_union isOpen_upper (isOpen_part _) isPathConnected_upper hOs c
      (fun w => (hmem _).2) (fun γ hγ => by
        obtain ⟨β, hβ⟩ := exists_homotopic_core hcor (hinter ▸ inter_subset_left)
          ⟨fun w => ⟨core Γ w, (hmem w).1⟩, continuous_core.subtype_mk _⟩ (fun _ => rfl) γ fun w =>
            (hinter ▸ ⟨(γ w).2, hγ w⟩ : (γ w).1 ∈ {z | z ∉ wall Γ ∧ 1 < gauge (shadow z)})
        refine ⟨⟨fun w => β w * ω⁻¹, (continuous_mul_const _).comp β.continuous⟩, ?_⟩
        convert hβ using 1
        exact ContinuousMap.ext fun w => Subtype.ext
          (congrArg (core Γ) (inv_mul_cancel_right (β w) ω))) hr
  have hlift : (FreeGroup.lift fun i => VanKampen.loopClass h0 (bridgeLoop i) (hl i)) =
      j.comp (ψ.symm : FreeGroup (Fin 2) →* _) := FreeGroup.ext_hom _ _ fun i => by
    have e : ψ.symm (FreeGroup.of i) =
        VanKampen.loopClass pole_mem_upper (bridgeLoop i) (bridgeLoop_mem_upper i) := by
      rw [MulEquiv.symm_apply_eq, hψ, hΨ.bridgeLoop_cross]
      rfl
    rw [FreeGroup.lift_apply_of]
    exact (congrArg j e).symm
  rw [hlift]
  refine ⟨hj.comp ψ.symm.surjective, ?_⟩
  rw [normalClosure_relator, ← hψr, MonoidHom.ker_comp_mulEquiv, hker,
    Subgroup.map_normalClosure _ _ ψ.surjective, image_singleton]
  rfl

/-- The circles around the bridges avoid the four arcs. -/
theorem bridgeCircle_mem_compl (p : ℕ) (q : ℤ) (i : Fin 2) (s : ℝ) :
    bridgeCircle i s ∈ (arcs p q)ᶜ := by
  have hi := sgn_sq i
  have h2 : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, sq_sqrt zero_le_two]
  have hs := sin_sq_add_cos_sq s
  have e1 : (bridgeCircle i s).1 1 ^ 2 = (1 - cos s) ^ 2 / 4 := by
    change (sgn i * ((1 - cos s) / 2)) ^ 2 = _
    rw [mul_pow, hi]
    ring
  have e3 : (bridgeCircle i s).1 3 ^ 2 = sin s ^ 2 / 2 := by
    change (sgn i * (sin s / √2)) ^ 2 = _
    rw [mul_pow, hi, div_pow, sq_sqrt zero_le_two, one_mul]
  have f1 : ∀ ε x y, pillowPoint ε x y 1 ^ 2 = cos (π * y) ^ 2 / 2 := fun ε x y => by
    change ((√2)⁻¹ * cos (π * y)) ^ 2 = _
    rw [mul_pow, h2]
    ring
  rintro ⟨t, -, k, hk, h | h⟩
  · have hk0 : sin (π * k) = 0 := by rcases hk with rfl | rfl <;> simp
    have hk1 := sin_sq_add_cos_sq (π * k)
    rw [hk0] at hk1
    have h3 : pillowPoint 1 t k 3 = 0 := by simp [pillowPoint, hk0]
    rw [h, f1] at e1
    rw [h, h3] at e3
    nlinarith
  · have h4 : (bridgeCircle i s).1 2 ≤ 0 := by
      rw [h]
      change (√2)⁻¹ * (-1 * √_) ≤ 0
      have := mul_nonneg (inv_nonneg.2 (sqrt_nonneg 2)) (sqrt_nonneg
        (1 - (cos (π * (q * t)) * cos (π * (p * t + k))) ^ 2))
      linarith
    have h5 : (1 + cos s) / 2 ≤ 0 := h4
    rw [h, f1, le_antisymm (by linarith) (neg_one_le_cos s)] at e1
    nlinarith [sin_sq_add_cos_sq (π * (p * t + k))]

/-- The upper pole is not on the arcs. -/
theorem pole_mem_compl (p : ℕ) (q : ℤ) : pole 1 (one_pow 2) ∈ (arcs p q)ᶜ :=
  bridgeCircle_eq_pole 0 cos_zero ▸ bridgeCircle_mem_compl p q 0 0

/-- The class of the loop around a bridge in the complement of Schubert's normal form. -/
def bridgeClass (p : ℕ) (q : ℤ) (i : Fin 2) :
    FundamentalGroup ↥(arcs p q)ᶜ ⟨pole 1 (one_pow 2), pole_mem_compl p q⟩ :=
  VanKampen.loopClass _ (bridgeLoop i) fun _ => bridgeCircle_mem_compl p q i _

/-- **The group of Schubert's normal form.** -/
theorem presentation_arcs (hp : 0 < p) (hm : Odd m) (hpm : p.Coprime m) :
    IsPathConnected (arcs p m)ᶜ ∧ Surjective (FreeGroup.lift (bridgeClass p m)) ∧
      (FreeGroup.lift (bridgeClass p m)).ker =
        Subgroup.normalClosure {Published3.twoBridgeWord p m * FreeGroup.of (side p) *
          (FreeGroup.of 1 * Published3.twoBridgeWord p m)⁻¹} := by
  obtain ⟨b, d, hbd, hb⟩ : ∃ b d : ℤ, m * d - b * p = 1 ∧ Even b := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hpm
    rcases Int.even_or_odd u with hu | hu
    · exact ⟨-u, v, by linear_combination huv, hu.neg⟩
    · exact ⟨-u + m, v + p, by linear_combination huv, hu.neg.add_odd (by exact_mod_cast hm)⟩
  obtain ⟨Γ, hΓ, -⟩ := exists_isExactTorusMap hbd
  have hW : upper ∪ part (-1) Γ = (arcs p m)ᶜ := compl_arcs hΓ hb
  refine ⟨?_, presentation_of_union hΓ hp hm hpm hW _ _⟩
  rw [← hW]
  exact isPathConnected_upper.union (isSimplyConnected_part neg_one_sq).isPathConnected
    (by
      have : upper ∩ part (-1) Γ = _ := inter_lower
      rw [this]
      exact ⟨_, core_mem (mapsTo_corners_symm hΓ) 1⟩)

/-- **The group of a set in Schubert's normal form.** -/
theorem exists_presentation (hp : 0 < p) (hm : Odd m) (hpm : p.Coprime m)
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : g '' A = arcs p m) (x : ↥Aᶜ) :
    ∃ a : Fin 2 → FundamentalGroup ↥Aᶜ x,
      (∀ i, ∃ γ : C(Circle, ↥Aᶜ), RepresentsLoop (a i) γ ∧
        ∀ t : I, g (γ (Circle.exp (2 * π * t))) = bridgeLoop i t) ∧
      Surjective (FreeGroup.lift a) ∧ (FreeGroup.lift a).ker =
        Subgroup.normalClosure {Published3.twoBridgeWord p m * FreeGroup.of (side p) *
          (FreeGroup.of 1 * Published3.twoBridgeWord p m)⁻¹} := by
  obtain ⟨hc, hs, hk⟩ := presentation_arcs hp hm hpm
  let h : ↥(arcs p m)ᶜ ≃ₜ ↥Aᶜ := g.symm.subtype fun z => by
    rw [← hg, mem_compl_iff, mem_compl_iff, g.image_eq_preimage_symm]
    rfl
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  have : PathConnectedSpace ↥Aᶜ := h.surjective.pathConnectedSpace h.continuous
  let P := PathConnectedSpace.somePath (h ⟨pole 1 (one_pow 2), pole_mem_compl p m⟩) x
  let φ := (fundamentalGroupMulEquivOfPath P).toMonoidHom.comp
    (map (h : C(↥(arcs p m)ᶜ, ↥Aᶜ)) ⟨pole 1 (one_pow 2), pole_mem_compl p m⟩)
  have hφ : Bijective φ :=
    (fundamentalGroupMulEquivOfPath P).bijective.comp (map_homeomorph_bijective h _)
  have hlift : FreeGroup.lift (φ ∘ bridgeClass p m) = φ.comp (FreeGroup.lift (bridgeClass p m)) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  refine ⟨φ ∘ bridgeClass p m, fun i => ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_circleMap
      ((bridgeLoop i).subtypeMk fun _ => bridgeCircle_mem_compl p m i _)
    refine ⟨(h : C(↥(arcs p m)ᶜ, ↥Aᶜ)).comp γ, (representsLoop_mulEquivOfPath_iff P).2
      ((representsLoop_fromPath _ γ hγ).map _), fun t => ?_⟩
    change g (g.symm (γ _).1) = _
    rw [g.apply_symm_apply, hγ]
    rfl
  · rw [hlift]
    exact hφ.2.comp hs
  · rw [hlift, MonoidHom.ker_comp_of_injective _ _ hφ.1, hk]

end Knot.PillowLink

namespace Knot

variable {n p m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The group of Schubert's two-bridge link** `b(p, m)` is generated by oriented meridians
`b = a 0` and `a = a 1` of the two bridges, and all relations follow from one of them.  It is
`a w = w b` for odd `p` and `a w = w a` for even `p`, where `w = b^ε₁ a^ε₂ b^ε₃ ⋯` has `p - 1`
letters and `εⱼ = (-1)^⌊j m / p⌋`.  In the normal form, the meridians are two round circles through
the upper pole, each around the middle of one bridge. -/
theorem IsSchubertTwoBridge.exists_presentation (h : IsSchubertTwoBridge p m K) (hp : 0 < p)
    (x : ↥K.complement) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (a : Fin 2 → FundamentalGroup ↥K.complement x),
      (PreservesSphereOrientation g ∧ g '' K.carrier = schubertArcs p m ∧
        ∀ c ∈ ({0, 1} : Set ℝ), ∃ (i : Fin n) (θ : ℝ ≃o ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
          (g (K i (θ t))).1 = pillowcase 1 t c) ∧
      (∀ i, ∃ γ : C(Circle, ↥K.complement), RepresentsLoop (a i) γ ∧
        ∀ t : I, g (γ (Circle.exp (2 * π * t))) = PillowLink.bridgeLoop i t) ∧
      Surjective (FreeGroup.lift a) ∧ (FreeGroup.lift a).ker =
        Subgroup.normalClosure {Published3.twoBridgeWord p m *
          FreeGroup.of (if Even p then 1 else 0) *
            (FreeGroup.of 1 * Published3.twoBridgeWord p m)⁻¹} := by
  obtain ⟨hc, hq, g, hg⟩ := h
  obtain ⟨a, ha⟩ := PillowLink.exists_presentation hp (by exact_mod_cast hq)
    (Nat.isCoprime_iff_coprime.1 hc) (g := g) hg.2.1 x
  exact ⟨g, a, hg, ha⟩

/-- **The group of Schubert's two-bridge knot** `b(p, m)` has the presentation `⟨a, b | w a = b w⟩`
for the word of the knot. -/
theorem IsSchubertTwoBridge.exists_isTwoBridgePair (h : IsSchubertTwoBridge p m K) (hp : Odd p)
    (x : ↥K.complement) : ∃ a b : FundamentalGroup ↥K.complement x,
      Published3.IsTwoBridgePair (Published3.twoBridgeWord p m) a b := by
  obtain ⟨-, a, -, -, hs, hk⟩ := h.exists_presentation hp.pos x
  have e : ![a 0, a 1] = a := by
    ext i
    fin_cases i <;> rfl
  rw [if_neg (Nat.not_even_iff_odd.2 hp)] at hk
  exact ⟨a 0, a 1, by rw [Published3.IsTwoBridgePair, e]; exact ⟨hs, hk⟩⟩

end Knot
