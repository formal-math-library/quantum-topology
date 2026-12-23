/-
The regions of a drawing in the sectors at its crossings.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.FaceRegion
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree
import Canon.Lemmas.Diagram.Raw.Drawing.SquareArcs

/-!
# Sectors at a crossing

Near a crossing of a drawing the two branches stay in thin cones about their tangents.  So the
points in the sector between a dart and the next one lie in the region on the right of the next one,
and a function that is locally constant off the drawing has one value for every dart, the same
for the darts of a face.

## Main results

* `FurtherProofs.HaydenSundberg.exists_forall_ne_of_hasDerivAt`: a curve avoids a cone about a
  transversal direction.
* `FurtherProofs.HaydenSundberg.eventually_mem_sector`: the sector before a dart.
* `FurtherProofs.HaydenSundberg.exists_dartValue`: the values of a locally constant function.
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The coordinates of a curve with respect to its tangent and a transversal direction. -/
theorem exists_coords_of_hasDerivAt {β : ℝ → ℂ} {u v : ℂ} (hβ : HasDerivAt β u 0)
    (huv : cross u v ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ τ : ℝ, |τ| < η → ∃ p q : ℝ, β τ = β 0 + ((τ + p : ℝ) * u + q * v) ∧
      |p| ≤ δ * |τ| ∧ |q| ≤ δ * |τ| := by
  have hΔ : 0 < |cross u v| := abs_pos.2 huv
  set K := ‖u‖ + ‖v‖ + 1
  have hK : 0 < K := by positivity
  set ω := δ * |cross u v| / K
  have hω : ω * K = δ * |cross u v| := div_mul_cancel₀ _ hK.ne'
  have hω0 : 0 < ω := div_pos (mul_pos hδ hΔ) hK
  obtain ⟨η, hη, h⟩ := exists_norm_sub_le hβ hω0
  refine ⟨η, hη, fun τ hτ => ?_⟩
  have h1 := h τ hτ
  rw [zero_add] at h1
  set r := β τ - β 0 - τ * u with hr
  have hb : ∀ {w : ℂ} {x : ℝ}, ‖w‖ ≤ K → |x| ≤ ‖r‖ * ‖w‖ → |x / cross u v| ≤ δ * |τ| :=
    fun {w x} hw hx => by
      rw [abs_div, div_le_iff₀ hΔ]
      calc |x| ≤ ω * |τ| * K := hx.trans (mul_le_mul h1 hw (norm_nonneg _) (by positivity))
        _ = δ * |τ| * |cross u v| := by linear_combination |τ| * hω
  refine ⟨cross r v / cross u v, cross u r / cross u v, ?_,
    hb (w := v) (by simp only [K]; linarith [norm_nonneg u]) (abs_cross_le _ _),
    hb (w := u) (by simp only [K]; linarith [norm_nonneg v])
      ((abs_cross_le _ _).trans_eq (mul_comm _ _))⟩
  have h2 : (cross u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 huv
  push_cast
  field_simp
  linear_combination (cross u v : ℂ) * -hr + cross_smul_eq u v r

/-- **A curve avoids a cone about a transversal direction.** -/
theorem exists_forall_ne_of_hasDerivAt {β : ℝ → ℂ} {u v : ℂ} (hβ : HasDerivAt β u 0)
    (huv : cross u v ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ η > 0, ∀ a b τ : ℝ, |a| ≤ R * |b| → b ≠ 0 → |τ| < η → β τ ≠ β 0 + (a * u + b * v) := by
  obtain ⟨η, hη, h⟩ := exists_coords_of_hasDerivAt hβ huv (δ := 1 / (2 * (R + 1))) (by positivity)
  refine ⟨η, hη, fun a b τ hab hb hτ he => ?_⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := h τ hτ
  have h1 : (a : ℂ) * u + b * v = (τ + p : ℝ) * u + q * v := add_left_cancel (he.symm.trans hpq)
  have ha : a = τ + p := mul_right_cancel₀ huv (by
    have := congr_arg (cross · v) h1
    simpa only [cross_add_left, cross_real_mul_left, cross_self, mul_zero, add_zero] using this)
  have hb' : b = q := mul_right_cancel₀ huv (by
    have := congr_arg (cross u ·) h1
    simpa only [cross_add_right, cross_real_mul_right, cross_self, mul_zero, zero_add] using this)
  rw [← hb'] at hq
  have h2 : |τ| ≤ |a| + |p| := by
    rw [show τ = a - p by rw [ha, add_sub_cancel_right]]
    exact abs_sub _ _
  have h3 : (R + 1) * (1 / (2 * (R + 1)) * |τ|) = |τ| / 2 := by field_simp
  have h4 : |τ| = 0 := le_antisymm (by nlinarith) (abs_nonneg τ)
  rw [h4, mul_zero] at hq
  exact hb (abs_nonpos_iff.1 hq)

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- Near a crossing the drawing misses all cones about directions between those of the darts. -/
theorem exists_notMem_support (e : P.Dart) {R : ℝ} (hR : 0 ≤ R) :
    ∃ r > 0, ∀ a b : ℝ, ‖(a * A.dir e + b * A.dir (P.rot e) : ℂ)‖ < r → |a| ≤ R * |b| →
      |b| ≤ R * |a| → a ≠ 0 → b ≠ 0 →
      A.point e + (a * A.dir e + b * A.dir (P.rot e)) ∉ A.support := by
  have hΔ := A.cross_dir_pos e
  obtain ⟨η, hη, h⟩ := exists_forall_ne_of_hasDerivAt (A.hasDerivAt_branch e) hΔ.ne' hR
  obtain ⟨η', hη', h'⟩ := exists_forall_ne_of_hasDerivAt (A.hasDerivAt_branch (P.rot e))
    (v := A.dir e) (by rw [cross_swap]; exact neg_ne_zero.2 hΔ.ne') hR
  obtain ⟨r, hr, hnear⟩ := A.exists_branch_of_dist_lt e (lt_min hη hη')
  refine ⟨r, hr, fun a b hab h1 h2 ha hb hm => ?_⟩
  rcases hnear _ hm (by rwa [dist_eq_norm, add_sub_cancel_left]) with ⟨τ, hτ, he⟩ | ⟨τ, hτ, he⟩
  · refine h a b τ h1 hb (hτ.trans_le (min_le_left _ _)) ?_
    rw [mul_zero, add_zero]
    exact he.symm
  · refine h' b a τ h2 ha (hτ.trans_le (min_le_right _ _)) ?_
    rw [mul_zero, add_zero, ← he, ← A.point_rot e, add_comm (_ * A.dir e)]
    rfl

/-- **The sector before a dart** lies in the region on the right of the dart. -/
theorem eventually_mem_sector {e : P.Dart} {q : ℂ}
    (h : A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.rot e)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A.point e + ε * (a * A.dir e + b * A.dir (P.rot e)) ∈ connectedComponentIn A.supportᶜ q := by
  set u := A.dir e with hu
  set v := A.dir (P.rot e) with hv
  have hΔ : 0 < cross u v := A.cross_dir_pos e
  set l₀ := min (a / b) (1 / 4)
  set l₁ := max (a / b) 1
  have hl₀ : 0 < l₀ := lt_min (div_pos ha hb) (by norm_num)
  have hl₁ : 0 < l₁ := lt_max_of_lt_right one_pos
  obtain ⟨r, hr, hoff⟩ := exists_notMem_support (A := A) e (R := max l₁ l₀⁻¹)
    (hl₁.le.trans (le_max_left _ _))
  set K := l₁ * ‖u‖ + ‖v‖ + 1
  have hK : 0 < K := by positivity
  -- the truncated cone
  set T : Set ℂ := (fun s : ℝ × ℝ => A.point e + s.1 * (s.2 * u + v)) '' Ioo 0 (r / K) ×ˢ Icc l₀ l₁
  have hT : IsPreconnected T :=
    (((convex_Ioo _ _).prod (convex_Icc _ _)).isPreconnected).image _ (by fun_prop)
  have hTs : T ⊆ A.supportᶜ := by
    rintro _ ⟨⟨ε, l⟩, ⟨⟨hε, hεr⟩, hl, hl'⟩, rfl⟩
    have hl0 : 0 < l := hl₀.trans_le hl
    have h1 : (ε : ℂ) * (l * u + v) = (ε * l : ℝ) * u + ε * v := by
      push_cast
      ring
    show A.point e + ε * (l * u + v) ∉ A.support
    rw [h1]
    refine hoff (ε * l) ε ?_ ?_ ?_ (mul_pos hε hl0).ne' hε.ne'
    · rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have h2 : ‖(l : ℂ) * u + v‖ ≤ K := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
        have := mul_le_mul_of_nonneg_right hl' (norm_nonneg u)
        simp only [K]
        linarith
      exact (mul_le_mul_of_nonneg_left h2 hε.le).trans_lt ((lt_div_iff₀ hK).1 hεr)
    · rw [abs_mul, abs_of_pos hl0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hl'.trans (le_max_left _ _)) (abs_nonneg ε)
    · rw [abs_mul, abs_of_pos hl0]
      have h2 : 1 ≤ max l₁ l₀⁻¹ * l := by
        calc 1 = l₀⁻¹ * l₀ := (inv_mul_cancel₀ hl₀.ne').symm
          _ ≤ max l₁ l₀⁻¹ * l := mul_le_mul (le_max_right _ _) hl hl₀.le
            (hl₁.le.trans (le_max_left _ _))
      nlinarith [abs_nonneg ε]
  -- a point next to the branch of the next dart
  obtain ⟨Z, hZ, hZs, η, hη, hcor⟩ := A.exists_corner_region e
  obtain ⟨η', hη', hco⟩ := exists_coords_of_hasDerivAt (A.hasDerivAt_branch (P.rot e))
    (v := u) (by rw [cross_swap]; exact neg_ne_zero.2 hΔ.ne') (δ := 1 / 8) (by norm_num)
  have hvel : ∀ᶠ τ : ℝ in 𝓝 0, cross (o.sgn (P.rot e) *
      A.velocity (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * τ)) u < 0 := by
    refine (Continuous.continuousAt ?_).eventually (gt_mem_nhds ?_)
    · have := A.continuous_velocity (A.comp (P.rot e))
      simp only [cross]
      fun_prop
    · rw [mul_zero, add_zero]
      show cross v u < 0
      rw [cross_swap]
      exact neg_lt_zero.2 hΔ
  obtain ⟨τ, hτv, hτ0, hτ⟩ := ((hvel.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT (lt_min (lt_min hη hη') (lt_min (A.len_pos (P.rot e))
      (half_pos (div_pos hr hK)))))).exists
  simp only [lt_min_iff] at hτ
  obtain ⟨⟨hτη, hτη'⟩, hτl, hτr⟩ := hτ
  obtain ⟨ε, hε, hε0, hετ⟩ := ((h τ ⟨hτ0, hτl⟩ u hτv).and (Ioo_mem_nhdsGT hτ0)).exists
  have hZC := A.subset_component_of_mem hZ hZs (hcor τ ε hε0 hετ hτη).2 hε
  have hTC : T ⊆ connectedComponentIn A.supportᶜ q := by
    refine A.subset_component_of_mem hT hTs ?_
      (hZC (hcor τ (τ / 2) (half_pos hτ0) (half_lt_self hτ0) hτη).2)
    obtain ⟨x, y, hxy, hx, hy⟩ := hco τ (by rwa [abs_of_pos hτ0])
    rw [abs_of_pos hτ0, abs_le] at hx hy
    have hpos : 0 < τ + x := by linarith
    refine ⟨(τ + x, (τ / 2 + y) / (τ + x)), ⟨⟨hpos, by linarith⟩, ?_, ?_⟩, ?_⟩
    · exact (min_le_right _ _).trans ((le_div_iff₀ hpos).2 (by linarith))
    · exact ((div_le_iff₀ hpos).2 (by linarith)).trans (le_max_right _ _)
    · have h0 : ((τ + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      have h1 : A.curve (A.comp (P.rot e)) (A.par (P.rot e) + o.sgn (P.rot e) * 0) = A.point e := by
        rw [mul_zero, add_zero]
        exact A.point_rot e
      rw [h1] at hxy
      rw [hxy]
      push_cast at h0 ⊢
      field_simp
      ring
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / K / b := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [hlim, self_mem_nhdsWithin] with ε hε hε0
  refine hTC ⟨(ε * b, a / b), ⟨⟨mul_pos hε0 hb, (lt_div_iff₀ hb).1 hε⟩, min_le_left _ _,
    le_max_left _ _⟩, ?_⟩
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp

/-- A point of the arc of a dart and a direction to the right there. -/
theorem exists_cross_neg (d : P.Dart) : ∃ θ ∈ Ioo 0 (A.len d), ∃ w : ℂ,
    cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 := by
  refine ⟨A.len d / 2, ⟨half_pos (A.len_pos d), half_lt_self (A.len_pos d)⟩, ?_⟩
  set v : ℂ := o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * (A.len d / 2 : ℝ))
  have hv : v ≠ 0 := mul_ne_zero (by rcases o.sgn_eq_or d with h | h <;> simp [h])
    (A.velocity_ne_zero _ _)
  refine ⟨-(v * Complex.I), ?_⟩
  rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
  exact Complex.normSq_pos.2 hv

/-- **Every region lies on the right of a dart**, when the drawing is connected. -/
theorem exists_mem_isRightOf (hP : P.IsPieceMap fun _ : P.Crossing => ())
    [Nonempty P.Crossing] (hA : ∀ i, ∃ d, A.comp d = i) {x : ℂ} (hx : x ∉ A.support) :
    ∃ d, A.IsRightOf (connectedComponentIn A.supportᶜ x) d := by
  have c₀ : P.Crossing := Classical.arbitrary _
  let M : A.PartData Unit 0 := ⟨(fun _ => (), Fin.elim0), hP, fun _ => ⟨c₀, rfl⟩,
    fun i => i.elim0, fun _ i => i.elim0, fun i => i.elim0⟩
  have hM : ⋃ i, M.partSet i = A.support := by
    refine (iUnion_subset M.partSet_subset_support).antisymm ?_
    rintro _ ⟨i, t, rfl⟩
    exact mem_iUnion.2 (M.curve_mem_partSet (fun i => .inl (hA i)) i t)
  have hoff : ∀ i, x ∉ M.partSet i := fun i h => hx (M.partSet_subset_support i h)
  obtain ⟨d, -, hd⟩ := exists_rightWinding_eq hP c₀ (hoff (.inl ()))
  obtain ⟨q, hq⟩ := A.exists_isRightOf d
  refine ⟨d, ?_⟩
  obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) d
  obtain ⟨ε, hε, hεM, hεw⟩ :=
    ((hq _ hθ _ hw).and (M.eventually_partWinding_eq_sideValue hθ hw)).exists
  have h1 := M.mem_connectedComponentIn_of_partWinding_eq hoff hεM fun i => by
    rw [hεw]
    rcases i with i | i
    · refine hd.trans ?_
      unfold PartData.sideValue PlaneMap.nestedValue
      rw [Function.update_self]
    · exact i.elim0
  rw [hM] at h1
  rwa [connectedComponentIn_eq h1, ← connectedComponentIn_eq hε]

/-- **The values of a locally constant function** off a connected drawing: it has one value at
every dart, the same for the darts of a face, near a crossing the value in the sector before a
dart, and no other values. -/
theorem exists_dartValue {H : Type*} (hP : P.IsPieceMap fun _ : P.Crossing => ())
    [Nonempty P.Crossing] (hA : ∀ i, ∃ d, A.comp d = i) {G : ℂ → H}
    (hG : ∀ x y, JoinedIn A.supportᶜ x y → G x = G y) :
    ∃ g : P.Dart → H, (∀ d, g (P.rot (P.edge d)) = g d) ∧
      (∀ e, ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        A.point e + ε * (a * A.dir e + b * A.dir (P.rot e)) ∉ A.support ∧
          G (A.point e + ε * (a * A.dir e + b * A.dir (P.rot e))) = g (P.rot e)) ∧
      ∀ x ∉ A.support, ∃ d, G x = g d := by
  choose q hq using A.exists_isRightOf
  have hGq : ∀ {x y}, y ∈ connectedComponentIn A.supportᶜ x → G y = G x := fun {x y} h => by
    have hx := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
    have hC := (isCompact_support A).isClosed.isOpen_compl.connectedComponentIn (x := x)
    exact hG y x ((hC.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
      hx)).joinedIn y h x (mem_connectedComponentIn hx) |>.mono (connectedComponentIn_subset _ _))
  -- two components on the right of a dart have the same value
  have huniq : ∀ {x d}, A.IsRightOf (connectedComponentIn A.supportᶜ x) d → G x = G (q d) :=
    fun {x d} h => by
      obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) d
      obtain ⟨ε, h1, h2⟩ := ((h _ hθ _ hw).and (hq d _ hθ _ hw)).exists
      exact (hGq h1).symm.trans (hGq h2)
  refine ⟨fun d => G (q d), fun d => (huniq (hq d).next).symm, fun e a b ha hb => ?_,
    fun x hx => ?_⟩
  · exact (eventually_mem_sector (hq (P.rot e)) ha hb).mono fun ε h =>
      ⟨connectedComponentIn_subset _ _ h, hGq h⟩
  · obtain ⟨d, hd⟩ := exists_mem_isRightOf hP hA hx
    exact ⟨d, huniq hd⟩

end FurtherProofs.HaydenSundberg

end
