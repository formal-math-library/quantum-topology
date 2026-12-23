/-
The germs of the children of a sheet made of copies of the upper part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ProductChild
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnLayers

/-!
# The germs along the layers of a sheet

Let a sheet of class zero turn from a part of `R₋` on which the turns are constant to one of `R₊`,
both onto in the piece on fundamental groupoids.  Between two levels the germ of the rounded cuts
holds the part of the collar above the lower level that is close to it compared with the height, or,
below the lowest level, it reaches the given part of `R₋`.  Both are onto, and every point of the
germ is joined to them along `R₋`, where the turns do not rise.  So the children have onto germs.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isGroupoidEquiv_lowCollar`
* `FurtherTheorems.ZeroSurgery.exists_isGroupoidOnto_cutGerm_of_layers`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild_of_layers`
-/

noncomputable section

open Set Filter Function Topology Real Metric Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
  {x y : N} {δ : ℝ}

/-- Points inside a piece that are joined in an open set of the piece are joined there off the
edge. -/
theorem joinedIn_openSide_of_side (P : Piece N) {W : Set N} (hW : IsOpen W) {x y : N}
    (hx : 0 < P.height x) (hy : 0 < P.height y) (h : JoinedIn (P.side ∩ W) x y) :
    JoinedIn ({x | 0 < P.height x} ∩ W) x y := by
  obtain ⟨m, hm, Φ, hΦ, hΦ0, hΦh⟩ := exists_raise P
  obtain ⟨q, hq⟩ := h
  have hc : Continuous fun z : I × I => Φ (z.1, q z.2) :=
    hΦ.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, (hq z.2).1⟩
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I)) (K := univ)
    (P := fun u t => Φ (u, q t) ∈ W) fun t _ => (hW.preimage hc).mem_nhds
      (show Φ (0, q t) ∈ W by rw [hΦ0 _ (hq t).1]; exact (hq t).2)
  obtain ⟨u₀, hu₀, hu⟩ := nhds_bot_basis_Iic.eventually_iff.1 this
  have hmem : ∀ (u t : I), u ≤ u₀ → (0 < P.height (q t) ∨ 0 < u) →
      Φ (u, q t) ∈ {x | 0 < P.height x} ∩ W := fun u t hut h => by
    refine ⟨?_, hu hut t trivial⟩
    show 0 < P.height _
    rw [hΦh u _ (hq t).1]
    exact h.elim lt_max_of_lt_left fun h => lt_max_of_lt_right (mul_pos h hm)
  have hend : ∀ t : I, 0 < P.height (q t) →
      JoinedIn ({x | 0 < P.height x} ∩ W) (q t) (Φ (u₀, q t)) := fun t ht =>
    ⟨{ toFun := fun s => Φ (s * u₀, q t)
       continuous_toFun := hΦ.comp_continuous (by fun_prop) fun s => ⟨mem_univ _, (hq t).1⟩
       source' := by simp [hΦ0 _ (hq t).1]
       target' := by simp }, fun s => hmem _ t unitInterval.mul_le_right (.inl ht)⟩
  have h0 := hend 0 (by simpa using hx)
  have h1 := hend 1 (by simpa using hy)
  rw [q.source] at h0
  rw [q.target] at h1
  refine h0.trans (JoinedIn.trans ⟨{ toFun := fun t => Φ (u₀, q t)
                                     continuous_toFun := hΦ.comp_continuous (by fun_prop)
                                       fun t => ⟨mem_univ _, (hq t).1⟩
                                     source' := by simp
                                     target' := by simp }, fun t => hmem _ t le_rfl (.inr hu₀)⟩
    h1.symm)

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The germ of the rounded cuts is given by open conditions in the open piece. -/
theorem openSide_inter_eq_cutGerm : {x | 0 < P.height x} ∩
    {x | cutGauge φ x * P.height x < δ ∧ P.cutSign φ x < 0} = cutGerm P φ δ := by
  refine Set.ext fun x => ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨mul_pos (cutGauge_pos_of_ne fun h => ?_) hx, h1⟩,
    h2⟩, fun h => ⟨height_pos_of_cutGauge_mul h.1.1, h.1.2, h.2⟩⟩
  simp [cutSign, cutGauge, h] at h2

/-- **The low collar.**  The part of the collar above a sheet that is close to the sheet compared
with the height is an equivalence into the collar, and points of the collar next to `R₋` are pushed
down to it. -/
theorem exists_isGroupoidEquiv_lowCollar (hφ : P.IsSheet φ) :
    ∃ e ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioc 0 e, ∀ l > (0 : ℝ),
      IsGroupoidEquiv {x ∈ collarAbove P φ a | (φ x).im < l * min (P.height x) e}
        (collarAbove P φ a) ∧
      ∀ x ∈ collarAbove P φ a, P.height x < e → P.sign x < 0 →
        ∃ y, (φ y).im < l * min (P.height y) e ∧
          JoinedIn {z ∈ collarAbove P φ a | P.height z = P.height x ∧ P.sign z < 0} x y := by
  obtain ⟨Φ, hc, h0, e₀, he₀, h⟩ := exists_collarFlow hφ
  refine ⟨min e₀ 1, ⟨lt_min he₀ one_pos, min_le_right _ _⟩, fun a ha l hl => ?_⟩
  set e := min e₀ 1
  have he : 0 < e := lt_min he₀ one_pos
  have hee : e ≤ e₀ := min_le_left _ _
  set c : N → ℝ := fun x => max 0 ((φ x).im - l / 2 * min (P.height x) e)
  have hcc : Continuous c := continuous_const.max ((Complex.continuous_im.comp
    hφ.contMDiff.continuous).sub (continuous_const.mul (P.continuous_height.min continuous_const)))
  have key : ∀ x ∈ collarAbove P φ a, ∀ u : I, Φ (u * c x) x ∈ collarAbove P φ a ∧
      (φ (Φ (u * c x) x)).im = (φ x).im - u * c x ∧ 0 ≤ u * c x ∧
      min (P.height (Φ (u * c x) x)) e = min (P.height x) e ∧
      (P.height x < e → P.height (Φ (u * c x) x) = P.height x ∧
        (P.sign x < 0 → P.sign (Φ (u * c x) x) < 0)) := fun x hx u => by
    obtain ⟨hx0, hre, him, hxa⟩ := hx
    have hm : 0 < min (P.height x) e := lt_min hx0 he
    have h1 : c x < (φ x).im := max_lt him (by linarith [mul_pos (half_pos hl) hm])
    have h2 : 0 ≤ c x := le_max_left _ _
    have h3 : (u : ℝ) * c x ≤ c x := mul_le_of_le_one_left h2 u.2.2
    have h4 : 0 ≤ (u : ℝ) * c x := mul_nonneg u.2.1 h2
    obtain ⟨k1, k2, k3, k4⟩ := h x hx0.le hre (hxa.le.trans (ha.2.trans hee)) (u * c x)
      ⟨h4, by linarith⟩
    refine ⟨⟨?_, k2, by linarith, by linarith⟩, k1, h4, ?_, fun hxe => ⟨?_, fun hs => ?_⟩⟩
    · rcases k3 with k | k
      · exact k.symm ▸ hx0
      · exact he₀.trans_le k.2
    · rcases k3 with k | k
      · rw [k]
      · rw [min_eq_right (hee.trans k.1), min_eq_right (hee.trans k.2)]
    · exact k3.resolve_right fun k => absurd k.1 (not_le.2 (hxe.trans_le hee))
    · rcases k4 (hxe.trans_le hee) with k | k | k
      · exact k.symm ▸ hs
      · linarith [k.1]
      · linarith [k.2]
  have hend : ∀ x ∈ collarAbove P φ a,
      (φ (Φ (1 * c x) x)).im < l * min (P.height (Φ (1 * c x) x)) e := fun x hx => by
    obtain ⟨-, k1, -, k2, -⟩ := key x hx 1
    simp only [Icc.coe_one] at k1 k2
    have hm : 0 < l * min (P.height x) e := mul_pos hl (lt_min hx.1 he)
    rw [k1, k2]
    have := le_max_right 0 ((φ x).im - l / 2 * min (P.height x) e)
    simp only [c]
    linarith
  refine ⟨.of_push (sep_subset _ _) (fun p => Φ (p.1 * c p.2) p.2)
    ((hc.comp (((continuous_subtype_val.comp continuous_fst).mul (hcc.comp continuous_snd)).prodMk
      continuous_snd)).continuousOn) (fun x _ => by simp [h0]) (fun u x hx => (key x hx u).1)
    (fun u x hx => ⟨(key x hx.1 u).1, ?_⟩) fun x hx => ⟨(key x hx 1).1, by simpa using hend x hx⟩,
    fun x hx hxe hs => ⟨_, hend x hx, ⟨{ toFun := fun u : I => Φ (u * c x) x
                                         continuous_toFun := hc.comp
                                           ((continuous_subtype_val.mul continuous_const).prodMk
                                             continuous_const)
                                         source' := by simp [h0]
                                         target' := by simp }, fun u => ?_⟩⟩⟩
  · obtain ⟨-, k1, k2, k3, -⟩ := key x hx.1 u
    simp only [k1, k3]
    linarith [hx.2]
  · obtain ⟨k1, -, -, -, k2⟩ := key x hx u
    exact ⟨k1, (k2 hxe).1, (k2 hxe).2 hs⟩

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The low collar lies in the germ of the rounded cuts. -/
theorem exists_lowCollar_subset (hφ : P.IsSheet φ) (hδ : 0 < δ) :
    ∃ l > (0 : ℝ), ∀ e ≤ (1 : ℝ), ∀ a, ∀ x ∈ collarAbove P φ a,
      (φ x).im < l * min (P.height x) e → x ∈ cutGerm P φ δ := by
  obtain ⟨B, hB⟩ := P.isCompact_side.exists_bound_of_continuousOn
    (f := fun x => (P.height x, P.sign x))
    (P.continuous_height.prodMk P.continuous_sign).continuousOn
  have hB1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  refine ⟨min 1 δ / (2 * max B 1), by positivity, fun e he a x hx hl => ?_⟩
  have hB' := (hB x (show 0 ≤ P.height x from hx.1.le)).trans (le_max_left B 1)
  rw [Prod.norm_mk, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hB'
  set l := min 1 δ / (2 * max B 1)
  have hl0 : 0 < l := by positivity
  have h1 : 2 * l * max B 1 ≤ 1 ∧ 2 * l * max B 1 ≤ δ := by
    have : 2 * l * max B 1 = min 1 δ := by simp only [l]; field_simp
    exact this ▸ ⟨min_le_left _ _, min_le_right _ _⟩
  have h2 : (φ x).im < l * P.height x := hl.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _)
    hl0.le)
  have h3 : (φ x).im < l :=
    hl.trans_le (mul_le_of_le_one_right hl0.le ((min_le_right _ _).trans he))
  exact mem_cutGerm_of_collar hφ hx.1 hx.2.1 hx.2.2.1 le_rfl
    ((le_abs_self _).trans (cutGauge_bounds hφ hx.1.le).1) le_rfl ((le_abs_self _).trans hB'.2)
    hB1.le ((le_abs_self _).trans hB'.1) (by nlinarith [hx.1]) (by nlinarith)

/-- A point of the germ of the rounded cuts is joined in it to a high point just above the sheet, or
through the piece to the edge. -/
theorem exists_joinedIn_collar_or_edge (hφ : P.IsSheet φ) : ∃ m > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ δ ∈ Ioc 0 δ₀, ∀ v > (0 : ℝ), ∀ x ∈ cutGerm P φ δ,
      (∃ z, JoinedIn (cutGerm P φ δ) x z ∧ m ≤ P.height z ∧ z ∈ collarAbove P φ v) ∨
      ∃ y ∈ P.edge, JoinedIn
        (P.side ∩ {x | cutGauge φ x * P.height x < δ ∧ P.cutSign φ x < 0}) x y := by
  obtain ⟨m, hm, δ₀, hδ₀, hfar⟩ := exists_joinedIn_cutGerm_far hφ
  refine ⟨m, hm, δ₀, hδ₀, fun δ hδ v hv x hx => ?_⟩
  obtain ⟨b, hb, him⟩ := exists_im_mem_of_le_height hφ hm hv
  have hS := (P.contMDiff_cutSign hφ.contMDiff).continuous
  have hG := (contMDiff_cutGauge_mul_height hφ (P := P)).continuous
  have hδ0 := hδ.1
  obtain ⟨κ, hκ, hedge⟩ := exists_joinedIn_edge P (hS.prodMk hG)
    (show 0 < min (m ^ 2 / 2) (δ / 2) by positivity)
  obtain ⟨z, hxz, hzκ, hz⟩ := hfar δ hδ (min b (min (δ / 2) (m * min κ (m ^ 2 / 2))))
    (by positivity) x hx
  obtain ⟨hzb, hzδ, hzm⟩ : cutGauge φ z * P.height z < b ∧ cutGauge φ z * P.height z < δ / 2 ∧
    cutGauge φ z * P.height z < m * min κ (m ^ 2 / 2) := by simpa only [lt_min_iff] using hzκ
  have hzc := hxz.target_mem
  have hz0 := height_pos_of_cutGauge_mul hzc.1.1
  rcases hz with hz | ⟨hz, hz'⟩
  · obtain ⟨h1, h2⟩ := him z ⟨hzc.1.1, hzb⟩ hzc.2.le hz
    exact .inl ⟨z, hxz, hz, hz0, h1, h2⟩
  obtain ⟨h1, h2⟩ : P.height z < κ ∧ P.height z < m ^ 2 / 2 := lt_min_iff.1
    (lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hz' hz0.le).trans_lt hzm) hm.le)
  obtain ⟨y, hy, hzy⟩ := hedge z hz0.le h1
  have h3 : P.cutSign φ z < -(m ^ 2 / 2) := by
    have h4 := (abs_le.1 (cutGauge_bounds hφ hz0.le).1).1
    simp only [cutSign]
    nlinarith
  refine .inr ⟨y, hy, JoinedIn.trans (hxz.mono fun w hw =>
    ⟨(height_pos_of_cutGauge_mul hw.1.1).le, hw.1.2, hw.2⟩) (hzy.mono fun w hw => ⟨hw.1, ?_⟩)⟩
  have h5 := hw.2
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, Real.dist_eq, Real.dist_eq] at h5
  exact ⟨by linarith [(abs_lt.1 h5.2.2).2], by linarith [(abs_lt.1 h5.1.1).2]⟩

section Turns

variable {t : N → ℝ} {k : ℤ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Between two levels there are no points of the sheet. -/
theorem ne_one_of_turns (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
    (hx : 0 ≤ P.height x) (h : t x ∈ Ioo (k : ℝ) (k + 1)) : φ x ≠ 1 := fun h' => by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Subtype.ext ((ht x hx).trans h'))
  rw [mul_left_cancel₀ two_pi_pos.ne' (hn.trans (mul_comm _ _))] at h
  have h3 : k < n := by exact_mod_cast h.1
  have h4 : n < k + 1 := by exact_mod_cast h.2
  omega

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Points joined in a set off the sheet are joined between two levels. -/
theorem joinedIn_Ioo_of_turns (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {A : Set N}
    (hA : ∀ z ∈ A, 0 ≤ P.height z ∧ φ z ≠ 1) (h : JoinedIn A x y)
    (hx : t x ∈ Ioo (k : ℝ) (k + 1)) : JoinedIn (A ∩ {z | t z ∈ Ioo (k : ℝ) (k + 1)}) x y := by
  obtain ⟨p, hp⟩ := h
  have hne (j : ℤ) : (j : ℝ) ∉ range (t ∘ p) := by
    rintro ⟨v, hv⟩
    exact (hA _ (hp v)).2 (eq_one_of_turns ht (hA _ (hp v)).1 hv)
  have hc := (isPreconnected_range (htc.comp p.continuous)).ordConnected
  have h0 : t x ∈ range (t ∘ p) := ⟨0, by simp⟩
  refine ⟨p, fun u => ⟨hp u, not_le.1 fun h => hne k (hc.out (mem_range_self u) h0 ⟨h, hx.1.le⟩),
    not_le.1 fun h => hne (k + 1) (hc.out h0 (mem_range_self u) ?_)⟩⟩
  push_cast
  exact ⟨hx.2.le, h⟩

end Turns

/-- A path that falls to a level is stopped there. -/
theorem exists_joinedIn_of_le {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hf : Continuous f) {x y : X} (h : JoinedIn S x y) {c : ℝ} (hx : c ≤ f x) (hy : f y ≤ c) :
    ∃ z, f z = c ∧ JoinedIn (S ∩ {w | c ≤ f w}) x z := by
  obtain ⟨p, hp⟩ := h
  have hg : Continuous fun u => f (p u) := hf.comp p.continuous
  obtain ⟨u₀, hu₀, hmin⟩ := ((isClosed_singleton (x := c)).preimage hg).isCompact.exists_isLeast
    (mem_range_of_exists_le_of_exists_ge hg ⟨1, by simpa using hy⟩ ⟨0, by simpa using hx⟩)
  refine ⟨p u₀, hu₀, ⟨{ toFun := fun u => p (u * u₀)
                        continuous_toFun := by fun_prop
                        source' := by simp
                        target' := by simp }, fun u => ⟨hp _, ?_⟩⟩⟩
  show c ≤ f (p (u * u₀))
  by_contra! hlt
  obtain ⟨v, hv, hvc⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.2 (unitInterval.nonneg' : 0 ≤ u * u₀)) (left_mem_Icc.2 unitInterval.nonneg')
    hg.continuousOn (show c ∈ Icc (f (p (u * u₀))) (f (p 0)) from ⟨hlt.le, by simpa using hx⟩)
  have h1 : u₀ ≤ u * u₀ := (hmin hvc).trans hv.2
  rw [le_antisymm unitInterval.mul_le_right h1] at hlt
  exact hlt.ne hu₀

/-- **The germ along the layers.**  Let the turns of a sheet not rise along `R₋` to a part of it
that is onto in the piece, on no level and not below a level that lies below a point.  If the layers
are equivalences into the open piece and thin layers above the levels are onto there, then the small
germs of the rounded cuts are onto off the sheet. -/
theorem exists_isGroupoidOnto_cutGerm_of_layers (hφ : P.IsSheet φ) {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {K : Set N} {r : ℝ}
    (hK : IsGroupoidOnto K P.side) (hKr : ∀ w ∈ K, w ∈ P.edge ∧ P.sign w < 0 ∧ t w = r)
    (hd : ∀ y ∈ P.edge, P.sign y < 0 →
      ∃ w ∈ K, JoinedIn {z | z ∈ P.edge ∧ P.sign z < 0 ∧ t z ≤ t y} y w)
    (hr : ∀ k : ℤ, r ≠ k) (hlow : ∀ x ∈ P.side, ∀ k : ℤ, (k : ℝ) < r → k < t x)
    (hthin : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioo 0 a₀, ∀ k : ℤ, r < k → (∃ x ∈ P.side, (k : ℝ) < t x) →
      IsGroupoidOnto {x | 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + a)} {x | 0 < P.height x})
    (hlayer : ∀ k : ℤ, (∃ x, 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)) →
      IsGroupoidEquiv {x | 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)} {x | 0 < P.height x}) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ) := by
  have hπ := pi_pos
  obtain ⟨m, hm, δ₀, hδ₀, hfar⟩ := exists_joinedIn_collar_or_edge hφ
  obtain ⟨e, he, hcol⟩ := exists_isGroupoidEquiv_lowCollar hφ
  obtain ⟨a₀, ha₀, hthin⟩ := hthin
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  obtain ⟨l, hl, hlc⟩ := exists_lowCollar_subset hφ hδ0
  have hS := (P.contMDiff_cutSign hφ.contMDiff).continuous
  have hG := (contMDiff_cutGauge_mul_height hφ (P := P)).continuous
  set W := {x | cutGauge φ x * P.height x < δ ∧ P.cutSign φ x < 0}
  have hW : IsOpen W := (isOpen_lt hG continuous_const).inter (isOpen_lt hS continuous_const)
  have hWφ : ∀ z ∈ P.side ∩ W, 0 ≤ P.height z ∧ φ z ≠ 1 := fun z hz => ⟨hz.1, fun h => by
    have := hz.2.2
    simp [cutSign, cutGauge, h] at this⟩
  have hOW : {x | 0 < P.height x} ∩ W = cutGerm P φ δ := openSide_inter_eq_cutGerm
  have hcW : cutGerm P φ δ ⊆ P.side ∩ W := fun x hx =>
    ⟨(height_pos_of_cutGauge_mul hx.1.1).le, hx.1.2, hx.2⟩
  set L : ℤ → Set N := fun k => {x | t x ∈ Ioo (k : ℝ) (k + 1)}
  have hL (k : ℤ) : IsOpen (L k) := isOpen_Ioo.preimage htc
  have hsign : ∀ y ∈ P.edge, y ∈ W → P.sign y < 0 := fun y (hy : P.height y = 0) hyW => by
    have := hyW.2
    simp only [cutSign, hy, zero_mul, sub_zero] at this
    exact neg_of_mul_neg_right this (Complex.normSq_nonneg _)
  have hedge : ∀ y ∈ P.edge, P.sign y < 0 → φ y ≠ 1 → y ∈ W := fun y (hy : P.height y = 0) hs h1 =>
    ⟨by simpa [hy] using hδ0, by
      simp only [cutSign, hy, zero_mul, sub_zero]
      exact mul_neg_of_pos_of_neg (cutGauge_pos_of_ne h1) hs⟩
  have hsmall : ∀ b > (0 : ℝ),
      ∃ a ∈ Ioo 0 b, a < 1 / 4 ∧ sin (2 * π * a) ∈ Ioc 0 e := fun b hb => by
    obtain ⟨a, ha, hab⟩ := exists_between (show 0 < min b (min (1 / 4) (e / (2 * π))) by
      have := he.1
      positivity)
    obtain ⟨h1, h2, h3⟩ : a < b ∧ a < 1 / 4 ∧ a < e / (2 * π) := by
      simpa only [lt_min_iff] using hab
    rw [lt_div_iff₀ two_pi_pos] at h3
    exact ⟨a, ⟨ha, h1⟩, h2, sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith),
      (sin_le (by positivity)).trans (by linarith)⟩
  -- the germ is onto in each layer
  have key : ∀ k : ℤ, (∃ x, 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)) →
      IsGroupoidOnto (cutGerm P φ δ ∩ L k) {x | 0 < P.height x} := by
    rintro k ⟨x₀, hx₀, hx₀k⟩
    rcases (hr k).lt_or_gt with hrk | hrk
    · -- above a level
      obtain ⟨a, ha, ha4, hv⟩ := hsmall a₀ ha₀
      set v := sin (2 * π * a)
      have hT := hthin a ha k hrk ⟨x₀, hx₀.le, hx₀k.1⟩
      have hTL : {x | 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + a)} = collarAbove P φ v ∩ L k := by
        refine Set.ext fun x => ⟨fun ⟨hx, h1, h2⟩ => ?_, fun ⟨hx, hxk⟩ => ⟨hx.1, hxk.1,
          lt_add_of_mem_collarAbove ht ⟨ha.1, ha4⟩ hx hxk⟩⟩
        obtain ⟨h3, h4⟩ := re_im_of_turns ht hx.le k
        refine ⟨⟨hx, ?_, ?_, ?_⟩, h1, by linarith⟩
        · rw [h3]
          exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
        · rw [h4]
          exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
        · rw [h4]
          exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
      have hA : IsGroupoidOnto ({x ∈ collarAbove P φ v | (φ x).im < l * min (P.height x) e} ∩ L k)
          {x | 0 < P.height x} :=
        ((hcol v hv l hl).1.inter_saturated (W := L k) fun p hp hx u => mem_Ioo_of_path_cutInterior
          htc ht p (fun u => ⟨(hp u).1, fun h => by simpa [h] using (hp u).2.2.1⟩) hx
            u).toIsGroupoidOnto.trans (hTL ▸ hT)
      refine hA.of_between (fun x hx => ⟨hlc e he.2 v x hx.1.1 hx.1.2, hx.2⟩)
        (fun x hx => (cutGerm_subset_cutInterior δ hx.1).1) fun x hx => ?_
      suffices h : ∃ y ∈ collarAbove P φ v, (φ y).im < l * min (P.height y) e ∧
          JoinedIn (cutGerm P φ δ) x y by
        obtain ⟨y, hy, hyl, hxy⟩ := h
        have h1 := joinedIn_Ioo_of_turns htc ht (fun z hz => hWφ z (hcW hz)) hxy hx.2
        exact ⟨y, ⟨⟨hy, hyl⟩, h1.target_mem.2⟩, h1.somePath, h1.somePath_mem⟩
      rcases hfar δ hδ (min v (l * min m e)) (lt_min hv.1 (mul_pos hl (lt_min hm he.1))) x hx.1 with
        ⟨z, hxz, hzm, hz0, hzr, hz⟩ | ⟨y, hy, hxy⟩
      · obtain ⟨h1, h2⟩ := lt_min_iff.1 hz.2
        exact ⟨z, ⟨hz0, hzr, hz.1, h1⟩, h2.trans_le (mul_le_mul_of_nonneg_left
          (min_le_min_right e hzm) hl.le), hxz⟩
      -- along `R₋` down to the level
      have hyk := (joinedIn_Ioo_of_turns htc ht hWφ hxy hx.2).target_mem.2
      obtain ⟨w, hw, hyw⟩ := hd y hy (hsign y hy hxy.target_mem.2)
      obtain ⟨c, hc, hca⟩ := exists_between (lt_min ha.1 (sub_pos.2 hyk.1))
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hca
      obtain ⟨q, hqc, hyq⟩ := exists_joinedIn_of_le htc hyw (c := k + c) (by linarith)
        (by linarith [(hKr w hw).2.2])
      have hyq' : JoinedIn (P.side ∩ W) y q := hyq.mono fun z ⟨⟨hz, hzs, hzy⟩, hzc⟩ =>
        ⟨hz.ge, hedge z hz hzs (ne_one_of_turns (k := k) ht hz.ge
          ⟨lt_of_lt_of_le (by linarith) (show (k : ℝ) + c ≤ t z from hzc),
            hzy.trans_lt hyk.2⟩)⟩
      -- off the edge and down the collar
      obtain ⟨⟨hq, hqs, -⟩, -⟩ := hyq.target_mem
      have hqT : q ∈ {x | 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 v} := by
        obtain ⟨h3, h4⟩ := re_im_of_turns ht hq.ge k
        rw [mem_ofPred_eq, h3, h4, hqc, add_sub_cancel_left]
        exact ⟨cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩, sin_pos_of_pos_of_lt_pi
          (by nlinarith) (by nlinarith), sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith)
          (by nlinarith) (by nlinarith)⟩
      have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφ.contMDiff.continuous
      have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hφ.contMDiff.continuous
      obtain ⟨u, hu, hqu⟩ := exists_joinedIn_openSide P
        (W := W ∩ ({x | P.sign x < 0 ∧ P.height x < min e (δ / 4)} ∩
          {x | 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 v}))
        (hW.inter (((isOpen_lt P.continuous_sign continuous_const).inter
          (isOpen_lt P.continuous_height continuous_const)).inter
            ((isOpen_lt continuous_const hre).inter (isOpen_Ioo.preimage him)))) hq.ge
        ⟨hyq'.target_mem.2, ⟨hqs, by
          rw [show P.height q = 0 from hq]
          exact lt_min he.1 (by positivity)⟩, hqT⟩
      obtain ⟨-, -, ⟨hus, huh⟩, hur⟩ := hqu.target_mem
      obtain ⟨hue, huδ⟩ := lt_min_iff.1 huh
      obtain ⟨y', hy', huy⟩ := (hcol v hv l hl).2 u ⟨hu, hur⟩ hue hus
      have hxu := joinedIn_openSide_of_side P hW (cutGerm_subset_cutInterior δ hx.1).1 hu
        (hxy.trans (hyq'.trans (hqu.mono fun z hz => ⟨hz.1, hz.2.1⟩)))
      rw [hOW] at hxu
      refine ⟨y', huy.target_mem.1, hy', hxu.trans (huy.mono fun z ⟨hz, hzu, hzs⟩ => ?_)⟩
      have hzg := cutGauge_pos_of_ne (φ := φ) (x := z) fun h => by simpa [h] using hz.2.2.1
      refine ⟨⟨mul_pos hzg hz.1, ?_⟩, ?_⟩
      · nlinarith [(cutGauge_bounds hφ hz.1.le).2.2.1, hz.1]
      · have h3 := mul_neg_of_pos_of_neg hzg hzs
        have h4 := mul_pos hz.1 hz.2.2.1
        simp only [cutSign]
        linarith
    · -- the bottom layer
      have hrk1 : r < k + 1 := by
        refine lt_of_not_ge fun h => ?_
        have h1 := hlow x₀ hx₀.le (k + 1) (by
          push_cast
          exact h.lt_of_ne fun h' => hr (k + 1) (by push_cast; exact h'.symm))
        push_cast at h1
        exact h1.not_gt hx₀k.2
      have hE : ∀ y ∈ P.edge, P.sign y < 0 → t y < k + 1 →
          ∃ w ∈ K, JoinedIn (P.side ∩ (W ∩ L k)) y w := fun y hy hys hyk => by
        obtain ⟨w, hw, h⟩ := hd y hy hys
        refine ⟨w, hw, h.mono fun z ⟨hz, hzs, hzy⟩ => ?_⟩
        have hzk : t z ∈ Ioo (k : ℝ) (k + 1) := ⟨hlow z hz.ge k hrk, hzy.trans_lt hyk⟩
        exact ⟨hz.ge, hedge z hz hzs (ne_one_of_turns ht hz.ge hzk), hzk⟩
      have h1 := isGroupoidOnto_open_of_side P (hW.inter (hL k)) (hK.of_between (fun w hw => ?_)
        inter_subset_left fun x hx => ?_)
      · rwa [← inter_assoc, hOW] at h1
      · obtain ⟨hwe, hws, hwr⟩ := hKr w hw
        obtain ⟨w', -, h⟩ := hE w hwe hws (by linarith)
        exact h.source_mem
      suffices h : ∃ w ∈ K, JoinedIn (P.side ∩ (W ∩ L k)) x w by
        obtain ⟨w, hw, h⟩ := h
        exact ⟨w, hw, h.somePath, h.somePath_mem⟩
      rcases (show 0 ≤ P.height x from hx.1).eq_or_lt with hx0 | hx0
      · exact hE x hx0.symm (hsign x hx0.symm hx.2.1) hx.2.2.2
      obtain ⟨c, hc, hct⟩ := P.isCompact_side.exists_forall_le' htc.continuousOn
        fun x hx => hlow x hx k hrk
      obtain ⟨a, ha, ha4, hv⟩ := hsmall (c - k) (sub_pos.2 hc)
      rcases hfar δ hδ _ hv.1 x (hOW.le ⟨hx0, hx.2.1⟩) with ⟨z, hxz, -, hz⟩ | ⟨y, hy, hxy⟩
      · have h2 := (joinedIn_Ioo_of_turns htc ht (fun z hz => hWφ z (hcW hz)) hxz
          hx.2.2).target_mem.2
        linarith [lt_add_of_mem_collarAbove ht ⟨ha.1, ha4⟩ hz h2, hct z hz.1.le, ha.2]
      · have h2 := joinedIn_Ioo_of_turns htc ht hWφ hxy hx.2.2
        obtain ⟨w, hw, hyw⟩ := hE y hy (hsign y hy hxy.target_mem.2) h2.target_mem.2.2
        exact ⟨w, hw, JoinedIn.trans (h2.mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩) hyw⟩
  have hlev : ∀ x ∈ cutInterior P φ, ∃ k : ℤ, t x ∈ Ioo (k : ℝ) (k + 1) ∧
      IsGroupoidOnto (cutGerm P φ δ ∩ L k)
        {x | 0 < P.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)} := fun x hx => by
    have hk : t x ∈ Ioo (⌊t x⌋ : ℝ) (⌊t x⌋ + 1) :=
      ⟨(Int.floor_le _).lt_of_ne fun h => hx.2 (eq_one_of_turns ht hx.1.le h.symm),
        Int.lt_floor_add_one _⟩
    exact ⟨⌊t x⌋, hk, isGroupoidOnto_of_isGroupoidEquiv (key _ ⟨x, hx.1, hk⟩)
      (hlayer _ ⟨x, hx.1, hk⟩) fun z hz => ⟨(cutGerm_subset_cutInterior δ hz.1).1, hz.2⟩⟩
  refine ⟨cutGerm_subset_cutInterior δ, fun x hx => ?_, fun {a a'} ha ha' p hp => ?_⟩
  · obtain ⟨k, hk, h⟩ := hlev x hx
    obtain ⟨a, ha, q, hq⟩ := h.joined x ⟨hx.1, hk⟩
    exact ⟨a, ha.1, q, fun u => mem_cutInterior_of_turns ht (hq u).1 (hq u).2.1 (hq u).2.2⟩
  · obtain ⟨k, hk, h⟩ := hlev a (cutGerm_subset_cutInterior δ ha)
    have hpk := mem_Ioo_of_path_cutInterior htc ht p hp hk
    have hk' : t a' ∈ Ioo (k : ℝ) (k + 1) := by simpa only [p.target] using hpk 1
    obtain ⟨q, hq, hpq⟩ := h.onto ⟨ha, hk⟩ ⟨ha', hk'⟩ p fun u => ⟨(hp u).1, hpk u⟩
    exact ⟨q, fun u => (hq u).1, hpq.mono fun z hz =>
      mem_cutInterior_of_turns ht hz.1 hz.2.1 hz.2.2⟩

variable [CompactSpace N]

/-- The small germs of the rounded cuts are onto off the sheet if the turns do not rise along `R₋`
to a part of it and do not fall along `R₊` to one of it, both onto in the piece. -/
private theorem exists_isGroupoidOnto_cutGerm_of_turns (hφ : P.IsSheet φ) {t : N → ℝ}
    (htc : Continuous t) (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
    {K K' : Set N} {r s : ℝ} (hK : IsGroupoidOnto K P.side) (hK' : IsGroupoidOnto K' P.side)
    (hKr : ∀ w ∈ K, w ∈ P.edge ∧ P.sign w < 0 ∧ t w = r) (hKs : ∀ w ∈ K', t w = s)
    (hd : ∀ y ∈ P.edge, P.sign y < 0 →
      ∃ w ∈ K, JoinedIn {z | z ∈ P.edge ∧ P.sign z < 0 ∧ t z ≤ t y} y w)
    (hu : ∀ y ∈ P.edge, 0 < P.sign y →
      ∃ w ∈ K', JoinedIn {z | z ∈ P.edge ∧ 0 < P.sign z ∧ t y ≤ t z} y w)
    (hr : ∀ k : ℤ, r ≠ k) (hs : ∀ k : ℤ, s ≠ k)
    (hne : ∀ P', P.IsChild φ P' → (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y)
    (hret : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ)) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ) := by
  obtain ⟨⟨a₀, ha₀, hlay⟩, hbd⟩ := exists_isGroupoidOnto_layers hφ htc ht hK hK'
    (fun w hw => (hKr w hw).2.2) hKs (fun y hy hys => by
      obtain ⟨w, hw, h⟩ := hd y hy hys
      exact ⟨w, hw, h.mono fun z hz => ⟨hz.1.ge, hz.2.2⟩⟩) (fun y hy hys => by
      obtain ⟨w, hw, h⟩ := hu y hy hys
      exact ⟨w, hw, h.mono fun z hz => ⟨hz.1.ge, hz.2.2⟩⟩) hne
  have hks : ∀ k : ℤ, (∃ x ∈ P.side, (k : ℝ) < t x) → (k : ℝ) < s := fun k ⟨x, hx, hk⟩ => by
    by_contra! h
    exact ((hbd x hx k).2 (h.lt_of_ne (hs k))).not_gt hk
  refine exists_isGroupoidOnto_cutGerm_of_layers hφ htc ht hK hKr hd hr
    (fun x hx k => (hbd x hx k).1) ⟨a₀, ha₀, fun a ha k hrk h => ?_⟩ fun k ⟨x, hx, hk⟩ =>
      isGroupoidEquiv_layer htc ht hret ?_
  · exact hlay a ⟨ha.1.le, ha.2⟩ k k (hks k h) (by linarith [ha.1]) (by linarith [ha.1])
  · have h1 := hlay 0 ⟨le_rfl, ha₀⟩ k (k + 1) (hks k ⟨x, hx.le, hk.1⟩) (by
      by_contra! h
      rw [add_zero] at h
      exact ((hbd x hx.le (k + 1)).1 (h.lt_of_ne (hr _).symm)).not_gt (by
        push_cast
        exact hk.2)) (by push_cast; linarith)
    simpa using h1

/-- **The children along the layers.**  Let a sheet of class zero have children with points on both
sides of their sutures, and let discs retreat from the piece into what is left off the sheet.  If
its turns do not rise along `R₋` to a part of it and do not fall along `R₊` to a part of it, both
onto in the piece and on no level, then the children have onto germs. -/
theorem isGermOnto_of_isChild_of_layers {P' : Piece N} (hφ : P.IsSheet φ) {t : N → ℝ}
    (htc : Continuous t) (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
    {K K' : Set N} {r s : ℝ} (hK : IsGroupoidOnto K P.side) (hK' : IsGroupoidOnto K' P.side)
    (hKr : ∀ w ∈ K, w ∈ P.edge ∧ P.sign w < 0 ∧ t w = r)
    (hKs : ∀ w ∈ K', w ∈ P.edge ∧ 0 < P.sign w ∧ t w = s)
    (hd : ∀ y ∈ P.edge, P.sign y < 0 →
      ∃ w ∈ K, JoinedIn {z | z ∈ P.edge ∧ P.sign z < 0 ∧ t z ≤ t y} y w)
    (hu : ∀ y ∈ P.edge, 0 < P.sign y →
      ∃ w ∈ K', JoinedIn {z | z ∈ P.edge ∧ 0 < P.sign z ∧ t y ≤ t z} y w)
    (hr : ∀ k : ℤ, r ≠ k) (hs : ∀ k : ℤ, s ≠ k)
    (hne : ∀ P', P.IsChild φ P' → (∃ y ∈ P'.edge, P'.sign y < 0) ∧ ∃ y ∈ P'.edge, 0 < P'.sign y)
    (hret : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ))
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign := by
  have hcut : cutInterior P.neg (starRingEnd ℂ ∘ φ) = cutInterior P φ :=
    Set.ext fun x => and_congr Iff.rfl (not_congr (by
      rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]))
  refine isGermOnto_of_isGroupoidOnto_cutGerm hφ (exists_isGroupoidOnto_cutGerm_of_turns hφ htc ht
    hK hK' hKr (fun w hw => (hKs w hw).2.2) hd hu hr hs hne hret)
    (exists_isGroupoidOnto_cutGerm_of_turns (P := P.neg) (t := fun x => -t x) (r := -s) (s := -r)
      hφ.neg htc.neg (fun x hx => by
        rw [mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj, ht x hx, comp_apply]) hK' hK
      (fun w hw => ⟨(hKs w hw).1, neg_lt_zero.2 (hKs w hw).2.1, congrArg Neg.neg (hKs w hw).2.2⟩)
      (fun w hw => congrArg Neg.neg (hKr w hw).2.2) (fun y hy hys => ?_) (fun y hy hys => ?_)
      (fun k h => hs (-k) (by push_cast; linarith)) (fun k h => hr (-k) (by push_cast; linarith))
      ?_ (by rw [hcut]; exact hret)) hP'
  · obtain ⟨w, hw, h⟩ := hu y hy (neg_lt_zero.1 hys)
    exact ⟨w, hw, h.mono fun z hz => ⟨hz.1, neg_lt_zero.2 hz.2.1, neg_le_neg hz.2.2⟩⟩
  · obtain ⟨w, hw, h⟩ := hd y hy (neg_pos.1 hys)
    exact ⟨w, hw, h.mono fun z hz => ⟨hz.1, neg_pos.2 hz.2.1, neg_le_neg hz.2.2⟩⟩
  · rintro P' ⟨ε, h⟩
    have hc := h.neg hφ.neg
    rw [P.neg_neg, conj_conj_comp] at hc
    obtain ⟨⟨y, hy, hys⟩, z, hz, hzs⟩ := hne _ ⟨ε, hc⟩
    exact ⟨⟨z, hz, neg_pos.1 hzs⟩, y, hy, neg_lt_zero.1 hys⟩

end FurtherTheorems.ZeroSurgery
