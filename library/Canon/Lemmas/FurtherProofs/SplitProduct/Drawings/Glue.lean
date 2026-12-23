/-
Two homeomorphisms of the plane glued along a line.
-/
import Canon.Lemmas.FloerLinks.SameLink.Pin
import Canon.Lemmas.FloerLinks.MorseFlat.DiscFixed

/-!
# Gluing plane homeomorphisms across a line

Two ends of isotopies of the plane that carry compact sets on the two sides of the axis to the
two sides of a vertical line agree there with one end of an isotopy: each is pinned at infinity
and squeezed into its half plane.

* `FurtherProofs.SplitProduct.exists_homeomorph_halfPlane`: one half plane.
* `FurtherProofs.SplitProduct.exists_isotopic_eqOn_both`: the two together.
-/

open Set Filter Topology FoamCat
open FoamCat.PlaneBends (transIsotopy)

noncomputable section

namespace FurtherProofs.SplitProduct

variable {d : ℝ}

/-- The increasing map of the line onto the negative numbers that fixes those up to `-d`. -/
def squeeze (d x : ℝ) : ℝ :=
  min x (-d) + (d - d ^ 2 / (max x (-d) + 2 * d))

/-- The inverse of the squeeze on the negative numbers. -/
def unsqueeze (d y : ℝ) : ℝ :=
  min y (-d) + (-(d ^ 2 / max y (-d)) - d)

theorem squeeze_of_le {x : ℝ} (hx : x ≤ -d) : squeeze d x = x := by
  rw [squeeze, min_eq_left hx, max_eq_right hx]
  field_simp
  ring

theorem squeeze_of_ge {x : ℝ} (hx : -d ≤ x) : squeeze d x = -(d ^ 2 / (x + 2 * d)) := by
  rw [squeeze, min_eq_right hx, max_eq_left hx]
  ring

theorem unsqueeze_of_le {y : ℝ} (hy : y ≤ -d) : unsqueeze d y = y := by
  rw [unsqueeze, min_eq_left hy, max_eq_right hy]
  field_simp
  ring

theorem unsqueeze_of_ge {y : ℝ} (hy : -d ≤ y) : unsqueeze d y = -(d ^ 2 / y) - 2 * d := by
  rw [unsqueeze, min_eq_right hy, max_eq_left hy]
  ring

theorem squeeze_neg (hd : 0 < d) (x : ℝ) : squeeze d x < 0 := by
  rcases le_or_gt x (-d) with h | h
  · rw [squeeze_of_le h]; linarith
  · rw [squeeze_of_ge h.le, neg_lt_zero]
    exact div_pos (by positivity) (by linarith)

theorem continuous_squeeze (hd : 0 < d) : Continuous (squeeze d) :=
  (continuous_id.min continuous_const).add (continuous_const.sub (continuous_const.div
    ((continuous_id.max continuous_const).add continuous_const) fun x => by
      have := le_max_right x (-d)
      show max x (-d) + 2 * d ≠ 0
      linarith))

theorem continuousOn_unsqueeze (hd : 0 < d) : ContinuousOn (unsqueeze d) (Iio 0) :=
  (continuous_id.min continuous_const).continuousOn.add (((continuousOn_const.div
    (continuous_id.max continuous_const).continuousOn fun y (hy : y < 0) =>
      (max_lt hy (neg_lt_zero.2 hd)).ne).neg).sub continuousOn_const)

theorem unsqueeze_squeeze (hd : 0 < d) (x : ℝ) : unsqueeze d (squeeze d x) = x := by
  rcases le_or_gt x (-d) with h | h
  · rw [squeeze_of_le h, unsqueeze_of_le h]
  · have hx : 0 < x + 2 * d := by linarith
    have hge : -d ≤ squeeze d x := by
      rw [squeeze_of_ge h.le, neg_le_neg_iff, div_le_iff₀ hx]
      nlinarith
    rw [unsqueeze_of_ge hge, squeeze_of_ge h.le]
    field_simp
    ring

theorem squeeze_unsqueeze (hd : 0 < d) {y : ℝ} (hy : y < 0) :
    squeeze d (unsqueeze d y) = y := by
  rcases le_or_gt y (-d) with h | h
  · rw [unsqueeze_of_le h, squeeze_of_le h]
  · have hge : -d ≤ unsqueeze d y := by
      rw [unsqueeze_of_ge h.le]
      have : d ≤ -(d ^ 2 / y) := by
        rw [← div_neg, le_div_iff₀ (neg_pos.2 hy)]
        nlinarith
      linarith
    rw [squeeze_of_ge hge, unsqueeze_of_ge h.le]
    have := hy.ne
    have := hd.ne'
    rw [sub_add_cancel]
    field_simp

theorem le_unsqueeze (hd : 0 < d) {R y : ℝ} (hy : squeeze d R < y) (hy0 : y < 0) :
    R ≤ unsqueeze d y := by
  by_contra h
  rw [not_le] at h
  have hmono : Monotone (squeeze d) := fun a b hab => by
    rcases le_or_gt b (-d) with hb | hb
    · rw [squeeze_of_le hb, squeeze_of_le (hab.trans hb)]; exact hab
    rcases le_or_gt a (-d) with ha | ha
    · rw [squeeze_of_le ha, squeeze_of_ge hb.le, le_neg]
      refine le_trans ?_ (show d ≤ -a by linarith)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [squeeze_of_ge ha.le, squeeze_of_ge hb.le, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg d) (by linarith) (by linarith)
  have := hmono h.le
  rw [squeeze_unsqueeze hd hy0] at this
  linarith

/-- A map of the plane squeezed into the left half plane, and the identity on the other. -/
def squeezeMap (d : ℝ) (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 < 0 then
    (squeeze d (f (unsqueeze d p.1, p.2)).1, (f (unsqueeze d p.1, p.2)).2)
  else p

theorem squeezeMap_comp (hd : 0 < d) {f f' : ℝ × ℝ → ℝ × ℝ} (h : ∀ q, f (f' q) = q)
    (p : ℝ × ℝ) : squeezeMap d f (squeezeMap d f' p) = p := by
  by_cases hp : p.1 < 0
  · simp only [squeezeMap, if_pos hp, if_pos (squeeze_neg hd _), unsqueeze_squeeze hd, h,
      squeeze_unsqueeze hd hp, Prod.mk.eta]
  · simp only [squeezeMap, if_neg hp]

theorem continuous_squeezeMap (hd : 0 < d) {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ q : ℝ × ℝ, R ≤ q.1 → f q = q) : Continuous (squeezeMap d f) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_or_ge p.1 0 with hp | hp
  · have ho : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
    refine ContinuousOn.continuousAt (s := {q | q.1 < 0}) ?_ (ho.mem_nhds hp)
    have hu : ContinuousOn (fun q : ℝ × ℝ => f (unsqueeze d q.1, q.2)) {q | q.1 < 0} :=
      hf.comp_continuousOn (((continuousOn_unsqueeze hd).comp continuous_fst.continuousOn
        fun q hq => hq).prodMk continuous_snd.continuousOn)
    refine (((continuous_squeeze hd).comp_continuousOn (continuous_fst.comp_continuousOn hu)).prodMk
      (continuous_snd.comp_continuousOn hu)).congr fun q hq => ?_
    exact if_pos hq
  · refine continuousAt_id.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show squeeze d R < p.1 from (squeeze_neg hd R).trans_le hp)] with q hq
    rw [id, squeezeMap]
    split_ifs with hq0
    · rw [hR _ (le_unsqueeze hd hq hq0)]
      simp [squeeze_unsqueeze hd hq0]
    · rfl

/-- The end of an isotopy that keeps a compact set in the left half plane agrees there with one
that moves nothing in the right half plane or far out. -/
theorem exists_homeomorph_halfPlane (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hneg : ∀ p ∈ K, p.1 < 0) (hgneg : ∀ p ∈ K, (g p).1 < 0) :
    ∃ u : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn u g K ∧ (∀ p : ℝ × ℝ, 0 ≤ p.1 → u p = p) ∧
      ∃ R, ∀ p : ℝ × ℝ, R ≤ ‖p‖ → u p = p := by
  obtain ⟨g₁, hg₁, hfar⟩ := FloerLinks.SameLink.exists_homeomorph_eqOn_eventually_id g hg hK
  obtain ⟨C, hC, hCsub⟩ := mem_cocompact.1 hfar
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨d, hd, hdK⟩ : ∃ d > 0, ∀ p ∈ K ∪ g '' K, p.1 ≤ -d := by
    rcases (K ∪ g '' K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p, hp, hmax⟩ := (hK.union (hK.image g.continuous)).exists_isMaxOn h
      continuous_fst.continuousOn
    refine ⟨-p.1, neg_pos.2 ?_, fun q hq => (neg_neg p.1).symm ▸ hmax hq⟩
    rcases hp with hp | ⟨q, hq, rfl⟩
    exacts [hneg p hp, hgneg q hq]
  have hid : ∀ q : ℝ × ℝ, R < ‖q‖ → g₁ q = q := fun q hq =>
    hCsub fun hqC => absurd (hR q hqC) (not_le.2 hq)
  have hfix : ∀ q : ℝ × ℝ, R + 1 ≤ q.1 → g₁ q = q := fun q hq =>
    hid q (lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one R) hq)
      ((le_abs_self q.1).trans (norm_fst_le q)))
  let u : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := squeezeMap d g₁
      invFun := squeezeMap d g₁.symm
      left_inv := squeezeMap_comp hd g₁.symm_apply_apply
      right_inv := squeezeMap_comp hd g₁.apply_symm_apply
      continuous_toFun := continuous_squeezeMap hd g₁.continuous hfix
      continuous_invFun := continuous_squeezeMap hd g₁.symm.continuous fun q hq =>
        g₁.symm_apply_eq.2 (hfix q hq).symm }
  refine ⟨u, fun p hp => ?_, fun p hp => if_neg (not_lt.2 hp), max R d + 1, fun p hp => ?_⟩
  · show squeezeMap d g₁ p = g p
    have hpd := hdK p (.inl hp)
    have hgpd := hdK (g p) (.inr (mem_image_of_mem g hp))
    rw [squeezeMap, if_pos (hneg p hp), unsqueeze_of_le hpd, Prod.mk.eta, hg₁ hp,
      squeeze_of_le hgpd]
  · show squeezeMap d g₁ p = p
    rw [squeezeMap]
    split_ifs with hp0
    · suffices h : g₁ (unsqueeze d p.1, p.2) = (unsqueeze d p.1, p.2) by
        rw [h]
        simp [squeeze_unsqueeze hd hp0]
      refine hid _ ?_
      rcases le_or_gt p.1 (-d) with h | h
      · rw [unsqueeze_of_le h]
        linarith [le_max_left R d]
      · have h2 : ‖p‖ = |p.2| := by
          simp only [Prod.norm_def, Real.norm_eq_abs] at hp ⊢
          refine max_eq_right ?_
          by_contra h'
          rw [max_eq_left (le_of_not_ge h'), abs_of_neg hp0] at hp
          linarith [le_max_right R d]
        calc R < |p.2| := by linarith [le_max_left R d]
          _ ≤ ‖(unsqueeze d p.1, p.2)‖ := norm_snd_le (unsqueeze d p.1, p.2)
    · rfl

/-- **Two ends of isotopies glued.**  If they carry compact sets on the two sides of the axis to
the two sides of a vertical line, one end of an isotopy agrees with each on its set. -/
theorem exists_isotopic_eqOn_both (g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x)
    (hg' : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g' x) {K K' : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hK' : IsCompact K') {c : ℝ} (hneg : ∀ p ∈ K, p.1 < 0)
    (hpos : ∀ p ∈ K', 0 < p.1) (hgK : ∀ p ∈ K, (g p).1 < c) (hgK' : ∀ p ∈ K', c < (g' p).1) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧
      EqOn h g K ∧ EqOn h g' K' := by
  let v : ℝ → PlaneIsotopy := fun a =>
    ⟨fun t => Homeomorph.addRight (t • ((a, 0) : ℝ × ℝ)),
      continuous_snd.add (continuous_fst.smul continuous_const), fun x => by simp⟩
  have hv : ∀ a x, (v a).toFun 1 x = x + (a, 0) := fun a x => by
    show x + (1 : ℝ) • ((a, 0) : ℝ × ℝ) = _
    rw [one_smul]
  obtain ⟨ψ, hψ⟩ := hg
  obtain ⟨ψ', hψ'⟩ := hg'
  let η : PlaneIsotopy :=
    ⟨fun t => ((Homeomorph.neg (ℝ × ℝ)).trans ((transIsotopy ψ' (v (-c))).toFun t)).trans
        (Homeomorph.neg (ℝ × ℝ)),
      continuous_neg.comp ((transIsotopy ψ' (v (-c))).2.1.comp
        (continuous_fst.prodMk (continuous_neg.comp continuous_snd))), fun x => by
        show -(transIsotopy ψ' (v (-c))).toFun 0 (-x) = x
        rw [show (transIsotopy ψ' (v (-c))).toFun 0 (-x) = -x from
          (transIsotopy ψ' (v (-c))).2.2 _, neg_neg]⟩
  have hη : ∀ x, η.toFun 1 x = -(g' (-x) + (-c, 0)) := fun x => by
    show -((v (-c)).toFun 1 (ψ'.toFun 1 (-x))) = _
    rw [hv, hψ']
  obtain ⟨u, hu, huid, R, huR⟩ := exists_homeomorph_halfPlane
    ((transIsotopy ψ (v (-c))).toFun 1) ⟨_, fun _ => rfl⟩ hK hneg fun p hp => by
      rw [PlaneBends.transIsotopy_one, hv, hψ]
      simpa using hgK p hp
  obtain ⟨w, hw, hwid, R', hwR⟩ := exists_homeomorph_halfPlane (η.toFun 1) ⟨η, fun _ => rfl⟩
    hK'.neg (fun p hp => by simpa using hpos (-p) hp) fun p hp => by
      rw [hη]
      simpa using hgK' (-p) hp
  let w' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ((Homeomorph.neg (ℝ × ℝ)).trans w).trans (Homeomorph.neg _)
  have hw' : ∀ p, w' p = -w (-p) := fun p => rfl
  obtain ⟨φ, hφ⟩ := FloerLinks.MorseFlat.exists_planeIsotopy_of_fixed (u.trans w')
    (r := 2 * max (max R R') 0) fun p hp => by
    have hnorm : max (max R R') 0 ≤ ‖p‖ := by
      by_contra h
      refine hp (show (p.1 - (0 : ℝ × ℝ).1) ^ 2 + (p.2 - (0 : ℝ × ℝ).2) ^ 2 ≤ _ from ?_)
      have h1 : |p.1| ≤ max (max R R') 0 := (norm_fst_le p).trans (not_le.1 h).le
      have h2 : |p.2| ≤ max (max R R') 0 := (norm_snd_le p).trans (not_le.1 h).le
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
      nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
    have h' : R' ≤ ‖-p‖ := by
      rw [norm_neg]
      exact ((le_max_right R R').trans (le_max_left _ _)).trans hnorm
    show w' (u p) = p
    rw [huR p (((le_max_left R R').trans (le_max_left _ _)).trans hnorm), hw', hwR (-p) h',
      neg_neg]
  refine ⟨(u.trans w').trans ((v c).toFun 1), ⟨transIsotopy φ (v c), fun x => ?_⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [PlaneBends.transIsotopy_one, hφ]
    rfl
  · show (v c).toFun 1 (w' (u p)) = g p
    rw [hu hp, hw', PlaneBends.transIsotopy_one, hv, hψ, hv, hwid _ (by
      simpa using (hgK p hp).le), neg_neg]
    ext <;> simp
  · show (v c).toFun 1 (w' (u p)) = g' p
    rw [huid p (hpos p hp).le, hw', hw (show -p ∈ -K' by simpa using hp), hη, hv]
    ext <;> simp

end FurtherProofs.SplitProduct

end
