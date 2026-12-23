/-
Homeomorphisms of a disc with a row of holes and the real axis.
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.UpperHalf

/-!
# The axis of a disc with a row of holes

The real axis cuts a standard disc with a row of holes into two discs.  So a homeomorphism which
moves only points of the open disc with holes is isotopic to the identity there if it fixes the
axis, and, by the Schoenflies theorem with crosscuts, also if the axis and its image lie in one
disc.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowDisc.exists_gaps`: the holes leave finitely many segments.
* `FurtherTheorems.MaximalMarkings.IsRowDisc.isotopicThrough_of_axis`
* `FurtherTheorems.MaximalMarkings.IsRowDisc.isotopicThrough_of_cell`
-/

open Metric Set Jordan Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R : ℝ} {a : Finset ℂ}

/-- A homeomorphism which fixes the real axis and all points outside a disc keeps both half
planes. -/
theorem im_mul_pos_of_fixes {k : ℂ ≃ₜ ℂ} (hk : ∀ x : ℝ, k x = x) (hR : ∀ z, R ≤ ‖z‖ → k z = z)
    {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : 0 < e * z.im) : 0 < e * (k z).im := by
  have hS : IsPreconnected {z : ℂ | 0 < e * z.im} :=
    ((convex_Ioi (0 : ℝ)).is_linear_preimage (f := fun z : ℂ => e * z.im)
      ⟨fun z w => by simp [mul_add], fun c z => by simp [mul_left_comm]⟩).isPreconnected
  set w : ℂ := ⟨0, (|R| + 1) * e / |e|⟩
  have hw : k w = w := hR w ((le_abs_self R).trans (by
    have : |w.im| = |R| + 1 := by
      simp only [w, abs_div, abs_mul, abs_abs, mul_div_assoc, div_self (abs_ne_zero.2 he), mul_one]
      exact abs_of_pos (by positivity)
    linarith [Complex.abs_im_le_norm w]))
  have hwS : 0 < e * w.im := by
    have : e * w.im = (|R| + 1) * (e * e / |e|) := by simp only [w]; ring
    rw [this, ← abs_mul_abs_self e, mul_div_assoc, div_self (abs_ne_zero.2 he)]
    positivity
  by_contra hn
  obtain ⟨v, hv, hv0⟩ := hS.intermediate_value₂ (f := fun z => e * (k z).im) (g := fun _ => 0) hz
    hwS (by fun_prop) continuousOn_const (not_lt.1 hn) (by simpa [hw] using hwS.le)
  have him : (k v).im = 0 := (mul_eq_zero.1 hv0).resolve_left he
  have hre : k v = ((k v).re : ℝ) := Complex.ext rfl (by simp [him])
  have : v = ((k v).re : ℝ) := k.injective (by rw [hk, ← hre])
  rw [this] at hv
  simp at hv

/-- Such a homeomorphism may be cut off at the axis. -/
theorem exists_halfHomeo {k : ℂ ≃ₜ ℂ} (hk : ∀ x : ℝ, k x = x) (hR : ∀ z, R ≤ ‖z‖ → k z = z)
    {e : ℝ} (he : e ≠ 0) : ∃ f : ℂ ≃ₜ ℂ, ∀ z, f z = if 0 ≤ e * z.im then k z else z := by
  have hc : ∀ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = x) →
      Continuous fun z : ℂ => if 0 ≤ e * z.im then k z else z := fun k hk =>
    Continuous.if_le k.continuous continuous_id continuous_const (by fun_prop) fun z hz => by
      have him : z.im = 0 := (mul_eq_zero.1 hz.symm).resolve_left he
      have hre : z = (z.re : ℝ) := Complex.ext rfl (by simp [him])
      exact (congrArg k hre).trans ((hk _).trans hre.symm)
  have hinv : ∀ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = x) → (∀ z, R ≤ ‖z‖ → k z = z) → ∀ z : ℂ,
      (if 0 ≤ e * (if 0 ≤ e * z.im then k z else z).im then
        k.symm (if 0 ≤ e * z.im then k z else z) else (if 0 ≤ e * z.im then k z else z)) = z :=
    fun k hk hR z => by
      rcases lt_trichotomy 0 (e * z.im) with h | h | h
      · rw [if_pos h.le, if_pos (im_mul_pos_of_fixes hk hR he h).le, k.symm_apply_apply]
      · have him : z.im = 0 := (mul_eq_zero.1 h.symm).resolve_left he
        have hre : z = (z.re : ℝ) := Complex.ext rfl (by simp [him])
        rw [if_pos h.le, if_pos (by rw [hre, hk]; simp), k.symm_apply_apply]
      · simp [if_neg h.not_ge]
  have hk' : ∀ x : ℝ, k.symm x = x := fun x => k.injective (by rw [k.apply_symm_apply, hk])
  have hR' : ∀ z, R ≤ ‖z‖ → k.symm z = z := fun z hz => k.injective (by
    rw [k.apply_symm_apply, hR z hz])
  exact ⟨{
    toFun := fun z => if 0 ≤ e * z.im then k z else z
    invFun := fun z => if 0 ≤ e * z.im then k.symm z else z
    left_inv := hinv k hk hR
    right_inv := hinv k.symm hk' hR'
    continuous_toFun := hc k hk
    continuous_invFun := hc k.symm hk' }, fun z => rfl⟩

/-- A homeomorphism which fixes the axis is isotopic to the identity: both halves of the disc with
holes are discs. -/
theorem IsRowDisc.isotopicThrough_of_axis (h : IsRowDisc R a) {k : ℂ ≃ₜ ℂ}
    (hk : ∀ z ∉ openHoledDisc R a, k z = z) (hx : ∀ x : ℝ, k x = x) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) k 1 := by
  have hR : ∀ z, R ≤ ‖z‖ → k z = z := fun z hz => hk z fun hz' =>
    ((mem_openHoledDisc_iff.1 hz').1.trans_le hz).false
  have hx' : ∀ z : ℂ, z.im = 0 → k z = z := fun z hz => by
    rw [show z = (z.re : ℝ) from Complex.ext rfl (by simp [hz]), hx]
  obtain ⟨f, hf⟩ := exists_halfHomeo hx hR one_ne_zero
  obtain ⟨g, hg⟩ := exists_halfHomeo hx hR (neg_ne_zero.2 one_ne_zero)
  have hfg : k = f * g := Homeomorph.ext fun z => by
    rw [Homeomorph.mul_apply, hg]
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have := im_mul_pos_of_fixes hx hR (neg_ne_zero.2 one_ne_zero) (z := z) (by linarith)
      rw [if_pos (by linarith), hf, if_neg (by linarith)]
    · simp [hf, hx' z hz]
    · rw [if_neg (by linarith), hf, if_pos (by linarith)]
  obtain ⟨T, hT, hT', -⟩ := exists_lowerCell h
  rw [hfg]
  refine (h.isotopicThrough_of_lower (fun z hz => ?_) fun z hz => ?_).mul_one
    (isotopicThrough_of_ball hT fun z hz => ?_)
  · rw [hf, hk z hz, ite_self]
  · rw [hf]
    split_ifs with h'
    exacts [hx' z (by linarith), rfl]
  · rw [hg]
    split_ifs with h'
    · exact hk z fun hzo => hz (hT' ⟨hzo, by simpa using h'⟩)
    · rfl

/-- **The gaps of a row of holes** are finitely many disjoint segments of the real axis. -/
theorem IsRowDisc.exists_gaps (h : IsRowDisc R a) : ∃ (s : Finset ℝ) (r : ℝ → ℝ),
    (∀ x ∈ s, x < r x ∧ (∀ y ∈ Icc x (r x), (y : ℂ) ∈ holedDisc R a) ∧
      (∀ y ∈ Ioo x (r x), (y : ℂ) ∈ openHoledDisc R a) ∧ (x : ℂ) ∉ openHoledDisc R a ∧
        ((r x : ℝ) : ℂ) ∉ openHoledDisc R a) ∧
    (∀ x ∈ s, ∀ y ∈ s, x < y → r x < y) ∧
    ∀ y : ℝ, (y : ℂ) ∈ holedDisc R a → ∃ x ∈ s, y ∈ Icc x (r x) := by
  classical
  set t := a.image Complex.re
  have ha := fun z hz => (h.mem z hz).1
  have hb : ∀ b ∈ t, |b| + 1 / 2 < R := fun b hb => by
    simpa using (forall_image_re (p := fun z => ‖z‖ + 1 / 2 < R) ha).2
      (fun z hz => (h.mem z hz).2) b hb
  have hcl : ∀ y : ℝ, (y : ℂ) ∈ holedDisc R a ↔ |y| ≤ R ∧ ∀ b ∈ t, 1 / 2 ≤ |y - b| := fun y => by
    rw [mem_holedDisc_iff, ← forall_image_re (p := fun z => 1 / 2 ≤ ‖y - z‖) ha, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, t]
  have hop : ∀ y : ℝ, (y : ℂ) ∈ openHoledDisc R a ↔ |y| < R ∧ ∀ b ∈ t, 1 / 2 < |y - b| :=
      fun y => by
    rw [mem_openHoledDisc_iff, ← forall_image_re (p := fun z => 1 / 2 < ‖y - z‖) ha,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, t]
  have hd : ∀ b ∈ t, ∀ b' ∈ t, b < b' → b + 1 < b' :=
    (forall_image_re (p := fun z => ∀ b' ∈ t, z.re < b' → z.re + 1 < b') ha).2 fun z hz =>
      (forall_image_re (p := fun w => z.re < w.re → z.re + 1 < w.re) ha).2 fun w hw hlt => by
        have h₁ := h.pairwise hz hw (by rintro rfl; exact hlt.false)
        rw [show z = (z.re : ℂ) from Complex.ext rfl (ha z hz), show w = (w.re : ℂ) from
          Complex.ext rfl (ha w hw), dist_ofReal, abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at h₁
        linarith
  have hR := h.half_lt
  let s := insert (-R) (t.image (· + 1 / 2))
  have hex : ∀ x : ℝ, ∃ r, x < R → x < r ∧ r ≤ R ∧ (∀ b ∈ t, x < b - 1 / 2 → r ≤ b - 1 / 2) ∧
      (r = R ∨ ∃ b ∈ t, r = b - 1 / 2) := fun x => by
    set F := insert R ((t.image (· - 1 / 2)).filter (x < ·))
    have hF := F.min'_mem (Finset.insert_nonempty _ _)
    refine ⟨F.min' (Finset.insert_nonempty _ _), fun hx => ⟨?_,
      F.min'_le _ (Finset.mem_insert_self R _), fun b hb hxb => F.min'_le _
        (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hb, hxb⟩)), ?_⟩⟩
    · rcases Finset.mem_insert.1 hF with e | e
      exacts [hx.trans_eq e.symm, (Finset.mem_filter.1 e).2]
    · refine (Finset.mem_insert.1 hF).imp_right fun e => ?_
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 e).1
      exact ⟨b, hb, e.symm⟩
  choose r hr using hex
  have hs : ∀ x ∈ s, -R ≤ x ∧ x < R ∧ (x = -R ∨ ∃ b ∈ t, x = b + 1 / 2) := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, by linarith, Or.inl rfl⟩
    · obtain ⟨b, hbt, rfl⟩ := Finset.mem_image.1 hx
      have := hb b hbt
      have := abs_lt.1 (lt_sub_iff_add_lt.2 this)
      exact ⟨by linarith, by linarith, Or.inr ⟨b, hbt, rfl⟩⟩
  -- the holes lie on one side of a gap
  have hside : ∀ x ∈ s, ∀ b ∈ t, r x ≤ b - 1 / 2 ∨ b + 1 / 2 ≤ x := fun x hx b hbt => by
    obtain ⟨h₁, h₂, h₃⟩ := hs x hx
    obtain ⟨-, -, h₄, -⟩ := hr x h₂
    have hb' := abs_lt.1 (lt_sub_iff_add_lt.2 (hb b hbt))
    by_cases hxb : x < b - 1 / 2
    · exact Or.inl (h₄ b hbt hxb)
    · rcases h₃ with rfl | ⟨b', hb't, rfl⟩
      · linarith
      · exact Or.inr (by
          by_contra hlt
          linarith [hd b' hb't b hbt (by linarith)])
  refine ⟨s, r, fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hs x hx
    obtain ⟨h₄, h₅, h₆, h₇⟩ := hr x h₂
    refine ⟨h₄, fun y hy => (hcl y).2 ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      fun b hbt => ?_⟩, fun y hy => (hop y).2 ⟨abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      fun b hbt => ?_⟩, fun hx' => ?_, fun hx' => ?_⟩
    · rcases hside x hx b hbt with h | h
      · exact le_abs.2 (Or.inr (by linarith [hy.2]))
      · exact le_abs.2 (Or.inl (by linarith [hy.1]))
    · rcases hside x hx b hbt with h | h
      · exact lt_abs.2 (Or.inr (by linarith [hy.2]))
      · exact lt_abs.2 (Or.inl (by linarith [hy.1]))
    · rw [hop] at hx'
      rcases h₃ with rfl | ⟨b, hbt, rfl⟩
      · linarith [neg_le_abs (-R)]
      · have := hx'.2 b hbt
        norm_num at this
    · rw [hop] at hx'
      rcases h₇ with e | ⟨b, hbt, e⟩
      · linarith [le_abs_self (r x)]
      · have := hx'.2 b hbt
        rw [e] at this
        norm_num at this
  · obtain ⟨h₁, h₂, h₃⟩ := hs y hy
    obtain ⟨h₄, h₅, h₆⟩ := hs x hx
    rcases h₃ with rfl | ⟨b, hbt, rfl⟩
    · linarith
    · rcases hside x hx b hbt with h | h <;> linarith
  · rw [hcl] at hy
    set F := s.filter (· ≤ y)
    have hF : F.Nonempty :=
      ⟨-R, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, (abs_le.1 hy.1).1⟩⟩
    obtain ⟨hxs, hxy⟩ := Finset.mem_filter.1 (F.max'_mem hF)
    refine ⟨F.max' hF, hxs, hxy, ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hs _ hxs
    obtain ⟨h₄, h₅, h₆, h₇⟩ := hr _ h₂
    rcases h₇ with e | ⟨b, hbt, e⟩
    · exact e ▸ (abs_le.1 hy.1).2
    · by_contra hlt
      have h₈ := le_abs.1 (hy.2 b hbt)
      have h₉ : b + 1 / 2 ≤ y := by rcases h₈ with h | h <;> linarith
      have := F.le_max' _ (Finset.mem_filter.2
        ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· + 1 / 2) hbt), h₉⟩)
      linarith

/-- **The Schoenflies theorem for the images of crosscuts of a disc** under a homeomorphism of the
plane. -/
theorem exists_eqOn_crosscuts {ι : Type*} {T u : ℂ ≃ₜ ℂ} (s : Finset ι) {L : ι → Set ℂ}
    {p q : ι → ℂ} (hL : ∀ i ∈ s, IsArc (L i) (p i) (q i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j))
    (hp : ∀ i ∈ s, p i ∈ T '' sphere 0 1 ∧ u (p i) = p i)
    (hq : ∀ i ∈ s, q i ∈ T '' sphere 0 1 ∧ u (q i) = q i)
    (hi : ∀ i ∈ s, ∀ z ∈ L i, z ≠ p i → z ≠ q i → z ∈ T '' ball 0 1 ∧ u z ∈ T '' ball 0 1) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z ∉ T '' ball 0 1, H z = z) ∧ ∀ i ∈ s, EqOn H u (L i) := by
  have hmem : ∀ {S : Set ℂ} {z : ℂ}, z ∈ T '' S → T.symm z ∈ S := by
    rintro S _ ⟨w, hw, rfl⟩
    rwa [T.symm_apply_apply]
  have hJ := isJordanCurve_sphere one_pos
  have hin := inside_sphere one_pos
  have hsub : ∀ i ∈ s, ∀ z ∈ L i, z ≠ p i → z ≠ q i →
      T.symm z ∈ ball 0 1 ∧ T.symm (u z) ∈ ball 0 1 :=
    fun i his z hz h₁ h₂ => (hi i his z hz h₁ h₂).imp hmem hmem
  obtain ⟨H, hc, hinj, him, hid, hH⟩ := exists_homeomorph_cell_extending_crosscuts s hJ hJ
    continuousOn_id (injOn_id _) (image_id _) (fun i => T.symm '' L i)
    (fun i => T.symm '' (u '' L i)) (fun i => T.symm (p i)) (fun i => T.symm (q i))
    (fun i his => (hL i his).image T.symm.continuous.continuousOn T.symm.injective.injOn)
    (fun i his => by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h₁ : z = p i
      · simp [h₁]
      by_cases h₂ : z = q i
      · simp [h₂]
      exact Or.inl (hin ▸ (hsub i his z hz h₁ h₂).1))
    (fun i his => hmem (hp i his).1) (fun i his => hmem (hq i his).1)
    (fun i his j hjs hij => disjoint_image_iff T.symm.injective |>.2 (hd i his j hjs hij))
    (fun i his => by
      have := ((hL i his).image u.continuous.continuousOn u.injective.injOn).image
        T.symm.continuous.continuousOn T.symm.injective.injOn
      rwa [(hp i his).2, (hq i his).2] at this)
    (fun i his => by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases h₁ : z = p i
      · simp [h₁, (hp i his).2]
      by_cases h₂ : z = q i
      · simp [h₂, (hq i his).2]
      exact Or.inl (hin ▸ (hsub i his z hz h₁ h₂).2))
    (fun i his j hjs hij => disjoint_image_iff T.symm.injective |>.2
      (disjoint_image_iff u.injective |>.2 (hd i his j hjs hij)))
    (fun _ => T.symm ∘ u ∘ T)
    (fun i his => ⟨by fun_prop, (T.symm.injective.comp (u.injective.comp T.injective)).injOn, by
      simp [image_image], by simp [(hp i his).2], by simp [(hq i his).2]⟩)
  obtain ⟨G, hG, hG'⟩ := hJ.exists_homeomorph_of_cell hc hinj him hid
  refine ⟨T.symm.trans (G.trans T), fun z hz => ?_, fun i his z hz => ?_⟩
  · have := hG' (T.symm z) fun h => hz ⟨_, hin ▸ h, T.apply_symm_apply z⟩
    simp [this]
  · have hzc : T.symm z ∈ cell (sphere (0 : ℂ) 1) := by
      by_cases h₁ : z = p i
      · exact Or.inr (h₁ ▸ hmem (hp i his).1)
      by_cases h₂ : z = q i
      · exact Or.inr (h₂ ▸ hmem (hq i his).1)
      exact Or.inl (hin ▸ (hsub i his z hz h₁ h₂).1)
    have := hH i his (mem_image_of_mem _ hz)
    simp [hG hzc, this]

/-- **The Alexander method in a disc with a row of holes.**  A homeomorphism which moves only points
of the open disc with holes is isotopic to the identity in it, if the axis and its image run in a
disc. -/
theorem IsRowDisc.isotopicThrough_of_cell (h : IsRowDisc R a) {T u : ℂ ≃ₜ ℂ}
    (hu : ∀ z ∉ openHoledDisc R a, u z = z) (hT : T '' ball 0 1 ⊆ openHoledDisc R a)
    (hb : ∀ x : ℝ, (x : ℂ) ∈ openHoledDisc R a → (x : ℂ) ∈ T '' ball 0 1 ∧ u x ∈ T '' ball 0 1)
    (hs : ∀ x : ℝ, (x : ℂ) ∈ holedDisc R a \ openHoledDisc R a → (x : ℂ) ∈ T '' sphere 0 1) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 := by
  obtain ⟨s, r, hr, hord, hcov⟩ := h.exists_gaps
  have hend : ∀ y : ℝ, (y : ℂ) ∈ holedDisc R a → (y : ℂ) ∉ openHoledDisc R a →
      (y : ℂ) ∈ T '' sphere 0 1 ∧ u y = y := fun y hy hy' => ⟨hs y ⟨hy, hy'⟩, hu _ hy'⟩
  obtain ⟨H, hH, hHu⟩ := exists_eqOn_crosscuts (T := T) (u := u) s
    (L := fun x => Complex.ofReal '' Icc x (r x)) (p := fun x => x) (q := fun x => r x)
    (fun x hx => by
      have := (isArc_segment (hr x hx).1.ne).image Complex.continuous_ofReal.continuousOn
        Complex.ofReal_injective.injOn
      rwa [segment_eq_Icc (hr x hx).1.le] at this)
    (fun x hx y hy hxy => disjoint_image_iff Complex.ofReal_injective |>.2
      (disjoint_left.2 fun z hz hz' => hxy.lt_or_gt.elim
        (fun h => (hz.2.trans_lt (hord x hx y hy h)).not_ge hz'.1)
        fun h => (hz'.2.trans_lt (hord y hy x hx h)).not_ge hz.1))
    (fun x hx => hend x ((hr x hx).2.1 x (left_mem_Icc.2 (hr x hx).1.le)) (hr x hx).2.2.2.1)
    (fun x hx => hend (r x) ((hr x hx).2.1 _ (right_mem_Icc.2 (hr x hx).1.le)) (hr x hx).2.2.2.2)
    (fun x hx => by
      rintro _ ⟨y, hy, rfl⟩ h₁ h₂
      exact hb y ((hr x hx).2.2.1 y ⟨hy.1.lt_of_ne fun e => h₁ (by rw [e]),
        hy.2.lt_of_ne fun e => h₂ (by rw [e])⟩))
  have hHO : ∀ z ∉ openHoledDisc R a, H z = z := fun z hz => hH z fun h => hz (hT h)
  have hk : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) (H⁻¹ * u) 1 :=
    h.isotopicThrough_of_axis (fun z hz => H.injective (by
      rw [← Homeomorph.mul_apply, mul_inv_cancel_left, hu z hz, hHO z hz])) fun x => H.injective (by
      rw [← Homeomorph.mul_apply, mul_inv_cancel_left]
      by_cases hx : (x : ℂ) ∈ holedDisc R a
      · obtain ⟨y, hy, hxy⟩ := hcov x hx
        exact (hHu y hy (mem_image_of_mem _ hxy)).symm
      · have hx' := fun h => hx (BordismPresentation.openHoledDisc_subset R a h)
        rw [hu _ hx', hHO _ hx'])
  simpa using (isotopicThrough_of_ball hT hH).mul_one hk

end FurtherTheorems.MaximalMarkings
