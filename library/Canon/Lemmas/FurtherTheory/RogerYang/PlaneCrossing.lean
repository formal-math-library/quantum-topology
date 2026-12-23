/-
The crossing relation for curves of a surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneDisc
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# The crossing relation for multicurves

Let two strands of a generalized multicurve cross in a disc of the surface off the punctures.  The
multicurve is the sum of its two smoothings in the classical limit.  This is the first relation of
the algebra of curves of Roger and Yang, for curves that lie on the surface.

## Main definitions and results

* `FurtherTheory.RogerYang.IsCross K ψ κ s v`: in the disc `ψ` two strands cross.
* `FurtherTheory.RogerYang.IsCross.exists_isLift`: a link whose strands cross as in the standard
  picture.
* `FurtherTheory.RogerYang.Multicurve.IsResolved o γ γA γB`: a crossing of `γ` and its two
  smoothings.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_eq_add_of_isResolved`: the crossing relation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {ψ : ℝ × ℝ → Sbar}
  {κ : Bool → Fin n ⊕ Fin m} {s v : Bool → ℝ}

/-- In the disc `ψ` the curves are two strands that run at constant speed over the two axes. -/
structure IsCross (K : Fin n ⊕ Fin m → ℝ → Sbar) (ψ : ℝ × ℝ → Sbar)
    (κ : Bool → Fin n ⊕ Fin m) (s v : Bool → ℝ) : Prop where
  ne_zero : ∀ b, v b ≠ 0
  strand : ∀ b, ∀ x ∈ Icc (-3 : ℝ) 3, s b + v b * x ∈ coreDom (n := n) (m := m) (κ b) ∧
    K (κ b) (s b + v b * x) = ψ (cond b (x, 0) (0, x))
  only : ∀ μ, ∀ t ∈ coreDom (n := n) (m := m) μ, K μ t ∈ ψ '' planeSquare 3 →
    ∃ b, ∃ x ∈ Icc (-3 : ℝ) 3, SameParam μ (κ b) t (s b + v b * x)

/-- Parameters of one point stay so when both are moved. -/
theorem sameParam_add {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ} (h : SameParam κ κ' t t') (d : ℝ) :
    SameParam κ κ' (t + d) (t' + d) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact .rfl
  · exact ⟨rfl, .inr ⟨hk, z, by ring⟩⟩

theorem planeSquare_mono {a b : ℝ} (h : a ≤ b) : planeSquare a ⊆ planeSquare b :=
  prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)

/-- The two axes lie in the square. -/
theorem axis_mem_planeSquare {b : Bool} {x a : ℝ} (hx : x ∈ Icc (-a) a) :
    (cond b (x, 0) (0, x) : ℝ × ℝ) ∈ planeSquare a := by
  have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  cases b
  exacts [⟨h0, hx⟩, ⟨hx, h0⟩]

theorem axis_mem_planeSquare_iff {b : Bool} {x a : ℝ} :
    (cond b (x, 0) (0, x) : ℝ × ℝ) ∈ planeSquare a ↔ x ∈ Icc (-a) a := by
  refine ⟨fun h => ?_, axis_mem_planeSquare⟩
  cases b
  exacts [h.2, h.1]

open Classical in
/-- The height of the strands over a crossing: a hill over the first axis, a valley over the second
one. -/
def crossHeight (κ : Bool → Fin n ⊕ Fin m) (s v : Bool → ℝ) (μ : Fin n ⊕ Fin m) (t : ℝ) : ℝ :=
  if h : ∃ q : Bool × ℝ, q.2 ∈ Icc (-3 : ℝ) 3 ∧ SameParam μ (κ q.1) t (s q.1 + v q.1 * q.2) then
    cond h.choose.1 1 (-1) * Skein.hill h.choose.2 else 0

/-- Off the disc the height over a crossing vanishes. -/
theorem IsCross.crossHeight_eq_zero (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    {μ : Fin n ⊕ Fin m} {t : ℝ} (ht : K μ t ∉ ψ '' planeSquare 3) : crossHeight κ s v μ t = 0 := by
  refine dif_neg ?_
  rintro ⟨⟨b, x⟩, hx, hs⟩
  rw [hK.eq_of_sameParam hs, (h.strand b x hx).2] at ht
  exact ht (mem_image_of_mem _ (axis_mem_planeSquare hx))

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}

section Cross

omit [T2Space Sbar]

/-- The two strands have different parameters at the crossing. -/
theorem IsCross.not_sameParam (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2)) :
    ¬SameParam (κ true) (κ false) (s true) (s false) := fun hs => by
  have h1 := abs_pos.2 (h.ne_zero true)
  have h2 := abs_pos.2 (h.ne_zero false)
  obtain ⟨d, hd, l1, l2⟩ : ∃ d > 0, d ≤ |v true| ∧ d ≤ |v false| :=
    ⟨min |v true| |v false|, lt_min h1 h2, min_le_left _ _, min_le_right _ _⟩
  have key : ∀ b, d ≤ |v b| → d / v b ∈ Icc (-3 : ℝ) 3 := fun b hb => by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hd]
    exact ((div_le_one (abs_pos.2 (h.ne_zero b))).2 hb).trans (by norm_num)
  have h3 := (h.strand true _ (key true l1)).2
  have h4 := (h.strand false _ (key false l2)).2
  rw [mul_div_cancel₀ _ (h.ne_zero _)] at h3 h4
  have := injOn_disc hψ (axis_mem_planeSquare (b := true) (key true l1))
    (axis_mem_planeSquare (b := false) (key false l2))
    (h3.symm.trans ((hK.eq_of_sameParam (sameParam_add hs d)).trans h4))
  exact div_ne_zero hd.ne' (h.ne_zero true) (congrArg Prod.fst this)

/-- A parameter belongs to one point of the two strands. -/
theorem IsCross.unique (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    {μ : Fin n ⊕ Fin m} {t : ℝ} {b b' : Bool} {x x' : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3)
    (hx' : x' ∈ Icc (-3 : ℝ) 3) (hs : SameParam μ (κ b) t (s b + v b * x))
    (hs' : SameParam μ (κ b') t (s b' + v b' * x')) : b = b' ∧ x = x' := by
  have e := injOn_disc hψ (axis_mem_planeSquare hx) (axis_mem_planeSquare hx')
    ((h.strand b x hx).2.symm.trans
      ((hK.eq_of_sameParam (hs.symm.trans hs')).trans (h.strand b' x' hx').2))
  have hn := h.not_sameParam hK hψ
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Prod.mk.injEq] at e
  · exact ⟨rfl, e.2⟩
  · obtain ⟨rfl, rfl⟩ := e
    exact absurd (hs'.symm.trans hs) (by simpa using hn)
  · obtain ⟨rfl, rfl⟩ := e
    exact absurd (hs.symm.trans hs') (by simpa using hn)
  · exact ⟨rfl, e.1⟩

theorem IsCross.crossHeight_eq (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    {μ : Fin n ⊕ Fin m} {t : ℝ} {b : Bool} {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3)
    (hs : SameParam μ (κ b) t (s b + v b * x)) :
    crossHeight κ s v μ t = cond b 1 (-1) * Skein.hill x := by
  have he : ∃ q : Bool × ℝ, q.2 ∈ Icc (-3 : ℝ) 3 ∧ SameParam μ (κ q.1) t (s q.1 + v q.1 * q.2) :=
    ⟨(b, x), hx, hs⟩
  obtain ⟨h1, h2⟩ := h.unique hK hψ he.choose_spec.1 hx he.choose_spec.2 hs
  rw [crossHeight, dif_pos he, h1, h2]

theorem IsCross.crossHeight_eq_of_sameParam (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    {μ μ' : Fin n ⊕ Fin m} {t t' : ℝ} (hs : SameParam μ μ' t t') :
    crossHeight κ s v μ t = crossHeight κ s v μ' t' := by
  by_cases he : ∃ q : Bool × ℝ, q.2 ∈ Icc (-3 : ℝ) 3 ∧ SameParam μ (κ q.1) t (s q.1 + v q.1 * q.2)
  · obtain ⟨⟨b, x⟩, hx, hs'⟩ := he
    rw [h.crossHeight_eq hK hψ hx hs', h.crossHeight_eq hK hψ hx (hs.symm.trans hs')]
  · rw [crossHeight, crossHeight, dif_neg he, dif_neg fun ⟨q, hq, hs'⟩ => he ⟨q, hq, hs.trans hs'⟩]

end Cross

/-- The height over a crossing is smooth along the curves. -/
theorem IsCross.contDiffOn_crossHeight (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (μ : Fin n ⊕ Fin m) :
    ContDiffOn ℝ ∞ (crossHeight κ s v μ) (coreDom (n := n) (m := m) μ) := by
  intro t ht
  have h23 := planeSquare_mono (show (2 : ℝ) ≤ 3 by norm_num)
  have hax : ∀ b, ∀ x ∈ Icc (-3 : ℝ) 3, ψ (cond b (x, 0) (0, x)) ∈ ψ '' planeSquare 2 →
      x ∈ Icc (-2 : ℝ) 2 := by
    rintro b x hx ⟨p, hp, e⟩
    obtain rfl := injOn_disc hψ (h23 hp) (axis_mem_planeSquare hx) e
    exact axis_mem_planeSquare_iff.1 hp
  by_cases hin : K μ t ∈ ψ '' planeSquare 2
  · obtain ⟨b, x, hx, hs⟩ := h.only μ t ht (image_mono h23 hin)
    rw [hK.eq_of_sameParam hs, (h.strand b x hx).2] at hin
    have hx2 := hax b x hx hin
    have hev : ∀ᶠ t' in 𝓝 t, x + (t' - t) / v b ∈ Ioo (-3 : ℝ) 3 :=
      (show Continuous fun t' => x + (t' - t) / v b by fun_prop).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simpa using by linarith [hx2.1]) (by simpa using by linarith [hx2.2]))
    have hsm : ContDiffAt ℝ ∞ (fun t' => cond b 1 (-1) * Skein.hill (x + (t' - t) / v b)) t :=
      (contDiff_const.mul (Skein.contDiff_hill.comp (by fun_prop))).contDiffAt
    refine (hsm.congr_of_eventuallyEq (hev.mono fun t' ht' => ?_)).contDiffWithinAt
    refine h.crossHeight_eq hK hψ (Ioo_subset_Icc_self ht') ?_
    have := sameParam_add hs (t' - t)
    rwa [add_sub_cancel, show s b + v b * x + (t' - t) = s b + v b * (x + (t' - t) / v b) by
      rw [mul_add, mul_div_cancel₀ _ (h.ne_zero b)]; ring] at this
  · have hev : ∀ᶠ t' in 𝓝[coreDom (n := n) (m := m) μ] t, K μ t' ∉ ψ '' planeSquare 2 :=
      (hK.continuousOn μ t ht).eventually
        ((isClosed_image_planeSquare hψ 2).isOpen_compl.mem_nhds hin)
    have hz : ∀ t', K μ t' ∉ ψ '' planeSquare 2 → crossHeight κ s v μ t' = 0 := by
      intro t' ht'
      by_cases he : ∃ q : Bool × ℝ, q.2 ∈ Icc (-3 : ℝ) 3 ∧
          SameParam μ (κ q.1) t' (s q.1 + v q.1 * q.2)
      · obtain ⟨⟨b, x⟩, hx, hs⟩ := he
        have hx2 : x ∉ Icc (-2 : ℝ) 2 := fun hx2 => ht' <| by
          rw [hK.eq_of_sameParam hs, (h.strand b x hx).2]
          exact mem_image_of_mem _ (axis_mem_planeSquare hx2)
        rw [mem_Icc, ← abs_le, not_le] at hx2
        rw [h.crossHeight_eq hK hψ hx hs, Skein.hill_of_one_le (by linarith), mul_zero]
      · rw [crossHeight, dif_neg he]
    exact contDiffWithinAt_const.congr_of_eventuallyEq (hev.mono hz) (hz t hin)

/-- A smooth function that is one at finitely many points and vanishes on a closed set. -/
theorem exists_one_of_finite {F D : Set Sbar} (hF : F.Finite) (hD : IsClosed D)
    (h : Disjoint F D) : ∃ g : Sbar → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∈ F, g x = 1) ∧
      ∀ x ∈ D, g x = 0 := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, contMDiff_const, by simp, fun _ _ => rfl⟩
  | @insert a F _ _ ih =>
    obtain ⟨g, hg, h1, h0⟩ := ih (h.mono_left (subset_insert _ _))
    have ha : a ∉ D := disjoint_left.1 h (mem_insert _ _)
    obtain ⟨b, hb, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 2)
      (hD.isOpen_compl.mem_nhds ha)).mem_iff.1 univ_mem
    refine ⟨fun x => 1 - (1 - g x) * (1 - b x), contMDiff_const.sub
      ((contMDiff_const.sub hg).mul (contMDiff_const.sub b.contMDiff)), ?_, fun x hx => ?_⟩
    · rintro x (rfl | hx)
      · simp
      · simp [h1 x hx]
    · have : b x = 0 := by
        by_contra hne
        exact hb (subset_tsupport _ hne) hx
      simp [this, h0 x hx]

/-- **Heights of a crossing.**  There is a link over the curves whose strands have the heights of
the standard crossing. -/
theorem IsCross.exists_isLift (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (hf : (multiplePoints K).Finite) :
    ∃ H, IsLift K H (1 / 4) ∧ ∀ μ t, K μ t ∈ ψ '' planeSquare 3 →
      H μ t = crossHeight κ s v μ t := by
  obtain ⟨H₀, r, h₀⟩ := hK.exists_isLift hf
  obtain ⟨g, hg, hg1, hg0⟩ := exists_one_of_finite
    (hf.subset (sdiff_subset (t := ψ '' planeSquare 3))) (isClosed_image_planeSquare hψ 3)
    disjoint_sdiff_left
  have hr := h₀.pos
  have hs : ∀ μ, ContDiffOn ℝ ∞ (fun t => g (K μ t) * ((4 * r)⁻¹ * H₀ μ t) + crossHeight κ s v μ t)
      (coreDom (n := n) (m := m) μ) := fun μ =>
    ((hg.comp_contMDiffOn (hK.contMDiffOn μ)).contDiffOn.mul
      (contDiffOn_const.mul (h₀.contDiffOn_coreDom μ))).add (h.contDiffOn_crossHeight hK hψ μ)
  refine ⟨fun μ t => g (K μ t) * ((4 * r)⁻¹ * H₀ μ t) + crossHeight κ s v μ t,
    ⟨by norm_num, fun i => contDiffOn_univ.1 (hs (.inl i)), fun i t => ?_, fun j => hs (.inr j),
      fun μ μ' t ht t' ht' e hne => ?_⟩,
    fun μ t ht => by simp only [hg0 _ ht, zero_mul, zero_add]⟩
  · simp only [h₀.periodic i t, hK.periodic i t]
    rw [h.crossHeight_eq_of_sameParam hK hψ (μ := .inl i) (μ' := .inl i) (t := t + 1) (t' := t)
      ⟨rfl, .inr ⟨rfl, -1, by simp⟩⟩]
  · by_cases hin : K μ t ∈ ψ '' planeSquare 3
    · obtain ⟨b, x, hx, hs⟩ := h.only μ t ht hin
      obtain ⟨b', x', hx', hs'⟩ := h.only μ' t' ht' (e ▸ hin)
      simp only [hg0 _ hin, hg0 _ (e ▸ hin), zero_mul, zero_add, h.crossHeight_eq hK hψ hx hs,
        h.crossHeight_eq hK hψ hx' hs']
      have e' := injOn_disc hψ (axis_mem_planeSquare hx) (axis_mem_planeSquare hx')
        ((h.strand b x hx).2.symm.trans ((hK.eq_of_sameParam hs).symm.trans
          (e.trans ((hK.eq_of_sameParam hs').trans (h.strand b' x' hx').2))))
      cases b <;> cases b' <;> simp only [cond_true, cond_false, Prod.mk.injEq] at e'
      · obtain rfl := e'.2
        exact absurd (hs.trans hs'.symm) hne
      · obtain ⟨rfl, rfl⟩ := e'
        norm_num [Skein.hill_zero]
      · obtain ⟨rfl, rfl⟩ := e'
        norm_num [Skein.hill_zero]
      · obtain rfl := e'.1
        exact absurd (hs.trans hs'.symm) hne
    · have hin' : K μ' t' ∉ ψ '' planeSquare 3 := e ▸ hin
      have hx : K μ t ∈ multiplePoints K := ⟨μ, μ', t, ht, t', ht', rfl, e.symm, hne⟩
      simp only [h.crossHeight_eq_zero hK hin, h.crossHeight_eq_zero hK hin', ← e,
        hg1 _ ⟨hx, hin⟩, one_mul, add_zero]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity), inv_mul_eq_div,
        lt_div_iff₀ (by positivity)]
      linarith [h₀.separated μ μ' t ht t' ht' e hne]

/-- The crossing of two ribbons, strand by strand. -/
theorem mem_ribbonCrossing_iff {q : EuclideanSpace ℝ (Fin 3)} : q ∈ ribbonCrossing ↔
    ∃ (b : Bool) (x : ℝ), (q 0, q 1) = cond b (x, 0) (0, x) ∧
      |q 2 - cond b 1 (-1) * Skein.hill x| ≤ 1 / 4 := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨true, q 0, Prod.ext rfl h1, by simpa [Skein.hill] using h2⟩
    · exact ⟨false, q 1, Prod.ext h1 rfl, by simpa [Skein.hill] using h2⟩
  · rintro ⟨_ | _, x, h1, h2⟩ <;> simp only [cond_true, cond_false, Prod.mk.injEq] at h1 h2
    · exact .inr ⟨h1.1, by simpa [Skein.hill, h1.2] using h2⟩
    · exact .inl ⟨h1.2, by simpa [Skein.hill, h1.1] using h2⟩

section Link

variable {H : Fin n ⊕ Fin m → ℝ → ℝ}

omit [T2Space Sbar] in
/-- The heights of the strands over the disc of a crossing. -/
theorem IsCross.mem_heightsOver_iff (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (hH : ∀ μ t, K μ t ∈ ψ '' planeSquare 3 → H μ t = crossHeight κ s v μ t) {p : ℝ × ℝ}
    (hp : p ∈ planeSquare 3) {z : ℝ} : z ∈ heightsOver K H (ψ p) ↔
      ∃ (b : Bool) (x : ℝ), p = cond b (x, 0) (0, x) ∧ z = cond b 1 (-1) * Skein.hill x := by
  constructor
  · rintro ⟨μ, t, ht, e, rfl⟩
    have hin : K μ t ∈ ψ '' planeSquare 3 := ⟨p, hp, e.symm⟩
    obtain ⟨b, x, hx, hs⟩ := h.only μ t ht hin
    exact ⟨b, x, injOn_disc hψ hp (axis_mem_planeSquare hx)
      (e.symm.trans ((hK.eq_of_sameParam hs).trans (h.strand b x hx).2)),
      (hH μ t hin).trans (h.crossHeight_eq hK hψ hx hs)⟩
  · rintro ⟨b, x, rfl, rfl⟩
    have hx := axis_mem_planeSquare_iff.1 hp
    obtain ⟨h1, h2⟩ := h.strand b x hx
    exact ⟨κ b, _, h1, h2, (hH _ _ ⟨_, hp, h2.symm⟩).trans (h.crossHeight_eq hK hψ hx .rfl)⟩

omit [T2Space Sbar] in
/-- The strands of the link over a crossing run lengthwise. -/
theorem IsCross.isCrossStrip (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (hH : ∀ μ t, K μ t ∈ ψ '' planeSquare 3 → H μ t = crossHeight κ s v μ t) (b : Bool)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hσ : ∀ x y, (ψ (σ (x, y) 0, σ (x, y) 1), σ (x, y) 2) =
      (ψ (cond b (x, 0) (0, x)), cond b 1 (-1) * Skein.hill x + 1 / 4 * y)) :
    IsCrossStrip (loopBands K H (1 / 4)) (fun p => (ψ (p 0, p 1), p 2)) σ ∨
      IsArcCrossStrip (arcBands K H (1 / 4)) (fun p => (ψ (p 0, p 1), p 2)) σ := by
  refine RibbonSurgery.isCrossStrip_or_of_strip (k := κ b) (s₀ := s b) (h.ne_zero b) abs_one
    fun x hx y _ => ?_
  obtain ⟨h3, h4⟩ := h.strand b x hx
  refine ⟨h3, ?_⟩
  rw [one_mul, sumElim_bands, hH _ _ (h4 ▸ mem_image_of_mem _ (axis_mem_planeSquare hx)),
    h.crossHeight_eq hK hψ hx .rfl, h4, hσ]

/-- **A smoothing of a crossing.**  Curves that run simply along `S` in the disc of a crossing and
agree with the crossing curves outside it carry a link that is a flat ribbon over `S` in the ball
and agrees with the crossing link outside it. -/
theorem IsCross.exists_isLift_of_isSmoothed (h : IsCross K ψ κ s v) (hK : IsShadow V K)
    (hψ : IsOrientedBall (thickenedOrientation o) fun p => (ψ (p 0, p 1), p 2))
    (hf : (multiplePoints K).Finite) (h' : IsLift K H (1 / 4))
    (hH : ∀ μ t, K μ t ∈ ψ '' planeSquare 3 → H μ t = crossHeight κ s v μ t)
    {K' : Fin n' ⊕ Fin m' → ℝ → Sbar} (hK' : IsShadow V K') (hf' : (multiplePoints K').Finite)
    {S : Set (ℝ × ℝ)} (hS : IsSmoothed K' ψ S)
    (hr : AgreeOff (ψ '' planeSquare 2) K K') :
    ∃ H', ∃ h'' : IsLift K' H' (1 / 4),
      (h''.link hK').1 ∩ (fun q => (ψ (q 0, q 1), q 2)) '' standardBall =
        (fun q => (ψ (q 0, q 1), q 2)) '' ({q | |q 2| ≤ 1 / 4 ∧ (q 0, q 1) ∈ S} ∩ standardBall) ∧
      (h'.link hK).1 \ (fun q => (ψ (q 0, q 1), q 2)) '' standardBall =
        (h''.link hK').1 \ (fun q => (ψ (q 0, q 1), q 2)) '' standardBall := by
  have h23 := planeSquare_mono (show (2 : ℝ) ≤ 3 by norm_num)
  obtain ⟨H', h1, h2, h3⟩ := h'.exists_isLift_of_isSmoothed hψ hK' hK hf' hf hS hr.2 hr.1
    (g := fun _ => 0) contMDiff_const (by
      rintro _ ⟨p, hp, rfl⟩ hp2 z hz
      obtain ⟨b, x, rfl, rfl⟩ := (h.mem_heightsOver_iff hK hψ hH hp).1 hz
      have hx : x ∉ Icc (-2 : ℝ) 2 := fun hx => hp2 (mem_image_of_mem _ (axis_mem_planeSquare hx))
      rw [mem_Icc, ← abs_le, not_le] at hx
      rw [Skein.hill_of_one_le (by linarith), mul_zero])
  refine ⟨H', h1, h1.link_inter_image_standardBall hK' fun q hq => ?_, Subset.antisymm
    (h'.link_diff_image_standardBall_subset hK hK' h1 (fun x hx => (h3 x hx).symm) ?_)
    (h1.link_diff_image_standardBall_subset hK' hK h' h3 fun x hx z hz => ?_)⟩
  · have hq3 := mem_planeSquare_of_mem_standardBall hq
    constructor
    · rintro ⟨hz, hqS⟩
      obtain ⟨μ, t, ht, e⟩ := (hS.image _ hq3).2 hqS
      have hm : H' μ t ∈ heightsOver K' H' (ψ (q 0, q 1)) := ⟨μ, t, ht, e, rfl⟩
      exact ⟨_, hm, by rwa [h2 _ (mem_image_of_mem _ hq3) _ hm, sub_zero]⟩
    · rintro ⟨z, hz, hqz⟩
      rw [h2 _ (mem_image_of_mem _ hq3) z hz, sub_zero] at hqz
      obtain ⟨μ, t, ht, e, -⟩ := hz
      exact ⟨hqz, (hS.image _ hq3).1 ⟨μ, t, ht, e⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ z hz
    obtain ⟨b, x, rfl, rfl⟩ := (h.mem_heightsOver_iff hK hψ hH (h23 hp)).1 hz
    have h4 := Skein.hill_nonneg x
    have h5 := Skein.hill_le_one x
    rw [abs_mul, abs_of_nonneg h4]
    cases b <;> norm_num <;> linarith
  · rw [h2 x (image_mono h23 hx) z hz]
    norm_num

end Link

/-- The multicurves `γA` and `γB` are the two smoothings of the multicurve `γ` at a crossing: in a
disc `ψ` of the surface off the punctures `γ` is two strands over the two axes, `γA` joins each end
of the first strand to the end of the second one next clockwise, `γB` to the other one.  The three
multicurves agree outside the disc. -/
def Multicurve.IsResolved (o : Manifold.Orientation (𝓡 2) Sbar) (γ γA γB : Multicurve V) : Prop :=
  ∃ (ψ : ℝ × ℝ → Sbar) (κ : Bool → Fin γ.n ⊕ Fin γ.m) (s v : Bool → ℝ),
    IsOrientedBall (thickenedOrientation o) (fun p => (ψ (p 0, p 1), p 2)) ∧
    (∀ p ∈ planeSquare 3, ψ p ∉ V) ∧ IsCross γ.curve ψ κ s v ∧
    IsSmoothed γA.curve ψ {p | |p.2 - p.1| = smoothAbs (p.1 + p.2)} ∧
    IsSmoothed γB.curve ψ {p | |p.1 + p.2| = smoothAbs (p.2 - p.1)} ∧
    AgreeOff (ψ '' planeSquare 2) γ.curve γA.curve ∧
    AgreeOff (ψ '' planeSquare 2) γ.curve γB.curve

/-- **The crossing relation.**  A multicurve with a crossing is the sum of its two smoothings in the
classical limit. -/
theorem ForgetsHeights.mk_eq_add_of_isResolved {R : Type*} [CommRing R] {w : V → Rˣ}
    (hw : ForgetsHeights o R w) {γ γA γB : Multicurve V} (h : γ.IsResolved o γA γB) :
    ClassicalLimit.mk o R w γ.link =
      ClassicalLimit.mk o R w γA.link + ClassicalLimit.mk o R w γB.link := by
  obtain ⟨ψ, κ, s, v, hψ, hV, hc, hA, hB, rA, rB⟩ := h
  obtain ⟨H, h', hH⟩ := hc.exists_isLift γ.isShadow hψ γ.finite
  obtain ⟨HA, hA', a1, a2⟩ := hc.exists_isLift_of_isSmoothed γ.isShadow hψ γ.finite h' hH
    γA.isShadow γA.finite hA rA
  obtain ⟨HB, hB', b1, b2⟩ := hc.exists_isLift_of_isSmoothed γ.isShadow hψ γ.finite h' hH
    γB.isShadow γB.finite hB rB
  have hT : IsCrossingTriple o (h'.link γ.isShadow) (hA'.link γA.isShadow)
      (hB'.link γB.isShadow) := by
    refine ⟨fun q => (ψ (q 0, q 1), q 2), hψ,
      fun q hq => hV _ (mem_planeSquare_of_mem_standardBall hq), ⟨_, _, _, _,
        h'.isLinkParam γ.isShadow, rfl, hc.isCrossStrip γ.isShadow hψ hH true fun x y => ?_,
        hc.isCrossStrip γ.isShadow hψ hH false fun x y => ?_⟩,
      h'.link_inter_image_standardBall γ.isShadow fun q hq => ?_, a1, b1, a2, b2⟩
    · exact Prod.ext rfl (by simp [overRibbon]; ring)
    · exact Prod.ext rfl (by simp [underRibbon]; ring)
    · simp only [mem_ribbonCrossing_iff, hc.mem_heightsOver_iff γ.isShadow hψ hH
        (mem_planeSquare_of_mem_standardBall hq)]
      exact ⟨fun ⟨b, x, h1, h2⟩ => ⟨_, ⟨b, x, h1, rfl⟩, h2⟩,
        fun ⟨_, ⟨b, x, h1, e⟩, h2⟩ => ⟨b, x, h1, e ▸ h2⟩⟩
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R w
  rw [← hw.mk_link γ h', ← hw.mk_link γA hA', ← hw.mk_link γB hB']
  refine e.injective ?_
  rw [map_add, he, he, he]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl (.inl (.inl ⟨_, _, _, hT, ?_⟩))))
  simp [sub_sub]

end FurtherTheory.RogerYang
