/-
Windows of flat disks at the levels of a framed tangle.
-/
import Canon.Lemmas.Kirby.DiskValue.TangleRibbons
import Canon.Lemmas.Kirby.EmbeddedTangle.ColumnShift
import Canon.Lemmas.Kirby.EmbeddedTangle.CubePosition

/-!
# Windows of flat disks

Near a level at which a framed tangle is vertical and flat, the tangle consists of vertical strands.
So a thin box about a flat disk at this level is a window.

## Main definitions

* `Kirby.DiskValue.levelBox`: the box about a flat disk.

## Main results

* `Kirby.DiskValue.exists_meetsIn_cylinder`: the strands in a thin box.
* `Kirby.DiskValue.eventually_isWindow`: windows of flat disks.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] {a c : ℕ} {T : FramedTangleB a c} {ζ : ℝ}

/-- **The strands in a thin box** round a part of a level at which a framed tangle is vertical and
flat. -/
theorem exists_meetsIn_cylinder (hζ : ζ ∈ Ioo 0 T.height) (hv : T.toTangleB.IsVerticalAt ζ)
    (hf : T.IsFlatAt ζ) (X : V) : ∃ δ > 0, ∀ p q : ℝ × ℝ × ℝ, p.1 < q.1 → p.2.1 < q.2.1 →
      p.2.2 < q.2.2 → p.1 + q.1 = 1 → ζ - δ ≤ p.2.2 → q.2.2 ≤ ζ + δ →
      (∀ x ∈ T.carrier, x.2.2 ∈ Icc p.2.2 q.2.2 → x.1 ≠ p.2.1 ∧ x.1 ≠ q.2.1) →
        ∃ Z : Boundary V, Z.IsCentred ∧
          MeetsIn ((ribbons T X).map toCube) (cornerBox p q) Z.cylinder := by
  obtain ⟨L, hL, hLw, δ, hδ, hδ', h⟩ := exists_levelStrands hζ hv hf
  refine ⟨δ, hδ, fun p q h₁ h₂ h₃ hpq hp hq hT => ?_⟩
  have h₁' := sub_pos.2 h₁
  have h₂' := sub_pos.2 h₂
  have h₃' := sub_pos.2 h₃
  have hI : ∀ z ∈ Icc p.2.2 q.2.2, z ∈ Icc (ζ - δ) (ζ + δ) := fun z hz =>
    ⟨hp.trans hz.1, hz.2.trans hq⟩
  have hL' : (L.map Prod.fst).Nodup := (List.pairwise_map.2 hL).imp ne_of_lt
  let Z : Boundary V :=
    { pts := {b | ∃ s ∈ L, s.1 ∈ Ioo p.2.1 q.2.1 ∧
        b = ((1 / 2, (s.1 - p.2.1) / (q.2.1 - p.2.1)), (1, 0), X, !s.2)}
      finite := by
        refine (L.finite_toSet.image fun s : ℝ × Bool =>
          (((1 / 2 : ℝ), (s.1 - p.2.1) / (q.2.1 - p.2.1)), ((1 : ℝ), (0 : ℝ)), X, !s.2)).subset ?_
        rintro _ ⟨s, hs, -, rfl⟩
        exact mem_image_of_mem _ hs
      mem_openSquare := by
        rintro _ ⟨s, -, hs, rfl⟩
        exact ⟨by norm_num, div_pos (sub_pos.2 hs.1) h₂',
          (div_lt_one h₂').2 (sub_lt_sub_right hs.2 _)⟩
      framing_ne_zero := by
        rintro _ ⟨s, -, -, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨s, hs, -, rfl⟩ _ ⟨s', hs', -, rfl⟩ e
        have e' := (div_left_inj' h₂'.ne').1 (congrArg Prod.snd e)
        rw [List.inj_on_of_nodup_map hL' hs hs' (sub_left_inj.1 e')] }
  refine ⟨Z, ?_, ?_, ?_⟩
  · rintro _ ⟨s, -, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · have hplane : ∀ x : ℝ × ℝ × ℝ, x.2.2 ∈ Icc p.2.2 q.2.2 → ∀ w : ℝ × ℝ × ℝ,
        (x, w) ∈ halfPlanes T ↔ (∃ s ∈ L, x.1 = s.1) ∧ x.2.1 = 0 ∧ w.1 = 0 ∧ w.2.1 < 0 :=
      fun x hx w => mem_halfPlanes_iff_of_strands (fun v => (h (x, v) (hI _ hx)).1)
        (fun ν => (h (x, ν) (hI _ hx)).2)
    have ho : ∀ b : Bool, outward (!b) * outward (!b) = 1 := fun b => by cases b <;> simp [outward]
    have hs : ∀ (b : Bool) (v : ℝ), (if b then v < 0 else 0 < v) ↔ 0 < v * outward (!b) :=
      fun b v => by cases b <;> simp [outward]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, ⟨hy₁, hy₂, hy₃⟩, rfl⟩, hy⟩
      rw [image_cornerBox h₁ h₂ h₃] at hy
      obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hy
      obtain ⟨s, hs₀, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := (h (y.1, y.2.1) (hI _ ⟨a3, b3⟩)).1.1 hy₁
      obtain ⟨-, -, h4, h5⟩ := (hplane y.1 ⟨a3, b3⟩ _).1 hy₂
      obtain ⟨h6, h7⟩ := hT y.1 (T.image_fst_orientedCarrier.subset ⟨_, hy₁, rfl⟩) ⟨a3, b3⟩
      refine ⟨_, ⟨_, ⟨s, hs₀, ⟨?_, ?_⟩, rfl⟩, (y.1.2.2 - p.2.2) / (q.2.2 - p.2.2),
        ⟨div_nonneg (sub_nonneg.2 a3) h₃'.le, (div_le_one h₃').2 (sub_le_sub_right b3 _)⟩,
        y.2.1.2.2 * outward (!s.2) / (q.2.2 - p.2.2), div_pos ((hs _ _).1 hs₅) h₃',
        -y.2.2.1.2.1 / 2 / (q.1 - p.1), by
          have := neg_pos.2 h5
          positivity, y.2.2.1.2.2 / (q.2.2 - p.2.2), rfl⟩, ?_⟩
      · exact hs₁ ▸ lt_of_le_of_ne a2 h6.symm
      · exact hs₁ ▸ lt_of_le_of_ne b2 h7
      · simp only [fderiv_cornerBox, fderiv_toCube, cornerBox, toCube, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub]
        simp only [mul_div_cancel₀ _ h₃'.ne', mul_div_cancel₀ _ h₂'.ne']
        simp only at hs₁ hs₂ hs₃ hs₄
        refine ⟨⟨by rw [hs₂]; linarith, by rw [hs₁]; ring, by ring⟩, ⟨by simp [hs₄], by simp [hs₃],
          ?_⟩, ⟨by rw [mul_one, mul_div_cancel₀ _ h₁'.ne'], by simp [h4], trivial⟩, hy₃.symm⟩
        rw [div_mul_eq_mul_div, mul_assoc, ho, mul_one, mul_div_cancel₀ _ h₃'.ne']
    · rintro ⟨_, ⟨_, ⟨s, hs₀, hs₁, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      have hz : p.2.2 + (q.2.2 - p.2.2) * t ∈ Icc p.2.2 q.2.2 :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      refine ⟨⟨((s.1, 0, p.2.2 + (q.2.2 - p.2.2) * t),
        (0, 0, (q.2.2 - p.2.2) * (x * outward (!s.2))),
        (0, -2 * (q.1 - p.1) * y, (q.2.2 - p.2.2) * w), X), ⟨?_, ?_, rfl⟩, ?_⟩,
        mem_image_of_mem _ ⟨⟨?_, ?_, ht.1⟩, ?_, ?_, ht.2⟩⟩
      · refine (h (_, _) (hI _ hz)).1.2 ⟨s, hs₀, rfl, rfl, rfl, rfl, (hs _ _).2 ?_⟩
        simp only [mul_assoc, ho, mul_one]
        positivity
      · refine (hplane _ hz _).2 ⟨⟨s, hs₀, rfl⟩, rfl, rfl, ?_⟩
        have := mul_pos h₁' hy
        simp only
        linarith
      · simp only [fderiv_cornerBox, fderiv_toCube, cornerBox, toCube, Prod.ext_iff, Prod.fst_add,
          Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub]
        simp only [mul_div_cancel₀ _ h₂'.ne']
        refine ⟨⟨by linarith, by ring, trivial⟩, ⟨by simp, by simp, trivial⟩, ⟨by ring, by simp,
          trivial⟩, trivial⟩
      · norm_num
      · exact div_nonneg (sub_nonneg.2 hs₁.1.le) h₂'.le
      · norm_num
      · exact (div_le_one h₂').2 (sub_le_sub_right hs₁.2.le _)
  · simp [Figure.map, ribbons, Boundary.cylinder]

theorem injective_cornerBox {p q : ℝ × ℝ × ℝ} (h₁ : p.1 < q.1) (h₂ : p.2.1 < q.2.1)
    (h₃ : p.2.2 < q.2.2) : Function.Injective (cornerBox p q) := by
  intro u v e
  have e := add_left_cancel e
  simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub,
    mul_right_inj' (sub_pos.2 h₁).ne', mul_right_inj' (sub_pos.2 h₂).ne',
    mul_right_inj' (sub_pos.2 h₃).ne'] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

theorem det_cornerBox {p q : ℝ × ℝ × ℝ} (h₁ : p.1 < q.1) (h₂ : p.2.1 < q.2.1)
    (h₃ : p.2.2 < q.2.2) (u : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (cornerBox p q) u (1, 0, 0))
      (fderiv ℝ (cornerBox p q) u (0, 1, 0)) (fderiv ℝ (cornerBox p q) u (0, 0, 1)) := by
  have := mul_pos (mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)) (sub_pos.2 h₃)
  simpa [fderiv_cornerBox, det3, mul_assoc] using this

/-- Curves that do not meet the rim of a round disk for some heights stay away from it. -/
theorem eventually_lt_abs_sub {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) {α β x r : ℝ}
    (h : ∀ p ∈ K, p.2.2 ∈ Icc α β → |p.1 - x| ≠ r) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K,
      p.2.2 ∈ Icc (α - ε) (β + ε) → ε < |(|p.1 - x| - r)| := by
  obtain ⟨m, hm, h₁⟩ := hK.exists_forall_le' (a := 0)
    (f := fun p => max (max (α - p.2.2) (p.2.2 - β)) |(|p.1 - x| - r)|) (by fun_prop) (by
      intro p hp
      by_contra! h₂
      obtain ⟨⟨h₃, h₄⟩, h₅⟩ := (max_le_iff.1 h₂).imp_left max_le_iff.1
      exact h p hp ⟨sub_nonpos.1 h₃, sub_nonpos.1 h₄⟩ (sub_eq_zero.1 (abs_nonpos_iff.1 h₅)))
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε p hp hz
  refine hε.2.trans_le ((le_max_iff.1 (h₁ p hp)).resolve_left fun h₂ => ?_)
  have h₃ : max (α - p.2.2) (p.2.2 - β) ≤ ε := max_le (by linarith [hz.1]) (by linarith [hz.2])
  exact (h₂.trans h₃).not_gt hε.2

/-- The box at the distance `ε` about the flat disk of radius `r` about `(x, 0, ζ)`, in the
coordinates of the cube. -/
def levelBox (ζ x r ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  cornerBox (1 / 2 - (r + ε) / 2, x - (r + ε), ζ - ε) (1 / 2 + (r + ε) / 2, x + (r + ε), ζ + ε)

theorem levelBox_apply (ζ x r ε : ℝ) (u : ℝ × ℝ × ℝ) : levelBox ζ x r ε u =
    (1 / 2 + (r + ε) * (u.1 - 1 / 2), x + 2 * (r + ε) * (u.2.1 - 1 / 2),
      ζ + 2 * ε * (u.2.2 - 1 / 2)) := by
  simp only [levelBox, cornerBox, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by ring, by ring⟩

theorem mem_image_levelBox {ζ x r ε : ℝ} {z : ℝ × ℝ × ℝ} (hr : 0 < r + ε) (hε : 0 < ε) :
    z ∈ levelBox ζ x r ε '' Icc 0 1 ↔
      |z.1 - 1 / 2| ≤ (r + ε) / 2 ∧ |z.2.1 - x| ≤ r + ε ∧ |z.2.2 - ζ| ≤ ε := by
  rw [levelBox, image_cornerBox (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith), mem_Icc, Prod.le_def, Prod.le_def, Prod.le_def, Prod.le_def]
  simp only [abs_sub_le_iff, sub_le_iff_le_add]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- A flat disk in the box about it. -/
theorem image_levelDisk {ε r : ℝ} (hr : 0 < r) (hε : 0 < ε) (ζ x : ℝ) :
    toCube '' levelDisk ζ x r = levelBox ζ x r ε '' {u | (u.1 - 1 / 2) ^ 2 +
      (u.2.1 - 1 / 2) ^ 2 ≤ (r / (2 * (r + ε))) ^ 2 ∧ u.2.2 = 1 / 2} := by
  have hρ : 0 < 2 * (r + ε) := by positivity
  have hball : ∀ u : ℂ, u ∈ Metric.closedBall (x : ℂ) r ↔ (u.re - x) ^ 2 + u.im ^ 2 ≤ r ^ 2 := by
    intro u
    rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
      Complex.normSq_apply]
    simp [sq]
  have hd : ∀ u : ℂ, toCube (discCoords (ζ, u)) = ((1 - u.im) / 2, u.re, ζ) := fun _ => rfl
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(1 / 2 - u.im / (2 * (r + ε)), 1 / 2 + (u.re - x) / (2 * (r + ε)), 1 / 2),
      ⟨?_, rfl⟩, ?_⟩
    · rw [sub_sub_cancel_left, add_sub_cancel_left, neg_sq, div_pow, div_pow, div_pow, ← add_div,
        add_comm]
      exact div_le_div_of_nonneg_right ((hball u).1 hu) (by positivity)
    · simp only [levelBox_apply, hd, Prod.mk.injEq]
      have := hρ.ne'
      exact ⟨by field_simp; ring, by field_simp; ring, by ring⟩
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    refine ⟨_, ⟨⟨x + 2 * (r + ε) * (u.2.1 - 1 / 2), -(2 * (r + ε) * (u.1 - 1 / 2))⟩,
      (hball _).2 ?_, rfl⟩, ?_⟩
    · rw [div_pow, le_div_iff₀ (by positivity)] at hu
      simp only [add_sub_cancel_left]
      linarith
    · simp only [levelBox_apply, hd, Prod.mk.injEq, hu']
      exact ⟨by ring, trivial, by ring⟩

/-- **Windows of flat disks.**  A thin box about a flat disk, at a level at which a framed tangle is
vertical and flat, is a window of the disk. -/
theorem eventually_isWindow (hh : T.height = 1) (hζ : ζ ∈ Ioo 0 1)
    (hv : T.toTangleB.IsVerticalAt ζ) (hf : T.IsFlatAt ζ) {x r : ℝ} (hr : r ∈ Ioo 0 1) (hx : r < x)
    (hx' : x + r < 1) (hT : ∀ p ∈ T.carrier, p.2.2 = ζ → |p.1 - x| ≠ r) (X : V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z : Boundary V,
      IsWindow ((ribbons T X).map toCube) (toCube '' levelDisk ζ x r) (levelBox ζ x r ε) Z := by
  obtain ⟨δ, hδ, h⟩ := exists_meetsIn_cylinder (hh ▸ hζ) hv hf X
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hζ.1, Ioo_mem_nhdsGT (sub_pos.2 hζ.2),
    Ioo_mem_nhdsGT (sub_pos.2 hx), Ioo_mem_nhdsGT (sub_pos.2 hx'), Ioo_mem_nhdsGT (sub_pos.2 hr.2),
    eventually_lt_abs_sub T.isCompact_carrier (α := ζ) (β := ζ) fun p hp hz =>
      hT p hp (hz.2.antisymm hz.1)] with ε h₁ h₂ h₃ h₄ h₅ h₀ h₆
  have hε := h₁.1
  have hrε : 0 < r + ε := add_pos hr.1 hε
  have a₁ : 1 / 2 - (r + ε) / 2 < 1 / 2 + (r + ε) / 2 := by linarith
  have a₂ : x - (r + ε) < x + (r + ε) := by linarith
  have a₃ : ζ - ε < ζ + ε := by linarith
  have h₈ : |r + ε| - r = ε := by rw [abs_of_pos hrε, add_sub_cancel_left]
  obtain ⟨Z, hZ, hm⟩ := h (1 / 2 - (r + ε) / 2, x - (r + ε), ζ - ε)
    (1 / 2 + (r + ε) / 2, x + (r + ε), ζ + ε) a₁ a₂ a₃ (by ring) (by linarith [h₁.2])
    (by linarith [h₁.2]) fun p hp hz => by
      have h₇ := h₆ p hp hz
      constructor <;> rintro e <;> refine h₇.ne' ?_ <;> simp only [e]
      · rw [sub_sub_cancel_left, abs_neg, h₈, abs_of_pos hε]
      · rw [add_sub_cancel_left, h₈, abs_of_pos hε]
  refine ⟨Z, contDiff_cornerBox _ _, (injective_cornerBox a₁ a₂ a₃).injOn, fun u hu => ?_,
    fun u _ => det_cornerBox a₁ a₂ a₃ u, ⟨ζ - ε, 2 * ε, by linarith, fun u => ?_⟩, hZ, hm,
    r / (2 * (r + ε)), ⟨?_, ?_⟩, image_levelDisk hr.1 hε ζ x, fun a ha => ?_⟩
  · obtain ⟨b₁, b₂, b₃⟩ := (mem_image_levelBox (ζ := ζ) (x := x) hrε hε).1 ⟨u, hu, rfl⟩
    rw [abs_le] at b₁ b₂ b₃
    exact ⟨⟨⟨by linarith [h₀.2], by linarith [h₀.2]⟩, by linarith [h₄.2], by linarith [h₅.2]⟩,
      by linarith [h₂.2], by linarith [h₃.2]⟩
  · rw [levelBox_apply]
    ring
  · exact div_pos hr.1 (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · have h₇ : _ ∈ Z.cylinder.1 := ⟨a, ha, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨⟨y, hy, e⟩, -⟩ := hm.1.superset (mem_image_of_mem _ h₇)
    have e₁ : toCube y.1 = levelBox ζ x r ε (a.1.1, a.1.2, 1 / 2) := congrArg Prod.fst e
    simp only [toCube, levelBox_apply, sub_self, mul_zero, add_zero, Prod.mk.injEq] at e₁
    have h₉ := h₆ y.1 (T.image_fst_orientedCarrier.subset ⟨_, hy.1, rfl⟩)
      (by rw [e₁.2.2, sub_eq_add_neg]; constructor <;> linarith)
    have hb := (Z.mem_openSquare a ha).2
    have hb' : |a.1.2 - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [e₁.2.1, add_sub_cancel_left, abs_mul, abs_of_pos (mul_pos two_pos hrε)] at h₉
    rw [lt_div_iff₀ (mul_pos two_pos hrε)]
    rcases lt_abs.1 h₉ with h₁₀ | h₁₀ <;> nlinarith

end Kirby.DiskValue

end
