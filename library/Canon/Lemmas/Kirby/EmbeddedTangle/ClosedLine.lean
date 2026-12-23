/-
The lines of a flat strip, closed on the right.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BentStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatStrip

/-!
# The lines of a flat strip, closed on the right

The ends of a line of a flat strip in the left half of the cube are joined by a maximum, a vertical
line on the right and a minimum.

## Main definitions

* `Kirby.closedLine q x`: the line over `x` in the closed strip.

## Main results

* `Kirby.isCompact_closedLine`: it is compact and connected.
* `Kirby.closedLine_mem_closedComponents`: it is a closed component of the Kirby tangles in which
  nothing else meets it.
-/

open Set TangleB

noncomputable section

namespace Kirby

open CubeTangle

variable {X Y : Finset ℝ} {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η u x y z : ℝ} {S : Set (ℝ × ℝ × ℝ)}

/-- The place of the strip in the left half of the cube, in the third quarter of its height. -/
def stripPart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / 2, p.2.1, 1 / 2 + p.2.2 / 4)

/-- The line over `x` of the strip `q`, closed by a maximum, a vertical line on the right and a
minimum. -/
def closedLine (q : ℝ × ℝ → ℝ × ℝ × ℝ) (x : ℝ) : Set (ℝ × ℝ × ℝ) :=
  stripPart '' (q '' ({x} ×ˢ Icc 0 1)) ∪
    {p | p.1 = 1 - x / 2 ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4)} ∪
      ((fun p => (p.1, p.2.1, 3 / 4 + p.2.2 / 4)) '' bentLine (x / 2) ∪
        (fun p => (p.1, p.2.1, (1 - p.2.2) / 2)) '' bentLine (x / 2))

theorem mem_image_stripPart : (x, y, z) ∈ stripPart '' S ↔ (2 * x, y, 4 * z - 2) ∈ S := by
  constructor
  · rintro ⟨p, hp, e⟩
    simp only [stripPart, Prod.mk.injEq] at e
    convert hp using 1
    exact Prod.ext (by linarith) (Prod.ext e.2.1.symm (by linarith))
  · exact fun h => ⟨_, h, Prod.ext (by simp [stripPart]) (Prod.ext rfl (by simp [stripPart]; ring))⟩

/-- The points of a line that is closed on the right. -/
theorem mem_closedLine : (x, y, z) ∈ closedLine q u ↔
    (2 * x, y, 4 * z - 2) ∈ q '' ({u} ×ˢ Icc 0 1) ∨
      (x = 1 - u / 2 ∧ y = 0 ∧ z ∈ Icc (1 / 2 : ℝ) (3 / 4)) ∨
        (x, y, 4 * z - 3) ∈ bentLine (u / 2) ∨ (x, y, 1 - 2 * z) ∈ bentLine (u / 2) := by
  rw [closedLine, mem_union, mem_union, mem_union, mem_image_stripPart, or_assoc]
  refine or_congr_right (or_congr_right (or_congr ⟨?_, fun h => ⟨_, h, ?_⟩⟩ ⟨?_, fun h =>
    ⟨_, h, ?_⟩⟩))
  · rintro ⟨p, hp, e⟩
    simp only [Prod.mk.injEq] at e
    convert hp using 1
    exact Prod.ext e.1.symm (Prod.ext e.2.1.symm (by linarith))
  · exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))
  · rintro ⟨p, hp, e⟩
    simp only [Prod.mk.injEq] at e
    convert hp using 1
    exact Prod.ext e.1.symm (Prod.ext e.2.1.symm (by linarith))
  · exact Prod.ext rfl (Prod.ext rfl (by simp only; ring))

/-- A bent line does not lie below the bottom of the cube. -/
theorem snd_snd_nonneg_of_mem_bentLine (hu : u ≤ 1 / 2) {p : ℝ × ℝ × ℝ} (hp : p ∈ bentLine u) :
    0 ≤ p.2.2 := by
  obtain ⟨t, ht, rfl⟩ := hp
  have h1 := smoothHump_le_bendMap_snd id (p := (u, t)) hu
  have h2 := Curve.smoothHump_nonneg ht.1 ht.2
  exact div_nonneg (h2.trans h1) two_pos.le

theorem isCompact_bentLine (u : ℝ) : IsCompact (bentLine u) ∧ IsConnected (bentLine u) := by
  have h : Continuous fun t : ℝ => bendMap id (1 / 2) (u, t) :=
    (contDiff_bendMap contDiff_id _).continuous.comp (by fun_prop)
  have h' := (h.fst.prodMk (continuous_const.prodMk (h.snd.div_const 2)) : Continuous fun t : ℝ =>
    ((bendMap id (1 / 2) (u, t)).1, (0 : ℝ), (bendMap id (1 / 2) (u, t)).2 / 2))
  have e : bentLine u = (fun t : ℝ => ((bendMap id (1 / 2) (u, t)).1, (0 : ℝ),
      (bendMap id (1 / 2) (u, t)).2 / 2)) '' Icc 0 1 := by
    ext p
    exact exists_congr fun t => and_congr_right fun _ => eq_comm
  rw [e]
  exact ⟨isCompact_Icc.image h', (isConnected_Icc zero_le_one).image _ h'.continuousOn⟩

/-- A bent line lies between its ends. -/
theorem fst_mem_Icc_of_mem_bentLine (hu : u ≤ 1 / 2) {p : ℝ × ℝ × ℝ} (hp : p ∈ bentLine u) :
    p.1 ∈ Icc u (1 - u) ∧ p.2.1 = 0 := by
  obtain ⟨t, -, rfl⟩ := hp
  have h1 := Real.neg_one_le_cos (Real.pi * Curve.smoothStep t)
  have h2 := Real.cos_le_one (Real.pi * Curve.smoothStep t)
  refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp only [bendMap, id_eq] <;> nlinarith

theorem mem_Ioo_of_abs_lt (hq : IsFlatStrip q (3 / 8) η) (hu : |u - 3 / 8| < η) :
    u ∈ Ioo (0 : ℝ) 1 ∧ ({u} ×ˢ Icc 0 1 : Set (ℝ × ℝ)) ⊆ stripAt (3 / 8) η := by
  have h : ({u} ×ˢ Icc 0 1 : Set (ℝ × ℝ)) ⊆ stripAt (3 / 8) η := by
    rintro ⟨v, w⟩ ⟨rfl, hw⟩
    exact ⟨⟨by linarith [(abs_lt.1 hu).1], by linarith [(abs_lt.1 hu).2]⟩, hw⟩
  have h1 := (hq.mem (u, 0) (h ⟨rfl, le_rfl, zero_le_one⟩)).1
  rw [hq.apply_zero] at h1
  exact ⟨h1, h⟩

/-- A closed line of a strip is compact and connected, and it lies in the open cube. -/
theorem isCompact_closedLine (hq : IsFlatStrip q (3 / 8) η) (hu : |u - 3 / 8| < η) :
    IsCompact (closedLine q u) ∧ IsConnected (closedLine q u) ∧ closedLine q u ⊆ openBox 1 1 := by
  obtain ⟨hu', hs⟩ := mem_Ioo_of_abs_lt hq hu
  have hp : Continuous stripPart := by
    unfold stripPart
    fun_prop
  have h₁ : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 3 / 4 + p.2.2 / 4) := by fun_prop
  have h₂ : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 - p.2.2) / 2) := by fun_prop
  have hv : {p : ℝ × ℝ × ℝ | p.1 = 1 - u / 2 ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4)} =
      (fun z => (1 - u / 2, (0 : ℝ), z)) '' Icc (1 / 2) (3 / 4) := by
    ext ⟨x, y, z⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨z, h3, h1.symm, h2.symm, rfl⟩, fun ⟨_, h, h1, h2, h3⟩ =>
      ⟨h1.symm, h2.symm, h3 ▸ h⟩⟩
  have h₃ : Continuous fun z : ℝ => (1 - u / 2, (0 : ℝ), z) := by fun_prop
  have hb := isCompact_bentLine (u / 2)
  have hu2 : u / 2 < 1 / 2 := by linarith [hu'.2]
  have m₀ : (u / 2, (0 : ℝ), (0 : ℝ)) ∈ bentLine (u / 2) := (mem_bentLine_zero hu2).2 (Or.inl rfl)
  have m₁ : (1 - u / 2, (0 : ℝ), (0 : ℝ)) ∈ bentLine (u / 2) :=
    (mem_bentLine_zero hu2).2 (Or.inr (by ring))
  rw [closedLine, hv]
  refine ⟨?_, ?_, ?_⟩
  · exact (((((isCompact_singleton.prod isCompact_Icc).image hq.contDiff.continuous).image hp).union
      (isCompact_Icc.image h₃))).union ((hb.1.image h₁).union (hb.1.image h₂))
  · rw [union_union_union_comm]
    refine ((((((isConnected_singleton.prod (isConnected_Icc zero_le_one)).image q
      hq.contDiff.continuous.continuousOn).image _ hp.continuousOn)).union ?_
        (hb.2.image _ h₁.continuousOn))).union ?_ ((((isConnected_Icc (by norm_num)).image _
          h₃.continuousOn)).union ?_ (hb.2.image _ h₂.continuousOn))
    · exact ⟨(u / 2, 0, 3 / 4), ⟨_, ⟨(u, 1), ⟨rfl, zero_le_one, le_rfl⟩, hq.apply_one u⟩, by
        norm_num [stripPart]⟩, _, m₀, by norm_num⟩
    · exact ⟨(1 - u / 2, 0, 3 / 4), Or.inr ⟨_, m₁, by norm_num⟩, Or.inl ⟨3 / 4, by norm_num, rfl⟩⟩
    · exact ⟨(1 - u / 2, 0, 1 / 2), ⟨1 / 2, by norm_num, rfl⟩, _, m₁, by norm_num⟩
  · have hb' : ∀ p ∈ bentLine (u / 2), 0 < p.1 ∧ p.1 < 1 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 :=
      fun p hp => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := fst_mem_Icc_of_mem_bentLine hu2.le hp
        exact ⟨by linarith [hu'.1], by linarith [hu'.1], h3,
          snd_snd_nonneg_of_mem_bentLine hu2.le hp,
          snd_snd_lt_one_of_mem_bentLine ⟨by linarith [hu'.1], hu2⟩ hp⟩
    rintro _ ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨h1, h2, h3, -⟩ := hq.mem p (hs hp)
      refine ⟨?_, ?_, h2.1, h2.2, ?_, ?_⟩ <;> simp only [stripPart] <;>
        linarith [h1.1, h1.2, h3.1, h3.2]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith [hu'.1, hu'.2, hz.1, hz.2]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hb' p hp
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> simp only [h3] <;> linarith
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hb' p hp
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> simp only [h3] <;> linarith

/-- **A closed line of a strip is a closed component** of the Kirby tangles in which nothing else
meets it. -/
theorem closedLine_mem_closedComponents {K : CubeTangle X Y} (hq : IsFlatStrip q (3 / 8) η)
    (hu : |u - 3 / 8| < η) {V : Set (ℝ × ℝ × ℝ)} (hV : IsClosed V)
    (hd : Disjoint V (closedLine q u)) (h : K.undotted = V ∪ closedLine q u) :
    closedLine q u ∈ K.closedComponents := by
  obtain ⟨h1, h2, h3⟩ := isCompact_closedLine hq hu
  refine K.toKirbyTangle.exists_range_circle_eq_iff.2 ⟨?_, h2, h1.isClosed, Vᶜ, hV.isOpen_compl, ?_⟩
  · rwa [K.width_eq, K.height_eq]
  · change K.undotted ∩ Vᶜ = _
    rw [h, union_inter_distrib_right, inter_compl_self, empty_union]
    exact inter_eq_left.2 hd.symm.subset_compl_right

end Kirby

end
