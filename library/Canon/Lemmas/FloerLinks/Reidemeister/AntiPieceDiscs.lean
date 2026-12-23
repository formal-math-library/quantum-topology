/-
The stack of the saddle and the plain cup at a standard antiparallel bigon: a sheet and a cup.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSheets
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces

/-!
# The normal piece of an antiparallel second move

The saddle between the straight strands, followed by the plain cup that puts the circle in, is
the saddle sheet and, apart from it, a bowl over the octagon: two discs.

* `FloerLinks.StandardAntiBigon.isDisc_cupSheet`: the bowl is a disc.
* `FloerLinks.StandardAntiBigon.isSheetBeside_stackTerm`: the stack is the sheet and the bowl.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

open FoamCat
open FoamCat.StandardBigon (bump bump_eq bump_le strandPath)

/-- The bowl over the octagon, squeezed above the height one half. -/
def cupSheet : Set ((ℝ × ℝ) × ℝ) :=
  octagonRim ×ˢ Set.Icc (3 / 4) 1 ∪ octagonPlate ×ˢ {(3 / 4 : ℝ)}

/-- The gauge is homogeneous. -/
theorem octagonGauge_smul {t : ℝ} (ht : 0 ≤ t) (w : ℝ × ℝ) :
    octagonGauge (t • w) = t * octagonGauge w := by
  simp only [octagonGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    mul_max_of_nonneg _ _ ht]
  ring_nf

/-- A vector read as a point of the bowl. -/
noncomputable def cupMap (w : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (middle + (max 1 (octagonGauge w))⁻¹ • w, 3 / 4 + (max 1 (octagonGauge w) - 1) / 4)

/-- The bowl is read from the doubled octagon. -/
theorem image_cupMap : cupMap '' {w | octagonGauge w ≤ 2} = cupSheet := by
  refine subset_antisymm (Set.image_subset_iff.2 fun w hw => ?_) ?_
  · have hw' : octagonGauge w ≤ 2 := hw
    show cupMap w ∈ cupSheet
    have hpos : 0 < max 1 (octagonGauge w) := lt_max_of_lt_left one_pos
    have hg : octagonGauge (middle + (max 1 (octagonGauge w))⁻¹ • w - middle) =
        (max 1 (octagonGauge w))⁻¹ * octagonGauge w := by
      rw [add_sub_cancel_left, octagonGauge_smul (inv_nonneg.2 hpos.le)]
    by_cases hle : octagonGauge w ≤ 1
    · refine .inr ⟨?_, ?_⟩
      · show octagonGauge _ ≤ 1
        simp only [cupMap]
        rw [hg, max_eq_left hle, inv_one, one_mul]
        exact hle
      · show _ = _
        simp [cupMap, max_eq_left hle]
    · have hlt := (not_le.1 hle).le
      refine .inl ⟨?_, ?_⟩
      · show octagonGauge _ = 1
        simp only [cupMap]
        rw [hg, max_eq_right hlt, inv_mul_cancel₀ (by linarith : octagonGauge w ≠ 0)]
      · simp only [cupMap, max_eq_right hlt]
        constructor <;> linarith
  · rintro ⟨x, z⟩ (⟨hx, hz₀, hz₁⟩ | ⟨hx, hz⟩)
    · set t := 1 + 4 * (z - 3 / 4) with ht
      have hg : octagonGauge (t • (x - middle)) = t := by
        rw [octagonGauge_smul (by linarith), show octagonGauge (x - middle) = 1 from hx, mul_one]
      refine ⟨t • (x - middle), show octagonGauge _ ≤ 2 by rw [hg]; linarith, ?_⟩
      rw [cupMap, hg, max_eq_right (by linarith), smul_smul, inv_mul_cancel₀ (by linarith),
        one_smul, add_sub_cancel]
      refine Prod.ext rfl ?_
      show 3 / 4 + (t - 1) / 4 = z
      rw [ht]
      ring
    · obtain rfl : z = 3 / 4 := hz
      refine ⟨x - middle, ?_, ?_⟩
      · have : octagonGauge (x - middle) ≤ 1 := hx
        show octagonGauge _ ≤ 2
        linarith
      · rw [cupMap, max_eq_left hx, inv_one, one_smul, add_sub_cancel]
        simp

/-- **The bowl is a disc.** -/
theorem isDisc_cupSheet :
    IsPreconnected cupSheet ∧ Nonempty (cupSheet ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  have hg : Continuous octagonGauge := by unfold octagonGauge; fun_prop
  have hf : Continuous cupMap :=
    (continuous_const.add (((continuous_const.max hg).inv₀ fun y =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id)).prodMk (by fun_prop)
  have hK : Convex ℝ {w | octagonGauge w ≤ 2} := by
    intro p hp q hq u v hu hv huv
    simp only [Set.mem_ofPred_eq, octagonGauge, max_le_iff] at hp hq ⊢
    obtain ⟨p₁, p₂, p₃⟩ := hp
    obtain ⟨q₁, q₂, q₃⟩ := hq
    have e₁ := abs_add_le (u • p.1) (v • q.1)
    have e₂ := abs_add_le (u • p.2) (v • q.2)
    simp only [smul_eq_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at e₁ e₂
    obtain rfl : v = 1 - u := by linarith
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hc : IsCompact {w | octagonGauge w ≤ 2} := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 24).of_isClosed_subset
      (isClosed_le hg continuous_const) fun w hw => ?_
    have hw' : octagonGauge w ≤ 2 := hw
    simp only [octagonGauge, max_le_iff] at hw'
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> linarith [hw'.1, hw'.2.1]
  have hne : (interior {w | octagonGauge w ≤ 2}).Nonempty :=
    ⟨0, interior_maximal (t := {w | octagonGauge w < 2})
      (fun _ h => le_of_lt (a := octagonGauge _) h) (isOpen_lt hg continuous_const)
      (by simp [octagonGauge])⟩
  have hinj : Set.InjOn cupMap {w | octagonGauge w ≤ 2} := fun y _ y' _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hm : max 1 (octagonGauge y) = max 1 (octagonGauge y') := by linarith
    rw [hm] at e₁
    exact smul_right_injective (ℝ × ℝ) (inv_ne_zero (lt_max_of_lt_left one_pos).ne')
      (add_left_cancel e₁)
  rw [← image_cupMap]
  exact ⟨hK.isPreconnected.image _ hf.continuousOn, nonempty_homeomorph_ball hK hc hne hf hinj⟩

/-- The points of the image of triangles under an affine map. -/
theorem iUnion_hull_image {ι : Type*} (f : Space →ᵃ[ℝ] Space) {g : Space → Space}
    (hfg : ∀ v, f v = g v) (P : Set ((ι → Space) × ℕ)) :
    (⋃ p ∈ (fun p => (fun i => g (p.1 i), p.2)) '' P, convexHull ℝ (Set.range p.1)) =
      g '' ⋃ p ∈ P, convexHull ℝ (Set.range p.1) := by
  obtain rfl : ⇑f = g := funext hfg
  rw [Set.biUnion_image, Set.image_iUnion₂]
  refine Set.iUnion₂_congr fun p _ => ?_
  rw [f.image_convexHull, ← Set.range_comp]
  rfl

/-- The points of a stack of two pieces. -/
theorem support_stackTerm {N : ℕ} (T S : LocalTerm N) :
    (stackTerm T S).support = lowerHalf '' T.support ∪ upperHalf '' S.support := by
  rw [LocalTerm.support, LocalTerm.support, LocalTerm.support,
    ← iUnion_hull_image lowerHalfMap lowerHalfMap_apply T.pieces,
    ← iUnion_hull_image upperHalfMap upperHalfMap_apply S.pieces, ← Set.biUnion_union]
  rfl

/-- The turning arcs stay near the two ends. -/
theorem turnArcs_far {q : ℝ × ℝ} (hq : q ∈ turnArcs) : 13 ≤ |q.2 - 16| := by
  rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact le_abs.2 (.inr (by linarith [(turnHeight_facts hx).1.2]))
  · exact le_abs.2 (.inl (by linarith [(turnHeight_facts hx).1.2]))

variable {N : ℕ}

/-- **The saddle followed by the plain cup is a cup beside a sheet.** -/
theorem isSheetBeside_stackTerm {T S : LocalTerm N} (hTc : T.coeff = 1) (hSc : S.coeff = 1)
    (hTd : T.dots = []) (hSd : S.dots = [])
    (hT : T.support = straightLines ×ˢ Set.Icc 0 (1 / 2) ∪ turnArcs ×ˢ Set.Icc (1 / 2) 1 ∪
      saddleRegion ×ˢ {(1 / 2 : ℝ)})
    (hS : S.support = turnArcs ×ˢ Set.Icc 0 (1 / 2) ∪ (turnArcs ∪ octagonRim) ×ˢ Set.Icc (1 / 2) 1 ∪
      octagonPlate ×ˢ {(1 / 2 : ℝ)}) : IsSheetBeside (stackTerm T S) 0 saddleSheet cupSheet := by
  have support : (stackTerm T S).support = saddleSheet ∪ cupSheet := by
    rw [support_stackTerm, hT, hS]
    ext ⟨q, z⟩
    constructor
    · rintro (⟨⟨a, b⟩, h, e⟩ | ⟨⟨a, b⟩, h, e⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · rcases h with (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩) | ⟨h, hb⟩
        · exact .inl (.inl (.inl ⟨h, by linarith, by linarith⟩))
        · exact .inl (.inr ⟨h, by linarith, by linarith⟩)
        · exact .inl (.inl (.inr ⟨h, show b / 2 = 1 / 4 by rw [show b = 1 / 2 from hb]; norm_num⟩))
      · rcases h with (⟨h, h₀, h₁⟩ | ⟨h | h, h₀, h₁⟩) | ⟨h, hb⟩
        · exact .inl (.inr ⟨h, by linarith, by linarith⟩)
        · exact .inl (.inr ⟨h, by linarith, by linarith⟩)
        · exact .inr (.inl ⟨h, by linarith, by linarith⟩)
        · exact .inr (.inr ⟨h, show (b + 1) / 2 = 3 / 4 by rw [show b = 1 / 2 from hb]; norm_num⟩)
    · rintro (((⟨h, h₀, h₁⟩ | ⟨h, hz⟩) | ⟨h, h₀, h₁⟩) | (⟨h, h₀, h₁⟩ | ⟨h, hz⟩))
      · exact .inl ⟨(q, 2 * z), .inl (.inl ⟨h, by linarith, by linarith⟩),
          Prod.ext rfl (show 2 * z / 2 = z by ring)⟩
      · exact .inl ⟨(q, 1 / 2), .inr ⟨h, rfl⟩,
          Prod.ext rfl (show 1 / 2 / 2 = z by rw [show z = 1 / 4 from hz]; norm_num)⟩
      · rcases le_total z (1 / 2) with hz | hz
        · exact .inl ⟨(q, 2 * z), .inl (.inr ⟨h, by linarith, by linarith⟩),
            Prod.ext rfl (show 2 * z / 2 = z by ring)⟩
        rcases le_total z (3 / 4) with hz' | hz'
        · exact .inr ⟨(q, 2 * z - 1), .inl (.inl ⟨h, by linarith, by linarith⟩),
            Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩
        · exact .inr ⟨(q, 2 * z - 1), .inl (.inr ⟨.inl h, by linarith, by linarith⟩),
            Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩
      · exact .inr ⟨(q, 2 * z - 1), .inl (.inr ⟨.inr h, by linarith, by linarith⟩),
          Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩
      · exact .inr ⟨(q, 1 / 2), .inr ⟨h, rfl⟩,
          Prod.ext rfl (show (1 / 2 + 1) / 2 = z by rw [show z = 3 / 4 from hz]; norm_num)⟩
  have hd : Disjoint ({p : (ℝ × ℝ) × ℝ | p.2 < 1 / 2} ∪ {p | 8 < |p.1.2 - 16|})
      ({p : (ℝ × ℝ) × ℝ | 1 / 2 < p.2} ∩ {p | |p.1.2 - 16| < 8}) :=
    Set.disjoint_left.2 fun p hu hv => hu.elim (fun h => lt_asymm (a := p.2) h hv.1)
      fun h => lt_asymm (a := (8 : ℝ)) (b := |p.1.2 - 16|) h hv.2
  have hA : saddleSheet ⊆ {p : (ℝ × ℝ) × ℝ | p.2 < 1 / 2} ∪ {p | 8 < |p.1.2 - 16|} := by
    rintro ⟨q, z⟩ ((⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -⟩)
    · exact .inl (show z < 1 / 2 by linarith [h.2])
    · exact .inl (show z < 1 / 2 by rw [show z = 1 / 4 from h]; norm_num)
    · exact .inr (show 8 < |q.2 - 16| by linarith [turnArcs_far h])
  have plate : ∀ {q : ℝ × ℝ}, q ∈ octagonPlate → |q.2 - 16| < 8 := fun h => by
    linarith [(mem_octagonPlate_iff.1 h).2.1]
  have hB : cupSheet ⊆ {p : (ℝ × ℝ) × ℝ | 1 / 2 < p.2} ∩ {p | |p.1.2 - 16| < 8} := by
    rintro ⟨q, z⟩ (⟨h, hz⟩ | ⟨h, hz⟩)
    · exact ⟨show 1 / 2 < z by linarith [hz.1], plate (le_of_eq (show octagonGauge _ = 1 from h))⟩
    · exact ⟨show 1 / 2 < z by rw [show z = 3 / 4 from hz]; norm_num, plate h⟩
  refine ⟨?_, ?_, support, hd.mono hA hB, isDisc_saddleSheet.2, isDisc_cupSheet.2,
    ⟨((bump 0, 0), 0), .inl (.inl ⟨.inl ⟨0, by norm_num, rfl⟩, by norm_num⟩), rfl⟩,
    ⟨((0, turnHeight 0), 1), .inr ⟨.inl ⟨0, by norm_num, rfl⟩, by norm_num⟩, rfl⟩, ?_⟩
  · rw [stackTerm_coeff, hTc, hSc, mul_one]
  · show List.map _ T.dots ++ List.map _ S.dots = []
    rw [hTd, hSd]
    rfl
  · rintro p hp (h : p.2 = 0)
    linarith [show 1 / 2 < p.2 from (hB hp).1]

end FloerLinks.StandardAntiBigon
