/-
Families of lines read backwards and in the mirror.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CurveLines
import Canon.Lemmas.FurtherProofs.GraphManifold.WordGeometry
import Canon.Lemmas.FurtherProofs.GraphManifold.WordMirror

/-!
# Families of lines in the mirror

The lines of a family of curves with signed multiplicities are finitely many, and their classes are
multiples of one direction.  If the lines of a family are read backwards or reflected in a diagonal,
the signs of all passages change, and so the slopes of the straight lines that are passed both ways
or not at all stay the same or are reflected.  So what is known about passages over lines that never
go to the left also holds for lines that never go to the right.

## Main definitions

* `Words.mirror`: the reflection as a gluing of tori.

## Main results

* `Words.isOneWay_image_iff`: changes of lines that change the signs of all passages.
* `Words.mixedSlopes_backwards`, `Words.mixedSlopes_reflect`: the slopes.
* `Words.exists_isOneWay_iff_disjoint`: the passages of two families.
* `Words.exists_isBundle`: straight lines of one direction.
* `SignedCurves.finite_lines`, `SignedCurves.exists_isLine`: the lines of a family of curves.
* `SignedCurves.eq_natAbs_cross_reflect_iff`: the number of intersections across a gluing.
-/

open Set
open scoped OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

namespace Words

variable {S T : Set (ℤ → ZMod 4)} {a : ℤ → ZMod 4} {u v w : Fin 2 → ℤ} {σ : ℤ} {ε : ℤˣ}

/-- Changes of lines that change the signs of all passages. -/
theorem isOneWay_image_iff {f g : (ℤ → ZMod 4) → ℤ → ZMod 4}
    (h : ∀ a b, ∀ σ : ℤˣ, b ∈ T → (Passes σ (f a) (g b) ↔ Passes (-σ : ℤˣ) a b)) :
    IsOneWay ε (f '' S) (g '' T) ↔ IsOneWay (-ε) S T := by
  simp only [IsOneWay, forall_mem_image, exists_mem_image]
  constructor
  · rintro ⟨h1, a, ha, b, hb, h2⟩
    refine ⟨fun a ha b hb σ hσ => ?_, a, ha, b, hb, (h a b ε hb).1 h2⟩
    exact neg_eq_iff_eq_neg.1 (h1 ha hb (-σ) ((h a b (-σ) hb).2 (by rwa [neg_neg])))
  · rintro ⟨h1, a, ha, b, hb, h2⟩
    refine ⟨fun a ha b hb σ hσ => ?_, a, ha, b, hb, (h a b ε hb).2 h2⟩
    exact neg_injective (h1 a ha b hb (-σ) ((h a b σ hb).1 hσ))

/-- Passages over the reflected ray. -/
theorem passes_reflect_ray (hv : IsCoprime (v 0) (v 1)) (hσ : σ = 1 ∨ σ = -1) :
    Passes σ (reflect a) (ray ![-v 1, -v 0]) ↔ Passes (-σ) a (ray v) := by
  obtain ⟨m, hm⟩ := exists_reflect_ray hv
  rw [← passes_reflect, passes_symm hσ, passes_symm hσ, funext hm, passes_shift]

/-- The straight lines that are passed in both directions or not at all, by lines read backwards. -/
theorem mixedSlopes_backwards : mixedSlopes ray (backwards '' S) = mixedSlopes ray S := by
  have key : ∀ (v : Fin 2 → ℤ) (ε : ℤˣ),
      IsOneWay ε (backwards '' S) {ray v} ↔ IsOneWay (-ε) S {ray v} := fun v ε => by
    rw [← isOneWay_image_iff (g := id) fun a b σ _ => passes_backwards_left, image_id]
  ext x
  refine exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [key]
  exact ⟨fun h ε => neg_neg ε ▸ h (-ε), fun h ε => h _⟩

/-- The reflection in a diagonal as a gluing of tori. -/
def mirror : Gluing :=
  ⟨!![0, -1; -1, 0], by simp⟩

/-- The reflected slopes. -/
theorem mirror_smul_slope (hv : v ≠ 0) : mirror.toGL • slope v = slope ![-v 1, -v 0] := by
  rw [Gluing.smul_slope _ hv, Matrix.mulVec_fin_two]
  simp [mirror]

/-- The straight lines that are passed in both directions or not at all, in the mirror. -/
theorem mixedSlopes_reflect :
    mixedSlopes ray (reflect '' S) = (fun x => mirror.toGL • x) '' mixedSlopes ray S := by
  have key : ∀ {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)),
      (∀ ε, ¬ IsOneWay ε (reflect '' S) {ray ![-v 1, -v 0]}) ↔ ∀ ε, ¬ IsOneWay ε S {ray v} :=
    fun {v} hv => by
    have h : ∀ ε : ℤˣ, IsOneWay ε (reflect '' S) {ray ![-v 1, -v 0]} ↔ IsOneWay (-ε) S {ray v} :=
      fun ε => by
      rw [← isOneWay_image_iff (f := reflect) (g := fun _ => ray ![-v 1, -v 0]) fun a b σ hb => by
        rw [mem_singleton_iff.1 hb]
        exact passes_reflect_ray hv (Int.isUnit_eq_one_or σ.isUnit), image_singleton]
    simp only [h]
    exact ⟨fun h ε => neg_neg ε ▸ h (-ε), fun h ε => h _⟩
  ext x
  constructor
  · rintro ⟨v, hv, rfl, h⟩
    have hw : IsCoprime (![-v 1, -v 0] 0) (![-v 1, -v 0] 1) := by simpa using hv.symm.neg_neg
    have e : ![-![-v 1, -v 0] 1, -![-v 1, -v 0] 0] = v := by
      ext i
      fin_cases i <;> simp
    exact ⟨_, ⟨_, hw, rfl, (key hw).1 (by rwa [e])⟩,
      (mirror_smul_slope (ne_zero_of_isCoprime hw)).trans (congrArg slope e)⟩
  · rintro ⟨_, ⟨v, hv, rfl, h⟩, rfl⟩
    exact ⟨_, by simpa using hv.symm.neg_neg, (mirror_smul_slope (ne_zero_of_isCoprime hv)).symm,
      (key hv).2 h⟩

/-- A straight line read backwards. -/
theorem IsStraight.backwards (h : IsStraight v a) : IsStraight (-v) (backwards a) := by
  obtain ⟨hv, m, hm⟩ := h
  obtain ⟨k, hk⟩ := exists_ray_neg hv
  refine ⟨hv.neg_neg, -m - k, fun n => ?_⟩
  rw [hk, Words.backwards, Words.backwards, hm]
  congr 2
  ring

/-- Lines round a corner in the mirror. -/
theorem IsTurning.reflect (h : IsTurning a) : IsTurning (reflect a) := by
  refine h.symm.imp (fun h _ => ?_) fun h _ => ?_ <;> rw [Words.reflect, Words.reflect, h] <;> ring

/-- The mirror image of the mirror image. -/
theorem reflect_reflect (a : ℤ → ZMod 4) : reflect (reflect a) = a :=
  funext fun _ => sub_sub_cancel _ _

/-- Bundles of straight lines read backwards. -/
theorem IsBundle.backwards (h : IsBundle IsStraight IsTurning w S) :
    IsBundle IsStraight IsTurning (-w) (backwards '' S) := by
  obtain ⟨⟨a, ha, ha'⟩, h⟩ := h
  refine ⟨⟨_, mem_image_of_mem _ ha, fun h => ha' (backwards_backwards a ▸ h.backwards)⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ha'
  exact (h a ha fun h => ha' h.backwards).backwards

/-- **Passages of two sets of lines**, whose classes are parallel in each set, if those of the
second set never go to the left or never go to the right. -/
theorem exists_isOneWay_iff_disjoint (hS : S.Finite) (hT : T.Finite) (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) (hS' : ∀ a ∈ S, ∃ k : ℤ, IsLine (k • u) a)
    (hT' : ∀ b ∈ T, ∃ k : ℤ, IsLine (k • v) b)
    (hgood : (∀ b ∈ T, ∀ n, b n ≠ 1) ∨ ∀ b ∈ T, ∀ n, b n ≠ 3)
    (hSb : ∀ w, ¬ IsBundle IsStraight IsTurning w S)
    (hTb : ∀ w, ¬ IsBundle IsStraight IsTurning w T) :
    (∃ ε, IsOneWay ε S T) ↔
      Disjoint (closure (mixedSlopes ray S)) (closure (mixedSlopes ray T)) := by
  rcases hgood with hgood | hgood
  · exact isGeometry.exists_isOneWay_iff_disjoint hS hT hu hv hS' hT' hgood hSb hTb
  have h := isGeometry.exists_isOneWay_iff_disjoint hS (hT.image backwards) hu hv hS' (by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hT' b hb
    exact ⟨-k, by simpa [neg_smul] using hk.backwards⟩) (by
    rintro _ ⟨b, hb, rfl⟩ n h
    have key : ∀ d : ZMod 4, d + 2 = 1 → d = 3 := by decide
    exact hgood b hb _ (key _ h)) hSb fun w hw => hTb (-w) (by
      simpa only [image_image, backwards_backwards, image_id'] using hw.backwards)
  rw [mixedSlopes_backwards] at h
  rw [← h]
  have key : ∀ ε : ℤˣ, IsOneWay ε S (backwards '' T) ↔ IsOneWay (-ε) S T := fun ε => by
    rw [← isOneWay_image_iff (f := id) fun a b σ _ => passes_backwards, image_id]
  simp only [key]
  exact ⟨fun ⟨ε, h⟩ => ⟨-ε, by rwa [neg_neg]⟩, fun ⟨ε, h⟩ => ⟨_, h⟩⟩

/-- The lines of a bundle in the mirror are straight or turn round a corner. -/
theorem IsBundle.isTurning_or (h : IsBundle IsStraight IsTurning w (reflect '' S)) (ha : a ∈ S) :
    IsTurning a ∨ ∃ v, IsStraight v a := by
  by_cases h' : IsTurning (reflect a)
  · exact Or.inl (reflect_reflect a ▸ h'.reflect)
  · exact Or.inr ⟨_, reflect_reflect a ▸ (h.2 _ (mem_image_of_mem _ ha) h').reflect⟩

/-- Straight lines and lines round a corner form a bundle if only one slope of straight lines is not
passed with one sign. -/
theorem exists_isBundle (hu : IsCoprime (u 0) (u 1)) (hS : ∀ a ∈ S, ∃ k : ℤ, IsLine (k • u) a)
    (h : ∀ a ∈ S, IsTurning a ∨ ∃ v, IsStraight v a) {x : OnePoint ℝ}
    (hx : mixedSlopes ray S ⊆ {x}) : ∃ w, IsBundle IsStraight IsTurning w S := by
  obtain ⟨v, hv, huv⟩ : ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧ cross u v = 1 := by
    obtain ⟨p, q, hpq⟩ := id hu
    refine ⟨![-q, p], ⟨-u 1, u 0, ?_⟩, ?_⟩
    · show -u 1 * -q + u 0 * p = 1
      linear_combination hpq
    · show u 0 * p - u 1 * -q = 1
      linear_combination hpq
  obtain ⟨ε, hε⟩ := isGeometry.exists_isOneWay_ray (S := S) hv fun hmem => by
    have h1 := (hx hmem).trans (hx (isGeometry.slope_mem_mixedSlopes hu hS)).symm
    rw [slope_eq_slope_iff (ne_zero_of_isCoprime hv) (ne_zero_of_isCoprime hu), cross_swap,
      huv] at h1
    exact absurd h1 (by decide)
  obtain ⟨-, a, ha, _, rfl, hp⟩ := id hε
  refine ⟨(ε : ℤ) • u, ⟨a, ha, fun h => h.not_passes (Int.isUnit_eq_one_or ε.isUnit) hp⟩,
    fun a ha ha' => ?_⟩
  obtain ⟨w, hw⟩ := (h a ha).resolve_left ha'
  obtain ⟨τ, rfl⟩ : ∃ τ : ℤˣ, w = (τ : ℤ) • u := by
    obtain ⟨k, hk⟩ := hS a ha
    obtain ⟨l, hl, hkl⟩ := hw.exists_eq_smul hk
    have h1 : l * cross u w = 0 := by
      rw [← cross_smul_right, ← hkl, cross_smul_right, cross, mul_comm (u 0), sub_self, mul_zero]
    rcases eq_or_eq_neg_of_cross_eq_zero hu hw.1 ((mul_eq_zero.1 h1).resolve_left hl.ne')
      with h2 | h2
    · exact ⟨1, by simpa using h2⟩
    · exact ⟨-1, by simpa using h2⟩
  have h1 : (τ : ℤ) * cross ((τ : ℤ) • u) v = 1 := by
    rw [cross_smul_left, huv, mul_one, Int.units_coe_mul_self]
  have h2 : Passes τ a (ray v) := hw.passes_iff.2 (isGeometry.passes_of_cross_pos
    (isLine_ray (ne_zero_of_isCoprime hw.1)) (isLine_ray (ne_zero_of_isCoprime hv))
    (h1.symm ▸ one_pos))
  rwa [← hε.1 a ha _ rfl τ h2]

/-- The classes of a line are multiples of each other. -/
theorem IsLine.exists_smul_eq {a : ℤ → ZMod 4} {d e : Fin 2 → ℤ} (h : IsLine d a)
    (h' : IsLine e a) : ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • d = n • e := by
  obtain ⟨-, N, hN, hp, h0, h1⟩ := h
  obtain ⟨-, M, hM, hp', h0', h1'⟩ := h'
  refine ⟨M, N, hM, hN, ?_⟩
  have e0 := lineY_add_mul_period hp 0 M
  have e0' := lineY_add_mul_period hp' 0 N
  have e1 := lineX_add_mul_period hp 0 M
  have e1' := lineX_add_mul_period hp' 0 N
  rw [mul_comm N M, h0'] at e0'
  rw [mul_comm N M, h1'] at e1'
  rw [h0] at e0
  rw [h1] at e1
  ext i
  fin_cases i
  · show M * d 0 = N * e 0
    linarith
  · show M * d 1 = N * e 1
    linarith

/-- Mirror images of directed lines. -/
theorem reflect_turned (ε : ℤˣ) (a : ℤ → ZMod 4) : reflect (turned ε a) = turned ε (reflect a) := by
  have key : ∀ d : ZMod 4, 3 - (d + 2) = 3 - d + 2 := by decide
  unfold turned
  split_ifs
  · rfl
  · exact funext fun n => key _

end Words

namespace SignedCurves

open Words BorderedFloer.CurvePairing

variable (W : SignedCurves)

/-- The lines of the curves are finitely many. -/
theorem finite_lines : W.lines.Finite := by
  refine (finite_range fun x : Fin W.card × ℤˣ => turned x.2 (line (W.word x.1))).subset ?_
  rintro _ ⟨c, ε, -, rfl⟩
  exact ⟨(c, ε), rfl⟩

/-- The classes of the curves are parallel. -/
theorem exists_isLine : ∃ u : Fin 2 → ℤ, IsCoprime (u 0) (u 1) ∧
    ∀ a ∈ W.lines, ∃ k : ℤ, IsLine (k • u) a := by
  obtain ⟨a, ha, h⟩ := W.exists_parallel
  obtain ⟨u, hu, hu'⟩ : ∃ u : Fin 2 → ℤ, IsCoprime (u 0) (u 1) ∧ ∀ c,
      u 0 * letterSum (W.word c) 1 + u 1 * letterSum (W.word c) 2 = 0 := by
    by_cases h1 : a 1 = 0
    · have h0 : a 0 ≠ 0 := fun h0 => ha <| by
        ext i
        fin_cases i
        exacts [h0, h1]
      refine ⟨![1, 0], by simp [isCoprime_one_left], fun c => ?_⟩
      simpa [h1, h0] using h c
    · refine ⟨![(a 0 / a 1).num, (a 0 / a 1).den], (a 0 / a 1).isCoprime_num_den, fun c => ?_⟩
      have h2 : (a 0 / a 1).num = (a 0 / a 1) * (a 0 / a 1).den := (Rat.mul_den_eq_num _).symm
      have h3 : ((a 0 / a 1).num * letterSum (W.word c) 1 +
          (a 0 / a 1).den * letterSum (W.word c) 2 : ℚ) = 0 := by
        rw [h2]
        have h4 := h c
        field_simp
        linear_combination ((a 0 / a 1).den : ℚ) * h4
      exact_mod_cast h3
  refine ⟨u, hu, ?_⟩
  rintro _ ⟨c, ε, -, rfl⟩
  have hc := isLine_line (W.isReducedWord c)
  rw [sum_stepX, sum_stepY] at hc
  obtain ⟨x, y, hxy⟩ := hu
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ![letterSum (W.word c) 2, -letterSum (W.word c) 1] = k • u := by
    refine ⟨x * letterSum (W.word c) 2 - y * letterSum (W.word c) 1, ?_⟩
    ext i
    fin_cases i
    · show letterSum (W.word c) 2 = _ * u 0
      linear_combination -letterSum (W.word c) 2 * hxy + y * hu' c
    · show -letterSum (W.word c) 1 = _ * u 1
      linear_combination letterSum (W.word c) 1 * hxy - x * hu' c
  rw [hk] at hc
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨k, hc⟩
  · exact ⟨-k, by simpa [turned, neg_smul] using hc.backwards⟩

/-- The lines of curves are straight or turn round a corner if the words do. -/
theorem isTurning_or_iff :
    (∀ a ∈ W.lines, Words.IsTurning a ∨ ∃ v, Words.IsStraight v a) ↔
      ∀ i, Words.IsTurning (line (W.word i)) ∨ ∃ v, Words.IsStraight v (line (W.word i)) := by
  have key : ∀ {a : ℤ → ZMod 4}, (Words.IsTurning a ∨ ∃ v, Words.IsStraight v a) →
      Words.IsTurning (backwards a) ∨ ∃ v, Words.IsStraight v (backwards a) := fun h =>
    h.imp (·.backwards) fun ⟨_, h⟩ => ⟨_, h.backwards⟩
  constructor
  · intro h i
    obtain ⟨ε, hε⟩ := exists_direction (m := W.mult i) (Int.natCast_pos.2 (W.rank_pos i))
    have h1 := h _ ⟨i, ε, hε, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h1
    · exact backwards_backwards (line (W.word i)) ▸ key h1
  · rintro h _ ⟨i, ε, -, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h i
    · exact key (h i)

/-- The lines of the curves seen from the other side. -/
theorem lines_reflect : W.reflect.lines = Words.reflect '' W.lines := by
  ext a
  constructor
  · rintro ⟨c, ε, h, rfl⟩
    exact ⟨_, ⟨c, ε, h, rfl⟩, reflect_turned ε _⟩
  · rintro ⟨_, ⟨c, ε, h, rfl⟩, rfl⟩
    exact ⟨c, ε, h, reflect_turned ε _⟩

/-- Words whose lines have classes that are not zero. -/
theorem exists_letterSum_ne_zero (h : ∀ a ∈ W.lines, ∃ d ≠ 0, IsLine d a) (c : Fin W.card) :
    ∃ x, letterSum (W.reflect.word c) x ≠ 0 := by
  by_contra! h0
  obtain ⟨ε, hε⟩ := exists_direction (m := W.mult c) (Int.natCast_pos.2 (W.rank_pos c))
  obtain ⟨d, hd, hd'⟩ := h _ ⟨c, ε, hε, rfl⟩
  have h1 := isLine_line (W.isReducedWord c)
  have h2 := letterSum_three_sub (W.word c)
  rw [sum_stepX, sum_stepY, ← h2.1, ← h2.2] at h1
  have h3 : IsLine 0 (line (W.word c)) := by
    convert h1
    ext i
    fin_cases i
    · exact (h0 1).symm
    · exact neg_eq_zero.2 (h0 2) |>.symm
  have h4 : IsLine 0 (turned ε (line (W.word c))) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact h3
    · exact neg_zero (G := Fin 2 → ℤ) ▸ h3.backwards
  obtain ⟨m, n, hm, -, hmn⟩ := hd'.exists_smul_eq h4
  rw [smul_zero] at hmn
  exact hd ((smul_eq_zero.1 hmn).resolve_left hm.ne')

/-- The number of intersections with curves of classes that are not zero. -/
theorem eq_natAbs_cross_reflect_iff {W' : SignedCurves} (h : ∀ a ∈ W'.lines, ∃ d ≠ 0, IsLine d a) :
    0 < (W'.reflect.cross W).natAbs ∧ W'.reflect.intersection W = (W'.reflect.cross W).natAbs ↔
      ∃ ε, IsOneWay ε (Words.reflect '' W.lines) W'.lines := by
  rw [eq_natAbs_cross_iff_of_ne_zero _ (W'.exists_letterSum_ne_zero h), lines_reflect]
  have key : ∀ ε, IsOneWay ε (Words.reflect '' W.lines) W'.lines ↔
      IsOneWay (-ε) W.lines (Words.reflect '' W'.lines) := fun ε => by
    rw [← isOneWay_image_iff (f := Words.reflect) fun a b σ _ => passes_reflect, image_image]
    simp only [reflect_reflect, image_id']
  simp only [key]
  exact ⟨fun ⟨ε, h⟩ => ⟨ε, h.symm isGeometry⟩, fun ⟨ε, h⟩ => ⟨ε, by simpa using h.symm isGeometry⟩⟩

end SignedCurves

end FurtherProofs.GraphManifold
