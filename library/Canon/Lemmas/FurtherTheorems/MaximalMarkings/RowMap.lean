/-
Discs with a row of round holes of any radii, as standard spheres with holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap
import Canon.Lemmas.FurtherTheory.GraphMarking.Star
import Canon.Lemmas.Manifold.DiscNonseparating

/-!
# Discs with a row of holes

The standard spheres with holes are discs about `0` with holes of radius `1/2` on the real axis.  A
disc about a real point with disjoint round holes of any radii on the axis is carried onto a
standard one by a homeomorphism of the plane which keeps the lower half plane.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsHoleRow`: discs in a row inside a disc.
* `FurtherTheorems.MaximalMarkings.openRowDisc`, `FurtherTheorems.MaximalMarkings.rowDisc`: the disc
  without them.

## Main results

* `FurtherTheorems.MaximalMarkings.IsHoleRow.exists_map`: it is a standard sphere with holes.
* `FurtherTheorems.MaximalMarkings.IsHoleRow.isConnected`: it is connected.
-/

open Metric Set Surface.Planar BordismPresentation FurtherTheory

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The closed disc about `x` without open discs about the points of `t`. -/
def rowDisc (x R : ℝ) (t : Finset ℝ) (ρ : ℝ → ℝ) : Set ℂ :=
  closedBall (x : ℂ) R \ ⋃ y ∈ t, ball (y : ℂ) (ρ y)

/-- The open disc about `x` without closed discs about the points of `t`. -/
def openRowDisc (x R : ℝ) (t : Finset ℝ) (ρ : ℝ → ℝ) : Set ℂ :=
  ball (x : ℂ) R \ ⋃ y ∈ t, closedBall (y : ℂ) (ρ y)

/-- The discs about the points of `t` lie in the one about `x` and are disjoint. -/
structure IsHoleRow (x R : ℝ) (t : Finset ℝ) (ρ : ℝ → ℝ) : Prop where
  radius_pos : 0 < R
  pos : ∀ y ∈ t, 0 < ρ y
  inside : ∀ y ∈ t, |y - x| + ρ y < R
  disjoint : ∀ y ∈ t, ∀ z ∈ t, y ≠ z → ρ y + ρ z < |y - z|

variable {x R x' R' : ℝ} {t : Finset ℝ} {ρ ρ' σ : ℝ → ℝ} {T : ℂ ≃ₜ ℂ}

/-- The distance of real numbers in the complex plane. -/
theorem dist_ofReal (x y : ℝ) : dist (x : ℂ) y = |x - y| :=
  (Complex.isometry_ofReal.dist_eq x y).trans (Real.dist_eq x y)

/-- Holes listed from the left. -/
theorem IsHoleRow.isRow (h : IsHoleRow x R t ρ) {k : ℕ} {c : Fin k → ℝ} (hc : StrictMono c)
    (hm : ∀ i, c i ∈ t) : IsRow x R c (ρ ∘ c) := by
  refine ⟨h.radius_pos, fun i => h.pos _ (hm i), fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have := h.inside _ (hm i)
    have := neg_abs_le (c i - x)
    simp only [Function.comp_apply]
    linarith
  · have := h.inside _ (hm i)
    have := le_abs_self (c i - x)
    simp only [Function.comp_apply]
    linarith
  · have hlt := hc hij
    have := h.disjoint _ (hm i) _ (hm j) hlt.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at this
    simp only [Function.comp_apply]
    linarith

/-- The map `T` carries the disc of radius `R` about `x` with holes about the points of `t` to the
one of radius `R'` about `x'`: it keeps the axis and is affine outside the disc and on each hole.
The hole about `y` goes to the one about `σ y`. -/
structure IsHoleMap (x R : ℝ) (t : Finset ℝ) (ρ : ℝ → ℝ) (x' R' : ℝ) (ρ' σ : ℝ → ℝ) (T : ℂ ≃ₜ ℂ) :
    Prop where
  isAxial : IsAxial T
  outside : ∀ z : ℂ, R ≤ dist z x → T z = x' + (R' / R : ℝ) * (z - x)
  hole : ∀ y ∈ t, ∀ z : ℂ, dist z y ≤ ρ y → T z = σ y + (ρ' (σ y) / ρ y : ℝ) * (z - y)

/-- **Rows of holes in the same order are carried to each other.** -/
theorem IsHoleRow.exists_isHoleMap (h : IsHoleRow x R t ρ) (h' : IsHoleRow x' R' (t.image σ) ρ')
    (hσ : StrictMonoOn σ t) : ∃ T, IsHoleMap x R t ρ x' R' ρ' σ T := by
  set c := t.orderEmbOfFin rfl with hc
  have hm := t.orderEmbOfFin_mem rfl
  obtain ⟨T, hT, hout, hhole⟩ := exists_axial_map (h.isRow c.strictMono hm)
    (h'.isRow (c := σ ∘ c) (fun i j hij => hσ (hm i) (hm j) (c.strictMono hij))
      fun i => Finset.mem_image_of_mem σ (hm i))
  refine ⟨T, hT, fun z hz => hout z (by rwa [← dist_eq_norm]), fun y hy z hz => ?_⟩
  obtain ⟨i, rfl⟩ : y ∈ range c := by rwa [hc, Finset.range_orderEmbOfFin]
  exact hhole i z (by rwa [← dist_eq_norm])

/-- The map `z ↦ p z + q` scales distances by `p`. -/
theorem dist_axialAffine {p q : ℝ} (hp : 0 < p) (z w : ℂ) :
    dist (axialAffine p q hp z) (axialAffine p q hp w) = p * dist z w := by
  rw [axialAffine_apply, axialAffine_apply, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]

/-- A homeomorphism which is affine on a closed disc or outside an open disc carries the disc onto
one about the image of its centre. -/
theorem dist_apply_iff {c c' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (∀ z : ℂ, dist z c ≤ r → T z = c' + (r' / r : ℝ) * (z - c)) ∨
      ∀ z : ℂ, r ≤ dist z c → T z = c' + (r' / r : ℝ) * (z - c)) (z : ℂ) :
    (dist (T z) c' ≤ r' ↔ dist z c ≤ r) ∧ (dist (T z) c' < r' ↔ dist z c < r) := by
  have hp : 0 < r' / r := div_pos hr' hr
  set L := axialAffine (r' / r) (c' - r' / r * c) hp with hL
  have hLz : ∀ z : ℂ, L z = c' + (r' / r : ℝ) * (z - c) := fun z => by
    rw [hL, axialAffine_apply]
    push_cast
    ring
  obtain ⟨w, hw⟩ := L.surjective (T z)
  have hd : dist (T z) c' = r' / r * dist w c := by
    rw [← hw, ← dist_axialAffine hp, ← hL, hLz c, sub_self, mul_zero, add_zero]
  have key : T w = L w → w = z := fun e => T.injective (e.trans hw)
  have key' : T z = L z → w = z := fun e => L.injective (hw.trans e)
  rw [hd, div_mul_eq_mul_div, div_le_iff₀ hr, div_lt_iff₀ hr, mul_le_mul_iff_right₀ hr',
    mul_lt_mul_iff_right₀ hr']
  simp only [← hLz] at h
  rcases h with h | h
  · exact ⟨⟨fun hl => key (h w hl) ▸ hl, fun hl => (key' (h z hl)).symm ▸ hl⟩,
      ⟨fun hl => key (h w hl.le) ▸ hl, fun hl => (key' (h z hl.le)).symm ▸ hl⟩⟩
  · constructor
    · rw [← not_lt, ← not_lt, not_iff_not]
      exact ⟨fun hl => key (h w hl.le) ▸ hl, fun hl => (key' (h z hl.le)).symm ▸ hl⟩
    · rw [← not_le, ← not_le, not_iff_not]
      exact ⟨fun hl => key (h w hl) ▸ hl, fun hl => (key' (h z hl)).symm ▸ hl⟩

/-- So it carries the circle onto the circle. -/
theorem image_sphere_eq {c c' r r' : ℝ} (h : ∀ z, (dist (T z) c' ≤ r' ↔ dist z c ≤ r) ∧
    (dist (T z) c' < r' ↔ dist z c < r)) : T '' sphere (c : ℂ) r = sphere (c' : ℂ) r' := by
  ext w
  obtain ⟨z, rfl⟩ := T.surjective w
  rw [T.injective.mem_set_image, mem_sphere, mem_sphere, eq_iff_le_not_lt, eq_iff_le_not_lt,
    (h z).1, (h z).2]

namespace IsHoleMap

/-- The discs correspond. -/
theorem dist_outside (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ)
    (h' : IsHoleRow x' R' (t.image σ) ρ') (z : ℂ) :
    (dist (T z) x' ≤ R' ↔ dist z x ≤ R) ∧ (dist (T z) x' < R' ↔ dist z x < R) :=
  dist_apply_iff h.radius_pos h'.radius_pos (.inr hT.outside) z

/-- The holes correspond. -/
theorem dist_hole (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ)
    (h' : IsHoleRow x' R' (t.image σ) ρ') {y : ℝ} (hy : y ∈ t) (z : ℂ) :
    (dist (T z) (σ y) ≤ ρ' (σ y) ↔ dist z y ≤ ρ y) ∧
      (dist (T z) (σ y) < ρ' (σ y) ↔ dist z y < ρ y) :=
  dist_apply_iff (h.pos y hy) (h'.pos _ (Finset.mem_image_of_mem σ hy)) (.inl (hT.hole y hy)) z

/-- The discs without the open holes correspond. -/
theorem apply_mem_rowDisc (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ)
    (h' : IsHoleRow x' R' (t.image σ) ρ') (z : ℂ) :
    T z ∈ rowDisc x' R' (t.image σ) ρ' ↔ z ∈ rowDisc x R t ρ := by
  simp only [rowDisc, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, exists_prop, not_exists,
    not_and, (hT.dist_outside h h' z).1, Finset.forall_mem_image]
  exact and_congr_right fun _ => forall₂_congr fun y hy => by rw [(hT.dist_hole h h' hy z).2]

/-- The open discs without the holes correspond. -/
theorem apply_mem_openRowDisc (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ)
    (h' : IsHoleRow x' R' (t.image σ) ρ') (z : ℂ) :
    T z ∈ openRowDisc x' R' (t.image σ) ρ' ↔ z ∈ openRowDisc x R t ρ := by
  simp only [openRowDisc, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, exists_prop, not_exists,
    not_and, (hT.dist_outside h h' z).2, Finset.forall_mem_image]
  exact and_congr_right fun _ => forall₂_congr fun y hy => by rw [(hT.dist_hole h h' hy z).1]

/-- The circles correspond. -/
theorem image_circle (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ)
    (h' : IsHoleRow x' R' (t.image σ) ρ') :
    ∀ C ∈ insert (sphere (x : ℂ) R) ((fun y : ℝ => sphere (y : ℂ) (ρ y)) '' t),
      T '' C ∈ insert (sphere (x' : ℂ) R') ((fun y : ℝ => sphere (y : ℂ) (ρ' y)) '' t.image σ) := by
  rintro _ (rfl | ⟨y, hy, rfl⟩)
  · exact Or.inl (image_sphere_eq (hT.dist_outside h h'))
  · exact Or.inr ⟨σ y, Finset.mem_image_of_mem σ hy, (image_sphere_eq (hT.dist_hole h h' hy)).symm⟩

/-- The lowest point of the outer circle goes to that of the other one. -/
theorem apply_lowest (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (hR : 0 < R) :
    T (x - R * Complex.I) = x' - R' * Complex.I := by
  rw [hT.outside _ (by simp [abs_of_pos hR])]
  have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  push_cast
  field_simp
  ring

/-- The lowest points of the holes correspond. -/
theorem image_lowest (hT : IsHoleMap x R t ρ x' R' ρ' σ T) (h : IsHoleRow x R t ρ) :
    T '' ((fun y : ℝ => y - ρ y * Complex.I) '' t) =
      (fun y : ℝ => y - ρ' y * Complex.I) '' t.image σ := by
  rw [Finset.coe_image, image_image, image_image]
  refine image_congr fun y hy => ?_
  rw [hT.hole y hy _ (by simp [abs_of_pos (h.pos y hy)])]
  have : (ρ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos y hy).ne'
  push_cast
  field_simp
  ring

end IsHoleMap

/-! ### Standard spheres with holes -/

variable {R₀ : ℝ} {a : Finset ℂ}

/-- A statement about the centres of the holes, which are real. -/
theorem forall_image_re (ha : ∀ z ∈ a, z.im = 0) {p : ℂ → Prop} :
    (∀ y ∈ a.image Complex.re, p y) ↔ ∀ z ∈ a, p z := by
  rw [Finset.forall_mem_image]
  exact forall₂_congr fun z hz => by rw [show (z.re : ℂ) = z from Complex.ext rfl (ha z hz).symm]

/-- The number of holes. -/
theorem card_image_re (ha : ∀ z ∈ a, z.im = 0) : (a.image Complex.re).card = a.card :=
  Finset.card_image_of_injOn fun z hz w hw e => Complex.ext e ((ha z hz).trans (ha w hw).symm)

/-- A standard sphere with holes is a disc with a row of holes. -/
theorem isHoleRow_standard_iff (ha : ∀ z ∈ a, z.im = 0) :
    IsHoleRow 0 R₀ (a.image Complex.re) (fun _ => 1 / 2) ↔
      0 < R₀ ∧ (∀ z ∈ a, ‖z‖ + 1 / 2 < R₀) ∧ (a : Set ℂ).Pairwise fun z w => 1 < dist z w := by
  have hre : ∀ z ∈ a, (z.re : ℂ) = z := fun z hz => Complex.ext rfl (ha z hz).symm
  have hn : ∀ z ∈ a, ‖z‖ = |z.re - 0| := fun z hz => by
    rw [sub_zero, ← Real.norm_eq_abs, ← Complex.norm_real, hre z hz]
  have hd : ∀ z ∈ a, ∀ w ∈ a, dist z w = |z.re - w.re| := fun z hz w hw => by
    rw [← dist_ofReal, hre z hz, hre w hw]
  refine ⟨fun h => ⟨h.radius_pos, fun z hz => ?_, fun z hz w hw hne => ?_⟩,
    fun ⟨hR, h₁, h₂⟩ => ⟨hR, fun _ _ => by norm_num, Finset.forall_mem_image.2 fun z hz => ?_,
      Finset.forall_mem_image.2 fun z hz => Finset.forall_mem_image.2 fun w hw hne => ?_⟩⟩
  · rw [hn z hz]
    exact h.inside _ (Finset.mem_image_of_mem _ hz)
  · have := h.disjoint _ (Finset.mem_image_of_mem _ hz) _ (Finset.mem_image_of_mem _ hw)
      fun e => hne (by rw [← hre z hz, ← hre w hw, e])
    show 1 < dist z w
    rw [hd z hz w hw]
    linarith
  · rw [← hn z hz]
    exact h₁ z hz
  · have : 1 < dist z w := h₂ hz hw fun e => hne (congrArg _ e)
    rw [← hd z hz w hw]
    linarith

/-- The disc without the open holes. -/
theorem rowDisc_standard (ha : ∀ z ∈ a, z.im = 0) :
    rowDisc 0 R₀ (a.image Complex.re) (fun _ => 1 / 2) = holedDisc R₀ a := by
  ext z
  simp only [rowDisc, holedDisc, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and,
    Complex.ofReal_zero, forall_image_re ha (p := fun w => z ∉ ball w (1 / 2))]

/-- The open disc without the holes. -/
theorem openRowDisc_standard (ha : ∀ z ∈ a, z.im = 0) :
    openRowDisc 0 R₀ (a.image Complex.re) (fun _ => 1 / 2) = openHoledDisc R₀ a := by
  ext z
  simp only [openRowDisc, openHoledDisc, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and,
    Complex.ofReal_zero, forall_image_re ha (p := fun w => z ∉ closedBall w (1 / 2))]

/-- The circles. -/
theorem circles_standard (ha : ∀ z ∈ a, z.im = 0) :
    insert (sphere ((0 : ℝ) : ℂ) R₀)
      ((fun y : ℝ => sphere (y : ℂ) (1 / 2)) '' (a.image Complex.re : Finset ℝ)) =
        circles R₀ a := by
  rw [circles, Finset.coe_image, image_image, Complex.ofReal_zero]
  congr 1
  exact image_congr fun z hz => by rw [show (z.re : ℂ) = z from Complex.ext rfl (ha z hz).symm]

/-- The lowest points of the holes. -/
theorem lowest_standard (ha : ∀ z ∈ a, z.im = 0) :
    (fun y : ℝ => y - (1 / 2 : ℝ) * Complex.I) '' (a.image Complex.re : Finset ℝ) =
      (fun z => z - Complex.I / 2) '' a := by
  rw [Finset.coe_image, image_image]
  refine image_congr fun z hz => ?_
  rw [show (z.re : ℂ) = z from Complex.ext rfl (ha z hz).symm]
  push_cast
  ring

/-- Finite sets of real numbers of the same size differ by an increasing map. -/
theorem exists_strictMonoOn {s t : Finset ℝ} (h : s.card = t.card) :
    ∃ σ : ℝ → ℝ, StrictMonoOn σ s ∧ s.image σ = t := by
  set e := (s.orderIsoOfFin h).symm.trans (t.orderIsoOfFin rfl)
  refine ⟨fun y => if hy : y ∈ s then e ⟨y, hy⟩ else 0, fun y hy z hz hyz => ?_, ?_⟩
  · simp only [Finset.mem_coe.1 hy, Finset.mem_coe.1 hz, dif_pos]
    exact e.strictMono hyz
  · ext w
    rw [Finset.mem_image]
    refine ⟨?_, fun hw => ⟨e.symm ⟨w, hw⟩, (e.symm ⟨w, hw⟩).2, by simp⟩⟩
    rintro ⟨y, hy, rfl⟩
    rw [dif_pos hy]
    exact (e ⟨y, hy⟩).2

/-- The real numbers `0, 2, …, 2 (k - 1)`. -/
def evenPoints (k : ℕ) : Finset ℝ :=
  (Finset.range k).image fun i : ℕ => 2 * (i : ℝ)

/-- There are `k` of them. -/
theorem card_evenPoints (k : ℕ) : (evenPoints k).card = k := by
  rw [evenPoints, Finset.card_image_of_injective _ fun i j h => by simpa using h,
    Finset.card_range]

/-- The discs of radius `1/2` about `0, 2, …, 2 (k - 1)` form a row. -/
theorem isHoleRow_evenPoints (k : ℕ) : IsHoleRow 0 (2 * k + 1) (evenPoints k) fun _ => 1 / 2 := by
  refine ⟨by positivity, fun _ _ => by norm_num, fun y hy => ?_, fun y hy z hz hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    rw [sub_zero, abs_of_nonneg (by positivity)]
    linarith
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    have hij : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 fun e => hne (by rw [Int.natCast_inj.1 e])
      exact_mod_cast Int.one_le_abs this
    rw [← mul_sub, abs_mul, abs_two]
    linarith

/-- **A disc with a row of holes is a standard sphere with holes.**  Lower halves correspond, and
the star of the standard sphere lies there. -/
theorem IsHoleRow.exists_map (h : IsHoleRow x R t ρ) :
    ∃ (R₀ : ℝ) (a : Finset ℂ) (T : ℂ ≃ₜ ℂ), a.card = t.card ∧ IsAxial T ∧
      (∃ G D, IsStandardGraph R₀ a G D ∧ ∀ s ∈ G, s ⊆ {z | z.im ≤ 0}) ∧
      (∀ z, T z ∈ rowDisc x R t ρ ↔ z ∈ holedDisc R₀ a) ∧
      (∀ z, T z ∈ openRowDisc x R t ρ ↔ z ∈ openHoledDisc R₀ a) ∧
      (∀ C ∈ circles R₀ a, T '' C ∈ insert (sphere (x : ℂ) R)
        ((fun y : ℝ => sphere (y : ℂ) (ρ y)) '' t)) ∧
      T (-R₀ * Complex.I) = x - R * Complex.I ∧
      T '' ((fun z => z - Complex.I / 2) '' a) = (fun y : ℝ => y - ρ y * Complex.I) '' t := by
  set k := t.card with hk
  have h₀ := isHoleRow_evenPoints k
  obtain ⟨σ, hσ, ht⟩ := exists_strictMonoOn (card_evenPoints k)
  set R₀ : ℝ := 2 * k + 1
  obtain ⟨a, ha, hre, hak⟩ : ∃ a : Finset ℂ, (∀ z ∈ a, z.im = 0) ∧
      a.image Complex.re = evenPoints k ∧ a.card = k :=
    ⟨(evenPoints k).image (↑), Finset.forall_mem_image.2 fun y _ => Complex.ofReal_im y, by
      rw [Finset.image_image]
      exact Finset.image_id, by
      rw [Finset.card_image_of_injective _ Complex.ofReal_injective, card_evenPoints]⟩
  rw [← hre] at h₀ hσ ht
  rw [← ht] at h ⊢
  obtain ⟨T, hT⟩ := h₀.exists_isHoleMap h hσ
  refine ⟨R₀, a, T, hak, hT.isAxial, ?_, fun z => ?_, fun z => ?_,
    circles_standard ha ▸ hT.image_circle h₀ h, ?_, lowest_standard ha ▸ hT.image_lowest h₀⟩
  · have hv : ‖-(3 / 4 : ℝ) * Complex.I‖ < R₀ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    obtain ⟨hR₀, h₁, h₂⟩ := (isHoleRow_standard_iff ha).1 h₀
    refine ⟨_, _, ⟨fun z hz => ⟨ha z hz, h₁ z hz⟩, h₂, -(3 / 4 : ℝ) * Complex.I, hv,
      by simp; norm_num, rfl, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine (convex_halfSpace_im_le 0).segment_subset (by simp; norm_num) ?_
    rcases hp with rfl | ⟨z, hz, rfl⟩
    · simpa using hR₀.le
    · simp [ha z hz]
  · rw [hT.apply_mem_rowDisc h₀ h, rowDisc_standard ha]
  · rw [hT.apply_mem_openRowDisc h₀ h, openRowDisc_standard ha]
  · simpa using hT.apply_lowest h₀.radius_pos

/-- The open disc without closed discs is open. -/
theorem isOpen_openRowDisc (x R : ℝ) (t : Finset ℝ) (ρ : ℝ → ℝ) :
    IsOpen (openRowDisc x R t ρ) :=
  isOpen_ball.sdiff (t.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall)

/-- **A disc without a row of discs is connected.** -/
theorem IsHoleRow.isConnected (h : IsHoleRow x R t ρ) : IsConnected (openRowDisc x R t ρ) := by
  constructor
  · obtain ⟨R₀, a, T, -, -, ⟨G, D, hG, -⟩, -, hop, -⟩ := h.exists_map
    obtain ⟨-, -, v, hv, hv', -⟩ := id hG
    exact ⟨T v, (hop v).2 (vertex_mem hG.1 hv hv')⟩
  · have key : ∀ s ⊆ t, IsPreconnected (openRowDisc x R s ρ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simpa [openRowDisc] using (convex_ball (x : ℂ) R).isPreconnected
      | insert y s hys ih =>
        intro hs
        have hy := hs (Finset.mem_insert_self y s)
        have hρ := h.pos y hy
        set L := axialAffine (ρ y) y hρ
        have hL : L '' closedBall 0 1 = closedBall (y : ℂ) (ρ y) := by
          ext w
          obtain ⟨z, rfl⟩ := L.surjective w
          have h0 : L 0 = y := by rw [axialAffine_apply, mul_zero, zero_add]
          rw [L.injective.mem_set_image, mem_closedBall, mem_closedBall, ← h0, dist_axialAffine,
            mul_le_iff_le_one_right hρ]
        have := Manifold.isPreconnected_sdiff_image_closedBall (isOpen_openRowDisc x R s ρ)
          (ih ((Finset.subset_insert y s).trans hs)) L.continuous.continuousOn L.injective.injOn
          (by
            rw [hL]
            refine fun z hz => ⟨?_, fun hz' => ?_⟩
            · have := dist_triangle z y x
              rw [dist_ofReal] at this
              exact mem_ball.2 (by linarith [h.inside y hy, mem_closedBall.1 hz])
            · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
              have := dist_triangle_left (y : ℂ) w z
              rw [dist_ofReal] at this
              linarith [h.disjoint y hy w (hs (Finset.mem_insert_of_mem hw))
                fun e => hys (e ▸ hw), mem_closedBall.1 hz, mem_closedBall.1 hzw])
        rwa [openRowDisc, Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff, ← hL]
    exact key t Subset.rfl

end FurtherTheorems.MaximalMarkings
