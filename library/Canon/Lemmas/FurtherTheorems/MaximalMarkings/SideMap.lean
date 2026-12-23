/-
Discs with a row of holes and a circle.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StandardRow

/-!
# A round circle beside a round cut

A disc with a row of round holes of any radii and a round circle in it come from a standard disc
with holes.  So does each side of a round cut, with another round circle in it.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsSideMap`: parameters of a side of a round cut.
* `FurtherTheorems.MaximalMarkings.HasHolesAfter`: the holes beside a circle after a round cut.

## Main results

* `FurtherTheorems.MaximalMarkings.IsHoleRow.exists_map_circle`
* `FurtherTheorems.MaximalMarkings.IsSides.exists_isSideMap`: parameters of each side of a round cut.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_isSideMap`
-/

open Metric Set BordismPresentation Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {x R e s : ℝ} {t : Finset ℝ} {ρ : ℝ → ℝ}

/-- **A disc with a row of holes and a round circle is a standard sphere with holes and a round
circle.** -/
theorem IsHoleRow.exists_map_circle (h : IsHoleRow x R t ρ) (hs : 0 < s)
    (he : sphere (e : ℂ) s ⊆ openRowDisc x R t ρ) :
    ∃ (R₁ : ℝ) (a₁ : Finset ℂ) (b₁ r₁ : ℝ) (T : ℂ ≃ₜ ℂ), IsAxial T ∧ IsRowDisc R₁ a₁ ∧
      IsRoundCut R₁ a₁ b₁ r₁ ∧
      (∀ z, T z ∈ rowDisc x R t ρ ↔ z ∈ holedDisc R₁ a₁) ∧
      (∀ z, T z ∈ openRowDisc x R t ρ ↔ z ∈ openHoledDisc R₁ a₁) ∧
      (∀ C ∈ circles R₁ a₁, T '' C ∈ insert (sphere (x : ℂ) R)
        ((fun y : ℝ => sphere (y : ℂ) (ρ y)) '' t)) ∧
      MapsTo T (vertices R₁ a₁)
        (insert (x - R * Complex.I) ((fun y : ℝ => y - ρ y * Complex.I) '' t)) ∧
      T '' sphere (b₁ : ℂ) r₁ = sphere (e : ℂ) s ∧
      T (b₁ - r₁ * Complex.I) = e - s * Complex.I ∧
      (innerHoles a₁ b₁ r₁).card = (t.filter fun y => |y - e| < s).card ∧
      (outerHoles a₁ b₁ r₁).card = (t.filter fun y => s < |y - e|).card + 1 := by
  have hd : ∀ (z : ℂ) (y : ℝ), dist (z + x) y = dist z (y - x : ℝ) := fun z y => by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    push_cast
    ring
  have hx : ∀ z : ℂ, dist (z + x) x = ‖z‖ := fun z => by rw [hd, sub_self, Complex.ofReal_zero,
    dist_zero_right]
  have hlow : ∀ {y u : ℝ}, 0 < u → dist ((y - x : ℝ) - u * Complex.I) (y - x : ℝ) = u ∧
      ((y - x : ℝ) - u * Complex.I : ℂ).im < 0 := fun hu => by simp [abs_of_pos hu, hu]
  have he' : ∀ z : ℂ, dist z (e - x : ℝ) = s → ‖z‖ < R ∧ ∀ y ∈ t, ρ y < dist z (y - x : ℝ) :=
    fun z hz => by
      have := he (show z + x ∈ sphere (e : ℂ) s from (hd z e).trans hz)
      simp only [openRowDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, not_exists, not_le,
        hx, hd, exists_prop, not_and] at this
      exact this
  obtain ⟨κ, T, hκ, hT, hR, hb, hn, hv₀, hF, hc, hp⟩ := exists_axial_standard (F := t)
    (c := fun y => y - x) (ρ := ρ) (R₀ := R) (e := e - x) (s := s)
    (p := fun y => (y - x : ℝ) - ρ y * Complex.I) (p₀ := (e - x : ℝ) - s * Complex.I) h.pos hs
    (fun y hy => closedBall_subset_ball' (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, add_comm]
      exact h.inside y hy))
    (fun z hz => mem_ball_zero_iff.2 (he' z hz).1)
    (fun y hy z hz hyz => closedBall_disjoint_closedBall (by
      rw [dist_ofReal, sub_sub_sub_cancel_right]
      exact h.disjoint y hy z hz hyz))
    (fun y hy => disjoint_left.2 fun z hz hz' => not_le.2 ((he' z hz).2 y hy) hz')
    (fun y hy => hlow (h.pos y hy)) (hlow hs)
  have hax : ∀ z, (T.trans (axialAffine 1 x one_pos)) z = T z + x := fun z => by
    rw [Homeomorph.trans_apply, axialAffine_apply, Complex.ofReal_one, one_mul]
  set T' := T.trans (axialAffine 1 x one_pos)
  have himg : ∀ {c c' : ℂ} {r r' : ℝ}, (∀ z, dist (T' z) c' = r' ↔ dist z c = r) →
      T' '' sphere c r = sphere c' r' := @fun c c' r r' h => by
    rw [← T'.image_preimage (sphere c' r')]
    exact congrArg (T' '' ·) (ext fun z => (h z).symm)
  have hinj : Function.Injective (Complex.re ∘ fun y : ℝ => ((κ * (y - x) : ℝ) : ℂ)) :=
    fun y z hyz => by simpa [hκ.ne'] using hyz
  have habs : ∀ y, |(Complex.re ∘ fun y : ℝ => ((κ * (y - x) : ℝ) : ℂ)) y - κ * (e - x)| =
      κ * |y - e| := fun y => by
    simp only [Function.comp_apply, Complex.ofReal_re]
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hκ]
  refine ⟨_, _, _, _, T', hT.trans (isAxial_axialAffine one_pos), hR, hb, fun z => ?_, fun z => ?_,
    ?_, ?_, himg fun z => ?_, ?_, ?_, ?_⟩
  · rw [hax]
    simp only [rowDisc, holedDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, not_exists,
      not_lt, hx, hd, exists_prop, not_and, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, dist_zero_right, (hn z).1]
    exact and_congr_right fun _ => forall₂_congr fun y hy => by
      rw [← not_lt, ← not_lt, ((hF y hy).1 z).2]
  · rw [hax]
    simp only [openRowDisc, openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall,
      not_exists, not_le, hx, hd, exists_prop, not_and, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, dist_zero_right, (hn z).2]
    exact and_congr_right fun _ => forall₂_congr fun y hy => by
      rw [← not_le, ← not_le, ((hF y hy).1 z).1]
  · rintro _ (rfl | ⟨_, hy, rfl⟩)
    · refine Or.inl (himg fun z => ?_)
      rw [hax, hx, dist_zero_right, eq_iff_le_not_lt, eq_iff_le_not_lt, (hn z).1, (hn z).2]
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      refine Or.inr ⟨y, hy', (himg fun z => ?_).symm⟩
      rw [hax, hd, eq_iff_le_not_lt, eq_iff_le_not_lt, ((hF y hy').1 z).1, ((hF y hy').1 z).2]
  · rintro _ (rfl | ⟨_, hy, rfl⟩)
    · refine Or.inl ?_
      rw [hax, hv₀]
      ring
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      refine Or.inr ⟨y, hy', ?_⟩
      simp only [hax, (hF y hy').2]
      push_cast
      ring
  · rw [hax, hd, hc]
  · rw [hax, hp]
    push_cast
    ring
  · rw [innerHoles, Finset.image_image, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    exact congrArg _ (Finset.filter_congr fun y _ => by rw [habs, mul_lt_mul_iff_right₀ hκ])
  · rw [outerHoles, Finset.image_image, Finset.filter_image, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hinj]
    · exact congrArg (fun u : Finset ℝ => u.card + 1) (Finset.filter_congr fun y _ => by
        rw [habs, mul_lt_mul_iff_right₀ hκ])
    · rw [Finset.mem_image]
      rintro ⟨y, hy, e'⟩
      have := (Finset.mem_filter.1 hy).2
      rw [e', sub_self, abs_zero] at this
      exact absurd this (mul_pos hκ hs).not_gt

/-- The closed set `B` is the inside or the outside of a circle, and `B'` is its other side. -/
def IsSides (b r : ℝ) (B B' : Set ℂ) : Prop :=
  B = closedBall (b : ℂ) r ∧ B' = (ball (b : ℂ) r)ᶜ ∨
    B = (ball (b : ℂ) r)ᶜ ∧ B' = closedBall (b : ℂ) r

/-- The map `T` carries a disc with a row of holes onto the part of another one in the side `B` of a
round circle, which is opposite to the side `B'`.  It keeps lower halves and lowest points. -/
structure IsSideMap (R : ℝ) (a : Finset ℂ) (b r : ℝ) (B B' : Set ℂ) (R₁ : ℝ) (a₁ : Finset ℂ)
    (T : ℂ ≃ₜ ℂ) : Prop where
  isRowDisc : IsRowDisc R₁ a₁
  isAxial : IsAxial T
  mem_holedDisc : ∀ z, T z ∈ holedDisc R a ∩ B ↔ z ∈ holedDisc R₁ a₁
  mem_openHoledDisc : ∀ z, T z ∈ openHoledDisc R a \ B' ↔ z ∈ openHoledDisc R₁ a₁
  image_circles : ∀ C ∈ circles R₁ a₁, T '' C ∈ insert (sphere (b : ℂ) r) (circles R a)
  mapsTo_vertices : MapsTo T (vertices R₁ a₁) (insert (b - r * Complex.I) (vertices R a))

variable {a : Finset ℂ} {b r b' r' : ℝ} {B B' : Set ℂ}

/-- **Each side of a round cut** is a disc with a row of holes. -/
theorem IsSides.exists_isSideMap (hB : IsSides b r B B') (h : IsRoundCut R a b r) :
    ∃ R₁ a₁ T, IsSideMap R a b r B B' R₁ a₁ T := by
  have hole : ∀ y : ℝ, (y : ℂ) ∈ a → sphere (y : ℂ) (1 / 2) ∈ circles R a ∧
      y - (1 / 2 : ℝ) * Complex.I ∈ vertices R a := fun y hy =>
    ⟨mem_insert_of_mem _ (mem_image_of_mem _ hy), mem_insert_of_mem _ ⟨y, hy, by push_cast; ring⟩⟩
  -- the circles of the row are those of the disc and the cut
  have key : ∀ {x R' : ℝ} {t : Finset ℝ} {ρ : ℝ → ℝ}, IsHoleRow x R' t ρ →
      rowDisc x R' t ρ = holedDisc R a ∩ B → openRowDisc x R' t ρ = openHoledDisc R a \ B' →
      (∀ y s : ℝ, (y = x ∧ s = R' ∨ y ∈ t ∧ s = ρ y) → y = b ∧ s = r ∨
        sphere (y : ℂ) s ∈ circles R a ∧ y - s * Complex.I ∈ vertices R a) →
      ∃ R₁ a₁ T, IsSideMap R a b r B B' R₁ a₁ T := by
    intro x R' t ρ hrow hcl hop hcirc
    obtain ⟨R₁, a₁, T, -, hT, ⟨G, D, ⟨hm, hp, v, hv, hv', -⟩, -⟩, hcl', hop', hC, h0, h1⟩ :=
      hrow.exists_map
    have hs : ∀ y s : ℝ, (y = x ∧ s = R' ∨ y ∈ t ∧ s = ρ y) →
        sphere (y : ℂ) s ∈ insert (sphere (b : ℂ) r) (circles R a) ∧
          y - s * Complex.I ∈ insert (b - r * Complex.I) (vertices R a) := fun y s hys => by
      rcases hcirc y s hys with ⟨rfl, rfl⟩ | h'
      exacts [⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr h'.1, Or.inr h'.2⟩]
    refine ⟨R₁, a₁, T, ⟨FurtherTheory.half_lt_of_vertex hv hv', hm, hp⟩, hT, hcl ▸ hcl', hop ▸ hop',
      fun C hC' => ?_, fun p hp => ?_⟩
    · rcases hC C hC' with e | ⟨y, hy, e⟩
      · exact e ▸ (hs x R' (Or.inl ⟨rfl, rfl⟩)).1
      · exact e ▸ (hs y _ (Or.inr ⟨hy, rfl⟩)).1
    · rcases hp with rfl | hp
      · exact h0 ▸ (hs x R' (Or.inl ⟨rfl, rfl⟩)).2
      · obtain ⟨y, hy, e⟩ := h1.subset (mem_image_of_mem T hp)
        exact e ▸ (hs y _ (Or.inr ⟨hy, rfl⟩)).2
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key h.isHoleRow_inner h.rowDisc_inner (by rw [Set.sdiff_compl, h.openRowDisc_inner]) ?_
    rintro y s (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (hole y (h.mem_image_re.1 (Finset.mem_filter.1 hy).1))
  · refine key h.isHoleRow_outer (by rw [h.rowDisc_outer, Set.sdiff_eq]) h.openRowDisc_outer ?_
    rintro y s (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
    · exact Or.inr ⟨Or.inl (by simp), Or.inl (by simp)⟩
    · exact (h.forall_outerHoles_iff (p := fun y s => y = b ∧ s = r ∨
        sphere (y : ℂ) s ∈ circles R a ∧ y - s * Complex.I ∈ vertices R a)).2
          ⟨Or.inl ⟨rfl, rfl⟩, fun y hy _ => Or.inr (hole y hy)⟩ y hy

/-- After a cut along the circle of radius `r` about `b`, the disjoint one of radius `r'` about `b'`
has `i` holes inside and `j - 1` outside.  If neither circle surrounds the other, the clause on `j`
only says that there is a hole outside. -/
def HasHolesAfter (a : Finset ℂ) (b r b' r' : ℝ) (i j : ℕ) : Prop :=
  (|b' - b| + r' < r → i = (innerHoles a b' r').card ∧
    j = (innerHoles a b r \ innerHoles a b' r').card + 1) ∧
  (|b' - b| + r < r' → i = (innerHoles a b' r' \ innerHoles a b r).card + 1 ∧
    j = (outerHoles a b' r').card) ∧
  (r + r' < |b' - b| → i = (innerHoles a b' r').card ∧ 2 ≤ j)

/-- A hole is outside a circle if it is not inside. -/
theorem IsRoundCut.lt_iff (h : IsRoundCut R a b r) {y : ℝ} (hy : y ∈ a.image Complex.re) :
    r < |y - b| ↔ ¬ |y - b| < r :=
  ⟨fun h => h.not_gt, fun hn => by
    rcases h.bounds.2 y (h.mem_image_re.1 hy) with h | h <;> linarith⟩

/-- **A round circle in one side of another** is a round circle in the disc with holes which
parametrises this side. -/
theorem IsRoundCut.exists_isSideMap (h : IsRoundCut R a b r) (h' : IsRoundCut R a b' r')
    (hd : |b' - b| + r' < r ∨ |b' - b| + r < r' ∨ r + r' < |b' - b|) :
    ∃ B B' R₁ a₁ b₁ r₁ T, IsSides b r B B' ∧ sphere (b' : ℂ) r' ⊆ openHoledDisc R a \ B' ∧
      IsSideMap R a b r B B' R₁ a₁ T ∧ IsRoundCut R₁ a₁ b₁ r₁ ∧
      T '' sphere (b₁ : ℂ) r₁ = sphere (b' : ℂ) r' ∧
      T (b₁ - r₁ * Complex.I) = b' - r' * Complex.I ∧
      HasHolesAfter a b r b' r' (innerHoles a₁ b₁ r₁).card (outerHoles a₁ b₁ r₁).card := by
  have hr := h.pos
  have hr' := h'.pos
  have hdist : ∀ {z : ℂ}, dist z b' = r' → dist z b ≤ |b' - b| + r' ∧ r' - |b' - b| ≤ dist z b ∧
      |b' - b| - r' ≤ dist z b := fun {z} hz => by
    have h₁ := dist_triangle z b' b
    have h₂ := dist_triangle z b b'
    have h₃ := dist_triangle (b' : ℂ) z b
    rw [dist_ofReal] at h₁ h₂ h₃
    rw [abs_sub_comm] at h₂
    rw [dist_comm (b' : ℂ) z] at h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  have hole : ∀ y : ℝ, y ∈ a.image Complex.re → sphere (y : ℂ) (1 / 2) ∈ circles R a ∧
      y - (1 / 2 : ℝ) * Complex.I ∈ vertices R a := fun y hy =>
    ⟨mem_insert_of_mem _ (mem_image_of_mem _ (h.mem_image_re.1 hy)),
      mem_insert_of_mem _ ⟨y, h.mem_image_re.1 hy, by push_cast; ring⟩⟩
  by_cases hin : |b' - b| + r' < r
  · have hsub : sphere (b' : ℂ) r' ⊆ openHoledDisc R a ∩ ball (b : ℂ) r := fun z hz =>
      ⟨h'.subset hz, by
        have := (hdist hz).1
        rw [mem_ball]
        linarith⟩
    obtain ⟨R₁, a₁, b₁, r₁, T, hT, hR, hb, hcl, hop, hC, hv, hs, hp, hi, hj⟩ :=
      h.isHoleRow_inner.exists_map_circle h'.pos (h.openRowDisc_inner.symm ▸ hsub)
    refine ⟨_, _, R₁, a₁, b₁, r₁, T, Or.inl ⟨rfl, rfl⟩, by rwa [sdiff_compl],
      ⟨hR, hT, h.rowDisc_inner ▸ hcl, by rwa [sdiff_compl, ← h.openRowDisc_inner],
        fun C hC' => (hC C hC').imp_right ?_, fun p hp => (hv hp).imp_right ?_⟩, hb, hs, hp,
      fun _ => ⟨hi.trans ?_, hj.trans ?_⟩, fun h₁ => ?_, fun h₁ => ?_⟩
    · rintro ⟨y, hy, e⟩
      exact e ▸ (hole y (Finset.mem_filter.1 hy).1).1
    · rintro ⟨y, hy, e⟩
      exact e ▸ (hole y (Finset.mem_filter.1 hy).1).2
    · refine congrArg _ (Finset.ext fun y => ?_)
      simp only [innerHoles, Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ => and_iff_right_of_imp fun hy => ?_
      linarith [abs_sub_le y b' b]
    · refine congrArg (fun u : Finset ℝ => u.card + 1) (Finset.ext fun y => ?_)
      rw [Finset.mem_filter, Finset.mem_sdiff]
      refine and_congr_right fun hy => ?_
      rw [h'.lt_iff (Finset.mem_filter.1 hy).1, innerHoles, Finset.mem_filter,
        and_iff_right (Finset.mem_filter.1 hy).1]
    · linarith [abs_nonneg (b' - b)]
    · linarith [abs_nonneg (b' - b)]
  have hd := hd.resolve_left hin
  have hsub : sphere (b' : ℂ) r' ⊆ openHoledDisc R a \ closedBall (b : ℂ) r := fun z hz =>
    ⟨h'.subset hz, by
      have := (hdist hz).2
      rw [mem_closedBall, not_le]
      rcases hd with hd | hd <;> linarith⟩
  obtain ⟨R₁, a₁, b₁, r₁, T, hT, hR, hb, hcl, hop, hC, hv, hs, hp, hi, hj⟩ :=
    h.isHoleRow_outer.exists_map_circle h'.pos (h.openRowDisc_outer.symm ▸ hsub)
  have hcirc := (h.forall_outerHoles_iff (p := fun y s => sphere (y : ℂ) s ∈
    insert (sphere (b : ℂ) r) (circles R a) ∧ (y - s * Complex.I : ℂ) ∈
      insert (b - r * Complex.I : ℂ) (vertices R a))).2 ⟨⟨mem_insert _ _, mem_insert _ _⟩,
        fun y hy _ => (hole y (h.mem_image_re.2 hy)).imp Or.inr Or.inr⟩
  refine ⟨_, _, R₁, a₁, b₁, r₁, T, Or.inr ⟨rfl, rfl⟩, hsub,
    ⟨hR, hT, by rwa [← sdiff_eq, ← h.rowDisc_outer], h.openRowDisc_outer ▸ hop, fun C hC' => ?_,
      fun p hp => ?_⟩,
    hb, hs, hp, fun h₁ => absurd h₁ hin, fun h₁ => ⟨hi.trans ?_, hj.trans ?_⟩,
    fun h₁ => ⟨hi.trans ?_, ?_⟩⟩
  · rcases hC C hC' with e | ⟨y, hy, e⟩
    · exact Or.inr (Or.inl (by rw [e, Complex.ofReal_zero]))
    · exact e ▸ (hcirc y hy).1
  · rcases hv hp with e | ⟨y, hy, e⟩
    · exact Or.inr (Or.inl (by rw [e]; simp))
    · exact e ▸ (hcirc y hy).2
  · have hb' : |b - b'| < r' := by rw [abs_sub_comm]; linarith
    rw [outerHoles, Finset.filter_insert, if_pos hb',
      Finset.card_insert_of_notMem (by simp [hr.not_gt])]
    refine congrArg (fun u : Finset ℝ => u.card + 1) (Finset.ext fun y => ?_)
    simp only [Finset.mem_filter, Finset.mem_sdiff, innerHoles]
    constructor
    · exact fun hy => ⟨⟨hy.1.1, hy.2⟩, fun hy' => hy'.2.not_gt hy.1.2⟩
    · exact fun hy => ⟨⟨hy.1.1, (h.lt_iff hy.1.1).2 fun hy' => hy.2 ⟨hy.1.1, hy'⟩⟩, hy.1.2⟩
  · have hb' : ¬ r' < |b - b'| := by rw [abs_sub_comm]; linarith
    rw [outerHoles, outerHoles, Finset.filter_insert, if_neg hb',
      Finset.card_insert_of_notMem (by simp [hr'.not_gt])]
    refine congrArg (fun u : Finset ℝ => u.card + 1) (Finset.ext fun y => ?_)
    simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ => and_iff_right_of_imp fun hy => ?_
    linarith [abs_sub_le y b b', abs_sub_comm b b']
  · have hb' : ¬ |b - b'| < r' := by rw [abs_sub_comm]; linarith
    rw [outerHoles, Finset.filter_insert, if_neg hb']
    refine congrArg _ (Finset.ext fun y => ?_)
    simp only [Finset.mem_filter, and_assoc, innerHoles]
    refine and_congr_right fun _ => and_iff_right_of_imp fun hy => ?_
    linarith [abs_sub_le b' y b, abs_sub_comm b' y]
  · have : 0 < ((outerHoles a b r).filter fun y => r' < |y - b'|).card :=
      Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by
        rw [abs_sub_comm]; linarith⟩⟩
    omega

end FurtherTheorems.MaximalMarkings
