/-
Vertical bands over a diagram with heights.
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Links over a diagram

Heights on a diagram of a surface `F` are smooth functions on its curves which differ at the two
branches through every double point.  The vertical bands over the curves at these heights, short
against the differences, form a family of bands in `F × ℝ`.  Two systems of heights with the same
order at every double point give band families which are joined by a smooth family of bands.

## Main definitions and results

* `Goldman.IsHeights γ g`: heights on a diagram.
* `Goldman.SameOrder γ g g'`: the same branch is above at every double point.
* `Goldman.IsGap γ g r`: bands of half-height `r` at these heights do not touch.
* `Goldman.liftBands γ g r`: the vertical bands.
* `Goldman.IsHeights.exists_isGap`: short bands do not touch.
* `Goldman.isBandFamily_liftBands`: they form a band family.
* `Goldman.exists_liftFamily`: the same order gives a smooth family of band families.
* `Goldman.bandIsotopic_of_sameOrder`: and so isotopic framed links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n : ℕ} {γ : Fin n → ℝ → F}

/-- The functions `g i` are heights on the system of curves `γ`: smooth, of period `1`, with
different values at two different parameters of one point. -/
structure IsHeights (γ : Fin n → ℝ → F) (g : Fin n → ℝ → ℝ) : Prop where
  /-- The heights are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (g i)
  /-- The heights have period one. -/
  periodic : ∀ i, Function.Periodic (g i) 1
  /-- The heights separate the branches. -/
  ne : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → g i t ≠ g j t'

/-- At every double point the same branch is above for `g` and for `g'`. -/
def SameOrder (γ : Fin n → ℝ → F) (g g' : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → g i t < g j t' → g' i t < g' j t'

/-- Vertical bands of half-height `r` at the heights `g` do not touch. -/
def IsGap (γ : Fin n → ℝ → F) (g : Fin n → ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → r + r < |g i t - g j t'|

/-- The vertical bands of half-height `r` over the curves at the heights `g`. -/
def liftBands (γ : Fin n → ℝ → F) (g : Fin n → ℝ → ℝ) (r : ℝ) : Fin n → ℝ × ℝ → F × ℝ :=
  fun i => Skein.verticalBand (γ i) (g i) r

omit [TopologicalSpace F] in
/-- A point of the vertical bands. -/
@[simp] theorem liftBands_apply (γ : Fin n → ℝ → F) (g : Fin n → ℝ → ℝ) (r : ℝ) (i : Fin n)
    (p : ℝ × ℝ) : liftBands γ g r i p = (γ i p.1, g i p.1 + r * p.2) :=
  rfl

omit [TopologicalSpace F] in
/-- Shorter bands do not touch either. -/
theorem IsGap.mono {g : Fin n → ℝ → ℝ} {r r' : ℝ} (h : IsGap γ g r) (hr : 0 < r') (hle : r' ≤ r) :
    IsGap γ g r' :=
  ⟨hr, fun i t j t' heq hne => lt_of_le_of_lt (add_le_add hle hle) (h.2 i t j t' heq hne)⟩

omit [TopologicalSpace F] in
/-- Heights with a gap for two orders agree: the reverse inequality is kept as well. -/
theorem SameOrder.symm {g g' : Fin n → ℝ → ℝ} (h : SameOrder γ g g')
    (hg : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → g i t ≠ g j t') :
    SameOrder γ g' g := by
  intro i t j t' heq hne hlt
  rcases lt_or_gt_of_ne (hg i t j t' heq hne) with h1 | h1
  · exact h1
  · exact absurd hlt (h j t' i t heq.symm (fun hs => hne hs.symm) h1).not_gt

omit [TopologicalSpace F] in
/-- The relation of having the same order is transitive. -/
theorem SameOrder.trans {g g' g'' : Fin n → ℝ → ℝ} (h : SameOrder γ g g')
    (h' : SameOrder γ g' g'') : SameOrder γ g g'' :=
  fun i t j t' heq hne hlt => h' i t j t' heq hne (h i t j t' heq hne hlt)

/-- A double point of a diagram is a double point at parameters in `[0, 1]`. -/
theorem IsDiagram.fract_meeting (h : IsDiagram J γ) {i j : Fin n} {t t' : ℝ}
    (heq : γ i t = γ j t') (hne : ¬ SameParam i t j t') :
    γ i (Int.fract t) = γ j (Int.fract t') ∧
      ¬ SameParam i (Int.fract t) j (Int.fract t') := by
  have h1 : SameParam i t i (Int.fract t) := ⟨rfl, -⌊t⌋, by rw [← Int.self_sub_floor]; push_cast; ring⟩
  have h2 : SameParam j t' j (Int.fract t') :=
    ⟨rfl, -⌊t'⌋, by rw [← Int.self_sub_floor]; push_cast; ring⟩
  exact ⟨by rw [h.apply_eq_of_sameParam h1, h.apply_eq_of_sameParam h2, heq],
    fun hs => hne ((h1.trans hs).trans h2.symm)⟩

/-- **Short bands do not touch.**  Heights on a diagram have a gap. -/
theorem IsHeights.exists_isGap [IsManifold J ∞ F] [FiniteDimensional ℝ E] [T2Space F]
    (h : IsDiagram J γ) {g : Fin n → ℝ → ℝ} (hg : IsHeights γ g) : ∃ r, IsGap γ g r := by
  classical
  set S : Set (Fin n × Fin n × ℝ × ℝ) := {q | q.2.2 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
    γ q.1 q.2.2.1 = γ q.2.1 q.2.2.2 ∧ ¬ SameParam q.1 q.2.2.1 q.2.1 q.2.2.2} with hS
  have hfin : S.Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun j : Fin n =>
      (h.finite_meetings i j 0 1).image fun p => (i, j, p)) ?_
    rintro ⟨i, j, p⟩ hp
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, p, hp, rfl⟩⟩
  set d : Finset ℝ := insert 1 (hfin.toFinset.image fun q =>
    |g q.1 q.2.2.1 - g q.2.1 q.2.2.2|) with hd
  have hpos : ∀ x ∈ d, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      have hq' := hfin.mem_toFinset.1 hq
      exact abs_pos.2 (sub_ne_zero.2 (hg.ne _ _ _ _ hq'.2.1 hq'.2.2))
  have hne : d.Nonempty := Finset.insert_nonempty _ _
  have hmin : 0 < d.min' hne := hpos _ (d.min'_mem hne)
  refine ⟨d.min' hne / 3, by linarith, fun i t j t' heq hneq => ?_⟩
  obtain ⟨h1, h2⟩ := h.fract_meeting heq hneq
  have hmem : (i, j, Int.fract t, Int.fract t') ∈ S :=
    ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg t',
      (Int.fract_lt_one t').le⟩, h1, h2⟩
  have hgt : g i (Int.fract t) = g i t := by
    rw [← Int.self_sub_floor]; simpa using (hg.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  have hgt' : g j (Int.fract t') = g j t' := by
    rw [← Int.self_sub_floor]; simpa using (hg.periodic j).sub_int_mul_eq (x := t') ⌊t'⌋
  have hle := d.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hmem)))
  simp only [hgt, hgt'] at hle
  linarith

/-- The velocity of a curve of a diagram is a nonzero differential. -/
theorem IsDiagram.mfderiv_ne_zero (h : IsDiagram J γ) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) J (γ i) t ≠ 0 := by
  intro h0
  refine h.velocity_ne_zero i t ?_
  rw [pathVelocity, h0]
  exact zero_apply _

/-- **Vertical bands over a diagram form a band family.** -/
theorem isBandFamily_liftBands (h : IsDiagram J γ) {g : Fin n → ℝ → ℝ}
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgp : ∀ i, Function.Periodic (g i) 1) {r : ℝ}
    (hr : IsGap γ g r) : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (liftBands γ g r) := by
  refine Skein.isBandFamily_verticalBand (fun _ => hr.1) h.contMDiff hgs h.periodic hgp
    h.mfderiv_ne_zero (fun i j t t' heq => ?_) h.isInteriorPoint
  by_cases hs : SameParam i t j t'
  · exact Or.inl hs
  · exact Or.inr (hr.2 i t j t' heq hs)

omit [TopologicalSpace F] in
/-- The interpolation of two systems of heights with the same order keeps the gaps. -/
theorem isGap_lerp {g g' : Fin n → ℝ → ℝ} {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r')
    (hord : SameOrder γ g g') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGap γ (fun i t => (1 - u) * g i t + u * g' i t) ((1 - u) * r + u * r') := by
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hpos : 0 < (1 - u) * r + u * r' := by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hr.1
    · have := mul_pos h0 hr'.1
      have := mul_nonneg hu1 hr.1.le
      linarith
  refine ⟨hpos, fun i t j t' heq hne => ?_⟩
  have key : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → g i t < g j t' →
      2 * ((1 - u) * r + u * r') <
        ((1 - u) * g j t' + u * g' j t') - ((1 - u) * g i t + u * g' i t) := by
    intro i t j t' heq hne hlt
    have h1 := hr.2 i t j t' heq hne
    have h2 := hr'.2 i t j t' heq hne
    rw [abs_of_neg (sub_neg.2 hlt)] at h1
    rw [abs_of_neg (sub_neg.2 (hord i t j t' heq hne hlt))] at h2
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg hu1 (sub_pos.2 h1).le]
  rcases lt_or_gt_of_ne (show g i t ≠ g j t' from fun he => by
    have := hr.2 i t j t' heq hne
    rw [he, sub_self, abs_zero] at this
    linarith [hr.1]) with hlt | hlt
  · have h3 := key i t j t' heq hne hlt
    rw [abs_sub_comm, lt_abs]
    left; linarith
  · have h3 := key j t' i t heq.symm (fun hs => hne hs.symm) hlt
    rw [lt_abs]
    left; linarith

/-- **Heights with the same order give a smooth family of band families** joining the two systems
of vertical bands. -/
theorem exists_liftFamily (h : IsDiagram J γ) {g g' : Fin n → ℝ → ℝ}
    (hg : IsHeights γ g) (hg' : IsHeights γ g') {r r' : ℝ} (hr : IsGap γ g r)
    (hr' : IsGap γ g' r') (hord : SameOrder γ g g') :
    ∃ B : ℝ → Fin n → ℝ × ℝ → F × ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (B u)) ∧
      B 0 = liftBands γ g r ∧ B 1 = liftBands γ g' r' := by
  refine ⟨fun u => liftBands γ (fun i t => (1 - u) * g i t + u * g' i t)
    ((1 - u) * r + u * r'), fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · exact Skein.contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ i q.2)
      ((h.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (h := fun q : ℝ × ℝ => (1 - q.1) * g i q.2 + q.1 * g' i q.2)
      (((contDiff_const.sub contDiff_fst).mul ((hg.contDiff i).comp contDiff_snd)).add
        (contDiff_fst.mul ((hg'.contDiff i).comp contDiff_snd)))
      (r := fun u => (1 - u) * r + u * r') (by fun_prop)
  · refine isBandFamily_liftBands h (fun i => (contDiff_const.mul (hg.contDiff i)).add
      (contDiff_const.mul (hg'.contDiff i))) (fun i t => ?_) (isGap_lerp hr hr' hord hu)
    show (1 - u) * g i (t + 1) + u * g' i (t + 1) = (1 - u) * g i t + u * g' i t
    rw [hg.periodic i t, hg'.periodic i t]
  · funext i p; simp
  · funext i p; simp

/-- **Framed links over a diagram with the same order are isotopic.** -/
theorem bandIsotopic_of_sameOrder (h : IsDiagram J γ) {g g' : Fin n → ℝ → ℝ}
    (hg : IsHeights γ g) (hg' : IsHeights γ g') {r r' : ℝ} (hr : IsGap γ g r)
    (hr' : IsGap γ g' r') (hord : SameOrder γ g g')
    {L L' : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Skein.bandSet (liftBands γ g r))
    (hL' : (L' : Set (F × ℝ)) = Skein.bandSet (liftBands γ g' r')) : L.BandIsotopic L' := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily h hg hg' hr hr' hord
  exact ⟨n, B, h1, h2, by rw [hL, h3], by rw [hL', h4]⟩

end Goldman
