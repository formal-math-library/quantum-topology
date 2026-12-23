/-
The tube between the two parts of a composite of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite

/-!
# The tube in a composite

In a composite of two cobordisms the end of the first one, the neck and the end of the second one
make up a tube, the product of an interval of times with a bifold of dimension three.

## Main definitions

* `FurtherProofs.FoamMaps.TubePart`: the parts of the tube, and their times.
* `FurtherProofs.FoamMaps.Composite.tube`, `FurtherProofs.FoamMaps.Composite.time`: their charts
  and times in the composite.

## Main results

* `FurtherProofs.FoamMaps.Composite.time_eq_time`: where two parts meet.
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs.Orbifold.Official (IsPiece)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- The parts of the tube: the neck, the end of the first cobordism and that of the second. -/
inductive TubePart
  | neck
  | early
  | late

namespace TubePart

/-- The times of a part of the tube. -/
def times : TubePart → Set ℝ
  | neck => Ioo (-1) 1
  | early => Ioi 1
  | late => Iio 0

/-- The times at which a part of the tube is in the neck. -/
def inner : TubePart → Set ℝ
  | neck => Ioo (-1) 1
  | early => Ioi 2
  | late => Iio (-1)

/-- The time of the neck as a function of the time of a part. -/
def neckTime : TubePart → ℝ → ℝ
  | neck, t => t
  | early, t => -(t - 1)⁻¹
  | late, t => -t⁻¹

variable (p : TubePart)

theorem isOpen_times : IsOpen p.times := by
  cases p
  exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio]

theorem convex_times : Convex ℝ p.times := by
  cases p
  exacts [convex_Ioo _ _, convex_Ioi _, convex_Iio _]

theorem isOpen_inner : IsOpen p.inner := by
  cases p
  exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio]

theorem convex_inner : Convex ℝ p.inner := by
  cases p
  exacts [convex_Ioo _ _, convex_Ioi _, convex_Iio _]

theorem nonempty_inner : p.inner.Nonempty := by
  cases p
  exacts [⟨0, by norm_num, by norm_num⟩, nonempty_Ioi, nonempty_Iio]

theorem inner_subset : p.inner ⊆ p.times := by
  cases p
  exacts [Subset.rfl, Ioi_subset_Ioi one_le_two, Iio_subset_Iio (by norm_num)]

theorem mapsTo_neckTime : MapsTo p.neckTime p.inner (Ioo (-1) 1) := by
  cases p
  · exact fun t ht => ht
  · intro t (ht : 2 < t)
    have h1 : (t - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h2 : 0 < (t - 1)⁻¹ := inv_pos.2 (by linarith)
    exact ⟨neg_lt_neg h1, by show -(t - 1)⁻¹ < 1; linarith⟩
  · intro t (ht : t < -1)
    have h1 : (-t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h2 : 0 < (-t)⁻¹ := inv_pos.2 (by linarith)
    rw [← neg_inv] at h1 h2
    exact ⟨by show -1 < -t⁻¹; linarith, h1⟩

theorem contDiffOn_neckTime : ContDiffOn ℝ ∞ p.neckTime p.inner := by
  cases p
  · exact contDiffOn_id
  · refine ((contDiff_id.sub contDiff_const).contDiffOn.inv fun t (ht : 2 < t) => ?_).neg
    show t - 1 ≠ 0
    linarith
  · exact (contDiffOn_id.inv fun t (ht : t < -1) => show t ≠ 0 by linarith).neg

end TubePart

/-- The map `r` chooses one of the charts with the same group, domain and values. -/
structure IsChartChoice {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} (A : BifoldAtlas n I M S) (r : A.Index → A.Index) : Prop where
  axes_eq (i : A.Index) : A.axes (r i) = A.axes i
  domain_eq (i : A.Index) : A.domain (r i) = A.domain i
  chart_eq (i : A.Index) {x : Coord n} : x ∈ A.domain i → A.chart (r i) x = A.chart i x
  eq_of_eq {i j : A.Index} : A.axes i = A.axes j → A.domain i = A.domain j →
    (∀ x ∈ A.domain i, A.chart i x = A.chart j x) → r i = r j

theorem exists_isChartChoice {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} (A : BifoldAtlas n I M S) : ∃ r, IsChartChoice A r := by
  let s : Setoid A.Index :=
    { r i j := A.axes i = A.axes j ∧ A.domain i = A.domain j ∧
        ∀ x ∈ A.domain i, A.chart i x = A.chart j x
      iseqv := ⟨fun i => ⟨rfl, rfl, fun _ _ => rfl⟩, fun h => ⟨h.1.symm, h.2.1.symm, fun x hx =>
        (h.2.2 x (h.2.1 ▸ hx)).symm⟩, fun h h' => ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun x hx =>
          (h.2.2 x hx).trans (h'.2.2 x (h.2.1 ▸ hx))⟩⟩ }
  have h1 (i : A.Index) := Quotient.mk_out (s := s) i
  exact ⟨fun i => (Quotient.mk s i).out, fun i => (h1 i).1, fun i => (h1 i).2.1, fun i x hx =>
    (h1 i).2.2 x ((h1 i).2.1 ▸ hx), fun h h' h'' =>
      congrArg Quotient.out (Quotient.sound (s := s) ⟨h, h', h''⟩)⟩

theorem IsChartChoice.isRegularPoint_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}
    {r : A.Index → A.Index} (hr : IsChartChoice A r) {i : A.Index} {x : Coord n} :
    A.IsRegularPoint (r i) x ↔ A.IsRegularPoint i x := by
  rw [BifoldAtlas.IsRegularPoint, BifoldAtlas.IsRegularPoint, hr.domain_eq, hr.axes_eq]

theorem IsChartChoice.apply_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {r : A.Index → A.Index}
    (hr : IsChartChoice A r) (i : A.Index) : r (r i) = r i :=
  hr.eq_of_eq (hr.axes_eq i) (hr.domain_eq i) fun _ hx => hr.chart_eq i ((hr.domain_eq i).le hx)

namespace Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

/-- The times of the composite on a part of the tube. -/
def time : TubePart → ℝ → ℝ
  | .neck => h.middle
  | .early => h.early
  | .late => h.late

/-- The charts of a part of the tube. -/
def tube : TubePart → A'.Index → Z.atlas.Index
  | .neck, i => h.index (.inr (.inr i))
  | .early, i => h.index (.inl (X.right.index i))
  | .late, i => h.index (.inr (.inl (Y.left.index i)))

variable {p q : TubePart} {i j : A'.Index}

theorem axes_tube : Z.atlas.axes (h.tube p i) = (A'.axes i).map (Fin.succEmb 3) := by
  cases p
  · exact h.isPiece_middle.axes_eq i
  · exact (h.isPart_early.axes_eq _).trans (X.right.axes_index i)
  · exact (h.isPart_late.axes_eq _).trans (Y.left.axes_index i)

theorem domain_tube :
    Z.atlas.domain (h.tube p i) = {z | z 0 ∈ p.times ∧ spacePart z ∈ A'.domain i} := by
  cases p
  · exact h.isPiece_middle.domain_eq i
  · exact (h.isPart_early.domain_eq _).trans (X.right.domain_index i)
  · exact (h.isPart_late.domain_eq _).trans (Y.left.domain_index i)

variable {t t' : ℝ} {x : Coord 3}

theorem chart_tube (ht : t ∈ p.times) (hx : x ∈ A'.domain i) :
    Z.atlas.chart (h.tube p i) (timeCons t x) = (h.time p t, A'.chart i x) := by
  cases p
  · exact h.isPiece_middle.chart_timeCons i ht hx
  · refine (h.isPart_early.chart_eq _ ?_).trans
      (congrArg (Prod.map h.early id) (X.right.chart_index i t ht x hx))
    rw [X.right.domain_index]
    exact ⟨ht, hx⟩
  · refine (h.isPart_late.chart_eq _ ?_).trans
      (congrArg (Prod.map h.late id) (Y.left.chart_index i t ht x hx))
    rw [Y.left.domain_index]
    exact ⟨ht, hx⟩

theorem time_eq_middle (ht : t ∈ p.inner) : h.time p t = h.middle (p.neckTime t) := by
  cases p
  exacts [rfl, h.early_eq ht, h.late_eq ht]

/-- The first half of the neck is in the first cobordism. -/
theorem middle_eq_early {s : ℝ} (hs : s ∈ Ioo (-1) 0) :
    2 < 1 - s⁻¹ ∧ h.middle s = h.early (1 - s⁻¹) := by
  have h1 : 1 < (-s)⁻¹ := (one_lt_inv₀ (neg_pos.2 hs.2)).2 (by linarith [hs.1])
  rw [← neg_inv] at h1
  have h2 : 2 < 1 - s⁻¹ := by linarith
  exact ⟨h2, by rw [h.early_eq h2, sub_sub_cancel_left, inv_neg, inv_inv, neg_neg]⟩

/-- The second half of the neck is in the second cobordism. -/
theorem middle_eq_late {s : ℝ} (hs : s ∈ Ioo 0 1) : -s⁻¹ < -1 ∧ h.middle s = h.late (-s⁻¹) := by
  have h1 : -s⁻¹ < -1 := neg_lt_neg ((one_lt_inv₀ hs.1).2 hs.2)
  exact ⟨h1, by rw [h.late_eq h1, inv_neg, inv_inv, neg_neg]⟩

theorem early_lt (t : ℝ) : h.early t < h.middle 0 := h.range_early.le ⟨t, rfl⟩

theorem lt_late (t : ℝ) : h.middle 0 < h.late t := h.range_late.le ⟨t, rfl⟩

/-- The points of the neck in the first cobordism. -/
theorem neckTime_early (m : M) {s : ℝ} (hs : s ∈ Ioo (-1) 1) (e : h.middle s = h.early t) :
    2 < t ∧ s = -(t - 1)⁻¹ := by
  have h1 := h.early_lt t
  rcases lt_trichotomy s 0 with h2 | rfl | h2
  · obtain ⟨h3, h4⟩ := h.middle_eq_early ⟨hs.1, h2⟩
    have h5 : 1 - s⁻¹ = t := congrArg Prod.fst (h.isPart_early.injective (a₁ := (1 - s⁻¹, m))
      (a₂ := (t, m)) (Prod.ext (h4.symm.trans e) rfl))
    exact ⟨h5 ▸ h3, by rw [← h5, sub_sub_cancel_left, inv_neg, inv_inv, neg_neg]⟩
  · exact absurd e h1.ne'
  · exact absurd (e.symm.trans (h.middle_eq_late ⟨h2, hs.2⟩).2) (h1.trans (h.lt_late _)).ne

/-- The points of the neck in the second cobordism. -/
theorem neckTime_late (m : M) {s : ℝ} (hs : s ∈ Ioo (-1) 1) (e : h.middle s = h.late t) :
    t < -1 ∧ s = -t⁻¹ := by
  have h1 := h.lt_late t
  rcases lt_trichotomy s 0 with h2 | rfl | h2
  · exact absurd ((h.middle_eq_early ⟨hs.1, h2⟩).2.symm.trans e) ((h.early_lt _).trans h1).ne
  · exact absurd e h1.ne
  · obtain ⟨h3, h4⟩ := h.middle_eq_late ⟨h2, hs.2⟩
    have h5 : -s⁻¹ = t := congrArg Prod.fst (h.isPart_late.injective (a₁ := (-s⁻¹, m))
      (a₂ := (t, m)) (Prod.ext (h4.symm.trans e) rfl))
    exact ⟨h5 ▸ h3, by rw [← h5, inv_neg, inv_inv, neg_neg]⟩

/-- **Two parts of the tube** only meet in the neck. -/
theorem time_eq_time (m : M) (ht : t ∈ p.times) (ht' : t' ∈ q.times)
    (e : h.time p t = h.time q t') :
    p = q ∧ t = t' ∨ t ∈ p.inner ∧ t' ∈ q.inner ∧ p.neckTime t = q.neckTime t' := by
  have h1 {u : ℝ → ℝ} (hj : Injective (Prod.map u (id : M → M)))
      {t t' : ℝ} (e : u t = u t') : t = t' :=
    congrArg Prod.fst (hj (a₁ := (t, m)) (a₂ := (t', m)) (Prod.ext e rfl))
  cases p <;> cases q
  · exact .inl ⟨rfl, congrArg Prod.fst (h.isPiece_middle.injOn (x₁ := (t, m)) ⟨ht, trivial⟩
      (x₂ := (t', m)) ⟨ht', trivial⟩ (Prod.ext e rfl))⟩
  · exact .inr ⟨ht, h.neckTime_early m ht e⟩
  · exact .inr ⟨ht, h.neckTime_late m ht e⟩
  · exact .inr ⟨(h.neckTime_early m ht' e.symm).1, ht', (h.neckTime_early m ht' e.symm).2.symm⟩
  · exact .inl ⟨rfl, h1 h.isPart_early.injective e⟩
  · exact absurd e ((h.early_lt t).trans (h.lt_late t')).ne
  · exact .inr ⟨(h.neckTime_late m ht' e.symm).1, ht', (h.neckTime_late m ht' e.symm).2.symm⟩
  · exact absurd e ((h.early_lt t').trans (h.lt_late t)).ne'
  · exact .inl ⟨rfl, h1 h.isPart_late.injective e⟩

/-- A chart of the tube determines its part and the chart of the slice. -/
theorem eq_of_tube_eq {r : A'.Index → A'.Index} (hr : IsChartChoice A' r)
    (e : h.tube p i = h.tube q j) : p = q ∧ r i = r j := by
  obtain rfl : p = q := by
    cases p <;> cases q
    any_goals rfl
    all_goals exact absurd (h.index.injective e) (by simp)
  obtain ⟨t, ht⟩ := p.nonempty_inner
  have ht := p.inner_subset ht
  have h1 (x : Coord 3) : x ∈ A'.domain i ↔ x ∈ A'.domain j := by
    have h1 : timeCons t x ∈ Z.atlas.domain (h.tube p i) ↔
      timeCons t x ∈ Z.atlas.domain (h.tube p j) := by rw [e]
    rw [h.domain_tube, h.domain_tube] at h1
    exact ⟨fun hx => (h1.1 ⟨ht, hx⟩).2, fun hx => (h1.2 ⟨ht, hx⟩).2⟩
  refine ⟨rfl, hr.eq_of_eq (Finset.map_injective (Fin.succEmb 3) ?_) (Set.ext h1) fun x hx => ?_⟩
  · rw [← h.axes_tube (p := p), e, h.axes_tube]
  · exact congrArg Prod.snd ((h.chart_tube ht hx).symm.trans
      ((congrArg (Z.atlas.chart · _) e).trans (h.chart_tube ht ((h1 x).1 hx))))

end Composite

end FurtherProofs.FoamMaps
