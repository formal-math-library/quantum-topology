/-
Charts of discs, annuli and pairs of pants in normal form.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GlueChart
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Row
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Normal forms of charts

A piece with at most three boundary circles has charts in which a given cut lies where one wants it:
over the outer circle of a disc or an annulus about the origin, or over a hole of an annulus or a
pair of pants.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_outerChart`: a disc or an annulus with a cut outside.
* `FurtherTheorems.MaximalMarkings.exists_holeChart`: a piece with a hole over a cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C D : Set (Set S)} {V P₀ c U : Set S} {φ : ℂ → S} {r R R' : ℝ} {a a' : Finset ℂ}

/-- A homeomorphism between two discs with holes which respects the circles and their lowest points
turns charts into charts. -/
theorem isPieceChart_changeModel {ρ : ℂ → ℂ} (h : IsPieceChart X D V R' a' φ)
    (hc : ContinuousOn ρ (holedDisc R a)) (hm : MapsTo ρ (holedDisc R a) (holedDisc R' a'))
    (hb : BijOn ρ (openHoledDisc R a) (openHoledDisc R' a'))
    (ho : ∀ z ∈ openHoledDisc R a, IsOrientationPreservingAt ρ z)
    (hC : ∀ K ∈ circles R a, InjOn ρ K ∧ ρ '' K ∈ circles R' a')
    (hv : MapsTo ρ (vertices R a) (vertices R' a')) :
    IsPieceChart X D V R a (φ ∘ ρ) ∧ (φ ∘ ρ) '' openHoledDisc R a = φ '' openHoledDisc R' a' := by
  obtain ⟨hφc, hφi, hφU, hφo, hφC, hφv⟩ := h
  have he : (φ ∘ ρ) '' openHoledDisc R a = φ '' openHoledDisc R' a' := by
    rw [image_comp, hb.image_eq]
  refine ⟨⟨hφc.comp hc hm, hφi.comp hb.injOn hb.mapsTo, he.symm ▸ hφU,
    fun z hz => (hφo _ (hb.mapsTo hz)).comp_right (ho z hz), fun K hK => ?_, hφv.comp hv⟩, he⟩
  rw [image_comp]
  exact ⟨(hφC _ (hC K hK).2).1.comp (hC K hK).1 (mapsTo_image ρ K), (hφC _ (hC K hK).2).2⟩

/-- **A disc or an annulus may be centred**, with any outer radius. -/
theorem exists_centredChart (h : IsPieceChart X D V R a φ) {x : ℝ} (hx : |x| + 1 / 2 < R)
    (ha : a ⊆ {(x : ℂ)}) (hr : 1 / 2 < r) :
    ∃ φ' : ℂ → S, IsPieceChart X D V r (a.image fun w => w - x) φ' ∧
      φ' '' openHoledDisc r (a.image fun w => w - x) = φ '' openHoledDisc R a ∧
      φ' '' sphere 0 r = φ '' sphere 0 R ∧ φ' '' sphere 0 (1 / 2) = φ '' sphere x (1 / 2) := by
  have hr0 : 0 < r := by linarith
  have hR : 0 < R := by linarith [abs_nonneg x]
  have hrow : IsRow 0 r ![0] fun _ => 1 / 2 :=
    ⟨hr0, fun _ => by norm_num, by simp; linarith, by simp; linarith, by simp⟩
  have hrow' : IsRow 0 R ![x] fun _ => 1 / 2 :=
    ⟨hR, fun _ => by norm_num, by simp; linarith [neg_abs_le x], by simp; linarith [le_abs_self x],
      by simp⟩
  obtain ⟨T, hT, hout, hin⟩ := exists_axial_map hrow hrow'
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hout
  replace hin : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → T z = x + z := fun z hz => by
    simpa using hin 0 z (by simpa using hz)
  have hl : 0 < R / r := by positivity
  have h₁ : ∀ z, (R ≤ ‖T z‖ ↔ r ≤ ‖z‖) ∧ (R < ‖T z‖ ↔ r < ‖z‖) := fun z => by
    have h₁ := norm_sub_div_mem_iff (p := 0) (q := 0) hl (J := Ici r)
      (fun z hz => by simpa using hout z (by simpa using hz)) z
    have h₂ := norm_sub_div_mem_iff (p := 0) (q := 0) hl (J := Ioi r)
      (fun z hz => by simpa using hout z (le_of_lt (by simpa using hz))) z
    rw [sub_zero, sub_zero, mem_Ici, le_div_iff₀ hl, mul_div_cancel₀ _ hr0.ne'] at h₁
    rw [sub_zero, sub_zero, mem_Ioi, lt_div_iff₀ hl, mul_div_cancel₀ _ hr0.ne'] at h₂
    exact ⟨h₁, h₂⟩
  have h₂ : ∀ z, (‖T z - x‖ ≤ 1 / 2 ↔ ‖z‖ ≤ 1 / 2) ∧
      (‖T z - x‖ < 1 / 2 ↔ ‖z‖ < 1 / 2) := fun z => by
    have h₁ := norm_sub_div_mem_iff (p := 0) (q := x) one_pos (J := Iic (1 / 2))
      (fun z hz => by simpa using hin z (by simpa using hz)) z
    have h₂ := norm_sub_div_mem_iff (p := 0) (q := x) one_pos (J := Iio (1 / 2))
      (fun z hz => by simpa using hin z (le_of_lt (by simpa using hz))) z
    rw [div_one, sub_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have ha' : ∀ p : ℂ → Prop, (∀ w ∈ a.image fun w => w - (x : ℂ), p w) ↔ ∀ w ∈ a, p 0 := fun p => by
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun w hw => by rw [Finset.mem_singleton.1 (ha hw), sub_self]
  have hmem : ∀ z, (T z ∈ holedDisc R a ↔ z ∈ holedDisc r (a.image fun w => w - (x : ℂ))) ∧
      (T z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc r (a.image fun w => w - (x : ℂ))) := fun z => by
    rw [mem_holedDisc_iff, mem_holedDisc_iff, mem_openHoledDisc_iff, mem_openHoledDisc_iff, ha',
      ha', sub_zero]
    constructor
    · refine and_congr (by rw [← not_lt, ← not_lt, (h₁ z).2]) (forall₂_congr fun w hw => ?_)
      rw [Finset.mem_singleton.1 (ha hw), ← not_lt, ← not_lt, (h₂ z).2]
    · refine and_congr (by rw [← not_le, ← not_le, (h₁ z).1]) (forall₂_congr fun w hw => ?_)
      rw [Finset.mem_singleton.1 (ha hw), ← not_le, ← not_le, (h₂ z).1]
  have himg : ∀ {A B : Set ℂ}, (∀ z, T z ∈ B ↔ z ∈ A) → BijOn T A B := fun {A B} h => by
    have e : T '' A = B := by
      ext w
      obtain ⟨z, rfl⟩ := T.surjective w
      rw [T.injective.mem_set_image, h]
    exact e ▸ T.injective.injOn.bijOn_image
  have hS₁ : T '' sphere 0 r = sphere 0 R := (himg fun z => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, eq_comm, eq_iff_le_not_lt, (h₁ z).1,
      (h₁ z).2, ← eq_iff_le_not_lt, eq_comm]).image_eq
  have hS₂ : T '' sphere 0 (1 / 2) = sphere (x : ℂ) (1 / 2) := (himg fun z => by
    rw [mem_sphere_iff_norm, mem_sphere_zero_iff_norm, eq_iff_le_not_lt, (h₂ z).1, (h₂ z).2,
      ← eq_iff_le_not_lt]).image_eq
  have hK : ∀ K ∈ circles r (a.image fun w => w - (x : ℂ)), InjOn T K ∧ T '' K ∈ circles R a := by
    refine fun K hK => ⟨T.injective.injOn, ?_⟩
    rcases hK with rfl | ⟨w, hw, rfl⟩
    · exact hS₁ ▸ mem_insert _ _
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain rfl := Finset.mem_singleton.1 (ha hv)
      show T '' sphere (x - x) (1 / 2) ∈ _
      rw [sub_self, hS₂]
      exact mem_insert_of_mem _ (mem_image_of_mem _ hv)
  have hv : MapsTo T (vertices r (a.image fun w => w - (x : ℂ))) (vertices R a) := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · refine Or.inl ?_
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      rw [hout _ (by simp [abs_of_pos hr0])]
      push_cast
      field_simp
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain rfl := Finset.mem_singleton.1 (ha hv)
      refine Or.inr ⟨x, hv, ?_⟩
      show _ = T (x - x - Complex.I / 2)
      rw [sub_self, hin _ (by simp)]
      ring
  obtain ⟨h₃, h₄⟩ := isPieceChart_changeModel h T.continuous.continuousOn
    (himg fun z => (hmem z).1).mapsTo (himg fun z => (hmem z).2) (fun z _ => hT.orientation z) hK hv
  exact ⟨_, h₃, h₄, by rw [image_comp, hS₁], by rw [image_comp, hS₂]⟩

/-- **An annulus may be turned inside out**, by the map `w ↦ -(r / 2) / w`. -/
theorem isPieceChart_flip (h : IsPieceChart X D V r {0} φ) (hr : 1 / 2 < r) {ρ : ℂ → ℂ}
    (hρ : ∀ w, ρ w = -(r / 2) * w⁻¹) : IsPieceChart X D V r {0} (φ ∘ ρ) ∧
      φ ∘ ρ '' openHoledDisc r {0} = φ '' openHoledDisc r {0} ∧
      φ ∘ ρ '' sphere 0 r = φ '' sphere 0 (1 / 2) ∧
      φ ∘ ρ '' sphere 0 (1 / 2) = φ '' sphere 0 r := by
  obtain rfl : ρ = fun w : ℂ => -(r / 2) * w⁻¹ := funext hρ
  have hr0 : 0 < r := by linarith
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  let ρ : ℂ → ℂ := fun w => -(r / 2) * w⁻¹
  have hn : ∀ w, ‖ρ w‖ = r / 2 / ‖w‖ := fun w => by
    simp [ρ, abs_of_pos hr0, div_eq_mul_inv]
  have hinv : ∀ w, w ≠ 0 → ρ (ρ w) = w := fun w hw => by
    simp only [ρ]
    field_simp
  have hmem : ∀ z : ℂ, (z ∈ holedDisc r {0} ↔ ‖z‖ ≤ r ∧ 1 / 2 ≤ ‖z‖) ∧
      (z ∈ openHoledDisc r {0} ↔ ‖z‖ < r ∧ 1 / 2 < ‖z‖) := fun z => by
    simp [mem_holedDisc_iff, mem_openHoledDisc_iff]
  have hne : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith)
  have hle : ∀ z : ℂ, z ≠ 0 → (‖ρ z‖ ≤ r ↔ 1 / 2 ≤ ‖z‖) ∧ (‖ρ z‖ < r ↔ 1 / 2 < ‖z‖) ∧
      (1 / 2 ≤ ‖ρ z‖ ↔ ‖z‖ ≤ r) ∧ (1 / 2 < ‖ρ z‖ ↔ ‖z‖ < r) := fun z hz => by
    have h0 := norm_pos_iff.2 hz
    rw [hn, div_le_iff₀ h0, div_lt_iff₀ h0, le_div_iff₀ h0, lt_div_iff₀ h0]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
      ⟨fun h => ?_, fun h => ?_⟩⟩ <;> nlinarith
  have hm : MapsTo ρ (holedDisc r {0}) (holedDisc r {0}) := fun z hz => by
    rw [(hmem _).1] at hz ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hle z (hne z hz.2)
    exact ⟨h1.2 hz.2, h3.2 hz.1⟩
  have hmo : MapsTo ρ (openHoledDisc r {0}) (openHoledDisc r {0}) := fun z hz => by
    rw [(hmem _).2] at hz ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hle z (hne z hz.2.le)
    exact ⟨h2.2 hz.2, h4.2 hz.1⟩
  have hi : InjOn ρ {0}ᶜ := fun z hz w hw e => by rw [← hinv z hz, e, hinv w hw]
  have hb : BijOn ρ (openHoledDisc r {0}) (openHoledDisc r {0}) := by
    have h : LeftInvOn ρ ρ (openHoledDisc r {0}) := fun z hz =>
      hinv z (hne z ((hmem z).2.1 hz).2.le)
    exact InvOn.bijOn ⟨h, h⟩ hmo hmo
  have hS : ∀ s : ℝ, 0 < s → ρ '' sphere 0 s = sphere 0 (r / 2 / s) := fun s hs => by
    have hm : ∀ s : ℝ, MapsTo ρ (sphere 0 s) (sphere 0 (r / 2 / s)) := fun s z hz => by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [hn, hz]
    refine Subset.antisymm (hm s).image_subset fun z hz => ⟨ρ z, ?_, hinv z ?_⟩
    · have := hm _ hz
      rwa [div_div_cancel₀ (by positivity)] at this
    · rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.1 (hz ▸ by positivity)
  have hS₁ : ρ '' sphere 0 r = sphere 0 (1 / 2) := by
    rw [hS r hr0]
    congr 1
    field_simp
  have hS₂ : ρ '' sphere 0 (1 / 2) = sphere 0 r := by
    rw [hS _ (by norm_num)]
    congr 1
    field_simp
  have hK : ∀ K ∈ circles r {0}, InjOn ρ K ∧ ρ '' K ∈ circles r {0} := by
    have hi' : ∀ s : ℝ, 0 < s → InjOn ρ (sphere 0 s) := fun s hs => hi.mono fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact norm_pos_iff.1 (hz ▸ hs)
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨hi' r hr0, hS₁ ▸ mem_insert_of_mem _ (mem_image_of_mem _ (by simp))⟩
    · obtain rfl : w = 0 := by simpa using hw
      exact ⟨hi' _ (by norm_num), hS₂ ▸ mem_insert _ _⟩
  have hv : MapsTo ρ (vertices r {0}) (vertices r {0}) := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · refine Or.inr ⟨0, by simp, ?_⟩
      simp only [ρ, mul_inv, Complex.inv_I, inv_neg]
      field_simp
      ring
    · obtain rfl : w = 0 := by simpa using hw
      refine Or.inl ?_
      simp only [ρ, zero_sub, inv_neg, div_eq_mul_inv, mul_inv, inv_inv, Complex.inv_I]
      ring
  have hd : ∀ z : ℂ, z ≠ 0 → HasDerivAt ρ (-(r / 2) * -(z ^ 2)⁻¹) z := fun z hz =>
    (hasDerivAt_inv hz).const_mul (-(r / 2 : ℂ))
  have ho : ∀ z ∈ openHoledDisc r {0}, IsOrientationPreservingAt ρ z := fun z hz => by
    have hz' := hne z ((hmem z).2.1 hz).2.le
    refine Complex.isOrientationPreservingAt_of_hasDerivAt (hd z hz') (by simp [hz', hr0.ne']) ?_
    filter_upwards [isOpen_ne.mem_nhds hz'] with w hw using (hd w hw).continuousAt
  have hc : ContinuousOn ρ (holedDisc r {0}) := fun z hz =>
    (hd z (hne z ((hmem z).1.1 hz).2)).continuousAt.continuousWithinAt
  obtain ⟨h₃, h₄⟩ := isPieceChart_changeModel h hc hm hb ho hK hv
  exact ⟨h₃, h₄, by rw [image_comp, hS₁], by rw [image_comp, hS₂]⟩

/-- An annulus has a chart turned inside out. -/
theorem exists_flippedChart (h : IsPieceChart X D V r {0} φ) (hr : 1 / 2 < r) :
    ∃ φ' : ℂ → S, IsPieceChart X D V r {0} φ' ∧
      φ' '' openHoledDisc r {0} = φ '' openHoledDisc r {0} ∧
      φ' '' sphere 0 r = φ '' sphere 0 (1 / 2) ∧ φ' '' sphere 0 (1 / 2) = φ '' sphere 0 r :=
  ⟨_, isPieceChart_flip h hr fun _ => rfl⟩

/-- A cut which touches a piece lies under one of the circles of every chart of it. -/
theorem exists_circle_over (hC : IsCutSystem I C P₀) (h : IsPieceChart X C V R a φ) (hc : c ∈ C)
    (hcU : (c ∩ closure (φ '' openHoledDisc R a)).Nonempty) : ∃ K ∈ circles R a, φ '' K = c := by
  have := X.t2Space
  obtain ⟨x, hxc, hx⟩ := hcU
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono (openHoledDisc_subset R a))
    ((isCompact_holedDisc R a).image_of_continuousOn h.1).isClosed hx
  obtain ⟨K, hK, hzK⟩ := (mem_openHoledDisc_or_mem_circle hz).resolve_left fun hz =>
    (mem_region.1 (subset_region h.2.2.1 (mem_image_of_mem φ hz))).2 c hc hxc
  refine ⟨K, hK, by_contra fun hne => ?_⟩
  rcases (h.2.2.2.2.1 K hK).2 with hKC | ⟨y, -, hy⟩
  · exact disjoint_left.1 (hC.pairwise_disjoint hKC hc hne) (mem_image_of_mem φ hzK) hxc
  · exact disjoint_left.1 (hC.disjoint_boundary c hc) hxc
      (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzK))

/-- At most one hole about a real point. -/
theorem exists_real_subset (hR : 1 / 2 < R) (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (ha1 : a.card ≤ 1) : ∃ x : ℝ, |x| + 1 / 2 < R ∧ a ⊆ {(x : ℂ)} := by
  rcases a.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, by simpa using hR, Finset.empty_subset _⟩
  · have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [(ha z hz).1])
    refine ⟨z.re, ?_, fun w hw => ?_⟩
    · have := (ha z hz).2
      rwa [← hzx, Complex.norm_real, Real.norm_eq_abs] at this
    · rw [hzx, Finset.mem_singleton]
      exact Finset.card_le_one.1 ha1 w hw z hz

/-- **A disc or an annulus with a cut outside.** -/
theorem exists_outerChart (hC : IsCutSystem I C P₀) (h : IsPieceChart X C V R a φ) (hR : 1 / 2 < R)
    (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) (ha1 : a.card ≤ 1) (hc : c ∈ C)
    (hcU : (c ∩ closure (φ '' openHoledDisc R a)).Nonempty) (hr : 1 / 2 < r) :
    ∃ (a₁ : Finset ℂ) (φ₁ : ℂ → S), a₁ ⊆ {0} ∧ a₁.card = a.card ∧ IsPieceChart X C V r a₁ φ₁ ∧
      φ₁ '' openHoledDisc r a₁ = φ '' openHoledDisc R a ∧ φ₁ '' sphere 0 r = c := by
  obtain ⟨x, hx, hax⟩ := exists_real_subset hR ha ha1
  obtain ⟨φ₁, h₁, h₁U, hS, hS'⟩ := exists_centredChart h hx hax hr
  have hsub : (a.image fun w => w - (x : ℂ)) ⊆ {0} := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_singleton.1 (hax hv), sub_self]
    exact Finset.mem_singleton_self 0
  have hcard : (a.image fun w => w - (x : ℂ)).card = a.card :=
    Finset.card_image_of_injective _ fun v w e => by simpa using e
  obtain ⟨K, hK, hKc⟩ := exists_circle_over hC h₁ hc (h₁U ▸ hcU)
  rcases hK with rfl | ⟨w, hw, rfl⟩
  · exact ⟨_, φ₁, hsub, hcard, h₁, h₁U, hKc⟩
  · obtain rfl := Finset.mem_singleton.1 (hsub hw)
    have e : (a.image fun w => w - (x : ℂ)) = {0} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hw)
    rw [e] at h₁ h₁U hcard
    obtain ⟨φ₂, h₂, h₂U, h₂S, -⟩ := exists_flippedChart h₁ hr
    exact ⟨{0}, φ₂, Subset.rfl, hcard, h₂, h₂U.trans h₁U, h₂S.trans hKc⟩

/-- **A piece with its last hole over a cut.** -/
theorem exists_holeChart (hC : IsCutSystem I C P₀) (h : IsPieceChart X C V R a φ) (hR : 1 / 2 < R)
    (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (hne : a.Nonempty) (ha2 : a.card ≤ 2)
    (hc : c ∈ C) (hcU : (c ∩ closure (φ '' openHoledDisc R a)).Nonempty) :
    ∃ (R₂ : ℝ) (a₂ : Finset ℂ) (b : ℝ) (φ₂ : ℂ → S), (∀ z ∈ a₂, z.im = 0 ∧ ‖z‖ + 1 / 2 < R₂) ∧
      (a₂ : Set ℂ).Pairwise (fun z w => 1 < dist z w) ∧ a₂.card = a.card ∧ (b : ℂ) ∈ a₂ ∧
      (∀ z ∈ a₂, z = b ∨ z.re < b) ∧
      IsPieceChart X C V R₂ a₂ φ₂ ∧ φ₂ '' openHoledDisc R₂ a₂ = φ '' openHoledDisc R a ∧
      φ₂ '' sphere b (1 / 2) = c := by
  rcases (Nat.one_le_iff_ne_zero.2 (Finset.card_ne_zero.2 hne)).eq_or_lt with h1 | h1
  · obtain ⟨a₁, φ₁, hs, hcard, h₁, h₁U, h₁S⟩ :=
      exists_outerChart hC h hR ha h1.ge hc hcU (r := 1) (by norm_num)
    obtain rfl : a₁ = {0} := Finset.eq_of_subset_of_card_le hs (by simp [hcard, ← h1])
    obtain ⟨φ₂, h₂, h₂U, -, h₂S⟩ := exists_flippedChart h₁ (by norm_num)
    refine ⟨1, {0}, 0, φ₂, by simp; norm_num, by simp, hcard, by simp, by simp, h₂, h₂U.trans h₁U,
      ?_⟩
    rw [Complex.ofReal_zero, h₂S, h₁S]
  · obtain ⟨T, hT, -⟩ := FurtherNotions.LegoGraph.exists_isModelMap_row ha hd (by omega)
    obtain ⟨h₁, h₁U⟩ := hT.isPieceChart h
    obtain ⟨K, hK, hKc⟩ := exists_circle_over hC h₁ hc (h₁U ▸ hcU)
    obtain ⟨ρ, hρc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, -⟩ := GenusZero.exists_pantsRotation
    have hp := FurtherNotions.LegoGraph.pantsHoles_spec
    have hp' : (pantsHoles : Set ℂ).Pairwise fun z w => 1 < dist z w := by
      simp [pantsHoles, Set.pairwise_insert, dist_eq_norm]
      norm_num
    have hρK : ∀ K ∈ circles 2 pantsHoles, InjOn ρ K ∧ ρ '' K ∈ circles 2 pantsHoles := by
      refine fun K hK => ⟨hb.injOn.mono fun z hz =>
        (circle_spec two_pos (fun w hw => (hp w hw).2) hp' hK hz).1, ?_⟩
      rw [GenusZero.mem_pantsCircles] at hK ⊢
      rcases hK with rfl | rfl | rfl
      exacts [Or.inr (Or.inr h0), Or.inl h2, Or.inr (Or.inl h1)]
    have hv : MapsTo ρ (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
      rw [PantsModel.vertices_eq]
      rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
    have hrot : ∀ {ψ : ℂ → S}, IsPieceChart X C V 2 pantsHoles ψ → _ := fun h =>
      isPieceChart_changeModel h hρc hb.mapsTo hbo ho hρK hv
    obtain ⟨ψ, hψ, hψU, hψc⟩ : ∃ ψ : ℂ → S, IsPieceChart X C V 2 pantsHoles ψ ∧
        ψ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc R a ∧ ψ '' sphere 1 (1 / 2) = c := by
      rcases GenusZero.mem_pantsCircles.1 hK with rfl | rfl | rfl
      · obtain ⟨h₂, h₂U⟩ := hrot h₁
        obtain ⟨h₃, h₃U⟩ := hrot h₂
        exact ⟨_, h₃, h₃U.trans (h₂U.trans h₁U), by rw [image_comp, h1, image_comp, h2, hKc]⟩
      · obtain ⟨h₂, h₂U⟩ := hrot h₁
        exact ⟨_, h₂, h₂U.trans h₁U, by rw [image_comp, h1, hKc]⟩
      · exact ⟨_, h₁, h₁U, hKc⟩
    refine ⟨2, pantsHoles, 1, ψ, hp, hp', ?_, by simp [pantsHoles], ?_, hψ, hψU, by simpa using hψc⟩
    · rw [pantsHoles, Finset.card_pair (by norm_num)]
      omega
    · simp [pantsHoles]

end FurtherTheorems.MaximalMarkings
