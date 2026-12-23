/-
Charts of the pieces on the two sides of a cut, glued along the cut.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.AxialMap
import Canon.Lemmas.BordismPresentation.GenusZero.CircleExtension
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion

/-!
# Gluing charts along a cut

A disc or an annulus on one side of a cut, and any disc with holes on the other side, with the cut
over one of the holes, make up a disc with holes again.  The two charts give different
parametrisations of the cut.  They differ by a homeomorphism of the circle, which extends along the
rays.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_coneHomeo`: the change of parametrisation.
* `FurtherTheorems.MaximalMarkings.exists_glueChart`: the chart of the union.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings
open BordismPresentation.GenusZero (coneMap)

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- Two parametrisations of a curve by circles of the same radius differ by a homeomorphism of the
plane which keeps the distance to the centres and is linear on the rays. -/
theorem exists_coneHomeo {Y : Type*} [TopologicalSpace Y] [T2Space Y] {c c' : ℂ} {r : ℝ}
    (hr : 0 < r) {f f' : ℂ → Y} (hf : ContinuousOn f (sphere c r)) (hi : InjOn f (sphere c r))
    (hf' : ContinuousOn f' (sphere c' r)) (hi' : InjOn f' (sphere c' r))
    (h : f '' sphere c r = f' '' sphere c' r) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, ‖G z - c'‖ = ‖z - c‖) ∧ (∀ z ∈ sphere c r, f' (G z) = f z) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ z ∈ sphere c r, G (c + t * (z - c)) = c' + t * (G z - c') := by
  classical
  have key : ∀ {c c' : ℂ} {f f' : ℂ → Y}, ContinuousOn f (sphere c r) →
      ContinuousOn f' (sphere c' r) → InjOn f' (sphere c' r) →
      f '' sphere c r ⊆ f' '' sphere c' r →
      ContinuousOn (Function.invFunOn f' (sphere c' r) ∘ f) (sphere c r) ∧
        ∀ z ∈ sphere c r, Function.invFunOn f' (sphere c' r) (f z) ∈ sphere c' r ∧
          f' (Function.invFunOn f' (sphere c' r) (f z)) = f z := by
    intro c c' f f' hf hf' hi' h
    have hm : ∀ z ∈ sphere c r, f z ∈ f' '' sphere c' r := fun z hz => h (mem_image_of_mem f hz)
    exact ⟨(Jordan.continuousOn_invFunOn (isCompact_sphere c' r) hf' hi').comp hf hm, fun z hz =>
      ⟨Function.invFunOn_mem (hm z hz), Function.invFunOn_eq (hm z hz)⟩⟩
  obtain ⟨hc, hg⟩ := key hf hf' hi' h.subset
  obtain ⟨hc', hg'⟩ := key hf' hf hi h.symm.subset
  set g := Function.invFunOn f' (sphere c' r) ∘ f with hgdef
  set g' := Function.invFunOn f (sphere c r) ∘ f' with hgdef'
  have hm : MapsTo g (sphere c r) (sphere c' r) := fun z hz => (hg z hz).1
  have hm' : MapsTo g' (sphere c' r) (sphere c r) := fun z hz => (hg' z hz).1
  have hinv : ∀ z ∈ sphere c r, g' (g z) = z := fun z hz =>
    hi (hm' (hm hz)) hz ((hg' _ (hm hz)).2.trans (hg z hz).2)
  have hinv' : ∀ z ∈ sphere c' r, g (g' z) = z := fun z hz =>
    hi' (hm (hm' hz)) hz ((hg _ (hm' hz)).2.trans (hg' z hz).2)
  let G : ℂ ≃ₜ ℂ :=
    { toFun := coneMap c c' r g
      invFun := coneMap c' c r g'
      left_inv := fun z => by
        rw [GenusZero.coneMap_coneMap hr hm, GenusZero.coneMap_of_translation hr fun w hw => by
          simp [hinv w hw]]
        simp
      right_inv := fun z => by
        rw [GenusZero.coneMap_coneMap hr hm', GenusZero.coneMap_of_translation hr fun w hw => by
          simp [hinv' w hw]]
        simp
      continuous_toFun := GenusZero.continuous_coneMap hr hc hm
      continuous_invFun := GenusZero.continuous_coneMap hr hc' hm' }
  have hG : ∀ z ∈ sphere c r, G z = g z := fun z hz =>
    GenusZero.coneMap_of_mem_sphere hr.ne' (mem_sphere_iff_norm.1 hz)
  refine ⟨G, GenusZero.norm_coneMap_sub hr hm, fun z hz => by rw [hG z hz]; exact (hg z hz).2,
    fun t ht z hz => ?_⟩
  rw [hG z hz]
  have hz' := mem_sphere_iff_norm.1 hz
  rcases ht.eq_or_lt with rfl | ht
  · show coneMap c c' r g _ = _
    simp [GenusZero.coneMap_centre]
  · have hn : ‖c + t * (z - c) - c‖ = t * r := by
      rw [add_sub_cancel_left, norm_mul, hz', Complex.norm_real, Real.norm_of_nonneg ht.le]
    show coneMap c c' r g _ = _
    rw [coneMap, hn, add_sub_cancel_left, mul_div_cancel_right₀ _ hr.ne', ← mul_assoc,
      ← Complex.ofReal_mul, show r / (t * r) * t = 1 by field_simp]
    simp

/-- Where a homeomorphism scales about a point, it respects the conditions on the distance. -/
theorem norm_sub_div_mem_iff {T : ℂ ≃ₜ ℂ} {p q : ℂ} {l : ℝ} (hl : 0 < l) {J : Set ℝ}
    (h : ∀ z, ‖z - p‖ ∈ J → T z = q + l * (z - p)) (z : ℂ) :
    ‖T z - q‖ / l ∈ J ↔ ‖z - p‖ ∈ J := by
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor <;> intro hz
  · have hv : ‖p + (T z - q) / l - p‖ = ‖T z - q‖ / l := by
      rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
    have e := h _ (hv.symm ▸ hz)
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hlC, add_sub_cancel] at e
    rwa [← hv, T.injective e] at hz
  · rwa [h z hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le,
      mul_div_cancel_left₀ _ hl.ne']

/-- Stretching a hole: the disc of radius `1/2` becomes that of radius `r`. -/
theorem stretch_spec {b r s : ℝ} (hr : 0 < r) {T : ℂ ≃ₜ ℂ}
    (hout : ∀ z : ℂ, s ≤ ‖z - b‖ → T z = z)
    (hin : ∀ z : ℂ, ‖z - b‖ ≤ 1 / 2 → T z = b + (r / (1 / 2) : ℝ) * (z - b)) (w : ℂ) :
    (s ≤ ‖w - b‖ ∧ T w = w ∨ ‖w - b‖ < s ∧ ‖T w - b‖ < s) ∧
      (‖T w - b‖ ≤ r ↔ ‖w - b‖ ≤ 1 / 2) ∧ (‖T w - b‖ < r ↔ ‖w - b‖ < 1 / 2) := by
  have hl : 0 < r / (1 / 2) := by positivity
  have h₁ := norm_sub_div_mem_iff hl (J := Iic (1 / 2)) hin w
  have h₂ := norm_sub_div_mem_iff hl (J := Iio (1 / 2)) (fun z hz => hin z hz.le) w
  rw [mem_Iic, div_le_iff₀ hl, mul_div_cancel₀ _ (by norm_num)] at h₁
  rw [mem_Iio, div_lt_iff₀ hl, mul_div_cancel₀ _ (by norm_num)] at h₂
  refine ⟨?_, h₁, h₂⟩
  rcases le_or_gt s ‖w - b‖ with h | h
  · exact Or.inl ⟨h, hout w h⟩
  · refine Or.inr ⟨h, not_le.1 fun h' => ?_⟩
    exact absurd h (not_lt.2 (T.injective (hout _ h') ▸ h'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P₀ c P Q : Set S} {φ₁ φ₂ : ℂ → S} {r R s b : ℝ} {a₁ a₂ : Finset ℂ}

/-- The lowest point of a circle over a cut is the point of the cut. -/
theorem exists_point_of_vertex (hC : IsCutSystem I C P₀) (hc : c ∈ C) {x y : S}
    (hx : x ∈ P₀ ∪ X.markedPoints) (hxc : x ∈ c) (hy : y ∈ P₀ ∪ X.markedPoints) (hyc : y ∈ c) :
    x ∈ P₀ ∧ x = y := by
  have key : ∀ {x : S}, x ∈ P₀ ∪ X.markedPoints → x ∈ c → x ∈ P₀ := fun h hxc =>
    h.resolve_right fun h => disjoint_left.1 (hC.disjoint_boundary c hc) hxc
      (X.markedPoints_subset h)
  exact ⟨key hx hxc, (hC.existsUnique_point c hc).unique ⟨key hx hxc, hxc⟩ ⟨key hy hyc, hyc⟩⟩

/-- **Gluing charts along a cut.**  A disc or an annulus on one side of a cut fits into the hole of
the piece on the other side. -/
theorem exists_glueChart [FiniteDimensional ℝ E] (hC : IsCutSystem I C P₀) (hc : c ∈ C)
    (hP : IsCutComponent I C P) (hQ : IsCutComponent I C Q) (hPQ : P ≠ Q) (ha₁ : a₁ ⊆ {0})
    (hr : 1 / 2 < r)
    (h₁ : IsPieceChart X C (P₀ ∪ X.markedPoints) r a₁ φ₁) (h₁P : φ₁ '' openHoledDisc r a₁ = P)
    (h₁c : φ₁ '' sphere 0 r = c) (ha₂ : ∀ w ∈ a₂, ‖w‖ + 1 / 2 < R)
    (hd₂ : (a₂ : Set ℂ).Pairwise fun z w => 1 < dist z w)
    (h₂ : IsPieceChart X C (P₀ ∪ X.markedPoints) R a₂ φ₂) (h₂Q : φ₂ '' openHoledDisc R a₂ = Q)
    (hb : (b : ℂ) ∈ a₂) (h₂c : φ₂ '' sphere b (1 / 2) = c) (hrs : r < s) (hsR : |b| + s < R)
    (hsa : ∀ w ∈ a₂, w ≠ b → s + 1 / 2 < ‖w - b‖) :
    ∃ φ, IsPieceChart X (C \ {c}) (P₀ \ c ∪ X.markedPoints) R
        (a₂.erase b ∪ a₁.image fun w => b + w) φ ∧
      φ '' openHoledDisc R (a₂.erase b ∪ a₁.image fun w => b + w) = P ∪ c ∪ Q ∧
      φ '' sphere b r = c ∧ φ (b - r * Complex.I) ∈ P₀ := by
  classical
  have := X.t2Space
  have hr0 : 0 < r := by linarith
  have hR : 0 < R := by linarith [abs_nonneg b]
  obtain ⟨T, hTa, hout, hin⟩ := exists_axial_stretch b (r₀ := 1 / 2) (r₁ := r) (s := s)
    (by norm_num) hr0 (hr.trans hrs) hrs
  have hT : ∀ z : ℂ, (s ≤ ‖T.symm z - b‖ ∧ z = T.symm z ∨ ‖T.symm z - b‖ < s ∧ ‖z - b‖ < s) ∧
      (‖z - b‖ ≤ r ↔ ‖T.symm z - b‖ ≤ 1 / 2) ∧ (‖z - b‖ < r ↔ ‖T.symm z - b‖ < 1 / 2) := fun z => by
    simpa only [T.apply_symm_apply] using stretch_spec hr0 hout hin (T.symm z)
  have hTout : ∀ z : ℂ, s ≤ ‖z - b‖ → T.symm z = z := fun z hz =>
    (Homeomorph.symm_apply_eq T).2 (hout z hz).symm
  have hK₁ : sphere (0 : ℂ) r ∈ circles r a₁ := mem_insert _ _
  have hK₂ : sphere (b : ℂ) (1 / 2) ∈ circles R a₂ := mem_insert_of_mem _ (mem_image_of_mem _ hb)
  have ha₁' : ∀ w ∈ a₁, w = 0 := fun w hw => Finset.mem_singleton.1 (ha₁ hw)
  have hs₁ := fun z (hz : z ∈ sphere (0 : ℂ) r) => circle_spec hr0
    (fun w hw => by rw [ha₁' w hw, norm_zero, zero_add]; exact hr)
    (fun z hz w hw hzw => absurd ((ha₁' z hz).trans (ha₁' w hw).symm) hzw) hK₁ hz
  have hs₂ := fun z (hz : z ∈ sphere (b : ℂ) (1 / 2)) => circle_spec hR ha₂ hd₂ hK₂ hz
  have hTs : T.symm '' sphere (b : ℂ) r = sphere (b : ℂ) (1 / 2) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_iff_norm, eq_iff_le_not_lt] at hz ⊢
      rwa [← (hT z).2.1, ← (hT z).2.2]
    · intro hw
      have h := hT (T w)
      rw [T.symm_apply_apply] at h
      refine ⟨T w, ?_, T.symm_apply_apply w⟩
      rw [mem_sphere_iff_norm, eq_iff_le_not_lt] at hw ⊢
      rwa [h.2.1, h.2.2]
  have hTm : MapsTo T.symm (sphere (b : ℂ) r) (sphere (b : ℂ) (1 / 2)) :=
    mapsTo_iff_image_subset.2 hTs.subset
  obtain ⟨G, hGn, hGf, hGr⟩ := exists_coneHomeo hr0 (f := φ₂ ∘ T.symm) (c := b) (f' := φ₁) (c' := 0)
    ((h₂.1.mono fun z hz => (hs₂ z hz).1).comp T.symm.continuous.continuousOn hTm)
    ((h₂.2.2.2.2.1 _ hK₂).1.comp T.symm.injective.injOn hTm)
    (h₁.1.mono fun z hz => (hs₁ z hz).1) (h₁.2.2.2.2.1 _ hK₁).1
    (by rw [image_comp, hTs, h₂c, h₁c])
  simp only [sub_zero] at hGn
  let F : ℂ → S := fun z => if ‖z - b‖ ≤ r then φ₁ (G z) else φ₂ (T.symm z)
  have hFin : ∀ z : ℂ, ‖z - b‖ ≤ r → F z = φ₁ (G z) := fun z h => if_pos h
  have hFout : ∀ z : ℂ, r ≤ ‖z - b‖ → F z = φ₂ (T.symm z) := fun z h => by
    rcases h.eq_or_lt with h | h
    · rw [hFin z h.symm.le]
      exact hGf z (mem_sphere_iff_norm.2 h.symm)
    · exact if_neg h.not_ge
  set a₃ := a₂.erase b ∪ a₁.image fun w => (b : ℂ) + w with ha₃
  -- the two parts of the model
  have hball : ∀ z : ℂ, ‖z - b‖ < s → ‖z‖ < R ∧ ∀ w ∈ a₂, w ≠ b → 1 / 2 < ‖z - w‖ := by
    refine fun z hz => ⟨?_, fun w hw hwb => ?_⟩
    · have := norm_le_norm_add_norm_sub' z b
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    · have := norm_sub_le_norm_sub_add_norm_sub w z b
      rw [norm_sub_rev w z] at this
      linarith [hsa w hw hwb]
  have hpart₁ : ∀ z : ℂ, ‖z - b‖ ≤ r → (z ∈ holedDisc R a₃ ↔ G z ∈ holedDisc r a₁) ∧
      (‖z - b‖ < r → (z ∈ openHoledDisc R a₃ ↔ G z ∈ openHoledDisc r a₁)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hball z (hz.trans_lt hrs)
    have e : ∀ w ∈ a₁, ‖z - (b + w)‖ = ‖G z - w‖ := fun w hw => by
      rw [ha₁' w hw, add_zero, sub_zero, hGn]
    simp only [mem_holedDisc_iff, mem_openHoledDisc_iff, ha₃, Finset.mem_union, Finset.mem_erase,
      Finset.mem_image, hGn]
    refine ⟨⟨fun h => ⟨hz, fun w hw => e w hw ▸ h.2 _ (Or.inr ⟨w, hw, rfl⟩)⟩, fun h => ⟨h1.le, ?_⟩⟩,
      fun hz' => ⟨fun h => ⟨hz', fun w hw => e w hw ▸ h.2 _ (Or.inr ⟨w, hw, rfl⟩)⟩,
        fun h => ⟨h1, ?_⟩⟩⟩
    · rintro w (⟨hwb, hw⟩ | ⟨w, hw, rfl⟩)
      exacts [(h2 w hw hwb).le, (e w hw).symm ▸ h.2 w hw]
    · rintro w (⟨hwb, hw⟩ | ⟨w, hw, rfl⟩)
      exacts [h2 w hw hwb, (e w hw).symm ▸ h.2 w hw]
  have ha₃₂ : a₃ ⊆ a₂ := Finset.union_subset (Finset.erase_subset _ _) fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rwa [ha₁' v hv, add_zero]
  have hnear : ∀ z : ℂ, ‖z - b‖ < s → (1 / 2 ≤ ‖z - b‖ → ∀ a ⊆ a₂, z ∈ holedDisc R a) ∧
      (1 / 2 < ‖z - b‖ → ∀ a ⊆ a₂, z ∈ openHoledDisc R a) := fun z hz => by
    obtain ⟨h1, h2⟩ := hball z hz
    refine ⟨fun h a ha => mem_holedDisc_iff.2 ⟨h1.le, fun w hw => ?_⟩,
      fun h a ha => mem_openHoledDisc_iff.2 ⟨h1, fun w hw => ?_⟩⟩
    · rcases eq_or_ne w b with rfl | hwb
      exacts [h, (h2 w (ha hw) hwb).le]
    · rcases eq_or_ne w b with rfl | hwb
      exacts [h, h2 w (ha hw) hwb]
  have hpart₂ : ∀ z : ℂ, r ≤ ‖z - b‖ → (z ∈ holedDisc R a₃ ↔ T.symm z ∈ holedDisc R a₂) ∧
      (r < ‖z - b‖ → (z ∈ openHoledDisc R a₃ ↔ T.symm z ∈ openHoledDisc R a₂)) := by
    intro z hz
    rcases (hT z).1 with ⟨h, e⟩ | ⟨h, h'⟩
    · rw [← e] at h ⊢
      have h₂₃ : ∀ w ∈ a₂, w = b ∨ w ∈ a₃ := fun w hw => or_iff_not_imp_left.2 fun hwb =>
        Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwb, hw⟩)
      simp only [mem_holedDisc_iff, mem_openHoledDisc_iff]
      refine ⟨⟨fun hm => ⟨hm.1, fun w hw => ?_⟩, fun hm => ⟨hm.1, fun w hw => hm.2 w (ha₃₂ hw)⟩⟩,
        fun _ => ⟨fun hm => ⟨hm.1, fun w hw => ?_⟩, fun hm => ⟨hm.1, fun w hw => hm.2 w (ha₃₂ hw)⟩⟩⟩
      · rcases h₂₃ w hw with rfl | hw
        exacts [by linarith, hm.2 w hw]
      · rcases h₂₃ w hw with rfl | hw
        exacts [by linarith, hm.2 w hw]
    · have h₁ := not_lt.1 fun h => hz.not_gt ((hT z).2.2.2 h)
      refine ⟨iff_of_true ((hnear z h').1 (hr.le.trans hz) a₃ ha₃₂)
          ((hnear _ h).1 h₁ a₂ Subset.rfl),
        fun hz => iff_of_true ((hnear z h').2 (hr.trans hz) a₃ ha₃₂)
          ((hnear _ h).2 (not_le.1 fun h => hz.not_ge ((hT z).2.1.2 h)) a₂ Subset.rfl)⟩
  have hFc : ContinuousOn F (holedDisc R a₃) := by
    have hcl : IsClosed (holedDisc R a₃) := (isCompact_holedDisc R a₃).isClosed
    have h1 : ContinuousOn F (holedDisc R a₃ ∩ {z | ‖z - b‖ ≤ r}) :=
      (h₁.1.comp G.continuous.continuousOn fun z hz => ((hpart₁ z hz.2).1).1 hz.1).congr
        fun z hz => hFin z hz.2
    have h2 : ContinuousOn F (holedDisc R a₃ ∩ {z | r ≤ ‖z - b‖}) :=
      (h₂.1.comp T.symm.continuous.continuousOn fun z hz => ((hpart₂ z hz.2).1).1 hz.1).congr
        fun z hz => hFout z hz.2
    refine (h1.union_of_isClosed h2 (hcl.inter (isClosed_le (by fun_prop) continuous_const))
      (hcl.inter (isClosed_le continuous_const (by fun_prop)))).mono fun z hz => ?_
    rcases le_total ‖z - b‖ r with h | h
    exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]
  -- where the interior goes
  have hkind : ∀ z ∈ openHoledDisc R a₃, (‖z - b‖ < r ∧ F z ∈ P) ∨ (‖z - b‖ = r ∧ F z ∈ c) ∨
      (r < ‖z - b‖ ∧ F z ∈ Q) := by
    intro z hz
    rcases lt_trichotomy ‖z - b‖ r with h | h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [hFin z h.le, ← h₁P]
      exact mem_image_of_mem φ₁ (((hpart₁ z h.le).2 h).1 hz)
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [hFin z h.le, ← h₁c]
      exact mem_image_of_mem φ₁ (mem_sphere_zero_iff_norm.2 ((hGn z).trans h))
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      rw [hFout z h.le, ← h₂Q]
      exact mem_image_of_mem φ₂ (((hpart₂ z h.le).2 h).1 hz)
  have hPc : ∀ x ∈ P, x ∉ c := fun x hx => (mem_region.1 (subset_region hP hx)).2 c hc
  have hQc : ∀ x ∈ Q, x ∉ c := fun x hx => (mem_region.1 (subset_region hQ hx)).2 c hc
  have hdis : ∀ x ∈ P, x ∉ Q := fun x hx =>
    disjoint_left.1 ((eq_or_disjoint hQ hP).resolve_left hPQ) hx
  have hFi : InjOn F (openHoledDisc R a₃) := by
    intro x hx y hy e
    rcases hkind x hx with ⟨hnx, hix⟩ | ⟨hnx, hix⟩ | ⟨hnx, hix⟩ <;>
      rcases hkind y hy with ⟨hny, hiy⟩ | ⟨hny, hiy⟩ | ⟨hny, hiy⟩
    · rw [hFin x hnx.le, hFin y hny.le] at e
      exact G.injective (h₁.2.1 (((hpart₁ x hnx.le).2 hnx).1 hx) (((hpart₁ y hny.le).2 hny).1 hy) e)
    · exact absurd (e ▸ hiy) (hPc _ hix)
    · exact absurd (e ▸ hiy) (hdis _ hix)
    · exact absurd (e ▸ hix) (hPc _ hiy)
    · rw [hFin x hnx.le, hFin y hny.le] at e
      have hm : ∀ {z : ℂ}, ‖z - b‖ = r → G z ∈ sphere (0 : ℂ) r := fun h =>
        mem_sphere_zero_iff_norm.2 ((hGn _).trans h)
      exact G.injective ((h₁.2.2.2.2.1 _ hK₁).1 (hm hnx) (hm hny) e)
    · exact absurd (e ▸ hix) (hQc _ hiy)
    · exact absurd (e ▸ hix) (hdis _ hiy)
    · exact absurd (e ▸ hiy) (hQc _ hix)
    · rw [hFout x hnx.le, hFout y hny.le] at e
      exact T.symm.injective
        (h₂.2.1 (((hpart₂ x hnx.le).2 hnx).1 hx) (((hpart₂ y hny.le).2 hny).1 hy) e)
  have hsphere : sphere (b : ℂ) r ⊆ openHoledDisc R a₃ := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    exact (hnear z (by linarith)).2 (by linarith) a₃ ha₃₂
  have hFcut : F '' sphere b r = c := by
    rw [← h₂c, ← hTs, ← image_comp]
    exact image_congr fun z hz => hFout z (mem_sphere_iff_norm.1 hz).ge
  have himg : F '' openHoledDisc R a₃ = P ∪ c ∪ Q := by
    refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rcases hkind z hz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := h₁P.symm.subset hx
      have hlt : ‖G.symm w - b‖ < r := by
        rw [← hGn, G.apply_symm_apply]
        exact (mem_openHoledDisc_iff.1 hw).1
      exact ⟨G.symm w, ((hpart₁ _ hlt.le).2 hlt).2 (by rwa [G.apply_symm_apply]),
        by rw [hFin _ hlt.le, G.apply_symm_apply]⟩
    · exact hFcut.symm.subset.trans (image_mono hsphere)
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := h₂Q.symm.subset hx
      have hlt : r < ‖T w - b‖ := not_le.1 fun h => by
        rw [(hT _).2.1, T.symm_apply_apply] at h
        exact h.not_gt ((mem_openHoledDisc_iff.1 hw).2 b hb)
      exact ⟨T w, ((hpart₂ _ hlt.le).2 hlt).2 (by rwa [T.symm_apply_apply]),
        by rw [hFout _ hlt.le, T.symm_apply_apply]⟩
  have hcP : c ⊆ closure P := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := h₁c.symm.subset hx
    exact h₁P ▸ ((h₁.1 z (hs₁ z hz).1).mono (openHoledDisc_subset r a₁)).mem_closure_image
      (hs₁ z hz).2.2
  have hcQ : c ⊆ closure Q := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := h₂c.symm.subset hx
    exact h₂Q ▸ ((h₂.1 z (hs₂ z hz).1).mono (openHoledDisc_subset R a₂)).mem_closure_image
      (hs₂ z hz).2.2
  have hconn : IsPreconnected (P ∪ c ∪ Q) := by
    obtain ⟨x, hx⟩ := (hC.isSimpleClosedCurve c hc).isConnected.nonempty
    have hP' := (isConnected_of_isCutComponent hP).isPreconnected.subset_closure
      (t := P ∪ c) subset_union_left (union_subset subset_closure hcP)
    have hQ' := (isConnected_of_isCutComponent hQ).isPreconnected.subset_closure
      (t := Q ∪ c) subset_union_left (union_subset subset_closure hcQ)
    have := hP'.union x (Or.inr hx) (Or.inr hx) hQ'
    rwa [show P ∪ c ∪ (Q ∪ c) = P ∪ c ∪ Q by ext; simp; tauto] at this
  -- the marked point of the cut
  have hv₁ : -(r : ℂ) * Complex.I ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr0]
  have hv₂ : (b : ℂ) - Complex.I / 2 ∈ sphere (b : ℂ) (1 / 2) := by simp [mem_sphere_iff_norm]
  have hvT : T.symm (b - r * Complex.I) = b - Complex.I / 2 := by
    rw [Homeomorph.symm_apply_eq, hin _ (by simp)]
    push_cast
    ring
  have hvb : (b : ℂ) - r * Complex.I ∈ sphere (b : ℂ) r := by
    simp [mem_sphere_iff_norm, abs_of_pos hr0]
  obtain ⟨hp, hpe⟩ := exists_point_of_vertex (X := X) hC hc
    (h₂.2.2.2.2.2 (mem_insert_of_mem _ (mem_image_of_mem _ hb))) (h₂c ▸ mem_image_of_mem φ₂ hv₂)
    (h₁.2.2.2.2.2 (mem_insert _ _)) (h₁c ▸ mem_image_of_mem φ₁ hv₁)
  have hGp : G (b - r * Complex.I) = -(r : ℂ) * Complex.I := by
    refine (h₁.2.2.2.2.1 _ hK₁).1 ?_ hv₁ ?_
    · rw [mem_sphere_zero_iff_norm, hGn]
      exact mem_sphere_iff_norm.1 hvb
    · rw [hGf _ hvb, Function.comp_apply, hvT, hpe]
  -- the boundary circles
  have hfar : ∀ z : ℂ, s ≤ ‖z - b‖ → F z = φ₂ z := fun z hz => by
    rw [hFout z (hrs.le.trans hz), hTout z hz]
  have hfarR : ∀ z : ℂ, ‖z‖ = R → s ≤ ‖z - b‖ := fun z hz => by
    have := norm_sub_norm_le z b
    rw [hz, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hfara : ∀ w ∈ a₂, w ≠ b → ∀ z : ℂ, ‖z - w‖ = 1 / 2 → s ≤ ‖z - b‖ := fun w hw hwb z hz => by
    have := norm_sub_le_norm_sub_add_norm_sub w z b
    rw [norm_sub_rev w z, hz] at this
    linarith [hsa w hw hwb]
  have hcirc : ∀ K ∈ circles R a₃, InjOn F K ∧ (F '' K ∈ C ∨ IsBoundaryCircle I (F '' K)) := by
    have key : ∀ K ∈ circles R a₂, (∀ z ∈ K, s ≤ ‖z - b‖) →
        InjOn F K ∧ (F '' K ∈ C ∨ IsBoundaryCircle I (F '' K)) := fun K hK h => by
      have e : EqOn F φ₂ K := fun z hz => hfar z (h z hz)
      rw [e.image_eq, e.injOn_iff]
      exact h₂.2.2.2.2.1 K hK
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact key _ (mem_insert _ _) fun z hz => hfarR z (mem_sphere_zero_iff_norm.1 hz)
    · rcases Finset.mem_union.1 hw with hw | hw
      · obtain ⟨hwb, hw⟩ := Finset.mem_erase.1 hw
        exact key _ (mem_insert_of_mem _ (mem_image_of_mem _ hw)) fun z hz =>
          hfara w hw hwb z (mem_sphere_iff_norm.1 hz)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        obtain rfl := ha₁' v hv
        simp only [add_zero]
        have hn : ∀ z ∈ sphere (b : ℂ) (1 / 2), ‖z - b‖ = 1 / 2 := fun z hz =>
          mem_sphere_iff_norm.1 hz
        have e : EqOn F (φ₁ ∘ G) (sphere (b : ℂ) (1 / 2)) := fun z hz =>
          hFin z ((hn z hz).trans_le hr.le)
        have hG : G '' sphere (b : ℂ) (1 / 2) = sphere 0 (1 / 2) := by
          ext w
          obtain ⟨z, rfl⟩ := G.surjective w
          rw [G.injective.mem_set_image, mem_sphere_zero_iff_norm, hGn, mem_sphere_iff_norm]
        have h := h₁.2.2.2.2.1 _ (mem_insert_of_mem _ (mem_image_of_mem _ hv))
        rw [e.image_eq, e.injOn_iff, image_comp, hG]
        exact ⟨h.1.comp G.injective.injOn (mapsTo_iff_image_subset.2 hG.subset), h.2⟩
  have hvert : MapsTo F (vertices R a₃) (P₀ ∪ X.markedPoints) := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · rw [hfar _ (hfarR _ (by simp [abs_of_pos hR]))]
      exact h₂.2.2.2.2.2 (mem_insert _ _)
    · rcases Finset.mem_union.1 hw with hw | hw
      · obtain ⟨hwb, hw⟩ := Finset.mem_erase.1 hw
        show F (w - Complex.I / 2) ∈ _
        rw [hfar _ (hfara w hw hwb _ (by simp))]
        exact h₂.2.2.2.2.2 (mem_insert_of_mem _ (mem_image_of_mem _ hw))
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        have h := h₁.2.2.2.2.2 (mem_insert_of_mem _ (mem_image_of_mem _ hv))
        obtain rfl := ha₁' v hv
        have hg := hGr (1 / (2 * r)) (by positivity) _ hvb
        rw [hGp] at hg
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        have e₁ : (b : ℂ) + ((1 / (2 * r) : ℝ) : ℂ) * (b - r * Complex.I - b) =
            b + 0 - Complex.I / 2 := by
          push_cast
          field_simp
          ring
        have e₂ : (0 : ℂ) + ((1 / (2 * r) : ℝ) : ℂ) * (-(r : ℂ) * Complex.I - 0) =
            0 - Complex.I / 2 := by
          push_cast
          field_simp
          ring
        rw [e₁, e₂] at hg
        show F (b + 0 - Complex.I / 2) ∈ _
        rw [hFin _ (by simp; linarith), hg]
        exact h
  obtain ⟨w₀, hw₀⟩ : (openHoledDisc R a₂).Nonempty := by
    rw [← image_nonempty (f := φ₂), h₂Q]
    exact (isConnected_of_isCutComponent hQ).nonempty
  have hlt : r < ‖T w₀ - b‖ := not_le.1 fun h => by
    rw [(hT _).2.1, T.symm_apply_apply] at h
    exact h.not_gt ((mem_openHoledDisc_iff.1 hw₀).2 b hb)
  refine ⟨F, isPieceChart_of_circles (C := C) (z := T w₀) X hR (fun w hw => ha₂ w (ha₃₂ hw))
    (hd₂.mono (Finset.coe_subset.2 ha₃₂)) hFc hFi (himg ▸ hconn) ?_ ?_ ?_ ?_ hcirc hvert ?_, himg,
    hFcut, ?_⟩
  · rw [himg]
    have hcr : c ⊆ region I (C \ {c}) := fun x hx => mem_region.2
      ⟨disjoint_left.1 (hC.disjoint_boundary c hc) hx, fun d hd hxd =>
        disjoint_left.1 (hC.pairwise_disjoint hd.1 hc hd.2) hxd hx⟩
    exact union_subset (union_subset ((subset_region hP).trans (region_anti sdiff_subset)) hcr)
      ((subset_region hQ).trans (region_anti sdiff_subset))
  · intro d hd hdc
    obtain rfl : d = c := by_contra fun h => hdc ⟨hd, h⟩
    rw [himg]
    exact subset_union_right.trans subset_union_left
  · exact ((hpart₂ _ hlt.le).2 hlt).2 (by rwa [T.symm_apply_apply])
  · refine ((h₂.2.2.2.1 (T.symm (T w₀)) (by rwa [T.symm_apply_apply])).comp_right
      (hTa.symm.orientation _)).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun v : ℂ => ‖v - b‖)).mem_nhds hlt] with v hv
    exact (hFout v hv.le).symm
  · rw [himg]
    rintro x ⟨hx, hxU⟩
    exact hx.imp_left fun hx => ⟨hx, fun hxc => hxU (Or.inl (Or.inr hxc))⟩
  · rw [hFout _ (mem_sphere_iff_norm.1 hvb).ge, hvT]
    exact hp

end FurtherTheorems.MaximalMarkings
