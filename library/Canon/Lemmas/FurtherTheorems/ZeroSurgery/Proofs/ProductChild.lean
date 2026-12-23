/-
The children of a product sheet in a piece with onto germs have onto germs.
-/
import Canon.KnotFloer.Proofs.Fibred.Inclusions
import Canon.KnotFloer.Proofs.Fibred.OpenSide
import Canon.KnotFloer.Proofs.Fibred.ProductStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.GroupoidMeet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ChildGerm
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CutGermFar
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CutGermPaths

/-!
# The germs of the children of a product sheet

Let the germs of `R₋` be onto in a piece and in the open sheet of a sheet.  Then they are onto in
themselves with a tube of the sheet, and that set meets the piece less the sheet in a set that is
onto there when discs retreat into it.  The collars on both sides of the sheet are absorbed by the
germ, which slides into that of the rounded cuts.  So the children have onto germs.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isGroupoidOnto_inter_cutInterior`
* `FurtherTheorems.ZeroSurgery.exists_isGroupoidOnto_cutGerm`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isGroupoidOnto_cutGerm`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild_of_openSheet`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild_of_isProductSheet`
-/

open private exists_joinedIn_inter from Canon.KnotFloer.Proofs.Fibred.ProductStep

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured Canon.Sutured.Piece FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The collar above a sheet is open. -/
theorem isOpen_collarAbove (hφ : P.IsSheet φ) (a : ℝ) : IsOpen (collarAbove P φ a) :=
  (isOpen_lt continuous_const P.continuous_height).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp hφ.contMDiff.continuous)))

/-- The germ of `R₋` is onto in the tube of a sheet and in the collar above it if it is onto in the
open sheet. -/
theorem exists_isGroupoidOnto_collarAbove (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioc 0 e, ∀ η ≤ e,
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) →
        IsGroupoidOnto (openTube P φ a ∩ sideGerm P.height P.sign η) (openTube P φ a) ∧
        IsGroupoidOnto (collarAbove P φ a ∩ sideGerm P.height P.sign η) (collarAbove P φ a) := by
  obtain ⟨e₁, he₁, htube⟩ := exists_isGroupoidEquiv_openSheet_openTube hφ
  obtain ⟨e₂, he₂, hpush⟩ := exists_collarPush (isSheet_conj hφ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun a ha η hη hC => ?_⟩
  obtain ⟨h1, h2⟩ := htube a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩
  have h3 := h2 η (hη.trans (min_le_left _ _)) _ (.inl rfl)
  have hT : IsGroupoidOnto (openTube P φ a ∩ sideGerm P.height P.sign η) (openTube P φ a) :=
    (hC.trans h1.toIsGroupoidOnto).of_between (fun x hx => ⟨h1.subset hx.1, hx.2⟩)
      inter_subset_left h3.joined
  refine ⟨hT, ?_⟩
  -- the tube is pushed up into the collar above the sheet
  have him : Continuous fun x => (φ x).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  have hconj : ∀ {x}, x ∈ openTube P (fun y => starRingEnd ℂ (φ y)) a ↔ x ∈ openTube P φ a := by
    simp [openTube]
  have hsub : collarAbove P φ a ⊆ openTube P φ a := fun x hx =>
    ⟨hx.1, hx.2.1, by rw [abs_of_pos hx.2.2.1]; exact hx.2.2.2⟩
  obtain ⟨F, hF, hF0, -, hFT⟩ := hpush a ⟨ha.1, ha.2.trans (min_le_right _ _)⟩
    (fun x => max 0 (a / 2 - (φ x).im)) (continuous_const.max (continuous_const.sub him))
    fun x hx => by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hconj.1 hx).2.2
      refine ⟨le_max_left _ _, max_lt ?_ ?_⟩ <;> simp only [Complex.conj_im] <;> linarith [ha.1]
  have key : ∀ u : I, ∀ x ∈ openTube P φ a, F (u, x) ∈ openTube P φ a ∧
      (φ (F (u, x))).im = (φ x).im + u * max 0 (a / 2 - (φ x).im) ∧
      (x ∈ sideGerm P.height P.sign η → F (u, x) ∈ sideGerm P.height P.sign η) := fun u x hx => by
    obtain ⟨k1, k2, k3⟩ := hFT u x (hconj.2 hx)
    simp only [Complex.conj_im] at k2
    exact ⟨hconj.1 k1, by linarith, k3 η (hη.trans (min_le_right _ _)) _ (.inl rfl)⟩
  have hup : ∀ u : I, ∀ x ∈ collarAbove P φ a, F (u, x) ∈ collarAbove P φ a := fun u x hx => by
    obtain ⟨k1, k2, -⟩ := key u x (hsub hx)
    have := mul_nonneg u.2.1 (le_max_left 0 (a / 2 - (φ x).im))
    exact ⟨k1.1, k1.2.1, by linarith [hx.2.2.1], (le_abs_self _).trans_lt k1.2.2⟩
  have hend : ∀ x ∈ openTube P φ a, F (1, x) ∈ collarAbove P φ a := fun x hx => by
    obtain ⟨k1, k2, -⟩ := key 1 x hx
    rw [Icc.coe_one, one_mul] at k2
    exact ⟨k1.1, k1.2.1, by linarith [le_max_right 0 (a / 2 - (φ x).im), ha.1],
      (le_abs_self _).trans_lt k1.2.2⟩
  have hA : IsGroupoidEquiv (collarAbove P φ a) (openTube P φ a) :=
    .of_push hsub F hF.continuousOn (fun x _ => hF0 x) (fun u x hx => (key u x hx).1) hup hend
  have hU : IsGroupoidEquiv (collarAbove P φ a ∩ sideGerm P.height P.sign η)
      (openTube P φ a ∩ sideGerm P.height P.sign η) :=
    .of_push (inter_subset_inter_left _ hsub) F hF.continuousOn (fun x _ => hF0 x)
      (fun u x hx => ⟨(key u x hx.1).1, (key u x hx.1).2.2 hx.2⟩)
      (fun u x hx => ⟨hup u x hx.1, (key u x (hsub hx.1)).2.2 hx.2⟩)
      fun x hx => ⟨hend x hx.1, (key 1 x hx.1).2.2 hx.2⟩
  exact isGroupoidOnto_of_isGroupoidEquiv (hU.toIsGroupoidOnto.trans hT) hA inter_subset_left

variable [CompactSpace N]

/-- **The germ off a sheet.**  If the germ of `R₋` is onto in the piece and in the open sheet, and
discs retreat from the piece into what is left off the sheet, the germ is onto there. -/
theorem exists_isGroupoidOnto_inter_cutInterior (hφ : P.IsSheet φ)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ)) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e,
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) →
        IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} →
          IsGroupoidOnto (sideGerm P.height P.sign η ∩ cutInterior P φ) (cutInterior P φ) := by
  obtain ⟨e₁, he₁, h₁⟩ := exists_isGroupoidOnto_collarAbove hφ
  obtain ⟨e₂, he₂, h₂⟩ := exists_isGroupoidOnto_collarAbove (isSheet_conj hφ)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun η hη hC hg => ?_⟩
  set a := min e₁ e₂
  have ha : 0 < a := lt_min he₁ he₂
  have hconj : openSheet P (fun y => starRingEnd ℂ (φ y)) = openSheet P φ :=
    Set.ext fun x => and_congr_right' (by
      rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])
  obtain ⟨hT, hTp⟩ := h₁ a ⟨ha, min_le_left _ _⟩ η (hη.2.trans (min_le_left _ _)) hC
  have hTm := (h₂ a ⟨ha, min_le_right _ _⟩ η (hη.2.trans (min_le_right _ _))
    (by rw [hconj]; exact hC)).2
  set U := sideGerm P.height P.sign η
  set T := openTube P φ a
  set M := cutInterior P φ
  set Tp := collarAbove P φ a
  set Tm := collarAbove P (fun y => starRingEnd ℂ (φ y)) a
  have hre : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  have hUo : IsOpen U := isOpen_sideGerm P.continuous_height P.continuous_sign η
  have hTo : IsOpen T := (isOpen_lt continuous_const P.continuous_height).inter
    ((isOpen_lt continuous_const hre).inter (isOpen_lt him.abs continuous_const))
  have hMo : IsOpen M := isOpen_cutInterior hφ
  have hcover : {x | 0 < P.height x} = (U ∪ T) ∪ M := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases h : φ x = 1
      · exact Or.inl (Or.inr ⟨hx, by simp [h], by simp [h, ha]⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hX := isPathConnected_openSide P
  rw [hcover] at hr hX hg
  have hA : IsGroupoidOnto (U ∪ T) ((U ∪ T) ∪ M) := by
    refine hg.of_between subset_union_left subset_union_left fun x hx => ?_
    rcases hx with hx | hx
    · exact ⟨x, hx, Path.refl x, fun _ => .inl hx⟩
    · obtain ⟨y, hy, p, hp⟩ := hT.joined x hx
      exact ⟨y, hy.2, p, fun t => .inr (hp t)⟩
  have hAM : IsGroupoidOnto ((U ∪ T) ∩ M) M := by
    refine isGroupoidOnto_inter_of_injective (hUo.union hTo) hMo hX hA
      (injective_map_inclusion_of_discsRetreat hr _) fun x hx => ?_
    by_cases hxA : x ∈ U ∪ T
    · exact ⟨x, ⟨hxA, hx⟩, Path.refl x, fun _ => hx⟩
    obtain ⟨b, hb, p, hp⟩ := hA.joined x (.inr hx)
    obtain ⟨y, hy, hxy⟩ := exists_joinedIn_inter hMo (hUo.union hTo) p
      (fun t => (hp t).symm) hxA hb
    exact ⟨y, hy.symm, hxy.somePath, hxy.somePath_mem⟩
  refine IsGroupoidOnto.trans ?_ hAM
  -- the collars on both sides of the sheet are absorbed
  have hpM : Tp ⊆ M := fun x hx => ⟨hx.1, fun h => by simpa [h] using hx.2.2.1⟩
  have hmM : Tm ⊆ M := fun x hx => ⟨hx.1, fun h => by simpa [h] using hx.2.2.1⟩
  have hpo : IsOpen Tp := isOpen_collarAbove hφ a
  have hmo : IsOpen Tm := isOpen_collarAbove (isSheet_conj hφ) a
  have h3 : (U ∪ T) ∩ M = ((U ∩ M) ∪ Tp) ∪ Tm := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxM⟩
      · exact .inl (.inl ⟨hx, hxM⟩)
      · have hne : (φ x).im ≠ 0 := fun h =>
          hxM.2 (hφ.eq_one_of_im_eq_zero hx.1.le h hx.2.1.le)
        obtain ⟨h1, h2⟩ := abs_lt.1 hx.2.2
        rcases lt_or_gt_of_ne hne with h | h
        · exact .inr ⟨hx.1, by simpa using hx.2.1, by simpa using ⟨h, by linarith⟩⟩
        · exact .inl (.inr ⟨hx.1, hx.2.1, h, h2⟩)
    · rintro ((hx | hx) | hx)
      · exact ⟨.inl hx.1, hx.2⟩
      · exact ⟨.inr ⟨hx.1, hx.2.1, by rw [abs_of_pos hx.2.2.1]; exact hx.2.2.2⟩, hpM hx⟩
      · refine ⟨.inr ⟨hx.1, by simpa using hx.2.1, ?_⟩, hmM hx⟩
        have h1 : 0 < -(φ x).im ∧ -(φ x).im < a := by simpa using hx.2.2
        rw [abs_of_neg (by linarith)]
        exact h1.2
  rw [h3]
  have hUM : IsOpen (U ∩ M) := hUo.inter hMo
  have h4 : IsGroupoidOnto (U ∩ M) ((U ∩ M) ∪ Tp) := by
    refine IsGroupoidOnto.union subset_union_left hUM hpo (by rw [inter_self]; exact .refl _) ?_
      fun x hx => ⟨x, hx.1, Path.refl x, fun _ => hx⟩
    convert hTp using 1
    exact Set.ext fun x => ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hpM h.1⟩, h.1⟩⟩
  refine IsGroupoidOnto.union (subset_union_left.trans subset_union_left) (hUM.union hpo) hmo
    (by rw [inter_eq_left.2 subset_union_left]; exact h4) ?_ fun x hx => ?_
  · convert hTm using 1
    exact Set.ext fun x => ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hmM h.1⟩, h.1⟩⟩
  · refine ⟨x, hx.1.resolve_right fun h => ?_, Path.refl x, fun _ => hx⟩
    have h1 : 0 < -(φ x).im := by simpa using hx.2.2.2.1
    linarith [h.2.2.1]

omit [CompactSpace N] in
/-- **Down the band of the sutures.**  The germ of `R₋` is pushed to negative values of the suture
function, at the same height. -/
theorem exists_bandPush (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∃ F : I × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      ∀ x ∈ sideGerm P.height P.sign η, P.sign (F (1, x)) < -η ∧ ∀ u,
        P.height (F (u, x)) = P.height x ∧ P.sign (F (u, x)) ≤ P.sign x ∧
        (|(φ x).im| < e ∧ 0 < (φ x).re ∨ |(φ (F (u, x))).im| < e ∧ 0 < (φ (F (u, x))).re →
          φ (F (u, x)) = φ x) := by
  obtain ⟨Φ, hc, h0, e, he, h⟩ := exists_sutureFlow hφ
  refine ⟨e / 2, half_pos he, fun η hη => ⟨fun p => Φ (p.1 * max 0 (P.sign p.2 + 2 * η)) p.2,
    hc.comp (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.max
      ((P.continuous_sign.comp continuous_snd).add continuous_const))).prodMk continuous_snd),
    fun x => by simp [h0], fun x hx => ?_⟩⟩
  have hη0 := hη.1
  have hηe := hη.2
  rcases le_or_gt (P.sign x + 2 * η) 0 with hs | hs
  · simp only [max_eq_left hs, mul_zero, h0]
    exact ⟨by linarith, fun _ => ⟨trivial, le_rfl, fun _ => trivial⟩⟩
  simp only [max_eq_right hs.le]
  have hsx : P.sign x < η := hx.2.2
  have hhx : P.height x < η := hx.2.1
  have key : ∀ u : I, (u : ℝ) * (P.sign x + 2 * η) ∈ Icc 0 (P.sign x + e) := fun u =>
    ⟨mul_nonneg u.2.1 hs.le, (mul_le_of_le_one_left hs.le u.2.2).trans (by linarith)⟩
  have hflow := fun u => h x hx.1.le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) _ (key u)
  refine ⟨?_, fun u => ?_⟩
  · rw [(hflow 1).2.1, Icc.coe_one]
    linarith
  · obtain ⟨e1, e2, e3⟩ := hflow u
    refine ⟨e1, by rw [e2]; linarith [(key u).1], fun h' => e3 (h'.imp ?_ ?_)⟩ <;>
      exact fun h'' => ⟨by linarith [h''.1], h''.2⟩

/-- **The germ of the rounded cuts.**  If the small germs of `R₋` are onto in the piece and in the
open sheet, and discs retreat from the piece into what is left off the sheet, the small germs of the
rounded cuts are onto there. -/
theorem exists_isGroupoidOnto_cutGerm (hφ : P.IsSheet φ)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ))
    (hC : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ))
    (hg : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x}) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ) := by
  obtain ⟨e₀, he₀, hband⟩ := exists_bandPush hφ
  obtain ⟨e₁, he₁, hUM⟩ := exists_isGroupoidOnto_inter_cutInterior hφ hr
  obtain ⟨e₂, he₂, hlow⟩ := exists_homotopicIn_cutGerm_of_rMinus hφ
  obtain ⟨e₃, he₃, hhigh⟩ := exists_joinedIn_cutGerm_of_collarAbove hφ
  obtain ⟨e₄, he₄, hcol⟩ := exists_isGroupoidOnto_collarAbove hφ
  obtain ⟨e₅, he₅, hslide⟩ := exists_slide_into_cutGerm hφ
  obtain ⟨m, hm, δ₀, hδ₀, hfar⟩ := exists_joinedIn_cutGerm_far hφ
  set a := min e₀ (min e₂ (min e₃ (min e₄ e₅)))
  have ha : 0 < a := by positivity
  obtain ⟨ha₀, ha₂, ha₃, ha₄, ha₅⟩ : a ≤ e₀ ∧ a ≤ e₂ ∧ a ≤ e₃ ∧ a ≤ e₄ ∧ a ≤ e₅ := by
    simp only [a, min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨η, ⟨hCη, hgη⟩, hη, hη'⟩ := ((hC.and hg).and (Ioo_mem_nhdsGT
    (show 0 < min a (min e₁ m) by positivity))).exists
  obtain ⟨hηa, hη₁, hηm⟩ : η < a ∧ η < e₁ ∧ η < m := by simpa only [lt_min_iff] using hη'
  set M := cutInterior P φ
  obtain ⟨F, hF, hF0, hFU⟩ := hband η ⟨hη, hηa.le.trans ha₀⟩
  have hne : ∀ u, ∀ x ∈ sideGerm P.height P.sign η ∩ M, F (u, x) ∈ M := fun u x hx => by
    obtain ⟨k1, -, k2⟩ := (hFU x hx.1).2 u
    refine ⟨k1.symm ▸ hx.1.1, fun h => hx.2.2 ?_⟩
    rw [← k2 (.inr (by simp [h, he₀]))]
    exact h
  -- the deep part of the germ
  set D := {x | P.height x < η ∧ P.sign x < -η} ∩ M
  have hDU : D ⊆ sideGerm P.height P.sign η ∩ M := fun x hx =>
    ⟨⟨hx.2.1, hx.1.1, hx.1.2.trans (by linarith)⟩, hx.2⟩
  have hD : IsGroupoidOnto D M := by
    refine IsGroupoidOnto.trans ?_ (hUM η ⟨hη, hη₁.le⟩ hCη hgη)
    refine (IsGroupoidEquiv.of_push hDU F hF.continuousOn (fun x _ => hF0 x)
      (fun u x hx => ⟨?_, hne u x hx⟩) (fun u x hx => ⟨?_, hne u x (hDU hx)⟩)
      fun x hx => ⟨?_, hne 1 x hx⟩).toIsGroupoidOnto
    · obtain ⟨k1, k2, -⟩ := (hFU x hx.1).2 u
      exact ⟨k1.symm ▸ hx.1.1, k1.symm ▸ hx.1.2.1, k2.trans_lt hx.1.2.2⟩
    · obtain ⟨k1, k2, -⟩ := (hFU x (hDU hx).1).2 u
      exact ⟨k1.symm ▸ hx.1.1, k2.trans_lt hx.1.2⟩
    · exact ⟨((hFU x hx.1).2 1).1.symm ▸ hx.1.2.1, (hFU x hx.1).1⟩
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨κ, hκ, hlow⟩ := hlow η hη m hm δ hδ.1
  obtain ⟨v, hv, hhigh⟩ := hhigh a ha₃ m hm δ hδ.1
  obtain ⟨b, hb, him⟩ := exists_im_mem_of_le_height hφ hm (lt_min hv ha)
  refine isGroupoidOnto_of_ends (E := {y | y ∈ D ∧ P.height y ≤ κ ∧
    (m ≤ cutGauge φ y ∨ 0 < (φ y).re ∧ (φ y).im ∈ Ioo 0 e₂)}) (cutGerm_subset_cutInterior δ)
    (fun x hx => ?_) (fun x hx => ?_) fun {x y} hx hy p hp => ?_
  · obtain ⟨z, hxz, hzκ, hz⟩ := hfar δ hδ (min b (m * min η κ)) (by positivity) x hx
    have hzδ := hxz.target_mem
    rcases hz with hz | ⟨hz, hz'⟩
    · -- above the sheet and down to the germ
      obtain ⟨h1, h2⟩ := him z ⟨hzδ.1.1, hzκ.trans_le (min_le_left _ _)⟩ hzδ.2.le hz
      have hza : z ∈ collarAbove P φ a :=
        ⟨hm.trans_le hz, h1, h2.1, h2.2.trans_le (min_le_right _ _)⟩
      obtain ⟨η', hCη', hη'0, hη'⟩ := (hC.and (Ioo_mem_nhdsGT
        (show 0 < min η κ by positivity))).exists
      obtain ⟨hηη, hηκ⟩ := lt_min_iff.1 hη'
      obtain ⟨w, hw, p, hp⟩ := (hcol a ⟨ha, ha₄⟩ η' (by linarith) hCη').2.joined z hza
      have hwU : w ∈ sideGerm P.height P.sign η := sideGerm_mono hηη.le hw.2
      have hwF : ∀ u, φ (F (u, w)) = φ w := fun u => ((hFU w hwU).2 u).2.2 (.inl
        ⟨by rw [abs_of_pos hw.1.2.2.1]; linarith [hw.1.2.2.2], hw.1.2.1⟩)
      have hzw : JoinedIn (collarAbove P φ a) z (F (1, w)) := JoinedIn.trans ⟨p, hp⟩
        ⟨{ toFun := fun u => F (u, w)
           continuous_toFun := hF.comp (continuous_id.prodMk continuous_const)
           source' := hF0 w
           target' := rfl }, fun u => by
          show F (u, w) ∈ collarAbove P φ a
          rw [collarAbove, mem_ofPred_eq, ((hFU w hwU).2 u).1, hwF u]
          exact hw.1⟩
      have hwh : P.height (F (1, w)) < η' := ((hFU w hwU).2 1).1.trans_lt hw.2.2.1
      obtain ⟨y, hya, hzy, hyh, hys⟩ := hhigh z _ hzw hz (h2.2.le.trans (min_le_left _ _))
        (by linarith)
      have hws := (hFU w hwU).1
      refine ⟨y, ⟨⟨⟨by linarith, ?_⟩, cutGerm_subset_cutInterior δ hzy.target_mem⟩, by linarith,
        .inr ⟨hya.2.1, hya.2.2.1, hya.2.2.2.trans_le ha₂⟩⟩, hxz.trans hzy⟩
      rcases hys with h | h | h <;> linarith
    · have hzh : 0 < P.height z := height_pos_of_cutGauge_mul hzδ.1.1
      have hzm : P.height z < min η κ := by
        by_contra! h
        have h3 := hzκ.trans_le (min_le_right _ _)
        have h4 := mul_le_mul hz' h (by positivity) (hm.le.trans hz')
        linarith
      obtain ⟨h3, h4⟩ := lt_min_iff.1 hzm
      exact ⟨z, ⟨⟨⟨h3, by linarith⟩, cutGerm_subset_cutInterior δ hzδ⟩, h4.le, .inl hz'⟩, hxz⟩
  · obtain ⟨d, hd, p, hp⟩ := hD.joined x hx
    obtain ⟨G, hG, hG0, hGW, hG1⟩ := hslide η ⟨hη, by linarith⟩ a ⟨ha, ha₅⟩ δ hδ.1 {d}
      isCompact_singleton (singleton_subset_iff.2 ⟨.inr (hDU hd).1, hd.2⟩)
    exact ⟨_, hG1 d rfl, JoinedIn.trans ⟨p, hp⟩
      ⟨{ toFun := fun u : I => G (u, d)
         continuous_toFun := hG.comp_continuous (by fun_prop) fun u => ⟨u.2, rfl⟩
         source' := hG0 d rfl
         target' := rfl }, fun u => slabBottom_subset_cutInterior η a (hGW u u.2 d rfl)⟩⟩
  · obtain ⟨q, hq, hpq⟩ := hD.onto hx.1 hy.1 p hp
    obtain ⟨q', hq', hqq⟩ := hlow q (fun t => ⟨(hq t).2, by linarith [(hq t).1.1],
      (hq t).1.2.le⟩) (by
        rintro w (rfl | rfl)
        exacts [hx.2, hy.2])
    exact ⟨q', hq', hpq.trans hqq⟩

omit [CompactSpace N] in
/-- If a small germ of the rounded cuts is onto in the piece less the sheet, so are the germs of the
widths just above an admissible one. -/
theorem exists_isGroupoidOnto_cutGerm_above {ε δ : ℝ} (hφ : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε) (hδ : δ ∈ Ioc 0 ε)
    (h : IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ)) :
    ∃ δ₀ > ε, ∀ δ' ∈ Ioo ε δ₀, IsGroupoidOnto (cutGerm P φ δ') (cutInterior P φ) := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  obtain ⟨η₀, hη₀, Φ, hc, h0, hflow⟩ := exists_levelFlow hφ hε (half_pos hδ.1)
  refine ⟨ε + η₀, by linarith, fun δ' hδ' => h.of_between
    (fun x hx => ⟨⟨hx.1.1, hx.1.2.trans_le (hδ.2.trans hδ'.1.le)⟩, hx.2⟩)
    (cutGerm_subset_cutInterior δ') fun x hx => ?_⟩
  rcases le_or_gt (G x) (δ / 2) with hxδ | hxδ
  · exact ⟨x, ⟨⟨hx.1.1, lt_of_le_of_lt hxδ (half_lt_self hδ.1)⟩, hx.2⟩, Path.refl x, fun _ => hx⟩
  have hxδ' : G x < δ' := hx.1.2
  have key : ∀ u : I, G (Φ (-(u * (G x - δ / 2))) x) = G x - u * (G x - δ / 2) ∧
      Φ (-(u * (G x - δ / 2))) x ∈ cutGerm P φ δ' := fun u => by
    have h1 : (u : ℝ) * (G x - δ / 2) ≤ G x - δ / 2 :=
      mul_le_of_le_one_left (sub_nonneg.2 hxδ.le) u.2.2
    have h2 : 0 ≤ (u : ℝ) * (G x - δ / 2) := mul_nonneg u.2.1 (sub_nonneg.2 hxδ.le)
    obtain ⟨e1, e2⟩ := hflow x (-(u * (G x - δ / 2))) ⟨hxδ.le, by linarith [hδ'.2]⟩
      ⟨by linarith, by linarith [hδ'.2]⟩
    exact ⟨e1, ⟨by rw [e1]; linarith [hδ.1], by rw [e1]; linarith⟩, e2.2 hx.2⟩
  refine ⟨Φ (-(G x - δ / 2)) x, ?_,
    { toFun := fun u => Φ (-(u * (G x - δ / 2))) x
      continuous_toFun := hc.comp (((continuous_subtype_val.mul continuous_const).neg).prodMk
        continuous_const)
      source' := by simp [h0]
      target' := by simp }, fun u => (key u).2⟩
  have h1 := key 1
  simp only [Icc.coe_one, one_mul] at h1
  exact ⟨⟨h1.2.1.1, h1.1.trans_lt (by linarith [hδ.1])⟩, h1.2.2⟩

omit [CompactSpace N] in
/-- **The germs of a child.**  If the small germs of the rounded cuts and of those with the parts of
the edge exchanged are onto in the piece less the sheet, the germs of each child are onto. -/
theorem isGermOnto_of_isGroupoidOnto_cutGerm {P' : Piece N} (hφ : P.IsSheet φ)
    (h : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ))
    (h' : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto
      (cutGerm P.neg (starRingEnd ℂ ∘ φ) δ) (cutInterior P.neg (starRingEnd ℂ ∘ φ)))
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign := by
  obtain ⟨ε, hP'⟩ := hP'
  have key : ∀ {P P' : Piece N} {φ : N → ℂ}, P.IsSheet φ → P.IsChildOfWidth φ ε P' →
      (∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ)) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsGroupoidOnto (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} := by
    rintro P P' φ hφ hP' ⟨δ₀, hδ₀, h⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isGroupoidOnto_cutGerm_above hφ hP'.1
      ⟨lt_min hδ₀ hP'.1.1, min_le_right _ _⟩ (h _ ⟨lt_min hδ₀ hP'.1.1, min_le_left _ _⟩)
    exact eventually_isGroupoidOnto_sideGerm_of_cutGerm hφ hδ₁ h₁ hP'
  exact (key hφ hP' h).and (key hφ.neg (hP'.neg hφ) h')

/-- The children of a sheet have onto germs, if the germs are onto in the piece and in the open
sheet and discs retreat from the piece into what is left off the sheet. -/
theorem isGermOnto_of_isChild_of_openSheet {P' : Piece N} (hφ : P.IsSheet φ)
    (hC : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) ∧
        IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height (-P.sign) η) (openSheet P φ))
    (hg : IsGermOnto P.height P.sign)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ))
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign := by
  have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := fun x => by
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  have hopen : openSheet P.neg (starRingEnd ℂ ∘ φ) = openSheet P φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hcut : cutInterior P.neg (starRingEnd ℂ ∘ φ) = cutInterior P φ :=
    Set.ext fun x => and_congr Iff.rfl (not_congr (hone x))
  refine isGermOnto_of_isGroupoidOnto_cutGerm hφ
    (exists_isGroupoidOnto_cutGerm hφ hr (hC.mono fun _ h => h.1) (hg.mono fun _ h => h.1))
    (exists_isGroupoidOnto_cutGerm hφ.neg (by rw [hcut]; exact hr) ?_ (hg.mono fun _ h => h.2)) hP'
  rw [hopen]
  exact hC.mono fun _ h => h.2

/-- **The children of a product sheet.**  If discs retreat from a piece with onto germs into what is
left off a product sheet, its children have onto germs. -/
theorem isGermOnto_of_isChild_of_isProductSheet {P' : Piece N} (hp : IsProductSheet P φ)
    (hg : IsGermOnto P.height P.sign)
    (hr : Chartwise.DiscsRetreat {x | 0 < P.height x} (cutInterior P φ))
    (hP' : P.IsChild φ P') : IsGermOnto P'.height P'.sign :=
  isGermOnto_of_isChild_of_openSheet (hp.2.elim (fun h => h.1) fun h => h.1)
    (eventually_isGroupoidOnto_openSheet hp) hg hr hP'

end FurtherTheorems.ZeroSurgery
