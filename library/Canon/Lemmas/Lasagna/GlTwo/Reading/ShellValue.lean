/-
The levels of the reading of a shell and the slab between them.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Single
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.OfCobordism
import Canon.Lemmas.Lasagna.GlTwo.Reading.Shell
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces

/-!
# The levels of a shell

The levels of the reading of a shell over a cobordism `S : L → M` are scaled copies of `L` below
the height `-21/32` and `M` above `-3/32`, with the directions that the sphere links give them, and
between them they run through the levels of `S`.  So the slab between them gives the map of `S`,
up to a sign for the orientations of closed components, and exactly for a product.

## Main results

* `IsShellOver.isLevelLink_inner`, `IsShellOver.isLevelLink_outer`: the two ends.
* `IsShellOver.exists_sign_pathMap`: the slab between them.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

open CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight contDiff_slabHeight
  deriv_slabHeight deriv_slabHeight_nonneg)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The times of a slab from the height `-3/4` to a height in `[0, 1/2]` move, or rest at the end
on their side. -/
theorem deriv_shellTime_slabHeight {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) :
    0 ≤ deriv (fun u => shellTime (slabHeight (-3 / 4) τ u)) t ∧
      (deriv (fun u => shellTime (slabHeight (-3 / 4) τ u)) t ≠ 0 ∨
        (t < 1 / 2 ∧ shellTime (slabHeight (-3 / 4) τ t) = 0) ∨
        (1 / 2 < t ∧ shellTime (slabHeight (-3 / 4) τ t) = 1)) := by
  have hle : (-3 / 4 : ℝ) ≤ τ := by linarith [hτ.1]
  have hd : deriv (fun u => shellTime (slabHeight (-3 / 4) τ u)) t =
      deriv shellTime (slabHeight (-3 / 4) τ t) * deriv (slabHeight (-3 / 4) τ) t :=
    ((contDiff_shellTime.differentiable (by simp) _).hasDerivAt.comp t
      ((contDiff_slabHeight _ _).differentiable (by simp) t).hasDerivAt).deriv
  rw [hd]
  refine ⟨mul_nonneg (deriv_shellTime_nonneg _) (deriv_slabHeight_nonneg hle t), ?_⟩
  rcases le_or_gt t (1 / 8) with h1 | h1
  · exact Or.inr (Or.inl ⟨by linarith, by
      simp only [slabHeight, restProfile_of_le h1]
      exact shellTime_of_le (by linarith)⟩)
  rcases le_or_gt (7 / 8) t with h2 | h2
  · exact Or.inr (Or.inr ⟨by linarith, by
      simp only [slabHeight, restProfile_of_ge h2]
      exact shellTime_of_ge (by linarith [hτ.1])⟩)
  have hh : deriv (slabHeight (-3 / 4) τ) t ≠ 0 := by
    rw [deriv_slabHeight]
    nlinarith [deriv_restProfile_pos h1 h2, hτ.1]
  rcases deriv_shellTime_ne_or (slabHeight (-3 / 4) τ t) with h | h | h
  · exact Or.inl (mul_ne_zero h hh)
  · refine Or.inr (Or.inl ⟨?_, shellTime_of_le h⟩)
    by_contra ht
    have := restProfile_eq_of_ge (show 1 / 4 ≤ t by linarith [not_lt.1 ht])
    have hr : 1 / 2 ≤ restProfile t := by
      nlinarith [Knot.smoothStep_le_one (1 / 8 : ℝ) (1 / 4) (1 - t), not_lt.1 ht]
    simp only [slabHeight] at h
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ τ - -3 / 4 by linarith), hτ.1]
  · refine Or.inr (Or.inr ⟨?_, shellTime_of_ge h⟩)
    by_contra ht
    have := restProfile_eq_of_le (show t ≤ 3 / 4 by linarith [not_lt.1 ht])
    have hr : restProfile t ≤ 1 / 2 := by
      nlinarith [Knot.smoothStep_le_one (1 / 8 : ℝ) (1 / 4) t,
        Knot.smoothStep_nonneg (1 / 8 : ℝ) (1 / 4) t, not_lt.1 ht]
    simp only [slabHeight] at h
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ τ - -3 / 4 by linarith), hτ.2]

namespace IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S) {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P]
include h

/-- The capped system of the reading of the shell. -/
abbrev system (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] : CappedSystem P Unit :=
  (h.reading P).toConed.toCapped

/-- The points of the family without points taken out. -/
theorem mem_family_empty_iff (q : P × ℝ) (x : R3) :
    (q, x) ∈ ((h.system P).family ∅).carrier ↔
      -1 < q.2 ∧ shellMap r (x, q.2) ∈ E.surface.carrier :=
  ⟨fun hx => hx.1, fun hx => ⟨hx, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩

/-- That family lives above the cone point. -/
theorem mem_dom_empty_iff (q : P × ℝ) : q ∈ ((h.system P).family ∅).dom ↔ -1 < q.2 :=
  ⟨fun hq => hq.2 () (Finset.notMem_empty _),
    fun hq => ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => hq⟩⟩

/-- The differential of the map of the reading in space and time. -/
theorem fderiv_reading_apply {q : P × (R3 × ℝ)} (hq : -1 < q.2.2) (v : R3 × ℝ) :
    fderiv ℝ (h.reading P).toFun q (0, v) = fderiv ℝ (shellMap r) q.2 v := by
  have hd : DifferentiableAt ℝ (shellMap r) q.2 := ((contDiffOn_shellMap r).contDiffAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)).differentiableAt (by simp)
  rw [show fderiv ℝ (h.reading P).toFun q = _ from
    (hd.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).fderiv]
  rfl

/-- Equations of the family at a rest, on horizontal vectors. -/
theorem fderiv_pulled_horizontal {t : ℝ} (ht : -1 < t) {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) U g) {p : P} {x : R3}
    (hU : shellMap r (x, t) ∈ U) (a : R3) :
    fderiv ℝ ((h.reading P).pulled g) ((p, t), x) (0, a) =
      (fderiv ℝ g (shellMap r (x, t)) (((1 - shellTime t) * r + shellTime t) •
        fderiv ℝ (fun u : R3 => (skyPoint u : E4)) ((shellScale t)⁻¹ • x)
          ((shellScale t)⁻¹ • a))).swap := by
  rw [(h.reading P).fderiv_pulled hg (q := ((p, t), x)) ht hU]
  simp only [Reading.spacePoint_apply, Prod.fst_zero, Prod.snd_zero]
  rw [h.fderiv_reading_apply (q := (p, (x, t))) ht]
  exact congrArg (fun w => (fderiv ℝ g (shellMap r (x, t)) w).swap)
    (fderiv_shellMap_horizontal r (z := (x, t)) ht a)

/-- The heights of the two rests are levels. -/
theorem isLevel_rest (p : P) {t : ℝ} (ht : -1 < t) (hr : t ≤ -21 / 32 ∨ -3 / 32 ≤ t) :
    (h.system P).IsLevel ∅ (p, t) := by
  have hd : (p, t) ∈ ((h.system P).family ∅).dom := (h.mem_dom_empty_iff (p, t)).2 ht
  refine ⟨hd, hd, ?_⟩
  rintro _ _ ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ x hx y
  have hU : shellMap r (x, t) ∈ U := hx.1.1.1.2
  have hs : shellMap r (x, t) ∈ E.surface.carrier := ((h.mem_family_empty_iff (p, t) x).1 hx.2).2
  obtain ⟨a, ha⟩ := h.surjective_horizontal (z := (x, t)) ht hg hU hs hr y.swap
  refine ⟨a, ?_⟩
  show fderiv ℝ ((h.reading P).pulled g) ((p, t), x) (0, a) = y
  rw [h.fderiv_pulled_horizontal ht hg hU]
  simp only [fderiv_shellMap_horizontal r (z := (x, t)) ht] at ha
  rw [ha, Prod.swap_swap]

/-- A link of space parametrises a level with unscaled space over which frames of the surface
point outwards and along its velocity. -/
theorem isLevelLink_of_frames (p : P) {t : ℝ} (ht : -1 < t) (hσ : shellScale t = 1)
    {N : SpaceLink} (hN : ∀ x, x ∈ N.2.carrier ↔ shellMap r (x, t) ∈ E.surface.carrier)
    (hfr : ∀ i s, ∃ f ∈ E.surface.frames, f.1.proj = shellMap r (N.2 i s, t) ∧
      0 < ⟪(skyPoint (N.2 i s) : E4), vec f.1⟫ ∧ ∃ κ : ℝ, 0 < κ ∧
        vec f.2 = κ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) (N.2 i s) (deriv (N.2 i) s)) :
    ((h.system P).family ∅).IsLevelLink (p, t) N := by
  refine ⟨Set.ext fun x => (hN x).trans ?_, ?_⟩
  · exact ⟨fun hx => (h.mem_family_empty_iff (p, t) x).2 ⟨ht, hx⟩,
      fun hx => ((h.mem_family_empty_iff (p, t) x).1 hx).2⟩
  rintro _ _ ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ i s hx a b ha hb
  have hU : shellMap r (N.2 i s, t) ∈ U := hx.1.1.2
  change fderiv ℝ ((h.reading P).pulled g) _ _ = _ at ha hb
  rw [h.fderiv_pulled_horizontal ht hg hU, hσ, inv_one, one_smul, one_smul] at ha hb
  obtain ⟨f, hf, hfp, hv, κ, hκ, hm⟩ := hfr i s
  refine planeDet_pos_of_frame hg hf (hfp ▸ hU) hv (h.weight_pos (shellTime_mem_Icc t)) hκ hm ?_ ?_
  · rw [hfp, ← Prod.swap_swap (fderiv ℝ g _ _), ha]
    rfl
  · rw [hfp, ← Prod.swap_swap (fderiv ℝ g _ _), hb]
    rfl

/-- **From `-3/4` to the first rest the levels are the first link.** -/
theorem isLevelLink_inner (hK : IsSkyImage K L) (p : P) {t : ℝ}
    (ht : t ∈ Icc (-3 / 4 : ℝ) (-21 / 32)) : ((h.system P).family ∅).IsLevelLink (p, t) L := by
  refine h.isLevelLink_of_frames p (by linarith [ht.1]) (shellScale_of_ge ht.1) (fun x => ?_)
    fun i s => ?_
  · rw [h.shellMap_mem_iff_of_le ht.2, shellScale_of_ge ht.1, inv_one, one_smul]
  obtain ⟨f, hf, hfp, hv, hm⟩ :=
    exists_frame_of_crosses (E.crosses' ()) hK h.radius_pos h.ball_eq i s
  refine ⟨f, hf, ?_, hv, hm⟩
  rw [hfp, shellMap, shellTime_of_le ht.2, shellScale_of_ge ht.1, inv_one, one_smul]
  ring_nf

/-- **From the second rest on the levels are the second link.** -/
theorem isLevelLink_outer (hT : IsSkyImage T M) (p : P) {t : ℝ} (ht : -3 / 32 ≤ t) :
    ((h.system P).family ∅).IsLevelLink (p, t) M := by
  refine h.isLevelLink_of_frames p (by linarith) (shellScale_of_ge (by linarith))
    (fun x => (h.shellMap_mem_iff_of_ge (z := (x, t)) ht).symm) fun i s => ?_
  obtain ⟨f, hf, hfp, hv, hm⟩ := exists_frame_of_crosses E.crosses_standard' hT one_pos
    (fun q _ => (one_smul ℝ q).symm) i s
  refine ⟨f, hf, ?_, hv, hm⟩
  rw [hfp, shellMap, shellTime_of_ge ht, shellScale_of_ge (by linarith)]
  simp

/-- **The slab through the shell is the cobordism**, up to a sign, and exactly for a product. -/
theorem exists_sign_pathMap {k : Type} [Field k] {A : SpaceTheory k} (hA : A.SignBlind)
    (hK : IsSkyImage K L) (hT : IsSkyImage T M) (p : P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (hle : (-3 / 4 : ℝ) ≤ τ) (h₀ : (h.system P).IsLevel ∅ (p, -3 / 4))
    (h₁ : (h.system P).IsLevel ∅ (p, τ)) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ (IsProductOver S → s = 1) ∧ ∀ n,
      A.pathMap ((h.system P).isTransversal_slabPath hle h₀ h₁)
        (by rw [slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩)
        (by rw [slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])) n =
          s • A.map S n := by
  set γ := slabPath p (-3 / 4) τ
  have hT' := (h.system P).isTransversal_slabPath hle h₀ h₁
  have hL : ((h.system P).family ∅).IsLevelLink (γ 0) L := by
    simp only [γ, slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩
  have hM : ((h.system P).family ∅).IsLevelLink (γ 1) M := by
    simp only [γ, slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hT' hL hM
  obtain ⟨τ₀, h00, h01, -, hmono, hsplit, hr0, hr1, hτ₀, hS⟩ := LevelFamily.exists_profile S
  set W := LevelFamily.ofCobordism S
  set θ : ℝ → ℝ := fun u => shellTime (slabHeight (-3 / 4) τ u)
  have hθs : ContDiff ℝ ∞ θ := contDiff_shellTime.comp (contDiff_slabHeight _ _)
  have hθ0 : ∀ u ≤ (1 / 8 : ℝ), θ u = 0 := fun u hu => by
    simp only [θ, slabHeight, restProfile_of_le hu]
    exact shellTime_of_le (by linarith)
  have hθ1 : ∀ u, (7 / 8 : ℝ) ≤ u → θ u = 1 := fun u hu => by
    simp only [θ, slabHeight, restProfile_of_ge hu]
    exact shellTime_of_ge (by linarith [hτ.1])
  have hreg : ∀ u c, (u < (1 / 2 : ℝ) ∧ c = 0) ∨ (1 / 2 < u ∧ c = 1) → W.IsRegular c :=
    fun u c hc => hc.elim (fun hc => hc.2 ▸ hr0) fun hc => hc.2 ▸ hr1
  have hθT : W.IsTransversal θ := LevelFamily.isTransversal_of_deriv hθs
    ⟨1 / 8, by norm_num, fun t ht => by rw [hθ0 t ht.le, hθ0 0 (by norm_num)],
      fun t ht => by rw [hθ1 t (by linarith), hθ1 1 (by norm_num)]⟩ (fun _ => mem_univ _)
    fun t => (deriv_shellTime_slabHeight hτ t).2.imp id (hreg t (θ t))
  have hθL : W.IsLevelLink (θ 0) L := by
    rw [hθ0 0 (by norm_num), ← h00]
    exact hS.isLevelLink_zero hτ₀
  have hθM : W.IsLevelLink (θ 1) M := by
    rw [hθ1 1 (by norm_num), ← h01]
    exact hS.isLevelLink_one hτ₀
  obtain ⟨S'', hS''⟩ := LevelFamily.exists_pathCobordism hθT hθL hθM
  have hiso : S''.IsotopicB S := by
    set H : ℝ → ℝ → ℝ := fun u t => (1 - u) * θ t + u * τ₀ t
    have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hθs.comp contDiff_snd)).add
        (contDiff_fst.mul (hτ₀.1.comp contDiff_snd))
    obtain ⟨ε, hε, he0, he1⟩ := hτ₀.2.1
    have hends : ∀ u t, (t < min ε (1 / 8) → H u t = H 0 0) ∧
        (1 - min ε (1 / 8) < t → H u t = H 0 1) := fun u t => ⟨fun ht => by
      simp only [H, hθ0 t (ht.le.trans (min_le_right _ _)), hθ0 0 (by norm_num),
        he0 t (ht.trans_le (min_le_left _ _)), h00]
      ring, fun ht => by
      simp only [H, hθ1 t (by linarith [min_le_right ε (1 / 8)]), hθ1 1 (by norm_num),
        he1 t (by linarith [min_le_left ε (1 / 8)]), h01]
      ring⟩
    have hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u) := by
      rintro u ⟨hu0, hu1⟩
      rcases hu0.eq_or_lt with rfl | hu0'
      · simpa [H] using hθT
      rcases hu1.eq_or_lt with rfl | hu1'
      · simpa [H] using hτ₀
      refine LevelFamily.isTransversal_of_deriv ((contDiff_const.mul hθs).add
        (contDiff_const.mul hτ₀.1)) ⟨min ε (1 / 8), lt_min hε (by norm_num), fun t ht => ?_,
          fun t ht => ?_⟩ (fun _ => mem_univ _) fun t => ?_
      · exact ((hends u t).1 ht).trans ((hends u 0).1 (lt_min hε (by norm_num))).symm
      · exact ((hends u t).2 ht).trans ((hends u 1).2 (by
          linarith [lt_min hε (show (0 : ℝ) < 1 / 8 by norm_num)])).symm
      · have hd : deriv (fun t => (1 - u) * θ t + u * τ₀ t) t =
            (1 - u) * deriv θ t + u * deriv τ₀ t :=
          (((hθs.differentiable (by simp) t).hasDerivAt.const_mul (1 - u)).add
            ((hτ₀.1.differentiable (by simp) t).hasDerivAt.const_mul u)).deriv
        obtain ⟨hθd, hθc⟩ := deriv_shellTime_slabHeight hτ t
        rcases hθc with hp | hθc
        · left
          rw [hd]
          exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1') (hθd.lt_of_ne (Ne.symm hp)))
            (mul_nonneg hu0 (hmono t))).ne'
        rcases hsplit t with hp | hτc
        · left
          rw [hd]
          exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu1) hθd)
            (mul_pos hu0' ((hmono t).lt_of_ne (Ne.symm hp)))).ne'
        right
        rcases hθc with ⟨hθt, hθv⟩ | ⟨hθt, hθv⟩ <;> rcases hτc with ⟨hτt, hτv⟩ | ⟨hτt, hτv⟩
        · show W.IsRegular ((1 - u) * θ t + u * τ₀ t)
          rw [show θ t = 0 from hθv, hτv]; simpa using hr0
        · linarith
        · linarith
        · show W.IsRegular ((1 - u) * θ t + u * τ₀ t)
          rw [show θ t = 1 from hθv, hτv]; simpa using hr1
    have hH0 : H 0 = θ := by funext t; simp [H]
    have hH1 : H 1 = τ₀ := by funext t; simp [H]
    exact LevelFamily.isotopicB_of_homotopy hH hW ⟨_, lt_min hε (by norm_num), hends⟩ S'' S
      (hH0.symm ▸ hS'') (hH1.symm ▸ hS)
  have hcar : S'.carrier = S''.carrier := by
    rw [hS'.1, hS''.1]
    ext ⟨x, u⟩
    have hge : (-3 / 4 : ℝ) ≤ slabHeight (-3 / 4) τ u :=
      le_add_of_nonneg_right (mul_nonneg (restProfile_mem_Icc u).1 (sub_nonneg.2 hle))
    simp only [mem_ofPred_eq, pathPoint, W, LevelFamily.mem_carrier_ofCobordism]
    rw [congrFun (slabPath_eq p (-3 / 4) τ) u,
      h.mem_family_empty_iff, h.shellMap_mem_iff, shellScale_of_ge hge, inv_one, one_smul]
    exact and_iff_right (show -1 < slabHeight (-3 / 4) τ u by linarith)
  obtain ⟨s, hs, hsS⟩ := hA S' S'' hcar
  have hmap : A.map S'' = A.map S := A.map_isotopic' _ _ hiso
  by_cases hprod : IsProductOver S
  · refine ⟨1, Or.inl rfl, fun _ => rfl, fun n => ?_⟩
    rw [A.pathMap_eq hT' hL hM hS', one_smul, A.map_isotopic' S' S]
    refine IsProductOver.isotopicB (fun t x => ?_) hprod
    rw [hcar, hS''.1]
    exact hprod _ x
  · refine ⟨s, hs, fun hp => absurd hp hprod, fun n => ?_⟩
    rw [A.pathMap_eq hT' hL hM hS', hsS, hmap]

/-- At and below a height of the cap nothing lies off the ball of the cone point. -/
theorem notMem_family_univ {p : P} {a : ℝ} (ha : (p, a) ∈ ((h.system P).sect ()).dom) {s : ℝ}
    (hs : s ≤ a) (x : R3) : ((p, s), x) ∉ ((h.system P).family Finset.univ).carrier := by
  rintro ⟨hx, haway⟩
  have hs1 : -1 < s := hx.1
  have hcap : a < -1 + (h.reading P).toConed.capOf p := ha.2
  obtain ⟨h8, h8'⟩ := (h.reading P).toConed.capOf_le p
  have hR := surfaceBound_nonneg S
  set c := (h.reading P).toConed.capOf p
  change 8 * c ≤ 1 / 8 at h8
  change 8 * c ≤ 1 / 8 * (1 + surfaceBound S)⁻¹ at h8'
  have hn := h.norm_le_of_mem (z := (x, s)) hs1 hx.2
  rw [shellScale_of_le (show s ≤ -7 / 8 by linarith)] at hn
  have hc : 64 * c * (1 + surfaceBound S) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h8' (show 0 ≤ 1 + surfaceBound S by linarith)
    rw [mul_assoc (1 / 8 : ℝ), inv_mul_cancel₀ (show 1 + surfaceBound S ≠ 0 by linarith)] at this
    linarith
  have hd : (1 / 8 : ℝ) ≤ dist (x, s) ((0 : R3), (-1 : ℝ)) := haway () (Finset.mem_univ _)
  rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - -1)] at hd
  rcases le_max_iff.1 hd with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_right (show s + 1 ≤ c by linarith) hR]
  · linarith

end IsShellOver

end Lasagna.GlTwo

end
