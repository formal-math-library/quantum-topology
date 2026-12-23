/-
The left parts of the levels over one column and over both.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Lift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions

/-!
# From one column to both

Left of the axis the cuts over one column and over both agree, and so do the surgery maps.  A
diffeomorphism of the level over one column that is the identity right of the line at `-1/32`
gives one of the level over both.

## Main definitions

* `HandleCalculus.Calculus.planeCoord`: the coordinate in which the circles are points.

## Main results

* `HandleCalculus.Calculus.planeCoord_mem_iff`, `HandleCalculus.Calculus.apply_eq_of_left`: the
  surgery maps agree on the left.
* `HandleCalculus.Calculus.exists_leftExtension`: the diffeomorphism of the second level.
* `HandleCalculus.Calculus.exists_lifted_family`: families of tubes change levels.
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump cutFun)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The coordinate of a point of the sphere in the plane of the centres. -/
def planeCoord (A : E4 ≃ₗᵢ[ℝ] E4) (q : SphereThree) : ℂ :=
  (1 / 2 : ℝ) • secondCoord (A.symm q.1)

variable {k : ℕ}

/-- Left of the axis the right centres are further away than the radius of a hole. -/
theorem holeRadius_le_of_left {w : ℂ} (hw : w.re < 0) (l : Fin k) :
    holeRadius k ≤ ‖w - ⟨1 / 8, rowHeight k l⟩‖ := by
  have h := Complex.abs_re_le_norm (w - ⟨1 / 8, rowHeight k l⟩)
  rw [Complex.sub_re, abs_of_nonpos (by dsimp only; linarith)] at h
  linarith [(holeRadius_mem k).2]

/-- Left of the axis both cuts agree. -/
theorem columnCut_pairCentre_eq {p : E4} (hp : (secondCoord p).re < 0) :
    columnCut k (pairCentre k) p = columnCut k (rowCentre k) p := by
  simp only [columnCut, cutFun, pairCentre, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_zero (f := fun l : Fin k => bump _ _ (‖secondCoord p - ⟨1 / 8, _⟩‖ ^ 2))
    (fun l _ => HollowCut.bump_eq_zero (pow_le_pow_left₀ (holeRadius_mem k).1.le
      (holeRadius_le_of_left hp l) 2)), add_zero]

variable {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier}
  {σ : Fin k → ℝ × ℂ → Y.carrier} {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4}
  {ψ₂ : SphereThree → Y₂.carrier} {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}
  (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m)
  (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)

/-- The points of the circles, read in the plane. -/
theorem mem_sphereImage_iff {n : ℕ} {c : Fin n → ℂ}
    (hc : IsCircleSystem A (unitCentre c) (√(holeRadius k ^ 2) / (1 / 2))) (q : SphereThree) :
    q ∈ (roundFramedLink hc).toLink.sphereImage ↔ ∃ i, planeCoord A q = c i := by
  rw [mem_sphereImage_roundFramedLink_iff]
  refine exists_congr fun i => ?_
  rw [planeCoord, unitCentre, eq_inv_smul_iff₀ (by norm_num)]

/-- Left of the axis both links have the same points. -/
theorem planeCoord_mem_iff {q : SphereThree} (hq : (planeCoord A q).re < 0) :
    q ∈ (roundFramedLink h₂.circles).toLink.sphereImage ↔
      q ∈ (roundFramedLink h.circles).toLink.sphereImage := by
  rw [mem_sphereImage_iff, mem_sphereImage_iff]
  refine ⟨fun ⟨i, e⟩ => ?_, fun ⟨l, e⟩ => ⟨Fin.castAdd k l, e.trans (Fin.append_left ..).symm⟩⟩
  obtain ⟨a, l, hal, e'⟩ := pairCentre_eq i
  rcases hal with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨l, e.trans e'⟩
  · rw [e, e'] at hq
    norm_num at hq

/-- The surgery map keeps the side of the axis. -/
theorem IsColumnLevel.re_neg_iff {n : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k c Y j A ψ σ α β m) (hre : ∀ i, |(c i).re| = 1 / 8) {q : SphereThree}
    (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage) :
    (secondCoord (j (ψ q))).re < 0 ↔ (planeCoord A q).re < 0 := by
  have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = planeCoord A q := by
    apply Complex.ext <;> simp [secondCoord, planeCoord]
  rw [h.apply q hq, holeMap, Kirby.Straightening.secondCoord_join, hsec]
  obtain ⟨hr, hr'⟩ := holeRadius_mem k
  by_cases hnear : ∃ i, ‖planeCoord A q - c i‖ ^ 2 ≤ holeRadius k ^ 2
  · obtain ⟨i, hi⟩ := hnear
    have hpos : 0 < ‖planeCoord A q - c i‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (h.ne_centre hq i)))
    have hle := (isHoleSystem_of_isCutData h.cutData).norm_sq_holePush_le h.radial.eq_self
      h.radial.strictMono hi hpos (by
        have := h.radial.strictMono hpos
        rw [h.radial.map_zero] at this
        exact ((by positivity : 0 < holeRadius k ^ 2 / 4).trans this).le)
    have h1 := Complex.abs_re_le_norm (holePush α c (planeCoord A q) - c i)
    have h2 := (sq_le_sq₀ (norm_nonneg _) hr.le).1 hle
    have h3 := Complex.abs_re_le_norm (planeCoord A q - c i)
    have h4 := (sq_le_sq₀ (norm_nonneg _) hr.le).1 hi
    rw [Complex.sub_re] at h1 h3
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.1 (hre i) with h5 | h5 <;>
      constructor <;> intro _ <;> linarith [abs_le.1 (h1.trans h2), abs_le.1 (h3.trans h4)]
  · simp only [not_exists, not_le] at hnear
    rw [holePush_eq_self h.radial.eq_self (fun i => (hnear i).le) (pow_pos hr 2)]

/-- The centres of the left column have abscissa `-1/8`. -/
theorem abs_re_rowCentre (l : Fin k) : |(rowCentre k l).re| = 1 / 8 := by norm_num [rowCentre]

/-- The centres of both columns have abscissa `±1/8`. -/
theorem abs_re_pairCentre (i : Fin (k + k)) : |(pairCentre k i).re| = 1 / 8 := by
  obtain ⟨a, l, ha, e⟩ := pairCentre_eq i
  rw [e]
  rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

include h h₂

/-- **Left of the axis the surgery maps agree**, and they stay there. -/
theorem apply_eq_of_left {q : SphereThree}
    (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage) (hw : (planeCoord A q).re < 0) :
    j₂ (ψ₂ q) = j (ψ q) ∧ (secondCoord (j (ψ q))).re < 0 := by
  have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = planeCoord A q := by
    apply Complex.ext <;> simp [secondCoord, planeCoord]
  have hq₂ : q ∉ (roundFramedLink h₂.circles).toLink.sphereImage := fun e =>
    hq ((planeCoord_mem_iff h h₂ hw).1 e)
  have hr := (holeRadius_mem k).1
  have hν : ∀ l, holeRadius k ^ 2 ≤ ‖planeCoord A q - ⟨1 / 8, rowHeight k l⟩‖ ^ 2 := fun l =>
    pow_le_pow_left₀ hr.le (holeRadius_le_of_left hw l) 2
  constructor
  · rw [h₂.apply q hq₂, h.apply q hq, holeMap, holeMap, hsec]
    have hpush : holePush α (pairCentre k) (planeCoord A q) =
        holePush α (rowCentre k) (planeCoord A q) := by
      simp only [holePush, pairCentre, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      refine congrArg _ (add_eq_left.2 (Finset.sum_eq_zero fun l _ => ?_))
      rw [h.radial.eq_self _ (hν l), div_self ((pow_pos hr 2).trans_le (hν l)).ne',
        Real.sqrt_one, sub_self, zero_smul]
    rw [holeFactor, holeFactor, hpush]
    simp only [pairCentre, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    rw [Finset.prod_eq_one (s := Finset.univ) (f := fun l : Fin k => if
      ‖planeCoord A q - ⟨1 / 8, rowHeight k l⟩‖ ^ 2 < holeRadius k ^ 2 then _ else (1 : ℝ))
      fun l _ => if_neg (not_lt.2 (hν l)), mul_one]
  · exact (h.re_neg_iff abs_re_rowCentre hq).2 hw

/-- A point of the level over one column left of the axis is one of the level over both. -/
theorem exists_eq_of_left {y : Y.carrier} (hy : (secondCoord (j y)).re < 0) :
    ∃ y₂, j₂ y₂ = j y := by
  have hy0 : columnCut k (rowCentre k) (j y) = 0 := h.isLevelCopy.2.2.1.subset (mem_range_self y)
  exact h₂.isLevelCopy.2.2.1.symm.subset
    (show columnCut k (pairCentre k) (j y) = 0 from (columnCut_pairCentre_eq hy).trans hy0)

/-- A point of the level over both left of the axis is one of the level over one column. -/
theorem exists_eq_of_left' {y₂ : Y₂.carrier} (hy : (secondCoord (j₂ y₂)).re < 0) :
    ∃ y, j y = j₂ y₂ := by
  have hy0 : columnCut k (pairCentre k) (j₂ y₂) = 0 :=
    h₂.isLevelCopy.2.2.1.subset (mem_range_self y₂)
  exact h.isLevelCopy.2.2.1.symm.subset
    (show columnCut k (rowCentre k) (j₂ y₂) = 0 from (columnCut_pairCentre_eq hy).symm.trans hy0)

/-- **A diffeomorphism fixed on the right extends** to the level over both columns. -/
theorem exists_leftExtension (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → φ y = y) :
    ∃ φ₂ : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier,
      (∀ y₂, -(1 / 32) ≤ (secondCoord (j₂ y₂)).re → φ₂ y₂ = y₂) ∧
        ∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (φ₂ y₂) = j (φ y) := by
  classical
  have : Nonempty Y.carrier := ⟨ψ SphereThree.northPole⟩
  have : Nonempty Y₂.carrier := ⟨ψ₂ SphereThree.northPole⟩
  have hN₁ : (columnNode k (rowCentre k)).IsRegular := isRegular_cut h.cutData
  have hN₂ : (columnNode k (pairCentre k)).IsRegular := isRegular_cut h₂.cutData
  have hcont : Continuous fun y₂ => (secondCoord (j₂ y₂)).re := Complex.continuous_re.comp
    (Kirby.DottedCircle.contDiff_secondCoord.continuous.comp h₂.isLevelCopy.1.continuous)
  have hb : ∀ (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier),
      (∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → f y = y) → ∀ y, (secondCoord (j y)).re < 0 →
        (secondCoord (j (f y))).re < 0 := fun f hf y hy => by
    rcases le_or_gt (-(1 / 32)) (secondCoord (j (f y))).re with h' | h'
    · have e : f y = y := f.injective (hf _ h')
      rw [e]
      exact hy
    · linarith
  let F : (Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) → Y₂.carrier → Y₂.carrier := fun f y₂ =>
    if (secondCoord (j₂ y₂)).re < 0 then invFun j₂ (j (f (invFun j (j₂ y₂)))) else y₂
  have key : ∀ (f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier),
      (∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → f y = y) →
      (∀ y₂, -(1 / 32) ≤ (secondCoord (j₂ y₂)).re → F f y₂ = y₂) ∧
      (∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (F f y₂) = j (f y)) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ (F f) := fun f hf => by
    have h1 : ∀ y₂, -(1 / 32) ≤ (secondCoord (j₂ y₂)).re → F f y₂ = y₂ := fun y₂ hy => by
      by_cases hlt : (secondCoord (j₂ y₂)).re < 0
      · obtain ⟨y, e⟩ := exists_eq_of_left' h h₂ hlt
        show (if _ then _ else _) = _
        rw [if_pos hlt, ← e, leftInverse_invFun h.isLevelCopy.2.1.injective, hf y (e ▸ hy), e,
          leftInverse_invFun h₂.isLevelCopy.2.1.injective]
      · exact if_neg hlt
    refine ⟨h1, fun y y₂ hy e => ?_, ?_⟩
    · show j₂ (if _ then _ else _) = _
      rw [if_pos (e ▸ hy), e, leftInverse_invFun h.isLevelCopy.2.1.injective]
      exact invFun_eq (exists_eq_of_left h h₂ (hb f hf y hy))
    · intro y₂
      rcases lt_or_ge (secondCoord (j₂ y₂)).re 0 with hlt | hge
      · have hU : IsOpen {z : Y₂.carrier | (secondCoord (j₂ z)).re < 0} :=
          isOpen_lt hcont continuous_const
        have h2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun j ∘ j₂)
            {z | (secondCoord (j₂ z)).re < 0} :=
          h.isLevelCopy.contMDiffOn_invFun hN₁ h₂.isLevelCopy.1.contMDiffOn fun z hz => by
            obtain ⟨y, e⟩ := exists_eq_of_left' h h₂ hz
            exact h.isLevelCopy.2.2.1.subset ⟨y, e⟩
        have h3 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun j₂ ∘ fun z => j (f (invFun j (j₂ z))))
            {z | (secondCoord (j₂ z)).re < 0} := by
          refine h₂.isLevelCopy.contMDiffOn_invFun hN₂
            (h.isLevelCopy.1.comp_contMDiffOn (f.contMDiff.comp_contMDiffOn h2)) fun z hz => ?_
          obtain ⟨y, e⟩ := exists_eq_of_left' h h₂ hz
          show j (f (invFun j (j₂ z))) ∈ (columnNode k (pairCentre k)).level
          rw [← e, leftInverse_invFun h.isLevelCopy.2.1.injective]
          obtain ⟨z', hz'⟩ := exists_eq_of_left h h₂ (hb f hf y (e.symm ▸ hz))
          exact h₂.isLevelCopy.2.2.1.subset ⟨z', hz'⟩
        exact (h3.contMDiffAt (hU.mem_nhds hlt)).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds hlt) fun z hz => if_pos hz)
      · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
          ((isOpen_lt continuous_const hcont).mem_nhds
            (show -(1 / 32) < (secondCoord (j₂ y₂)).re by linarith)) fun z hz => h1 z hz.le)
  have hφ' : ∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → φ.symm y = y := fun y hy => by
    conv_lhs => rw [← hφ y hy]
    exact φ.symm_apply_apply y
  have inv : ∀ f g : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      (∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → f y = y) →
      (∀ y, -(1 / 32) ≤ (secondCoord (j y)).re → g y = y) → (∀ y, g (f y) = y) →
        LeftInverse (F g) (F f) := fun f g hf hg hgf y₂ => by
    obtain ⟨hf1, hf2, -⟩ := key f hf
    obtain ⟨hg1, hg2, -⟩ := key g hg
    rcases le_or_gt (-(1 / 32)) (secondCoord (j₂ y₂)).re with hy | hy
    · rw [hf1 _ hy, hg1 _ hy]
    · obtain ⟨y, e⟩ := exists_eq_of_left' h h₂ (y₂ := y₂) (by linarith)
      have hy' : (secondCoord (j y)).re < 0 := by rw [e]; linarith
      refine h₂.isLevelCopy.2.1.injective ?_
      rw [hg2 _ _ (hb f hf y hy') (hf2 y y₂ hy' e.symm), hgf, e]
  exact ⟨⟨⟨F φ, F φ.symm, inv φ φ.symm hφ hφ' φ.symm_apply_apply,
    inv φ.symm φ hφ' hφ φ.apply_symm_apply⟩, (key φ hφ).2.2, (key φ.symm hφ').2.2⟩,
    (key φ hφ).1, (key φ hφ).2.1⟩

/-- The image of space less the circles is the same left of the axis. -/
theorem mem_exteriorImage_iff_of_left {y : Y.carrier} {y₂ : Y₂.carrier} (e : j₂ y₂ = j y)
    (hy : (secondCoord (j y)).re < 0) :
    y₂ ∈ exteriorImage (roundFramedLink h₂.circles) ψ₂ ↔
      y ∈ exteriorImage (roundFramedLink h.circles) ψ := by
  have out : ∀ (F : Canon.SpatialFramedLink) (x : EuclideanSpace ℝ (Fin 3)),
      Canon.toSphereThree x ∈ F.toLink.sphereImage ↔ x ∈ F.toLink.image := fun F x =>
    Canon.toSphereThree_injective.mem_set_image
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun ⟨x, hx, hxy⟩ => ?_⟩
  · have hq : Canon.toSphereThree x ∉ (roundFramedLink h₂.circles).toLink.sphereImage :=
      (out _ x).not.2 hx
    have hw : (planeCoord A (Canon.toSphereThree x)).re < 0 :=
      (h₂.re_neg_iff abs_re_pairCentre hq).1
        (by rw [show ψ₂ (Canon.toSphereThree x) = y₂ from hxy, e]; exact hy)
    have hq' := fun hm => hq ((planeCoord_mem_iff h h₂ hw).2 hm)
    refine ⟨x, fun hm => hq' ((out _ x).2 hm), h.isLevelCopy.2.1.injective ?_⟩
    rw [← e, ← hxy]
    exact (apply_eq_of_left h h₂ hq' hw).1.symm
  · have hq : Canon.toSphereThree x ∉ (roundFramedLink h.circles).toLink.sphereImage :=
      (out _ x).not.2 hx
    have hw : (planeCoord A (Canon.toSphereThree x)).re < 0 :=
      (h.re_neg_iff abs_re_rowCentre hq).1
        (by rw [show ψ (Canon.toSphereThree x) = y from hxy]; exact hy)
    refine ⟨x, fun hm => hq ((planeCoord_mem_iff h h₂ hw).1 ((out _ x).2 hm)),
      h₂.isLevelCopy.2.1.injective ?_⟩
    rw [e, ← hxy]
    exact (apply_eq_of_left h h₂ hq hw).1

/-- The extension carries sets on the left given in the coordinates as the diffeomorphism does. -/
theorem image_eq_of_left {φ : Y.carrier → Y.carrier}
    {φ₂ : Y₂.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y₂.carrier}
    (hφ₂ : ∀ y y₂, (secondCoord (j y)).re < 0 → j₂ y₂ = j y → j₂ (φ₂ y₂) = j (φ y))
    {P P' : ℂ → Prop} (hP : ∀ w, P w → w.re < 0) (hP' : ∀ w, P' w → w.re < 0)
    (himage : φ '' {y | P (secondCoord (j y))} = {y | P' (secondCoord (j y))}) :
    φ₂ '' {y | P (secondCoord (j₂ y))} = {y | P' (secondCoord (j₂ y))} := by
  refine Subset.antisymm ?_ fun z (hz : P' _) => ?_
  · rintro _ ⟨z, hz : P _, rfl⟩
    obtain ⟨y, e⟩ := exists_eq_of_left' h h₂ (hP _ hz)
    show P' (secondCoord (j₂ (φ₂ z)))
    rw [hφ₂ y z (e ▸ hP _ hz) e.symm]
    exact himage.subset ⟨y, show P _ from e ▸ hz, rfl⟩
  · obtain ⟨y', e'⟩ := exists_eq_of_left' h h₂ (hP' _ hz)
    obtain ⟨y, hy, rfl⟩ := himage.symm.subset (show P' (secondCoord (j y')) from e' ▸ hz)
    obtain ⟨w, e⟩ := exists_eq_of_left h h₂ (hP _ hy)
    exact ⟨w, show P _ from e.symm ▸ hy,
      h₂.isLevelCopy.2.1.injective ((hφ₂ y w (hP _ hy) e).trans e')⟩

omit h h₂ in
/-- Families of tubes in one column level are families in another whose level holds them. -/
theorem exists_lifted_family {n n' d : ℕ} {c : Fin n → ℂ} {c' : Fin n' → ℂ}
    {Y Y' : ClosedOrientedManifold 3} {j : Y.carrier → E4} {j' : Y'.carrier → E4}
    {ψ : SphereThree → Y.carrier} {ψ' : SphereThree → Y'.carrier}
    {σ : Fin n → ℝ × ℂ → Y.carrier} {σ' : Fin n' → ℝ × ℂ → Y'.carrier}
    (h : IsColumnLevel k c Y j A ψ σ α β m) (h' : IsColumnLevel k c' Y' j' A ψ' σ' α β m)
    {H : ℝ → Fin d → ℝ × ℂ → Y.carrier}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, Cerf.IsTubes (H u)) (hmem : ∀ u i p, ∃ y', j' y' = j (H u i p)) :
    ∃ H' : ℝ → Fin d → ℝ × ℂ → Y'.carrier,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H' q.1 i q.2) ∧
      (∀ u, Cerf.IsTubes (H' u)) ∧ ∀ u i p, j' (H' u i p) = j (H u i p) := by
  have hN := isRegular_cut h'.cutData
  have hlev : ∀ u i p, j (H u i p) ∈ (columnNode k c').level := fun u i p => by
    obtain ⟨y', e⟩ := hmem u i p
    exact h'.isLevelCopy.2.2.1.subset ⟨y', e⟩
  choose S hS hjS using fun i => h'.isLevelCopy.exists_lift hN
    (J := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (h.isLevelCopy.1.comp (hH i))
    fun q => hlev q.1 i q.2
  refine ⟨fun u i p => S i (u, p), hS, fun u => h'.isLevelCopy.isTubes hN ?_,
    fun u i p => hjS i (u, p)⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := h.isLevelCopy.isTubeSystem (hHt u)
  have e : (fun i p => j' (S i (u, p))) = fun i p => j (H u i p) :=
    funext fun i => funext fun p => hjS i (u, p)
  rw [e]
  exact ⟨h1, h2, h3, h4, hlev u⟩

end HandleCalculus.Calculus

end
