/-
The strips between two circles in the plane without two points.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.IndexUnique
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Mobius
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenParts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.PuncturedPlane

/-!
# Strips between two circles

In the plane without `-2` and `2` the circles with the centres `-1` and `1` through `i` and `-i`
bound one lens.  The holomorphic strips between them are the constants at the two corners and the
translates of one bigon from `-i` to `i`, and all are cut out transversally.

## Main definitions

* `FurtherNotions.KahlerFloer.Lens.plane`, `FurtherNotions.KahlerFloer.Lens.circle`: the circles.
* `FurtherNotions.KahlerFloer.Lens.bigon`: the bigon.

## Main results

* `FurtherNotions.KahlerFloer.Lens.strips`: the strips.
* `FurtherNotions.KahlerFloer.Lens.isCutOutWithIndex_corner`,
  `FurtherNotions.KahlerFloer.Lens.isCutOutWithIndex_bigon`: their indices.
-/

open Complex Set Metric HeegaardFloer EmbeddedKahler FarFloer.Sutured PlaneModel SeidelSmith
open FloerAnalysis.Orientation (single)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-- A strip of an open subset that is cut out is cut out in the whole space. -/
theorem isCutOutWithIndex_inclDisk {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {W : TopologicalSpace.Opens X} {Tα Tβ : Set X}
    {x y : W} {φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) x y}
    {u : C(closedBall (0 : ℂ) 1, W)} {n : ℕ} (h : IsCutOutWithIndex (restrictPath W J) φ u n) :
    IsCutOutWithIndex J (inclClass W φ) (inclDisk u) n := by
  obtain ⟨r, b, hr, hm, hl, hb₁, hb₂, hb⟩ := h
  refine ⟨inclRep r, b, isOver_inclRep hr, fun q hq => ?_, (isLinearization_inclRep J).2 hl, hb₁,
    hb₂, hb⟩
  exact (congrArg Subtype.val (hm q hq)).trans
    (MaslovTransport.diskExtension_comp (inclMap W) u _).symm

/-- The plane without `2` and `-2`. -/
def plane : TopologicalSpace.Opens (Fin 1 → ℂ) where
  carrier := {ζ | ζ 0 ≠ 2 ∧ ζ 0 ≠ -2}
  is_open' := (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
    (isOpen_ne_fun (continuous_apply 0) continuous_const)

/-- The circle with the centre `σ` through `i` and `-i`, where `σ` is `1` or `-1`. -/
def circle (σ : ℝ) : Set plane := {ζ | power σ (ζ.1 0) = 0}

/-- The corner `-i`. -/
def bottom : plane := ⟨fun _ => -I, fun h => by simpa using congrArg re h,
  fun h => by simpa using congrArg re h⟩

/-- The corner `i`. -/
def top : plane := ⟨fun _ => I, fun h => by simpa using congrArg re h,
  fun h => by simpa using congrArg re h⟩

/-- The two circles meet in the corners. -/
theorem circle_inter_circle : circle (-1) ∩ circle 1 = {bottom, top} := by
  ext ζ
  constructor
  · rintro ⟨h1, h2⟩
    simp only [circle, power, mem_ofPred_eq] at h1 h2
    have h3 : (ζ.1 0).re = 0 := by linarith
    have h4 : ((ζ.1 0).im + 1) * ((ζ.1 0).im - 1) = 0 := by rw [h3] at h2; linarith
    rcases mul_eq_zero.1 h4 with h | h
    · refine Or.inl (Subtype.ext (funext fun k => ?_))
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [bottom, h3]) (by simp [bottom]; linarith)
    · refine Or.inr (Subtype.ext (funext fun k => ?_))
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [top, h3]) (by simp [top]; linarith)
  · rintro (rfl | rfl) <;> constructor <;> norm_num [circle, power, bottom, top]

/-- In the closed lens the transformation to the half disc is defined. -/
theorem add_ne_zero_of_power {ζ : ℂ} (h : power 1 ζ ≤ 0) : ζ + (2 - I) ≠ 0 := fun h0 => by
  rw [eq_neg_of_add_eq_zero_left h0] at h
  norm_num [power] at h

/-- The transformation carries the closed lens to the closed upper half disc. -/
theorem toHalf_mem {ζ : ℂ} (h₁ : power 1 ζ ≤ 0) (h₂ : power (-1) ζ ≤ 0) :
    ‖toHalf ζ‖ ≤ 1 ∧ 0 ≤ (toHalf ζ).im := by
  have h := add_ne_zero_of_power h₁
  have h' := normSq_pos.2 h
  have e1 := im_toHalf h
  have e2 := normSq_toHalf h
  constructor
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm]
    nlinarith
  · nlinarith

/-- **A strip of the lens is cut out when the strip of the half disc is.** -/
theorem isCutOutWithIndex_of_half {x y : plane} {u : C(closedBall (0 : ℂ) 1, plane)}
    {w : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {n : ℕ} {p q : Fin 1 → ℂ}
    (hw : ∀ z, ‖w z 0‖ ≤ 1 ∧ 0 ≤ (w z 0).im) (huw : ∀ z, (u z).1 0 = fromHalf (w z 0))
    {ψ : WhitneyClass realAxisTorus puncturedCircleTorus p q}
    (hm : w ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (Fin 1 → ℂ)) realAxisTorus
      puncturedCircleTorus p q ψ)
    (h : IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ)) ψ w n)
    (hu : IsWhitneyDisk (circle (-1)) (circle 1) x y u) :
    IsCutOutWithIndex (d := 1) (complexStructurePath plane) (Quot.mk _ ⟨u, hu⟩) u n := by
  have hH : ∀ z, w z ∈ halfPlane := fun z => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : w z 0 = -1 - 2 * I := by linear_combination I * h + (1 + w z 0) * I_sq
      have h2 := (hw z).2
      rw [h1] at h2
      norm_num at h2
    · have h2 := (hw z).2
      rw [h] at h2
      norm_num at h2
  set w' : C(closedBall (0 : ℂ) 1, halfPlane) := ⟨fun z => ⟨w z, hH z⟩, w.continuous.subtype_mk _⟩
  obtain ⟨hJ, hwd, hψ, hhol⟩ := hm
  set zp : closedBall (0 : ℂ) 1 := ⟨-I, by simp⟩
  set zq : closedBall (0 : ℂ) 1 := ⟨I, by simp⟩
  obtain rfl : w zp = p := hwd.1 _ rfl
  obtain rfl : w zq = q := hwd.2.1 _ rfl
  have hw' : IsWhitneyDisk (((↑) : halfPlane → Fin 1 → ℂ) ⁻¹' realAxisTorus)
      (((↑) : halfPlane → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) (w' zp) (w' zq) w' :=
    ⟨fun z hz => Subtype.ext (hwd.1 z hz), fun z hz => Subtype.ext (hwd.2.1 z hz), hwd.2.2.1,
      hwd.2.2.2⟩
  have h1 := isCutOutWithIndex_restrictPath (W := halfPlane) (u := w') (x := w' zp) (y := w' zq) h
    hw'
  have hα : mobius '' (((↑) : halfPlane → Fin 1 → ℂ) ⁻¹' realAxisTorus) =
      ((↑) : lensPlane → Fin 1 → ℂ) ⁻¹' {ζ | power (-1) (ζ 0) = 0} := by
    refine (mobius.toEquiv.image_eq_preimage_symm _).trans (Set.ext fun ζ => ?_)
    refine FirstPower.mem_torus_model_iff.trans ?_
    have h := im_toHalf ζ.2.1
    have h' := (normSq_pos.2 ζ.2.1).ne'
    show (toHalf (ζ.1 0)).im = 0 ↔ power (-1) (ζ.1 0) = 0
    exact ⟨fun h0 => by rw [h0] at h; linarith, fun h0 => by simpa [h0, h'] using h⟩
  have hβ : mobius '' (((↑) : halfPlane → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) =
      ((↑) : lensPlane → Fin 1 → ℂ) ⁻¹' {ζ | power 1 (ζ 0) = 0} := by
    refine (mobius.toEquiv.image_eq_preimage_symm _).trans (Set.ext fun ζ => ?_)
    refine FirstPower.mem_torus_model_iff.trans ?_
    have h := normSq_toHalf ζ.2.1
    have h' := (normSq_pos.2 ζ.2.1).ne'
    show ‖toHalf (ζ.1 0)‖ = 1 ∧ toHalf (ζ.1 0) ≠ -I ↔ power 1 (ζ.1 0) = 0
    refine ⟨fun h0 => ?_, fun h0 => ⟨?_, (mobius.symm ζ).2.2⟩⟩
    · rw [← Complex.sq_norm (toHalf _), h0.1] at h
      linarith
    · rw [h0, mul_zero, add_zero] at h
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, one_pow]
      exact mul_right_cancel₀ h' (h.trans (one_mul _).symm)
  have hmem : ∀ z, (u z).1 = (mobius (w' z)).1 := fun z => funext fun k =>
    (congrArg (u z).1 (Subsingleton.elim k 0)).trans (huw z)
  have h2 := isCutOutWithIndex_inclDisk (W := lensPlane)
    (J := complexStructurePath (Fin 1 → ℂ)) (isCutOutWithIndex_classImage (g := mobius)
      (J' := complexStructurePath lensPlane) intertwines_mobius hα hβ
      (rfl : mobius (w' zp) = mobius (w' zp)) (rfl : mobius (w' zq) = mobius (w' zq))
      ⟨isAlmostComplexPath_restrictPath halfPlane hJ, hw', rfl,
        (isHolomorphicDisk_inclDisk w').1 hhol⟩ h1)
  have h3 : ∀ a b : Fin 1 → ℂ, a = mobius (w' zp) → b = mobius (w' zq) →
      ∃ ψ' : WhitneyClass {ζ : Fin 1 → ℂ | power (-1) (ζ 0) = 0} {ζ | power 1 (ζ 0) = 0} a b,
        IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ)) ψ' (inclDisk u) n := by
    rintro _ _ rfl rfl
    rw [show inclDisk u = inclDisk (ModuliTransport.compEquiv mobius w') from
      ContinuousMap.ext hmem]
    exact ⟨_, h2⟩
  obtain ⟨ψ', h4⟩ := h3 x y (hu.1 zp rfl ▸ hmem zp) (hu.2.1 zq rfl ▸ hmem zq)
  exact isCutOutWithIndex_restrictPath h4 hu

/-! ### The strips -/

/-- The transformation carries the closed upper half disc to the closed lens, its diameter to the
first circle and its arc to the second one. -/
theorem fromHalf_mem {w : ℂ} (h₁ : ‖w‖ ≤ 1) (h₂ : 0 ≤ w.im) :
    (2 - I) - I * w ≠ 0 ∧ (power (-1) (fromHalf w) ≤ 0 ∧ power 1 (fromHalf w) ≤ 0) ∧
      (w.im = 0 → power (-1) (fromHalf w) = 0) ∧ (‖w‖ = 1 → power 1 (fromHalf w) = 0) := by
  have h : (2 - I) - I * w ≠ 0 := fun h => by
    have h1 : w = -1 - 2 * I := by linear_combination I * h + (1 + w) * I_sq
    norm_num [h1] at h₂
  have h' : fromHalf w + (2 - I) ≠ 0 := by
    rw [fromHalf_add h]
    exact div_ne_zero four_sub_ne_zero h
  have h'' := normSq_pos.2 h'
  have e1 := im_toHalf h'
  have e2 := normSq_toHalf h'
  rw [toHalf_fromHalf h] at e1 e2
  have h3 : normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) h₁
  refine ⟨h, ⟨by nlinarith, by nlinarith⟩, fun h4 => ?_, fun h4 => ?_⟩
  · rw [h4] at e1
    linarith
  · rw [← Complex.sq_norm w, h4] at e2
    linarith

/-- The closed lens contains none of the two points. -/
theorem mem_plane_of_power {ζ : Fin 1 → ℂ} (h₁ : power 1 (ζ 0) ≤ 0) (h₂ : power (-1) (ζ 0) ≤ 0) :
    ζ ∈ plane :=
  ⟨fun h => by norm_num [h, power] at h₂, fun h => by norm_num [h, power] at h₁⟩

/-- The bigon between the circles. -/
def bigon : C(closedBall (0 : ℂ) 1, plane) :=
  have h z := fromHalf_mem (planeBigon_mem z).1 (planeBigon_mem z).2
  ⟨fun z => ⟨fun _ => fromHalf (bigonDisk z), mem_plane_of_power (h z).2.1.2 (h z).2.1.1⟩,
    (continuous_pi fun _ => continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (f := bigonDisk) (contDiffAt_fromHalf (h z).1).continuousAt
        bigonDisk.continuous.continuousAt).subtype_mk _⟩

variable {x y : plane} {u : C(closedBall (0 : ℂ) 1, plane)}

/-- **The strips between the two circles**: constants at the corners, cut out with index zero, and
translates of the bigon, cut out with index one. -/
theorem strips (hx : x ∈ circle (-1) ∩ circle 1) (hy : y ∈ circle (-1) ∩ circle 1)
    (hw : IsWhitneyDisk (circle (-1)) (circle 1) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath plane) u) :
    (x = y ∧ (∀ z, u z = x) ∧
      IsCutOutWithIndex (d := 1) (complexStructurePath plane) (Quot.mk _ ⟨u, hw⟩) u 0) ∨
    (x = bottom ∧ y = top ∧ IsTranslate bigon u ∧
      IsCutOutWithIndex (d := 1) (complexStructurePath plane) (Quot.mk _ ⟨u, hw⟩) u 1) := by
  set g : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => (u z).1 0,
    (continuous_apply 0).comp (continuous_subtype_val.comp u.continuous)⟩
  have hg : inclDisk u = planeDisk g := (planeDisk_eval _).symm
  have hd : DifferentiableOn ℂ (diskExtension g) (ball 0 1) := (isHolomorphicDisk_planeDisk_iff g).1
    (hg ▸ (isHolomorphicDisk_inclDisk u).2 hu)
  have hge : ∀ z : closedBall (0 : ℂ) 1, diskExtension g z = (u z).1 0 := fun z =>
    diskExtension_of_mem g z.2
  have hmem : ∀ z : closedBall (0 : ℂ) 1, power 1 ((u z).1 0) ≤ 0 ∧ power (-1) ((u z).1 0) ≤ 0 := by
    intro z
    rw [← hge]
    refine power_nonpos (continuousOn_diskExtension g) hd (fun z hz => ?_) (fun z hz h => ?_)
      (fun z hz h => ?_) z z.2
    · exact hge ⟨z, hz⟩ ▸ (u _).2
    · exact (congrArg (power (-1)) (hge ⟨z, by simp [hz]⟩)).trans (hw.2.2.1 _ hz h)
    · exact (congrArg (power 1) (hge ⟨z, by simp [hz]⟩)).trans (hw.2.2.2 _ hz h)
  have hne := fun z => add_ne_zero_of_power (hmem z).1
  have hhalf := fun z => toHalf_mem (hmem z).1 (hmem z).2
  have hcont : Continuous fun z => toHalf ((u z).1 0) := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := g) (contDiffAt_toHalf (hne z)).continuousAt g.continuous.continuousAt
  set v : C(closedBall (0 : ℂ) 1, puncturedPlane) := ⟨fun z => ⟨fun _ => toHalf ((u z).1 0),
    fun h => absurd (hhalf z).2 (by rw [show toHalf ((u z).1 0) = -I from h]; norm_num)⟩,
    (continuous_pi fun _ => hcont).subtype_mk _⟩
  have hvα : ∀ z, u z ∈ circle (-1) → v z ∈ realLine := fun z hz => by
    have h1 := im_toHalf (hne z)
    rw [show power (-1) ((u z).1 0) = 0 from hz, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right (normSq_pos.2 (hne z)).ne'
  have hvβ : ∀ z, u z ∈ circle 1 → v z ∈ unitCircle := fun z hz => by
    have h1 := normSq_toHalf (hne z)
    rw [show power 1 ((u z).1 0) = 0 from hz, mul_zero, add_zero] at h1
    show ‖toHalf ((u z).1 0)‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, one_pow]
    exact mul_right_cancel₀ (normSq_pos.2 (hne z)).ne' (h1.trans (one_mul _).symm)
  set zp : closedBall (0 : ℂ) 1 := ⟨-I, by simp⟩
  set zq : closedBall (0 : ℂ) 1 := ⟨I, by simp⟩
  obtain rfl : u zp = x := hw.1 _ rfl
  obtain rfl : u zq = y := hw.2.1 _ rfl
  have hvw : IsWhitneyDisk realLine unitCircle (v zp) (v zq) v :=
    ⟨fun z hz => congrArg v (Subtype.ext hz), fun z hz => congrArg v (Subtype.ext hz),
      fun z hz h => hvα z (hw.2.2.1 z hz h), fun z hz h => hvβ z (hw.2.2.2 z hz h)⟩
  have hvh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure (inclDisk v) := by
    refine (isHolomorphicDisk_planeDisk_iff ⟨fun z => toHalf ((u z).1 0), hcont⟩).2 ?_
    refine DifferentiableOn.congr (f := toHalf ∘ diskExtension g) (fun z hz => ?_) fun z hz => ?_
    · have h1 := hge ⟨z, ball_subset_closedBall hz⟩
      refine DifferentiableAt.comp_differentiableWithinAt z ?_ (hd z hz)
      rw [h1]
      exact (contDiffAt_toHalf (hne _)).differentiableAt (by simp)
    · rw [diskExtension_of_mem _ (ball_subset_closedBall hz), Function.comp_apply,
        diskExtension_of_mem g (ball_subset_closedBall hz)]
      rfl
  have hback : ∀ z, (u z).1 0 = fromHalf ((v z).1 0) := fun z => (fromHalf_toHalf (hne z)).symm
  have hinj : ∀ {z z'}, v z = v z' → u z = u z' := fun {z z'} h => Subtype.ext (funext fun k => by
    rw [Subsingleton.elim k 0, hback, h, ← hback])
  have hm : inclDisk v ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (Fin 1 → ℂ))
      realAxisTorus puncturedCircleTorus (v zp) (v zq)
        (Quot.mk _ ⟨_, isWhitneyDisk_inclDisk.1 hvw⟩) :=
    ⟨isAlmostComplexPath_standardStructure, _, rfl, hvh⟩
  have hcut : ∀ n, IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ))
      (Quot.mk _ ⟨_, isWhitneyDisk_inclDisk.1 hvw⟩) (inclDisk v) n →
      IsCutOutWithIndex (d := 1) (complexStructurePath plane) (Quot.mk _ ⟨u, hw⟩) u n :=
    fun n h => isCutOutWithIndex_of_half (w := inclDisk v) hhalf hback hm h hw
  rcases strips_plane ⟨hvα _ hx.1, hvβ _ hx.2⟩ ⟨hvα _ hy.1, hvβ _ hy.2⟩ hvw
    ((isHolomorphicDisk_inclDisk v).1 hvh) with ⟨h1, h2⟩ | ⟨h1, h2, c, hc, h3⟩
  · refine .inl ⟨hinj h1, fun z => hinj (h2 z), hcut 0 ?_⟩
    obtain ⟨c, hc, hp⟩ : ∃ c : ℂ, (c = -1 ∨ c = 1) ∧ (v zp : Fin 1 → ℂ) = single c := by
      rcases realLine_inter_unitCircle.le ⟨hvα _ hx.1, hvβ _ hx.2⟩ with h | h
      · exact ⟨-1, .inl rfl, congrArg Subtype.val h⟩
      · exact ⟨1, .inr rfl, congrArg Subtype.val h⟩
    have key : ∀ (p q : Fin 1 → ℂ) (U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ))
        (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus p q U), p = single c → q = single c →
        U = .const _ (single c) → IsCutOutWithIndex (d := 1) (complexStructurePath (Fin 1 → ℂ))
          (Quot.mk _ ⟨_, hU⟩) U 0 := by
      rintro _ _ _ hU rfl rfl rfl
      exact isCutOutWithIndex_const hc hU
    exact key _ _ _ _ hp (h1 ▸ hp) (ContinuousMap.ext fun z =>
      (congrArg Subtype.val (h2 z)).trans hp)
  · refine .inr ⟨Subtype.ext (funext fun k => ?_), Subtype.ext (funext fun k => ?_), ⟨c, hc,
      fun z z' hz => Subtype.ext (funext fun k => ?_)⟩,
      hcut 1 ?_⟩
    · rw [Subsingleton.elim k 0, hback, h1]
      exact fromHalf_neg_one
    · rw [Subsingleton.elim k 0, hback, h2]
      exact fromHalf_one
    · rw [Subsingleton.elim k 0, hback, h3 z z' hz]
      rfl
    · have key : ∀ (p q : Fin 1 → ℂ) (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus p q
          (inclDisk v)), p = (fun _ => -1) → q = (fun _ => 1) → IsCutOutWithIndex (d := 1)
            (complexStructurePath (Fin 1 → ℂ)) (Quot.mk _ ⟨_, hU⟩) (inclDisk v) 1 := by
        rintro _ _ hU rfl rfl
        exact isCutOutWithIndex_bigonDisk
          ⟨c, hc, fun z z' hz => congrArg Subtype.val (h3 z z' hz)⟩ hU
      exact key _ _ _ (congrArg Subtype.val h1) (congrArg Subtype.val h2)

/-- The bigon goes from `-i` to `i`. -/
theorem isWhitneyDisk_bigon : IsWhitneyDisk (circle (-1)) (circle 1) bottom top bigon := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_planeBigon
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_, fun z hz h => ?_⟩
  · exact Subtype.ext (funext fun _ => (congrArg (fun w : puncturedPlane => fromHalf (w.1 0))
      (h1 z hz)).trans fromHalf_neg_one)
  · exact Subtype.ext (funext fun _ => (congrArg (fun w : puncturedPlane => fromHalf (w.1 0))
      (h2 z hz)).trans fromHalf_one)
  · exact (fromHalf_mem (planeBigon_mem z).1 (planeBigon_mem z).2).2.2.1 (h3 z hz h)
  · exact (fromHalf_mem (planeBigon_mem z).1 (planeBigon_mem z).2).2.2.2 (h4 z hz h)

/-- The bigon is holomorphic. -/
theorem isHolomorphicDisk_bigon :
    IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath plane) bigon := by
  have hb := (isHolomorphicDisk_planeDisk_iff bigonDisk).1 isHolomorphicDisk_planeDisk_bigonDisk
  have hc : Continuous fun z => fromHalf (bigonDisk z) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp bigon.continuous)
  refine (isHolomorphicDisk_inclDisk bigon).1 ((isHolomorphicDisk_planeDisk_iff
    ⟨fun z => fromHalf (bigonDisk z), hc⟩).2 ?_)
  refine DifferentiableOn.congr (f := fromHalf ∘ diskExtension bigonDisk) (fun z hz => ?_)
    fun z hz => ?_
  · refine DifferentiableAt.comp_differentiableWithinAt z ?_ (hb z hz)
    rw [diskExtension_of_mem _ (ball_subset_closedBall hz)]
    exact (contDiffAt_fromHalf (fromHalf_mem (planeBigon_mem _).1 (planeBigon_mem _).2).1
      ).differentiableAt (by simp)
  · rw [diskExtension_of_mem _ (ball_subset_closedBall hz), Function.comp_apply,
      diskExtension_of_mem _ (ball_subset_closedBall hz)]
    rfl

/-- The complex structure of the plane is a smooth path. -/
theorem isAlmostComplexPath_plane :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath plane) :=
  isAlmostComplexPath_restrictPath plane isAlmostComplexPath_standardStructure

/-- The corners are different. -/
theorem bottom_ne_top : bottom ≠ top := fun h => by
  have h1 : (-I).im = I.im := congrArg (fun ζ : plane => (ζ.1 0).im) h
  norm_num at h1

/-- **There is one rigid strip**, from `-i` at `-∞` to `i` at `+∞`. -/
theorem rigidStrips_bottom_top : rigidStrips (d := 1) (complexStructurePath plane) (circle (-1))
    (circle 1) bottom top = {{u | IsTranslate bigon u}} := by
  have hb : bottom ∈ circle (-1) ∩ circle 1 := circle_inter_circle ▸ .inl rfl
  have ht : top ∈ circle (-1) ∩ circle 1 := circle_inter_circle ▸ .inr rfl
  refine Subset.antisymm ?_ ?_
  · rintro O ⟨φ, hO, u, huO, hu⟩
    obtain ⟨rfl, -, hw, -, hh⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO huO
    rcases strips hb ht hw hh with ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact absurd h bottom_ne_top
    · exact mem_singleton_iff.2 h.setOf_eq
  · rintro _ rfl
    refine ⟨Quot.mk _ ⟨bigon, isWhitneyDisk_bigon⟩, ⟨bigon, ⟨isAlmostComplexPath_plane,
      isWhitneyDisk_bigon, rfl, isHolomorphicDisk_bigon⟩, rfl⟩, bigon, .refl _, ?_⟩
    rcases strips hb ht isWhitneyDisk_bigon isHolomorphicDisk_bigon with ⟨h, -⟩ | ⟨-, -, -, h⟩
    · exact absurd h bottom_ne_top
    · exact h

/-- There is no other rigid strip. -/
theorem rigidStrips_eq_empty (hx : x ∈ circle (-1) ∩ circle 1) (hy : y ∈ circle (-1) ∩ circle 1)
    (h : ¬ (x = bottom ∧ y = top)) :
    rigidStrips (d := 1) (complexStructurePath plane) (circle (-1)) (circle 1) x y = ∅ :=
  EmbeddedKahler.rigidStrips_eq_empty fun φ u ⟨_, hw, hφ, hh⟩ => by
    rcases strips hx hy hw hh with ⟨-, -, h'⟩ | ⟨h₁, h₂, -⟩
    · exact ⟨0, zero_ne_one, hφ ▸ h'⟩
    · exact absurd ⟨h₁, h₂⟩ h

end FurtherNotions.KahlerFloer.Lens
