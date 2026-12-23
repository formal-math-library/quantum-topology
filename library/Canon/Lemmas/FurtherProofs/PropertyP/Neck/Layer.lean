/-
The loops of the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Critical
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceFrame

/-!
# The loops of the neck of genus two

On the upper sheet the lines in the two directions of the plane are closed loops off strips about
the holes.  If the frame is standard there, they are two layers of loops, with the weights of a
profile.

## Main definitions

* `FurtherProofs.PropertyP.IsFramedNeck I e q d d' up low`: the neck with its frame and twist.
* `FurtherProofs.PropertyP.IsFramedNeck.layer`: the two layers of loops.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.layer_term_up`, `layer_term_low`: the gradients of the
  layers on the two sheets.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinate of the plane on which the loops of a family depend. -/
def loopPosition : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM, Complex.imCLM]

/-- The direction of the loops of a family. -/
def loopDirection : Fin 2 → Fin 3 := ![2, 1]

/-- The part of the upper sheet which is filled by the loops of a family. -/
def loopPart (k : Fin 2) : Set (ℝ × ℂ) := {x | ∀ m : ℤ, 1 / 5 < |loopPosition k x.2 - m|}

theorem isOpen_loopPart (k : Fin 2) : IsOpen (loopPart k) := by
  have h : loopPart k = {x | 1 / 5 < ‖(loopPosition k x.2 : UnitAddCircle)‖} := by
    ext x
    simp only [loopPart, mem_ofPred_eq, UnitAddCircle.norm_eq]
    exact ⟨fun hx => hx _, fun hx m => hx.trans_le (round_le _ m)⟩
  rw [h]
  exact isOpen_lt continuous_const (continuous_norm.comp ((AddCircle.continuous_mk' 1).comp
    ((loopPosition k).continuous.comp continuous_snd)))

theorem loopPart_subset {k : Fin 2} {x : ℝ × ℂ} (hx : x ∈ loopPart k) : x.2 ∈ widePlane := by
  intro m n
  fin_cases k
  exacts [Or.inl (hx m), Or.inr (hx n)]

theorem loopPosition_latticeVector (k : Fin 2) (l m n : ℤ) :
    ∃ j : ℤ, loopPosition k (latticeVector l m n).2 = j := by
  fin_cases k
  exacts [⟨m, rfl⟩, ⟨n, rfl⟩]

theorem add_latticeVector_mem_loopPart {k : Fin 2} {x : ℝ × ℂ} (hx : x ∈ loopPart k) (l m n : ℤ) :
    x + latticeVector l m n ∈ loopPart k := fun i => by
  obtain ⟨j, hj⟩ := loopPosition_latticeVector k l m n
  have h := hx (i - j)
  rwa [Int.cast_sub, ← sub_add, sub_add_eq_add_sub, ← hj, ← map_add] at h

/-- The position does not change along the loops. -/
theorem loopPosition_sheetBasis (k : Fin 2) :
    loopPosition k (sheetBasis (loopDirection k)).2 = 0 := by
  fin_cases k <;> simp [loopPosition, loopDirection, sheetBasis]

theorem add_mem_loopPart {k : Fin 2} {x : ℝ × ℂ} (hx : x ∈ loopPart k) (s : ℝ) :
    x + s • sheetBasis (loopDirection k) ∈ loopPart k := fun m => by
  rw [Prod.snd_add, Prod.smul_snd, map_add, map_smul, loopPosition_sheetBasis, smul_zero, add_zero]
  exact hx m

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}

variable (I) in
/-- The neck of genus two with a twist and a frame which is standard on the upper sheet, off squares
about the holes. -/
structure IsFramedNeck (e : Fin 3 → (x : N) → TangentSpace I x) (q : G → ℍ[ℝ]) (d d' : Fin 3 → G)
    (up low : ℝ × ℂ → N) : Prop extends IsGenusTwoNeck I d d' up low, IsNeckTwist q d d' where
  isTwist : IsTwist e q
  mfderiv_eq (i : Fin 3) (x : ℝ × ℂ) : x.2 ∈ widePlane →
    mfderiv 𝓘(ℝ, ℝ × ℂ) I up x (sheetBasis i) = e i (up x)

omit [Group G] in
theorem IsNeckTwist.eq_one_or (hq : IsNeckTwist q d d') (k : Fin 2) :
    q (d (loopDirection k)) = 1 ∨ q (d (loopDirection k)) = -1 := by
  fin_cases k
  exacts [hq.up_I, hq.up_one]

omit [Group G] in
theorem IsNeckTwist.abs_sign (hq : IsNeckTwist q d d') (k : Fin 2) :
    |![(q (d 2)).re, -(q (d 1)).re] k| = 1 := by
  have h : ∀ {p : ℍ[ℝ]}, p = 1 ∨ p = -1 → |p.re| = 1 := fun {p} hp => by
    rcases hp with rfl | rfl <;> simp
  fin_cases k
  exacts [h hq.up_I, (abs_neg _).trans (h hq.up_one)]

/-- **The loops of the upper sheet.** -/
theorem IsFramedNeck.isLoopCoordinates (hN : IsFramedNeck I e q d d' up low) (k : Fin 2) :
    IsLoopCoordinates q e up (loopPart k) sheetBasis (loopDirection k) 1 where
  isOpen := isOpen_loopPart k
  isLocalDiffeomorphAt x hx :=
    hN.isSheet_up.isLocalDiffeomorphAt x (widePlane_subset (loopPart_subset hx))
  mfderiv_eq x i hx := hN.mfderiv_eq i x (loopPart_subset hx)
  add_mem x s hx := add_mem_loopPart hx s
  smul_add g x y s hx hy h := by
    have hs := fun {x} (hx : x ∈ loopPart k) => widePlane_subset (loopPart_subset hx)
    obtain ⟨l, m, n, rfl⟩ := hN.isSheet_up.exists_eq_add g x y (hs hx) (hs hy) h
    rw [hN.isSheet_up.add_latticeVector (hs hx)] at h
    rw [add_right_comm, hN.isSheet_up.add_latticeVector (hs (add_mem_loopPart hx s)),
      group_eq_of_smul_eq (fun g x => hN.isTwist.eq_one_of_smul_eq g x) h]
  exists_add_period x hx := by
    have hs := widePlane_subset (loopPart_subset hx)
    refine ⟨d (loopDirection k), ?_, fun y => ?_⟩
    · rw [one_smul]
      fin_cases k
      exacts [hN.isSheet_up.add_I x hs, hN.isSheet_up.add_one x hs]
    · rcases hN.eq_one_or k with h | h <;> rw [h]
      exacts [Commute.one_left y, (Commute.one_left y).neg_left]

/-- The compact part of the sheet which contains the loops. -/
def loopCore (k : Fin 2) : Set (ℝ × ℂ) :=
  Icc 0 1 ×ˢ (Icc 0 1 ×ℂ Icc 0 1 ∩ loopPosition k ⁻¹' Icc (1 / 4) (3 / 4))

/-- The weight of the loops in coordinates. -/
def profileWeight (κ : Fin 2 → ℝ → ℝ → ℝ) (k : Fin 2) (x : ℝ × ℂ) : ℝ :=
  κ k x.1 (loopPosition k x.2)

theorem profileWeight_add_latticeVector (hκ : IsLoopProfile κ) (k : Fin 2) (x : ℝ × ℂ)
    (l m n : ℤ) : profileWeight κ k (x + latticeVector l m n) = profileWeight κ k x := by
  obtain ⟨j, hj⟩ := loopPosition_latticeVector k l m n
  rw [profileWeight, Prod.snd_add, map_add, hj]
  exact hκ.add_int k x.1 _ l j

theorem profileWeight_eq_zero (hκ : IsLoopProfile κ) {k : Fin 2} {x : ℝ × ℂ} (hx : x ∉ loopPart k) :
    profileWeight κ k x = 0 := by
  obtain ⟨m, hm⟩ := not_forall.1 hx
  exact hκ.eq_zero_of_abs_le k x.1 ((not_lt.1 hm).trans (by norm_num))

theorem isLoopWeight (hp : IsSheet I d up) (hκ : IsLoopProfile κ) (k : Fin 2) :
    IsLoopWeight G up (loopPart k) (sheetBasis (loopDirection k)) (loopCore k)
      (profileWeight κ k) where
  contDiffOn := ((hκ.contDiff k).comp (contDiff_fst.prodMk
    ((loopPosition k).contDiff.comp contDiff_snd))).contDiffOn
  add_smul x s hx := by
    have h1 : (s • sheetBasis (loopDirection k)).1 = 0 := by
      fin_cases k <;> simp [loopDirection, sheetBasis]
    rw [profileWeight, Prod.fst_add, h1, add_zero, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      loopPosition_sheetBasis, smul_zero, add_zero]
    rfl
  eq_of_smul_eq g x y hx hy h := by
    obtain ⟨l, m, n, rfl⟩ := hp.exists_eq_add g x y (widePlane_subset (loopPart_subset hx))
      (widePlane_subset (loopPart_subset hy)) h
    rw [profileWeight_add_latticeVector hκ]
  isCompact := isCompact_Icc.prod ((isCompact_Icc.reProdIm isCompact_Icc).inter_right
    (isClosed_Icc.preimage (loopPosition k).continuous))
  subset x hx := lt_abs_sub_intCast_of_lt (by linarith [hx.2.2.1]) (by linarith [hx.2.2.2])
  exists_of_ne_zero x hx h := by
    have hs := widePlane_subset (loopPart_subset hx)
    set y := x + latticeVector (-⌊x.1⌋) (-⌊x.2.re⌋) (-⌊x.2.im⌋) with hy
    have hys : y ∈ sheet := add_latticeVector_mem_sheet hs _ _ _
    have hxy : y + latticeVector ⌊x.1⌋ ⌊x.2.re⌋ ⌊x.2.im⌋ = x := by
      rw [hy, add_assoc, ← latticeVector_add]
      simp [latticeVector_eq]
    have hf : ∀ {r s : ℝ}, s = r - ⌊r⌋ → s ∈ Ico (0 : ℝ) 1 := fun h =>
      h ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have h1 : y.1 ∈ Ico (0 : ℝ) 1 := hf (r := x.1) (by simp [hy, latticeVector, sub_eq_add_neg])
    have h2 : y.2.re ∈ Ico (0 : ℝ) 1 :=
      hf (r := x.2.re) (by simp [hy, latticeVector, sub_eq_add_neg])
    have h3 : y.2.im ∈ Ico (0 : ℝ) 1 :=
      hf (r := x.2.im) (by simp [hy, latticeVector, sub_eq_add_neg])
    have h4 : loopPosition k y.2 ∈ Ico (0 : ℝ) 1 := by
      fin_cases k
      exacts [h2, h3]
    have h5 : ∀ n : ℤ, 1 / 4 < |loopPosition k y.2 + n| := fun n => by
      refine lt_of_not_ge fun h5 => h ?_
      rw [← hxy, profileWeight_add_latticeVector hκ, profileWeight,
        ← hκ.add_int k y.1 _ 0 n]
      exact hκ.eq_zero k _ _ h5
    have h6 := h5 0
    have h7 := h5 (-1)
    refine ⟨deckElement d ⌊x.1⌋ ⌊x.2.re⌋ ⌊x.2.im⌋, y, ⟨Ico_subset_Icc_self h1,
      ⟨Ico_subset_Icc_self h2, Ico_subset_Icc_self h3⟩, ?_, ?_⟩, ?_⟩
    · rw [Int.cast_zero, add_zero, abs_of_nonneg h4.1] at h6
      exact h6.le
    · rw [Int.cast_neg, Int.cast_one, abs_of_neg (by linarith [h4.2])] at h7
      linarith
    · rw [← hp.add_latticeVector hys, hxy]

variable [IsManifold I ∞ N] [FiniteDimensional ℝ E] [Finite G] [T2Space N]
  (hN : IsFramedNeck I e q d d' up low) (he : IsLocalFrameOn I E ∞ e univ) (hκ : IsLoopProfile κ)

/-- The two layers of loops of the upper sheet. -/
def IsFramedNeck.layer (k : Fin 2) : LoopLayer he q :=
  (hN.isLoopCoordinates k).loopLayer he hN.isTwist (isLoopWeight hN.isSheet_up hκ k)

namespace IsFramedNeck

variable {he hκ} {A : Fin 3 → N → ℍ[ℝ]} {k : Fin 2} {x : ℝ × ℂ}

/-- The motion along a loop. -/
theorem flow_up (hx : x ∈ loopPart k) (s : ℝ) : (hN.layer he hκ k).flow s (up x) =
    up (x + s • sheetBasis (loopDirection k)) := by
  have h1 := (hN.isLoopCoordinates k).loopLayer_flow he hN.isTwist
    (isLoopWeight hN.isSheet_up hκ k) 1 hx s
  rwa [one_smul, one_smul, one_mul] at h1

/-- A form on the velocity of a loop. -/
theorem along_up (hx : x ∈ loopPart k) (s : ℝ) : (hN.layer he hκ k).along A (up x) s =
    formPullback he up A (x + s • sheetBasis (loopDirection k)) (sheetBasis (loopDirection k)) := by
  have h2 : formPullback he up A (x + s • sheetBasis (loopDirection k))
      (sheetBasis (loopDirection k)) =
      A (loopDirection k) (up (x + s • sheetBasis (loopDirection k))) :=
    (congrArg (Manifold.ofFrameMap he A _)
      (hN.mfderiv_eq _ _ (loopPart_subset (add_mem_loopPart hx s)))).trans
        (Manifold.ofFrame_apply_frame he A _ _)
  rw [h2]
  exact (one_smul ℝ _).trans (congrArg (A (loopDirection k)) (hN.flow_up hx s))

/-- The holonomy round a loop. -/
theorem holonomy_up (hx : x ∈ loopPart k) : (hN.layer he hκ k).holonomy A (up x) =
    loopTransport (formPullback he up A) (sheetBasis (loopDirection k)) x :=
  congrArg (fun b => transport b 1) (funext (along_up hN hx))

/-- The weight of a loop. -/
theorem weight_up (hx : x ∈ sheet) : (hN.layer he hκ k).weight (up x) = profileWeight κ k x := by
  by_cases hx' : x ∈ loopPart k
  · have h1 := (hN.isLoopCoordinates k).loopLayer_weight he hN.isTwist
      (isLoopWeight hN.isSheet_up hκ k) 1 hx'
    rwa [one_smul] at h1
  · rw [profileWeight_eq_zero hκ hx']
    refine coordinateWeight_eq_zero ?_
    rintro ⟨g, y, hy, h2⟩
    obtain ⟨l, m, n, rfl⟩ := hN.isSheet_up.exists_eq_add g y x
      (widePlane_subset (loopPart_subset hy)) hx h2
    exact hx' (add_latticeVector_mem_loopPart hy l m n)

/-- The loops do not meet the quiet part of the lower sheet. -/
theorem weight_low (hx : x ∈ quietPart) : (hN.layer he hκ k).weight (low x) = 0 := by
  by_contra h
  have h1 : low x ∈ IsLoopCoordinates.region G up (loopPart k) :=
    not_not.1 fun h1 => h (coordinateWeight_eq_zero h1)
  obtain ⟨g, y, hy, h1⟩ := h1
  have hys := widePlane_subset (loopPart_subset hy)
  rw [← h1, (hN.layer he hκ k).weight_smul, weight_up hN hys] at h
  obtain ⟨t, z, hz, m, n, l, m', n', l', rfl, rfl⟩ := hN.exists_mem_ring g y x hys hx.1 h1
  rw [profileWeight_add_latticeVector hκ] at h
  have h2 : 1 / 4 < |loopPosition k z| := lt_of_not_ge fun h2 => h (hκ.eq_zero k t _ h2)
  have h3 := hx.2 n' l'
  simp only [latticeVector, Prod.snd_add, Complex.add_re, Complex.add_im, add_sub_cancel_right]
    at h3
  have h4 : Complex.normSq (ringInversion z) = _ := normSq_ringInversion
  rw [Complex.normSq_apply, ← sq, ← sq] at h4
  have h5 := normSq_pos_of_mem_gluingRing hz
  rw [h4, max_ringInversion, show 4 * ((16 * Complex.normSq z)⁻¹ ^ 2 * Complex.normSq z) =
    (16 * Complex.normSq z)⁻¹ * (1 / 4) by field_simp; norm_num,
    mul_le_mul_iff_right₀ (by positivity)] at h3
  fin_cases k
  exacts [h2.not_ge ((le_max_left _ _).trans h3), h2.not_ge ((le_max_right _ _).trans h3)]

/-- The perturbation on the upper sheet. -/
theorem layer_term_up (hx : x ∈ sheet) (i : Fin 3) : (hN.layer he hκ k).term A i (up x) =
    if i = loopDirection k then profileWeight κ k x •
      (loopTransport (formPullback he up A) (sheetBasis (loopDirection k)) x).im else 0 := by
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [hN.weight_up hx]
  by_cases hx' : x ∈ loopPart k
  · rw [hN.holonomy_up hx']
  · rw [profileWeight_eq_zero hκ hx', zero_smul, zero_smul]

theorem layer_term_low (hx : x ∈ quietPart) (i : Fin 3) :
    (hN.layer he hκ k).term A i (low x) = 0 := by
  rw [LoopLayer.term, hN.weight_low hx, zero_smul, ite_self]

end IsFramedNeck

end FurtherProofs.PropertyP
