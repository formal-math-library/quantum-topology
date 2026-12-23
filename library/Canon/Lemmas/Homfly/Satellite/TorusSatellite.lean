/-
Satellites of torus knots by closed braids in the skein of the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.Annulus.TurnedLoop
import Canon.Lemmas.Homfly.Satellite.BundleHolonomy
import Canon.Lemmas.Homfly.Satellite.CoreSqueeze

/-!
# Satellites of torus knots

The tube along the torus knot of type `(m, n)` in the thickened annulus, framed by the torus,
carries the closure of a braid on `l` strands to `(x v⁻¹) ^ (n l)` times the closure of
`dualGarside (m l) ^ (n l) * β`, with `β` on the first `l` strands.

## Main results

* `Homfly.image_pushPoints_torusTube`: the images of the strands of a pattern.
* `Homfly.pushMap_torusTube_braidClosure`: the satellite.
-/

noncomputable section

namespace Homfly

open Set AnnulusLoop Annulus Skein
open Braid (IsConfLoop ConfHomotopic strandPerm BraidGroup)
open Braid.ClosedBraid
open scoped ContDiff

variable {m l : ℕ} {n : ℤ} {u : List (Fin (l - 1) × Bool)}
  {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The derivative of the point of a circle around the core circle along the circle. -/
theorem hasDerivAt_circle {A : ℝ → ℝ} {d c σ θ t₀ : ℝ} (hA : HasDerivAt A d t₀) :
    HasDerivAt (fun t => cyl (c + σ * Real.sin (A t), σ * Real.cos (A t)) θ)
      ((σ * d) • turnField (A t₀ + Real.pi / 2) θ) t₀ := by
  refine hasDerivAt_of_coord fun i => ?_
  fin_cases i
  · simpa [cyl, turnField, Real.sin_add_pi_div_two, mul_comm, mul_assoc, mul_left_comm] using
      (((hA.sin).const_mul σ).const_add c).mul_const (Real.cos θ)
  · simpa [cyl, turnField, Real.sin_add_pi_div_two, mul_comm, mul_assoc, mul_left_comm] using
      (((hA.sin).const_mul σ).const_add c).mul_const (Real.sin θ)
  · simpa [cyl, turnField, Real.cos_add_pi_div_two, mul_comm, mul_assoc, mul_left_comm] using
      (hA.cos).const_mul σ

/-- The framed points of a strand of the bundles at the parameter `0`, with the field of the
torus. -/
def bundleFramed (m : ℕ) (n : ℤ) (u : List (Fin (l - 1) × Bool)) (x : Fin m × Fin l) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn
    (fun θ => cyl (squash (bundleR m n u 0 0 0 id x θ), bundleZ m n u 0 0 id x θ) θ)
    (fun θ => turnField (bundleAngle m n u 0 id x θ + Real.pi / 2) θ) univ

/-- The position of a strand of the bundles at the parameter `0`. -/
theorem bundle_zero_pos (hm : 0 < m) (x : Fin m × Fin l) (θ : ℝ) :
    squash (bundleR m n u 0 0 0 id x θ) =
        3 / 2 + (7 / 2 - squash (patternR m u x.2 (bundlePhase m x.1 θ))) / 8 *
          Real.sin (n * bundlePhase m x.1 θ +
            Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m) ∧
      bundleZ m n u 0 0 id x θ = (7 / 2 - squash (patternR m u x.2 (bundlePhase m x.1 θ))) / 8 *
          Real.cos (n * bundlePhase m x.1 θ +
            Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m) ∧
      bundleAngle m n u 0 id x θ = n * bundlePhase m x.1 θ +
        Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m := by
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hσ := bundleSigma_mem (u := u) hm hs x θ
  have ha : bundleAngle m n u 0 id x θ = n * bundlePhase m x.1 θ +
      Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m := by
    simp only [bundleAngle, bundlePhase, sub_zero, one_mul, zero_mul, add_zero]
    ring
  have hσ' : bundleSigma m u 0 x θ =
      (7 / 2 - squash (patternR m u x.2 (bundlePhase m x.1 θ))) / 8 := by
    simp only [bundleSigma]
    ring
  refine ⟨?_, ?_, ha⟩
  · rw [bundleR, ringR,
      squash_unsquash (ring_mem_Ioo le_rfl zero_lt_one hs hσ _).2, trackU_zero, ha, ringWeight]
    rw [← hσ']
    ring
  · rw [bundleZ, ringZ, trackV_zero, ha, hσ']

/-- All strands of one strand of the pattern have the same framed points. -/
theorem bundleFramed_eq (hm : 0 < m) (x : Fin m × Fin l) :
    bundleFramed m n u x = bundleFramed m n u (⟨0, hm⟩, x.2) := by
  have hph : ∀ θ, bundlePhase m (⟨0, hm⟩ : Fin m) (θ + 2 * Real.pi * (x.1 : ℕ)) =
      bundlePhase m x.1 θ := fun θ => by simp [bundlePhase]
  unfold bundleFramed
  conv_rhs => rw [← framedPointsOn_comp_add _ _ (2 * Real.pi * (x.1 : ℕ))]
  have e : ∀ θ, θ + 2 * Real.pi * ((x.1 : ℕ) : ℝ) = θ + ((x.1 : ℕ) : ℤ) * (2 * Real.pi) :=
    fun θ => by push_cast; ring
  congr 1 <;> funext θ
  · obtain ⟨a1, a2, -⟩ := bundle_zero_pos (n := n) (u := u) hm x θ
    obtain ⟨b1, b2, -⟩ := bundle_zero_pos (n := n) (u := u) hm (⟨0, hm⟩, x.2)
      (θ + 2 * Real.pi * (x.1 : ℕ))
    rw [a1, a2, b1, b2]
    simp only [hph]
    rw [e, cyl_add_int_mul_two_pi]
  · obtain ⟨-, -, a3⟩ := bundle_zero_pos (n := n) (u := u) hm x θ
    obtain ⟨-, -, b3⟩ := bundle_zero_pos (n := n) (u := u) hm (⟨0, hm⟩, x.2)
      (θ + 2 * Real.pi * (x.1 : ℕ))
    rw [a3, b3]
    simp only [hph]
    rw [e]
    have := turnField_add_turns (n * bundlePhase m x.1 θ +
      Real.arctan (patternZ m u x.2 (bundlePhase m x.1 θ)) / m + Real.pi / 2) θ 0 (x.1 : ℕ)
    simpa using this.symm

variable (hm : 0 < m) (hE : IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => E)
  (hEq : ∀ ρ h φ : ℝ, 1 < ρ → ρ < 2 → E (cyl (ρ, h) φ) =
    cyl (3 / 2 + (7 / 2 - ρ) / 8 * Real.sin (n * φ + Real.arctan h / m),
      (7 / 2 - ρ) / 8 * Real.cos (n * φ + Real.arctan h / m)) (m * φ))

include hm hE hEq in
/-- **The image of a strand of the pattern.** -/
theorem image_pushPoints_torusTube (b : Fin l) :
    pushPoints E '' framedPointsOn
        (fun φ => cyl (squashPos (patternR m u) (patternZ m u) b φ) φ) (fun _ => vertical) univ =
      bundleFramed m n u (⟨0, hm⟩, b) := by
  have hc := isConfLoop_pattern (u := u) hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ φ, 1 < squash (patternR m u b φ) := fun φ => one_lt_squash (hc.pos b φ)
  have h2 : ∀ φ, squash (patternR m u b φ) < 2 := fun φ => squash_lt_two (hc.pos b φ)
  have hd : ∀ φ, DifferentiableAt ℝ E (cyl (squashPos (patternR m u) (patternZ m u) b φ) φ) :=
    fun φ => ((hE.contDiffOn 0).contDiffAt ((isOpen_thickening region).mem_nhds
      (cyl_mem_thickening mem_interior_region_of (h1 φ) (h2 φ) φ))).differentiableAt (by simp)
  set A : ℝ → ℝ := fun φ => n * φ + Real.arctan (patternZ m u b φ) / m with hA
  set S : ℝ → ℝ := fun φ => (7 / 2 - squash (patternR m u b φ)) / 8 with hS
  have hfield : ∀ φ, fderiv ℝ E (cyl (squashPos (patternR m u) (patternZ m u) b φ) φ) vertical =
      (S φ * ((1 / (1 + patternZ m u b φ ^ 2)) / m)) •
        turnField (A φ + Real.pi / 2) (m * φ) := fun φ => by
    refine (HasFDerivAt.hasLineDerivAt (hd φ).hasFDerivAt vertical).unique ?_
    have hA' : HasDerivAt (fun t => n * φ + Real.arctan (patternZ m u b φ + t) / m)
        ((1 / (1 + patternZ m u b φ ^ 2)) / m) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (patternZ m u b φ)).arctan).div_const
        (m : ℝ)).const_add ((n : ℝ) * φ)
    have h3 := hasDerivAt_circle (c := 3 / 2) (σ := S φ) (θ := m * φ) hA'
    simp only [add_zero] at h3
    show HasDerivAt _ _ _
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have e : cyl (squashPos (patternR m u) (patternZ m u) b φ) φ + t • vertical =
        cyl (squash (patternR m u b φ), patternZ m u b φ + t) φ := by
      ext i
      fin_cases i <;> simp [cyl, squashPos, vertical]
    simp only [e]
    exact hEq _ _ _ (h1 φ) (h2 φ)
  rw [image_pushPoints_framedPointsOn (γ := fun φ =>
      cyl (squashPos (patternR m u) (patternZ m u) b φ) φ)
    ((contDiff_cyl (contDiff_squashPos hc b) contDiff_id).differentiable (by simp))
    fun φ _ => hd φ]
  simp only [hfield]
  rw [framedPointsOn_smul_field _ _ fun φ => mul_pos
    (by simp only [S]; linarith [h2 φ]) (by positivity)]
  unfold bundleFramed
  conv_rhs => rw [← framedPointsOn_comp_mul _ _ hm']
  have hph : ∀ φ, bundlePhase m (⟨0, hm⟩ : Fin m) (m * φ) = φ := fun φ => by
    simp [bundlePhase, hm'.ne']
  congr 1 <;> funext φ
  · obtain ⟨a1, a2, -⟩ := bundle_zero_pos (n := n) (u := u) hm (⟨0, hm⟩, b) (m * φ)
    rw [a1, a2]
    simp only [hph, Function.comp_apply]
    exact hEq _ _ _ (h1 φ) (h2 φ)
  · obtain ⟨-, -, a3⟩ := bundle_zero_pos (n := n) (u := u) hm (⟨0, hm⟩, b) (m * φ)
    rw [a3]
    simp only [hph, A]

variable {R : Type*} [CommRing R]

include hm hE hEq in
/-- **The satellite of a torus knot by a closed braid.** -/
theorem pushMap_torusTube_braidClosure (x v : Rˣ) (z : R) (hmn : IsCoprime (m : ℤ) n) {N : ℕ}
    (hN : m * l = N + 1) (β : BraidGroup l) :
    ClosedSkein.pushMap hE x v z (fun _ => braidClosure x v z β) =
      (((x * v⁻¹) ^ (n * l) : Rˣ) : R) • braidClosure x v z
        (Braid.dualGarside (N + 1) ^ (n * l) *
          BraidGroup.shiftHom 0 (N := N + 1)
            (by rw [zero_add, ← hN]; exact Nat.le_mul_of_pos_left l hm) β) := by
  obtain ⟨u, rfl⟩ := exists_word β
  have hl : 0 < l := Nat.pos_of_mul_pos_left (show 0 < m * l by omega)
  obtain ⟨hΛ, hΛ'⟩ := patternDepth_mem (u := u) hm
  have hc := isConfLoop_pattern (u := u) hm
  let D : ClosedLink region := ⟨_, isSurfaceTangle_curves mem_interior_region_of hc
    (existsUnique_sameCycle_cycleMin _)⟩
  have hD : Quot.mk _ D = braidClass mem_interior_region_of
      (BraidGroup.mk l (FreeGroup.mk u)) := by
    rw [braidClass_mk]
    exact (loopClass_eq_of_confHomotopic (Braid.confHomotopic_strandPos_pathLoop u hΛ' hΛ)
      (isConfLoop_strandPos u) hc).symm
  rw [show (fun _ : Fin 1 => braidClosure x v z (BraidGroup.mk l (FreeGroup.mk u))) =
    fun _ : Fin 1 => ClosedSkein.mk x v z D from
      funext fun _ => (mk_eq_braidClosure x v z hD).symm, ClosedSkein.pushMap_mk]
  obtain ⟨Φ, hΦ, hΦs, hΦ0, hΦ1⟩ := exists_freeze
  set p := m * l with hp
  have hp0 : 0 < p := Nat.mul_pos hm hl
  set a := trackParam (torusWidth p)
  have ha0 : 0 ≤ a := trackParam_nonneg (torusWidth_pos hp0).le (torusWidth_le hp0)
  have ha1 : a < 1 := trackParam_lt_one (torusWidth_pos hp0) (torusWidth_le hp0)
  let S := Real.smoothTransition
  have hS : ∀ t, S t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hSd : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hS0 : S 0 = 0 := Real.smoothTransition.zero
  have hS1 : S 1 = 1 := Real.smoothTransition.one
  have h₁ := confHomotopic_bundle (u := u) (n := n) hm hmn (a := fun t => a * S t)
    (t := fun _ => 0) (s := S) (contDiff_const.mul hSd) contDiff_const hSd hΦ hΦs fun t =>
      isBundleParam_spread ⟨mul_nonneg ha0 (hS t).1,
        lt_of_le_of_lt (mul_le_of_le_one_right ha0 (hS t).2) ha1⟩ (hS t) Φ
  have h₂ := confHomotopic_bundle (u := u) (n := n) hm hmn (a := fun _ => a) (t := S)
    (s := fun _ => 1) contDiff_const hSd contDiff_const hΦ hΦs fun t =>
      isBundleParam_chart hm hl hΦ0 (hS t)
  simp only [hS0, hS1, mul_zero, mul_one] at h₁ h₂
  have hzero : bundleR m n u 0 0 0 Φ = bundleR m n u 0 0 0 id ∧
      bundleZ m n u 0 0 Φ = bundleZ m n u 0 0 id := by
    constructor <;> funext y θ <;> simp [bundleR, bundleZ, bundleAngle]
  rw [hzero.1, hzero.2] at h₁
  let e : Fin m × Fin l ≃ Fin (N + 1) := finProdFinEquiv.trans (finCongr hN)
  have hhom := (h₁.trans h₂).relabel e
  have hc0 := (isConfLoop_bundle (u := u) (n := n) hm hmn (a := 0) (t := 0) (s := 0)
    (Φ := id) contDiff_id (fun θ => rfl)
    (isBundleParam_spread ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_le_one⟩ id)).relabel e
  have hc1 := hhom.isConfLoop_right
  let K : Fin (N + 1) → ℤ := fun k => if ((e.symm k).1 : ℕ) + 1 = m then n else 0
  have hα : IsTurning ((e.symm.trans (bundleSucc m (strandPerm u))).trans e) K
      (fun k θ => bundleAngle m n u 0 id (e.symm k) θ + Real.pi / 2) := by
    refine ⟨fun k => (contDiff_bundleAngle hm contDiff_const contDiff_id contDiff_id _).add
      contDiff_const, fun k θ => ?_⟩
    simp only [bundleAngle_succ hm 0
        (fun θ => rfl : ∀ θ, id (θ + 2 * Real.pi) = id θ + 2 * Real.pi),
      K, Equiv.trans_apply, Equiv.symm_apply_apply]
    ring
  have hK : ∑ k, K k = n * l := by
    rw [← e.sum_comp]
    simp only [K, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · simp only [show m - 1 + 1 = m by omega, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ => if_neg fun h => hj (Fin.ext ?_)
      simp only
      omega
    · simp
  have hpts : (hE.push fun _ => D).1.points =
      turnedPoints (fun k => bundleR m n u 0 0 0 id (e.symm k))
        (fun k => bundleZ m n u 0 0 id (e.symm k))
        (fun k θ => bundleAngle m n u 0 id (e.symm k) θ + Real.pi / 2) := by
    refine (hE.points_pushUnion fun _ => D.2).trans ((iUnion_const _).trans ?_)
    rw [show D.1.points = loopPoints (patternR m u) (patternZ m u) from
      points_curves hc (existsUnique_sameCycle_cycleMin _), loopPoints, image_iUnion]
    simp only [image_pushPoints_torusTube hm hE hEq]
    refine subset_antisymm (iUnion_subset fun b => subset_iUnion_of_subset (e (⟨0, hm⟩, b)) ?_)
      (iUnion_subset fun k => subset_iUnion_of_subset (e.symm k).2 ?_)
    · refine subset_of_eq ?_
      unfold bundleFramed turnedFrame squashPos
      simp only [Equiv.symm_apply_apply]
    · rw [← bundleFramed_eq hm (e.symm k)]
      exact subset_rfl
  show ClosedSkein.proj region x v z (Finsupp.single (Quot.mk _ (hE.push fun _ => D)) 1) = _
  rw [mk_eq_turnedClass (hF := mem_interior_region_of) hc0 hα hpts, proj_turnedClass, hK,
    loopClass_eq_of_confHomotopic hhom hc0 hc1,
    loopClass_bundle_eq (hF := mem_interior_region_of) hm hmn hN hΦ hΦs hΦ0 hΦ1 e hc1,
    braidClosure, Annulus.closureClass_eq_braidClass]

end Homfly
