/-
The models of the three pieces inside the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.PieceMaps

/-!
# The models of the pieces

By `x² + y² = 5/9 + 4/9 s` the domain `Trisection.model 1` is exactly a product of a circle and
a round 3-ball, which `ring` carries onto the points `|x| ≤ 1/4` of the 4-sphere.  Followed by
the turns this gives the maps of the models onto the pieces.

* `HandleCalculus.Stabilising.pieceMap`, with `image_pieceMap`, `injOn_pieceMap` and
  `isLocalDiffeomorphAt_pieceMap`.
-/

open Set Metric Filter
open scoped Real ContDiff Manifold Topology
open Trisection.SphereTrisection (S4 plane cap capDiffeo cap_four_nonneg_iff capInv_cap cap_capInv)

noncomputable section

namespace HandleCalculus.Stabilising

/-- The parameters: one circle in the middle piece. -/
def params : Fin 3 → ℕ := Pi.single 1 1

/-- The square of the radius in the first two coordinates. -/
def axisSq (q : E4) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- The point of the 3-ball under a point of the model of genus one. -/
def ringSpace (q : E4) : ℂ × ℝ :=
  ((core * (9 / 4)) • (⟨q 2, q 3⟩ : ℂ), core * (9 / 4) * (axisSq q - 5 / 9))

/-- The point of the 4-sphere under a point of the model of genus one, before the sphere. -/
def ringVal (q : E4) : E5 :=
  assemble (√((1 - heightSq (ringSpace q)) / axisSq q) • (⟨q 0, q 1⟩ : ℂ)) (ringSpace q)

theorem norm_ringVal {q : E4} (h : 0 < axisSq q) (h1 : heightSq (ringSpace q) < 1) :
    ‖ringVal q‖ = 1 := by
  rw [ringVal, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_assemble_sq, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg (by linarith) h.le), Complex.sq_norm, Complex.normSq_mk]
  rw [axisSq, ← sq, ← sq] at *
  field_simp
  ring

/-- The point of the 4-sphere under a point of the model of genus one. -/
def ring (q : E4) : S4 := Schoenflies.sphereRetraction 4 (ringVal q)

theorem coe_ring {q : E4} (h : 0 < axisSq q) (h1 : heightSq (ringSpace q) < 1) :
    (ring q : E5) = ringVal q := by
  have hn := norm_ringVal h h1
  rw [ring, Schoenflies.coe_sphereRetraction (fun h => by simp [h] at hn), hn, inv_one, one_smul]

/-- The inverse of `ring`. -/
def ringInv (p : S4) : E4 :=
  let a := √(5 / 9 + 4 / 9 * ((spaceCoord (p : E5)).2 / core)) / ‖zCoord (p : E5)‖
  !₂[a * (zCoord (p : E5)).re, a * (zCoord (p : E5)).im,
    4 / 9 * ((spaceCoord (p : E5)).1.re / core), 4 / 9 * ((spaceCoord (p : E5)).1.im / core)]

/-- The domain on which `ring` is a diffeomorphism. -/
def ringSource : Set E4 := {q | 0 < axisSq q ∧ heightSq (ringSpace q) < 1}

theorem continuous_ringSpace : Continuous ringSpace := by
  have e : ringSpace = fun q => ((core * (9 / 4)) • ((q 2 : ℂ) + (q 3 : ℂ) * Complex.I),
      core * (9 / 4) * (axisSq q - 5 / 9)) := by
    funext q; refine Prod.ext ?_ rfl; refine Complex.ext ?_ ?_ <;> simp [ringSpace]
  rw [e]; unfold axisSq; fun_prop

theorem contDiff_ringSpace : ContDiff ℝ ∞ ringSpace := by
  have e : ringSpace = fun q => ((core * (9 / 4)) •
      (Complex.ofRealCLM (q 2) + Complex.ofRealCLM (q 3) * Complex.I),
      core * (9 / 4) * (axisSq q - 5 / 9)) := by
    funext q; refine Prod.ext ?_ rfl; refine Complex.ext ?_ ?_ <;> simp [ringSpace]
  rw [e]; unfold axisSq; fun_prop

/-- `ring` as a partial diffeomorphism. -/
def ringDiffeo : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞ where
  toFun := ring
  invFun := ringInv
  source := ringSource
  target := {p | zCoord (p : E5) ≠ 0 ∧ 0 < 5 / 9 + 4 / 9 * ((spaceCoord (p : E5)).2 / core)}
  map_source' q hq := by
    rw [mem_ofPred_eq, coe_ring hq.1 hq.2, ringVal, zCoord_assemble, spaceCoord_assemble]
    refine ⟨smul_ne_zero (Real.sqrt_ne_zero'.2 (div_pos (by linarith [hq.2]) hq.1)) ?_, ?_⟩
    · intro h
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp only [Complex.zero_re, Complex.zero_im] at h0 h1
      have := hq.1
      simp [axisSq, h0, h1] at this
    · have := hq.1
      simp only [ringSpace]
      field_simp [core_ne_zero]
      linarith
  map_target' p hp := by
    obtain ⟨hz, hh⟩ := hp
    set a := √(5 / 9 + 4 / 9 * ((spaceCoord (p : E5)).2 / core)) / ‖zCoord (p : E5)‖ with ha
    have e : axisSq (ringInv p) = a ^ 2 * ‖zCoord (p : E5)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [axisSq, ringInv, ← ha]
      ring
    rw [ha, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)),
      Real.sq_sqrt hh.le] at e
    refine ⟨e ▸ hh, ?_⟩
    have hsp : ringSpace (ringInv p) = spaceCoord (p : E5) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [ringSpace, ringInv]
        field_simp [core_ne_zero]
      · simp [ringSpace, ringInv]
        field_simp [core_ne_zero]
      · simp only [ringSpace, e]
        field_simp [core_ne_zero]
        ring
    rw [hsp]
    nlinarith [norm_zCoord_sq p, norm_pos_iff.2 hz]
  left_inv' q hq := by
    have h1 := coe_ring hq.1 hq.2
    have hz : ‖zCoord (ring q : E5)‖ = √(1 - heightSq (ringSpace q)) := by
      rw [h1, ringVal, zCoord_assemble, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith [hq.2]) hq.1.le),
        Real.sq_sqrt (by linarith [hq.2]), Complex.sq_norm, Complex.normSq_mk]
      rw [show q 0 * q 0 + q 1 * q 1 = axisSq q by simp [axisSq]; ring,
        div_mul_cancel₀ _ hq.1.ne']
    have hh : 5 / 9 + 4 / 9 * ((ringSpace q).2 / core) = axisSq q := by
      simp only [ringSpace]
      field_simp [core_ne_zero]
      ring
    have hsq : √(axisSq q) / √(1 - heightSq (ringSpace q)) *
        √((1 - heightSq (ringSpace q)) / axisSq q) = 1 := by
      rw [Real.sqrt_div (by linarith [hq.2])]
      have := (Real.sqrt_pos.2 hq.1).ne'
      have := (Real.sqrt_pos.2 (by linarith [hq.2] : 0 < 1 - heightSq (ringSpace q))).ne'
      field_simp
    refine PiLp.ext fun i => ?_
    simp only [ringInv]
    rw [hz, h1, ringVal, spaceCoord_assemble, zCoord_assemble, hh]
    fin_cases i
    · simp [← mul_assoc, hsq]
    · simp [← mul_assoc, hsq]
    · simp [ringSpace]
      field_simp [core_ne_zero]
    · simp [ringSpace]
      field_simp [core_ne_zero]
  right_inv' p hp := by
    obtain ⟨hz, hh⟩ := hp
    set a := √(5 / 9 + 4 / 9 * ((spaceCoord (p : E5)).2 / core)) / ‖zCoord (p : E5)‖ with ha
    have e : axisSq (ringInv p) = a ^ 2 * ‖zCoord (p : E5)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [axisSq, ringInv, ← ha]
      ring
    rw [ha, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)),
      Real.sq_sqrt hh.le] at e
    have hsp : ringSpace (ringInv p) = spaceCoord (p : E5) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [ringSpace, ringInv]
        field_simp [core_ne_zero]
      · simp [ringSpace, ringInv]
        field_simp [core_ne_zero]
      · simp only [ringSpace, e]
        field_simp [core_ne_zero]
        ring
    have hlt : heightSq (ringSpace (ringInv p)) < 1 := by
      rw [hsp]; nlinarith [norm_zCoord_sq p, norm_pos_iff.2 hz]
    have ha0 : (⟨ringInv p 0, ringInv p 1⟩ : ℂ) = a • zCoord (p : E5) := by
      refine Complex.ext ?_ ?_ <;> simp [ringInv, ← ha]
    refine Subtype.ext ?_
    rw [coe_ring (e ▸ hh) hlt, ringVal, ha0, hsp, ← norm_zCoord_sq p, e, smul_smul,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ha]
    have := (Real.sqrt_pos.2 hh).ne'
    have := norm_ne_zero_iff.2 hz
    rw [div_mul_div_cancel₀ ‹√_ ≠ 0›, div_self ‹‖_‖ ≠ 0›, one_smul, assemble_eta]
  open_source := (isOpen_lt continuous_const (g := axisSq) (by unfold axisSq; fun_prop)).inter
    (isOpen_lt (contDiff_heightSq.continuous.comp continuous_ringSpace) continuous_const)
  open_target := (isOpen_ne.preimage (contDiff_zCoord.continuous.comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
      ((continuous_snd.comp (contDiff_spaceCoord.continuous.comp
        continuous_subtype_val)).div_const _))))
  contMDiffOn_toFun q hq := by
    have ha : ContDiff ℝ ∞ axisSq := by unfold axisSq; fun_prop
    have hv : ContDiffAt ℝ ∞ ringVal q := by
      refine contDiff_assemble.contDiffAt.comp q
          (ContDiffAt.prodMk ?_ contDiff_ringSpace.contDiffAt)
      have hz : ContDiffAt ℝ ∞ (fun q : E4 => (⟨q 0, q 1⟩ : ℂ)) q := by
        have e : (fun q : E4 => (⟨q 0, q 1⟩ : ℂ)) =
            fun q => Complex.ofRealCLM (q 0) + Complex.ofRealCLM (q 1) * Complex.I := by
          funext q; refine Complex.ext ?_ ?_ <;> simp
        rw [e]; fun_prop
      exact ((((contDiff_const.sub (contDiff_heightSq.comp contDiff_ringSpace)).contDiffAt).div
        ha.contDiffAt hq.1.ne').sqrt
          (div_pos (by simpa using sub_pos.2 hq.2) hq.1).ne').smul hz
    have hn := norm_ringVal hq.1 hq.2
    exact ((Manifold.contMDiffAt_sphereRetraction (fun h => by simp [h] at hn)).comp q
      hv.contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun p hp := by
    obtain ⟨hz, hh⟩ := hp
    have h : ContDiffAt ℝ ∞ (fun v : E5 =>
        (!₂[√(5 / 9 + 4 / 9 * ((spaceCoord v).2 / core)) / ‖zCoord v‖ * (zCoord v).re,
          √(5 / 9 + 4 / 9 * ((spaceCoord v).2 / core)) / ‖zCoord v‖ * (zCoord v).im,
          4 / 9 * ((spaceCoord v).1.re / core), 4 / 9 * ((spaceCoord v).1.im / core)] : E4))
        (p : E5) := by
      have ha : ContDiffAt ℝ ∞ (fun v : E5 =>
          √(5 / 9 + 4 / 9 * ((spaceCoord v).2 / core)) / ‖zCoord v‖) (p : E5) :=
        ((contDiffAt_const.add (contDiffAt_const.mul
          (contDiff_spaceCoord.snd.contDiffAt.div_const _))).sqrt hh.ne').div
          ((contDiffAt_norm ℝ hz).comp _ contDiff_zCoord.contDiffAt) (norm_ne_zero_iff.2 hz)
      refine contDiffAt_piLp' 2 fun i => ?_
      fin_cases i
      · exact ha.mul (Complex.reCLM.contDiff.comp contDiff_zCoord).contDiffAt
      · exact ha.mul (Complex.imCLM.contDiff.comp contDiff_zCoord).contDiffAt
      · exact contDiffAt_const.mul
          ((Complex.reCLM.contDiff.comp contDiff_spaceCoord.fst).contDiffAt.div_const _)
      · exact contDiffAt_const.mul
          ((Complex.imCLM.contDiff.comp contDiff_spaceCoord.fst).contDiffAt.div_const _)
    exact (h.contMDiffAt.comp p (contMDiff_coe_sphere p)).contMDiffWithinAt

theorem spaceCoord_ring {q : E4} (hq : q ∈ ringSource) :
    spaceCoord (ring q : E5) = ringSpace q := by
  rw [coe_ring hq.1 hq.2, ringVal, spaceCoord_assemble]

theorem mem_model_one_iff (q : E4) :
    q ∈ Trisection.model 1 ↔ heightSq (ringSpace q) ≤ core ^ 2 := by
  have e : heightSq (ringSpace q) =
      (core * (9 / 4)) ^ 2 * (q 2 ^ 2 + q 3 ^ 2 + (axisSq q - 5 / 9) ^ 2) := by
    simp only [heightSq, ringSpace, norm_smul, mul_pow, Complex.sq_norm, Complex.normSq_mk,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [e]
  simp [Trisection.model, axisSq, core]
  constructor <;> intro h <;> nlinarith

theorem model_one_subset_ringSource : Trisection.model 1 ⊆ ringSource := fun q hq => by
  have h := (mem_model_one_iff q).1 hq
  refine ⟨?_, lt_of_le_of_lt h (by norm_num [core])⟩
  by_contra! hle
  have h2 : (ringSpace q).2 ^ 2 ≤ heightSq (ringSpace q) :=
    le_add_of_nonneg_left (sq_nonneg _)
  simp only [ringSpace, core] at h2 h
  nlinarith

theorem image_ring : ring '' Trisection.model 1 =
    {p : S4 | spaceCoord (p : E5) ∈ {x : ℂ × ℝ | (bipolar x).re ≤ 0}} := by
  ext p
  simp only [mem_ofPred_eq, bipolar, sub_nonpos]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [spaceCoord_ring (model_one_subset_ringSource hq)]
    exact (mem_model_one_iff q).1 hq
  · intro hp
    have hz : zCoord (p : E5) ≠ 0 := fun h => by
      have := norm_zCoord_sq p
      rw [h] at this
      simp [core] at this hp
      linarith
    have hh : 0 < 5 / 9 + 4 / 9 * ((spaceCoord (p : E5)).2 / core) := by
      have h2 : (spaceCoord (p : E5)).2 ^ 2 ≤ core ^ 2 :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans hp
      have h' : -1 ≤ (spaceCoord (p : E5)).2 / core := by
        rw [le_div_iff₀ core_pos, neg_one_mul]
        exact (abs_le_of_sq_le_sq' h2 core_pos.le).1
      linarith
    refine ⟨ringInv p, ?_, ringDiffeo.right_inv ⟨hz, hh⟩⟩
    have hr : ringInv p ∈ ringSource := ringDiffeo.map_target ⟨hz, hh⟩
    rw [mem_model_one_iff, ← spaceCoord_ring hr]
    rwa [show ring (ringInv p) = p from ringDiffeo.right_inv ⟨hz, hh⟩]

theorem image_cap : cap '' Trisection.model 0 =
    {p : S4 | spaceCoord (p : E5) ∈ {x : ℂ × ℝ | 0 ≤ x.2}} := by
  rw [Trisection.TorusDiagram.model_zero]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (cap_four_nonneg_iff q).1.2 (mem_closedBall_zero_iff.1 hq)
  · intro hp
    have h4 : 0 ≤ (p : E5) 4 := hp
    refine ⟨Trisection.SphereTrisection.capInv p, ?_, cap_capInv (by linarith)⟩
    rw [mem_closedBall_zero_iff, ← (cap_four_nonneg_iff _).1, cap_capInv (by linarith)]
    exact h4

/-- The opening turn of the 4-sphere. -/
def openSphere : S4 → S4 := sliceMap (turnDiffeo (π / 2) openingChange)

/-- The middle turn of the 4-sphere. -/
def middleSphere : S4 → S4 := sliceMap middleTurn

/-- The map of the model onto the piece `c`. -/
def pieceMap : Fin 3 → E4 → S4 :=
  ![openSphere ∘ cap, middleSphere ∘ ring, mirror ∘ openSphere ∘ cap]

theorem mem_sector_of_circle (c : Fin 3) :
    ∀ x, bipolar x = 0 → x ∈ {x | plane (bipolar x) ∈ Trisection.sector c} :=
  fun _ hx => (mem_of_bipolar_eq_zero hx).2.2 c

theorem image_openSphere : (openSphere ∘ cap) '' Trisection.model 0 = piece 0 := by
  rw [image_comp, image_cap]
  exact isOpening_zero.image_sliceMap (fun x hx => (mem_of_bipolar_eq_zero hx).1.ge)
    (mem_sector_of_circle 0)

theorem image_middleSphere : (middleSphere ∘ ring) '' Trisection.model 1 = piece 1 := by
  rw [image_comp, image_ring]
  exact isOpening_one.image_sliceMap (fun x hx => by simp [hx]) (mem_sector_of_circle 1)

theorem injOn_cap : InjOn cap (Trisection.model 0) :=
  fun q _ q' _ h => by rw [← capInv_cap q, h, capInv_cap]

theorem injOn_openSphere : InjOn (openSphere ∘ cap) (Trisection.model 0) :=
  isOpening_zero.injOn_sliceMap.comp injOn_cap fun _ hq => image_cap.subset (mem_image_of_mem _ hq)

theorem injOn_middleSphere : InjOn (middleSphere ∘ ring) (Trisection.model 1) :=
  isOpening_one.injOn_sliceMap.comp (ringDiffeo.injOn.mono model_one_subset_ringSource)
    fun _ hq => image_ring.subset (mem_image_of_mem _ hq)

theorem image_pieceMap (c : Fin 3) : pieceMap c '' Trisection.model (params c) = piece c := by
  fin_cases c
  · exact image_openSphere
  · exact image_middleSphere
  · change (mirror ∘ openSphere ∘ cap) '' Trisection.model 0 = piece 2
    rw [image_comp, image_openSphere, image_mirror_piece.1]

theorem injOn_pieceMap (c : Fin 3) : InjOn (pieceMap c) (Trisection.model (params c)) := by
  fin_cases c
  · exact injOn_openSphere
  · exact injOn_middleSphere
  · exact (mirrorDiffeo.injective.injOn).comp injOn_openSphere (mapsTo_univ _ _)

theorem isLocalDiffeomorphAt_openSphere {q : E4} (hq : q ∈ Trisection.model 0)
    (h0 : bip (openSphere (cap q)) ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (openSphere ∘ cap) q := by
  have hm : spaceCoord (cap q : E5) ∈ {x : ℂ × ℝ | 0 ≤ x.2} :=
    image_cap.subset (mem_image_of_mem _ hq)
  exact IsLocalDiffeomorphAt.comp (𝓡 4) S4 ⟨capDiffeo, mem_univ _, fun _ _ => rfl⟩
    (isOpening_zero.isLocalDiffeomorphAt hm
      fun h => h0 ((isOpening_zero.bip_eq_zero_iff hm).2 h))

theorem isLocalDiffeomorphAt_pieceMap (c : Fin 3) {q : E4}
    (hq : q ∈ Trisection.model (params c)) (h0 : bip (pieceMap c q) ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (pieceMap c) q := by
  fin_cases c
  · exact isLocalDiffeomorphAt_openSphere hq h0
  · have hm : spaceCoord (ring q : E5) ∈ {x : ℂ × ℝ | (bipolar x).re ≤ 0} :=
      image_ring.subset (mem_image_of_mem _ hq)
    exact IsLocalDiffeomorphAt.comp (𝓡 4) S4
      ⟨ringDiffeo, model_one_subset_ringSource hq, fun _ _ => rfl⟩
      (isOpening_one.isLocalDiffeomorphAt hm
        fun h => h0 ((isOpening_one.bip_eq_zero_iff hm).2 h))
  · have h0' : bip (openSphere (cap q)) ≠ 0 := fun h => h0 <| by
      change bip (mirror (openSphere (cap q))) = 0
      rw [bip_mirror, h, map_zero]
    exact IsLocalDiffeomorphAt.comp (𝓡 4) S4 (isLocalDiffeomorphAt_openSphere hq h0')
      (mirrorDiffeo.isLocalDiffeomorph _)

end HandleCalculus.Stabilising

end
