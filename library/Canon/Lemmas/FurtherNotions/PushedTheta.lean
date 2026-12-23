/-
The standard realisation of the theta graph, moved near the common axis of its two Y-claspers.
-/
import Canon.Lemmas.Clasper.ThetaRealisation

/-!
# The standard realisation of the theta graph, moved near its axis

The two Y-claspers that realise the theta graph lie over each other: within distance `1` of the
first coordinate axis each is a flat disc, at the heights `0` and `-4`, and their linked leaves are
farther away.  Maps that fix the points outside that cylinder leave a realisation as long as the
two images are disjoint.

## Main results

* `FurtherNotions.mem_carrier_thetaY_iff`: the two Y-claspers near the axis.
* `FurtherNotions.isGraphRealisation_map_thetaY_iff`: their images under maps that fix the points
  outside the cylinder realise the theta graph if and only if they are disjoint.
* `FurtherNotions.shift f`: shears along the first axis; `FurtherNotions.contMDiff_shift`,
  `FurtherNotions.injective_shift`, `FurtherNotions.preserves_shift`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherNotions

open Clasper Clasper.ThetaRealisation

/-- The three coordinates of the point of Euclidean space that belongs to a pair `p`. -/
theorem modelToEuclidean_apply (p : ℝ × ℂ) :
    modelToEuclidean p = WithLp.toLp 2 ![p.1, p.2.re, p.2.im] :=
  ((modelToEuclidean.symm_apply_eq).1 (symm_toLp p.1 p.2.re p.2.im)).symm

/-- The real part of the coordinate of `ζ` along a slot is at most the norm of `ζ`. -/
theorem abs_slotCoord_re_le (k : Fin 3) (ζ : ℂ) : |(slotCoord k ζ).re| ≤ ‖ζ‖ := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [slotCoord, norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]

/-- Within distance `1` of the first axis the two Y-claspers are the flat discs at the heights `0`
and `-4`. -/
theorem mem_carrier_thetaY_iff {v : Fin 2} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 1 ^ 2 + x 2 ^ 2 ≤ 1) :
    x ∈ (thetaY v).carrier ↔ x 0 = if v = 0 then 0 else -4 := by
  obtain ⟨⟨h, ζ⟩, rfl⟩ := modelToEuclidean.surjective x
  rw [modelToEuclidean_apply] at hx
  have hζ : ‖ζ‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simpa [sq] using hx
  have hh : ∀ ζ : ℂ, (∀ k, (slotCoord k ζ).re ≤ 23 / 10) →
      height (decide (v = 1)) ζ = if v = 0 then 0 else -4 := fun ζ hζ => by
    fin_cases v
    · exact height_false ζ
    · exact height_node hζ
  have h0 : modelToEuclidean (h, ζ) 0 = h := by simp [modelToEuclidean_apply]
  rw [h0]
  constructor
  · intro hx
    rcases mem_carrier_thetaY hx with ⟨ξ, hξ, e⟩ | ⟨j, z, ⟨hz, -⟩, e, -⟩
    · rw [← hh ξ hξ]
      exact congrArg Prod.fst (modelToEuclidean.injective e)
    · have e2 : ζ = slotDir j * z := congrArg Prod.snd (modelToEuclidean.injective e)
      rw [e2, norm_mul, norm_slotDir, one_mul] at hζ
      linarith [Complex.re_le_norm z]
  · intro e
    have ht : turn (decide (v = 1)) ≠ 0 := fun e => by
      simpa [e] using norm_turn (decide (v = 1))
    set ξ : ℂ := (turn (decide (v = 1)))⁻¹ * ζ with hξ
    have hξ1 : ‖ξ‖ ≤ 1 := by rwa [hξ, norm_mul, norm_inv, norm_turn, inv_one, one_mul]
    rw [carrier_thetaY, flatY_carrier]
    refine ⟨(0, ξ), Or.inl (Or.inr ⟨rfl, hξ1.trans (by norm_num), fun k => ?_⟩), ?_⟩
    · exact (le_abs_self _).trans ((abs_slotCoord_re_le k ξ).trans (hξ1.trans one_le_two))
    have hf : flat (decide (v = 1)) ξ = ζ := by
      rw [flat, planar_eq_self fun j => ?_, hξ, mul_inv_cancel_left₀ ht]
      have h5 : ‖centre j‖ = 26 / 5 := by
        rw [centre, norm_mul, norm_slotDir, one_mul, Complex.norm_real]
        norm_num
      linarith [norm_sub_norm_le (centre j) ξ, norm_sub_rev (centre j) ξ]
    have h1 := hh ζ fun k => (le_abs_self _).trans
      ((abs_slotCoord_re_le k ζ).trans (hζ.trans (by norm_num)))
    simp only [embed, comp_apply, move, hf, h1, zero_add, e]

/-- The balls of the linked leaves are farther than `1` from the first axis. -/
theorem one_le_of_mem_linkingBox {k : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ range (linkingBox mid k)) : 1 ≤ x 1 ^ 2 + x 2 ^ 2 := by
  obtain ⟨⟨h, ζ⟩, rfl⟩ := modelToEuclidean.surjective x
  obtain ⟨h1, h2, -⟩ := mem_box_iff.1 hx
  obtain ⟨hm, -, -⟩ := mid_bounds
  rw [abs_lt] at h1 h2
  have h3 : 1 ≤ ‖ζ‖ := by linarith [(le_abs_self _).trans (abs_slotCoord_re_le k ζ)]
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h3
  simpa [modelToEuclidean_apply, sq] using h3

variable {j : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The images of the two Y-claspers under maps that fix the points at distance at least `1` from
the first axis realise the theta graph if and only if they are disjoint. -/
theorem isGraphRealisation_map_thetaY_iff (hj : ∀ v, ContMDiff (𝓡 3) (𝓡 3) ∞ (j v))
    (hinj : ∀ v, Injective (j v))
    (hor : ∀ v, (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (j v)) (hfix : ∀ v x, 1 ≤ x 1 ^ 2 + x 2 ^ 2 → j v x = x) :
    IsGraphRealisation twistedTheta (fun v => (thetaY v).map (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3))) (j v) (hj v) (hinj v) (hor v)
      (fun _ => ModelWithCorners.interior_eq_univ.ge trivial) (fun _ => Iff.rfl)) ↔
    Disjoint (j 0 '' (thetaY 0).carrier) (j 1 '' (thetaY 1).carrier) := by
  have hint : ∀ v x, j v x ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3)) := fun _ _ =>
    ModelWithCorners.interior_eq_univ.ge trivial
  have hc : ∀ v, ((thetaY v).map (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3))) (j v) (hj v) (hinj v) (hor v) (hint v)
      (fun _ => Iff.rfl)).carrier = j v '' (thetaY v).carrier := fun v =>
    GraphClasper.carrier_map (thetaY v) (hj v) (hinj v) (hor v) (hint v) fun _ => Iff.rfl
  -- in a box nothing is moved
  have hbox : ∀ v k x, x ∈ range (linkingBox mid k) → j v x = x := fun v k x hx =>
    hfix v x (one_le_of_mem_linkingBox hx)
  have hback : ∀ v k (A : Set (EuclideanSpace ℝ (Fin 3))) x, x ∈ j v '' A →
      x ∈ range (linkingBox mid k) → x ∈ A := by
    rintro v k A x ⟨y, hy, rfl⟩ hx
    rwa [hinj v (hbox v k _ hx)]
  constructor
  · rintro ⟨-, hd, -⟩
    have := hd (show (0 : Fin 2) ≠ 1 by decide)
    simpa only [hc] using this
  · intro hd
    refine ⟨fun v => ⟨rfl, rfl, rfl, ?_⟩, ?_, fun _ => flatYEnds,
      fun v c => j v ∘ embed (decide (v = 1)) ∘ flatYChart c, fun _ => id,
      fun h => linkingBox mid h.2, fun v => ?_, fun _ => bijective_id, fun _ _ _ => rfl, ?_, ?_⟩
    · rw [hc]
      exact (isGraphRealisation_thetaY.1 v).2.2.2.image _ (hj v).continuous.continuousOn
    · intro v w hvw
      change Disjoint (GraphClasper.carrier _) (GraphClasper.carrier _)
      rw [hc, hc]
      match v, w, hvw with
      | 0, 0, h => exact absurd rfl h
      | 1, 1, h => exact absurd rfl h
      | 0, 1, _ => exact hd
      | 1, 0, _ => exact hd.symm
    · exact (isAtlas_thetaY v).map (hj v) (hinj v) (hor v) (hint v) fun _ => Iff.rfl
    · rintro ⟨a, i⟩ ha ⟨b, k⟩ hb hne
      rw [Finset.mem_coe, mem_tailSlots_twistedTheta] at ha hb
      exact disjoint_box fun e => hne (Prod.ext (ha.trans hb.symm) e)
    · rintro ⟨a, k⟩ hk
      obtain rfl : a = 0 := mem_tailSlots_twistedTheta.1 hk
      have hp : twistedTheta.slotPair (0, k) = (1, k) := rfl
      rw [hp]
      have hleaf : ∀ v, j v '' (thetaY v).leaf k ⊆ range (linkingBox mid k) := by
        rintro v _ ⟨x, hx, rfl⟩
        have := leaf_subset_box v k hx
        rwa [hbox v k x this]
      have hcirc : ∀ v (r c : ℝ), 1 ≤ r → r ≤ 3 / 2 → c = 4 / 5 + r / 5 → ∀ t : ℝ,
          j v (embed (decide (v = 1)) (slotRot k (stdFlip false (0, (r : ℂ) *
            Complex.exp (t * Complex.I))))) = linkingBox mid k (hopfCircle (decide (v = 1)) c t) :=
        fun v r c h1 h2 h3 t => by
          rw [embed_circle (decide (v = 1)) k h1 h2 h3 t, hbox v k _ (mem_range_self _)]
      refine ⟨isLocalDiffeomorph_linkingBox _ _, injective_linkingBox _ _,
        preserves_linkingBox _ _, ?_, fun w x hx => ?_, fun x hx => ?_, fun x hx => ?_,
        fun t => ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro x (rfl | rfl)
        · exact hleaf 0
        · exact hleaf 1
      · have hx1 : x ∈ j w '' (thetaY w).carrier := hc w ▸ hx.1
        simp only [mem_iUnion]
        refine ⟨(w, k), ?_, rfl, ?_⟩
        · fin_cases w
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rcases mem_piece_of_mem_box (hback w k _ x hx1 hx.2) hx.2 with h | h
          · exact Or.inl ⟨x, h, hbox w k x hx.2⟩
          · exact Or.inr ⟨x, h, hbox w k x hx.2⟩
      · exact edge_inter_box_subset 0 k ⟨hback 0 k _ x hx.1 hx.2, hx.2⟩
      · exact edge_inter_box_subset 1 k ⟨hback 1 k _ x hx.1 hx.2, hx.2⟩
      · have h := hcirc 0 1 1 le_rfl (by norm_num) (by norm_num) t
        rw [Complex.ofReal_one, one_mul] at h
        exact h
      · exact hcirc 0 (3 / 2) (11 / 10) (by norm_num) le_rfl (by norm_num) t
      · have h := hcirc 1 1 1 le_rfl (by norm_num) (by norm_num) t
        rw [Complex.ofReal_one, one_mul] at h
        exact h
      · exact hcirc 1 (3 / 2) (11 / 10) (by norm_num) le_rfl (by norm_num) t

section Shift

variable {f : ℂ → ℝ}

/-- The shear along the first axis that moves the points over `ζ` by `f ζ`. -/
def shift (f : ℂ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 + f ⟨x 1, x 2⟩, x 1, x 2]

/-- In the coordinates `ℝ × ℂ` the shear adds `f ζ` to the first coordinate over `ζ`. -/
theorem shift_modelToEuclidean (f : ℂ → ℝ) (p : ℝ × ℂ) :
    shift f (modelToEuclidean p) = modelToEuclidean (p + f p.2 • ((1 : ℝ), (0 : ℂ))) := by
  simp [shift, modelToEuclidean_apply]

/-- The shear is injective. -/
theorem injective_shift (f : ℂ → ℝ) : Injective (shift f) := fun x y h => by
  have hc : ∀ i, shift f x i = shift f y i := fun i => congrArg (· i) h
  have h1 : x 1 = y 1 := hc 1
  have h2 : x 2 = y 2 := hc 2
  have h0 := hc 0
  simp only [shift, h1, h2] at h0
  ext i
  fin_cases i
  exacts [by simpa using h0, h1, h2]

/-- The shear by a smooth function is smooth in the coordinates `ℝ × ℂ`. -/
theorem contDiff_add_smul (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => p + f p.2 • ((1 : ℝ), (0 : ℂ)) :=
  contDiff_id.add ((hf.comp contDiff_snd).smul contDiff_const)

/-- The shear by a smooth function is smooth. -/
theorem contMDiff_shift (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓡 3) (𝓡 3) ∞ (shift f) := by
  have e : shift f = modelToEuclidean ∘ (fun p : ℝ × ℂ => p + f p.2 • ((1 : ℝ), (0 : ℂ))) ∘
      modelToEuclidean.symm := funext fun x => by
    obtain ⟨p, rfl⟩ := modelToEuclidean.surjective x
    simp [shift_modelToEuclidean]
  rw [e]
  exact (modelToEuclidean.contDiff.comp
    ((contDiff_add_smul hf).comp modelToEuclidean.symm.contDiff)).contMDiff

/-- The shear by a smooth function preserves the orientation. -/
theorem preserves_shift (hf : ContDiff ℝ ∞ f) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (shift f) := by
  intro x
  obtain ⟨p, rfl⟩ := modelToEuclidean.surjective x
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_modelToEuclidean p) ?_
    ((contMDiff_shift hf).mdifferentiableAt (by simp))
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  rw [show shift f ∘ modelToEuclidean = modelToEuclidean ∘
    fun p : ℝ × ℂ => p + f p.2 • ((1 : ℝ), (0 : ℂ)) from funext (shift_modelToEuclidean f)]
  refine Manifold.Orientation.PreservesAt.comp (preserves_modelToEuclidean _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_add_smul hf).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hd : HasFDerivAt (fun q : ℝ × ℂ => q + f q.2 • ((1 : ℝ), (0 : ℂ))) _ p :=
    (hasFDerivAt_id p).add (((hf.differentiable (by simp) p.2).hasFDerivAt.comp p
      hasFDerivAt_snd).smul_const ((1 : ℝ), (0 : ℂ)))
  rw [hd.fderiv, det_id_add_smulRight]
  simp

end Shift

end FurtherNotions
