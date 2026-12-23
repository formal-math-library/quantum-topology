/-
A frame of a cylinder with holes which is the constant one over a ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SignedMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame

/-!
# The frame over a ring

The frame of a cylinder with holes is changed so that it is the constant frame over a ring.  For all
holes the coverings of the cylinder with the two frames are the same up to a sign.

## Main definitions

* `FurtherProofs.PropertyP.HoledCylinder.IsRingFrame`: a frame of the cylinder which is constant
  over the ring.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_frame`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

open HoledCylinder Piece

/-- The frame `E` and the complex structure `w` of the cylinder are constant over the inner
part of the ring. -/
structure HoledCylinder.IsRingFrame (C : HoledCylinder) (κ : ℂ × ℂ → ℝ × C)
    (E : Fin 4 → (p : ℝ × C) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p) (w : ℝ × C → ℍ[ℝ]) : Prop where
  isLocalFrameOn : IsLocalFrameOn (𝓘(ℝ).prod (𝓡 3)) (ℝ × EuclideanSpace ℝ (Fin 3)) ∞ E univ
  exists_matrix (p : ℝ × C) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
    ∀ i, E i p = ∑ j, A i j • cylinderFrame C.frame j p
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ w
  mul_self (p : ℝ × C) : w p * w p = -1
  apply_eq {q : ℂ × ℂ} : q ∈ ring 3 → ringHeight q < 7 → w (κ q) = unitI
  mfderiv_eq {q : ℂ × ℂ} (i : Fin 4) : q ∈ ring 3 → ringHeight q < 7 →
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q (ringFrame i q) = E i (κ q)

/-- **The frame over the ring.**  The cylinder has a frame `E` and a complex structure `w` which are
the constant ones over the ring.  Whatever the holes are, the covering with this frame and that with
the frame of the cylinder are the same up to a sign. -/
theorem HoledCylinder.IsRing.exists_frame {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F : ℂ × ℂ → ℂ}
    (h : C.IsRing κ F) {v : C → ℍ[ℝ]} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ y, v y * v y = -1) :
    ∃ (ε : (Fin 2 → ℤˣ) →* ℤˣ)
      (E : Fin 4 → (p : ℝ × C) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) p) (w : ℝ × C → ℍ[ℝ])
      (hE : C.IsRingFrame κ E w),
      ∀ {F' : ℝ × C → ℂ} (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region),
        (∃ e : (C.withHole F' hF').isLabelling.piece finrank_cylinder hE.isLocalFrameOn →
            (C.withHole F' hF').piece,
          IsPart e ∧ Function.Surjective e ∧ (∀ x, (C.withHole F' hF').base (e x) =
            (C.withHole F' hF').isLabelling.base finrank_cylinder hE.isLocalFrameOn x) ∧
          CarriesUpToSign ε e (fun x =>
            w ((C.withHole F' hF').isLabelling.base finrank_cylinder hE.isLocalFrameOn x))
            fun x => v ((C.withHole F' hF').base x).2) ∧
        ∃ e : (C.withHole F' hF').piece →
            (C.withHole F' hF').isLabelling.piece finrank_cylinder hE.isLocalFrameOn,
          IsPart e ∧ Function.Surjective e ∧ (∀ x,
            (C.withHole F' hF').isLabelling.base finrank_cylinder hE.isLocalFrameOn (e x) =
              (C.withHole F' hF').base x) ∧
          CarriesUpToSign ε e (fun x => v ((C.withHole F' hF').base x).2) fun x =>
            w ((C.withHole F' hF').isLabelling.base finrank_cylinder hE.isLocalFrameOn x) := by
  obtain ⟨m, γ, a, hγ, hγ0, hγ1, ha, ha1, hκ⟩ := h.exists_turn hv hv1
  let c (p : ℝ × C) : ℂ := (C.right p.2 / ‖C.right p.2‖) ^ m
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ c := fun p =>
    ((contDiffAt_div_norm (C.right_ne_zero p.2)).pow m).comp_contMDiffAt
      (f := fun p : ℝ × C => C.right p.2) ((C.contMDiff_right.comp contMDiff_snd) p)
  have hc1 (p) : ‖c p‖ = 1 := by rw [norm_pow, norm_div_norm (C.right_ne_zero _), one_pow]
  let R (p : ℝ × C) : Matrix (Fin 4) (Fin 4) ℝ := normalMatrix unitI (c p) * pairTurn (a p) (a p)
  have hR (i j) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => R p i j := fun p =>
    contMDiffAt_mul_apply (fun i j => contMDiff_normalMatrix contMDiff_const hc i j p)
      (contMDiffAt_pairTurn (ha p) (ha p)) i j
  have hR1 (p) : R p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    mul_mem (normalMatrix_mem unitI_mul_self (hc1 p)) (pairTurn_mem (ha1 p) (ha1 p))
  have hd (p) : 0 < (γ (1, p) * R p).det := by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR1 p)).2, mul_one]
    exact hγ0 _
  obtain ⟨hE, -⟩ := isLocalFrameOn_sum_smul (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    (m := fun p => γ (1, p) * R p) (fun i j p => contMDiffAt_mul_apply (fun i j =>
      (hγ i j).comp (contMDiff_const.prodMk contMDiff_id) p) (fun i j => hR i j p) i j) hd
  have hw : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => quaternionTurn (R p) (v p.2) :=
    contDiff_quaternionTurn.comp_contMDiff (f := fun p => ((fun i j => R p i j), v p.2))
      ((contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hR i j).prodMk_space
        (hv.comp contMDiff_snd))
  refine ⟨secondSign m, _, _, ⟨hE, fun p => ⟨_, hd p, fun i => rfl⟩, hw, fun p => ?_,
    fun {q} hq hq7 => ?_, fun {q} i hq hq7 => (hκ q hq hq7).2 i⟩, fun {F'} hF' => ?_⟩
  · rw [← quaternionTurn_mul (hR1 p), hv1, quaternionTurn_neg_one]
  · obtain ⟨d, hd, hcd⟩ := exists_sq_eq (hc1 (κ q))
    have h1 := norm_unitQuaternion unitI_mul_self hd
    have h2 : unitQuaternion unitI d * unitI = unitI * unitQuaternion unitI d := by
      simp [unitQuaternion, mul_add, add_mul]
    have h3 : ‖unitQuaternion unitI d * a (κ q)‖ = 1 := by rw [norm_mul, h1, ha1, one_mul]
    simp only [R, hcd, normalMatrix_eq unitI_mul_self hd, ← pairTurn_mul]
    rw [quaternionTurn_pairTurn h3 h3, star_mul, mul_assoc, mul_assoc, ← mul_assoc (v _),
      ← mul_assoc (a _), ← mul_assoc (a _), (hκ q hq hq7).1, ← mul_assoc, h2, mul_assoc,
      self_mul_star_of_norm_eq_one h1, mul_one]
  · obtain ⟨e, he, hes, heb, hec⟩ := (C.withHole F' hF').isLabelling.exists_carriesUpToSign
      finrank_cylinder hE (isLocalFrameOn_cylinderFrame C.isLocalFrameOn) m hγ hγ0 hγ1 ha ha1
        (fun i w _ => rfl) (s' := fun p => v p.2) fun w _ => rfl
    obtain ⟨g, hg, hge, heg⟩ := he.exists_symm hes
    exact ⟨⟨e, he, hes, heb, hec⟩, g, hg, fun x => ⟨_, hge x⟩, fun x => (heb (g x)).symm.trans
      (congrArg (C.withHole F' hF').base (heg x)),
      hec.symm he hg hge heg⟩

end FurtherProofs.PropertyP
