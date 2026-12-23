/-
The number of solutions obeys the laws for one space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FrameLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Partition
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TwoFields
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.ComplexField
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Parts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace

/-!
# The laws for the number of solutions

The number of solutions with insertions does not depend on the order of the insertions, the surfaces
may be moved and divided, and up to one sign neither the metric in a compact part nor the complex
structure on forms matters.

## Main results

* `FurtherProofs.PropertyP.isInvariant_number`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The inverse of a rotation is a rotation. -/
private theorem mem_specialOrthogonalGroup_of_mul_eq_one {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (h : A * B = 1) :
    B ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : B = star A := by
    rw [← one_mul B, ← Unitary.star_mul_self_of_mem (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1,
      mul_assoc, h, mul_one]
  exact h1 ▸ (star (⟨A, hA⟩ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)).2

variable {X Y : TwistedSpace} {φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y}
  {e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}

/-- The inverse diffeomorphism. -/
theorem IsFrameDiffeo.exists_symm (h : IsFrameDiffeo (Fin 2 → ℤˣ) e' Y.frame φ)
    (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ) (ht' : IsTwist e' pairTwist)
    (hdet : ∀ x, 0 < (frameMatrix he' X.frame x).det) :
    ∃ f' : Fin 4 → (y : Y) → TangentSpace (𝓡 4) y, IsFrameDiffeo (Fin 2 → ℤˣ) f' X.frame φ.symm ∧
      IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f' univ ∧ IsTwist f' pairTwist ∧
        ∀ x, frameMatrix Y.isLocalFrameOn f' (φ x) = frameMatrix he' X.frame x := by
  let D : Y → Matrix (Fin 4) (Fin 4) ℝ := fun y => frameMatrix he' X.frame (φ.symm y)
  have h1 : ∀ y, frameMatrix Y.isLocalFrameOn (fun i y => ∑ j, D y i j • Y.frame j y) y = D y :=
    fun y => frameMatrix_eq Y.isLocalFrameOn fun _ => rfl
  refine ⟨fun i y => ∑ j, D y i j • Y.frame j y, ⟨h.symm_smul, fun y i => ?_⟩,
    (isLocalFrameOn_sum_smul Y.isLocalFrameOn (fun i j =>
      (contMDiff_frameMatrix he' X.isLocalFrameOn i j).comp φ.symm.contMDiff) fun y => hdet _).1,
    { Y.isTwist with mfderiv_smul := fun g i y => ?_ }, fun x =>
      (h1 (φ x)).trans (congrArg (frameMatrix he' X.frame) (φ.symm_apply_apply x))⟩
  · rw [map_sum, ← sum_frameMatrix_smul he' X.frame i (φ.symm y)]
    exact Finset.sum_congr rfl fun j _ => (_root_.map_smul _ _ _).trans
      (congrArg _ (mfderiv_symm_of_diffeomorph h.mfderiv_eq y j))
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => (_root_.map_smul _ _ _).trans ?_
    rw [Y.isTwist.mfderiv_smul]
    simp only [D, h.symm_smul, ht'.frameMatrix_smul X.isTwist he']

/-- **The laws for the number of solutions.** -/
theorem isInvariant_number : IsInvariant number where
  perm _ _ h := number_perm h
  move hX hl hl' h := number_move hX hl hl' h
  partition hX hl h := number_partition hX hl h
  part {X Y f} hX hf hs := by
    rintro ⟨K, hK, hA⟩
    obtain ⟨φ, e', hφ, h, he', ht', hmat⟩ := hf.exists_isFrameDiffeo hs
    have hmul : ∀ x, frameMatrix X.isLocalFrameOn e' x * frameMatrix he' X.frame x = 1 :=
      fun x => frameMatrix_mul_symm X.isLocalFrameOn he' x
    have hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det := fun x => by
      obtain ⟨A, hA0, hA'⟩ := hf.exists_matrix x
      have h1 := congrArg Matrix.det (hmat x A hA')
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 hA0
    have hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn e' x ∈
        Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => by
      obtain ⟨A, hA1, hA'⟩ := hA x hx
      exact mem_specialOrthogonalGroup_of_mul_eq_one hA1 (hmat x A hA')
    obtain ⟨g, hg, hgt, r, hr, hgr, -, hrot, hnum⟩ :=
      exists_forall_number_reframe_eq hX he' ht' hK hO hdet
    have hiso : IsIsometry (Fin 2 → ℤˣ) (X.reframe hg hgt hr hgr).isLocalFrameOn e' Y.frame φ :=
      ⟨h, hrot⟩
    have hs' := hiso.isComplexField he' Y.isLocalFrameOn hgt ht'
      (hiso.isBoundedFunction_frameMatrix he') (X.reframe hg hgt hr hgr).isComplexField
    have hY : Y.IsConnected := (hf.isConnected_iff hs).1 hX
    obtain ⟨ε, hε⟩ := exists_number_refield_eq hY hs'
    refine ⟨ε, fun l l' hl hll => ?_⟩
    have hl' : IsSeparated l' := (IsSeparated.of_isImage hf hll).1 hl
    by_cases hind : X.HasIndex (2 * l.length)
    · obtain ⟨hZ, hnum⟩ := hnum hl hind
      have h1 : number (Y.refield hs') l' = number (X.reframe hg hgt hr hgr)
          (l.map Place.reframe) :=
        IsIsometry.number_eq (X := X.reframe hg hgt hr hgr) (Y := Y.refield hs') (φ := φ) hiso he'
          ht' hX hY (fun x => congrArg (fun z => quaternionTurn (frameMatrix hg e' z)
            (X.complexField z)) (φ.symm_apply_apply x)) (List.pairwise_map.2 hl) hl'
          (List.forall₂_map_left_iff.2 (hll.imp fun p p' hp =>
            ⟨hp.region_eq.trans (image_congr fun x _ => (hφ x).symm), fun x hx =>
              (congrArg p'.toFun (hφ x)).trans (hp.apply_eq x hx)⟩)) (by rwa [List.length_map])
      rw [hε l' hl', hnum] at h1
      rw [← h1, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    · rw [number_eq_zero (l := l) fun A₀ h1 h2 => hind ⟨A₀, h1, h2⟩, mul_zero]
      refine number_eq_zero fun A₀ h1 h2 => hind ?_
      rw [← hll.length_eq] at h2
      have hdet' : ∀ x, 0 < (frameMatrix he' X.frame x).det := fun x => by
        have h3 := congrArg Matrix.det (hmul x)
        rw [Matrix.det_mul, Matrix.det_one] at h3
        exact (pos_iff_pos_of_mul_pos (h3 ▸ one_pos)).1 (hdet x)
      obtain ⟨f', hf', hfl, hft, hmat'⟩ := h.exists_symm he' ht' hdet'
      refine hf'.hasIndex (X := Y) (Y := X) hfl hft (hK.image φ.continuous) (fun y hy => ?_)
        (fun y => ?_) ⟨A₀, h1, h2⟩
      · obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
        rw [hmat']
        exact mem_specialOrthogonalGroup_of_mul_eq_one
          (hO x fun hx => hy (mem_image_of_mem φ hx)) (hmul x)
      · obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
        rw [hmat']
        exact hdet' x

end FurtherProofs.PropertyP
