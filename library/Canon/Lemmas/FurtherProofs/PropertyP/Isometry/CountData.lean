/-
The data of the number of solutions on another framed manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Index
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Places
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# Data of the number of solutions

A diffeomorphism of twisted spaces which is an isometry far out carries the data from which the
number of solutions is computed to such data, if the images are in general position.

## Main results

* `FurtherProofs.PropertyP.IsFrameDiffeo.exists_index_pushForm_eq`: the index of the linearised
  equation.
* `FurtherProofs.PropertyP.IsFrameDiffeo.exists_isCountData`: the data.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The curvature of a connection which is trivial far out vanishes there. -/
theorem IsTrivialFarOut.exists_curvature_eq_zero {X : TwistedSpace} {A : Fin 4 → X → ℍ[ℝ]}
    (hA : IsTrivialFarOut X A) :
    ∃ R, ∀ x, R < X.time x → ∀ i j, curvature X.isLocalFrameOn A i j x = 0 := by
  obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
  refine ⟨R, fun x hx i j => ?_⟩
  have h1 : ∀ᶠ y in nhds x, R < X.time y :=
    (isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous).mem_nhds hx
  have h2 := curvature_gaugeTransform_of_eventually X.isLocalFrameOn
    (fun i => (hA.isConnection i).1) (h1.mono fun y hy => ⟨(hu y hy).1, (hu y hy).2.1⟩) i j
  rw [curvature_eq_of_eventuallyEq X.isLocalFrameOn (B := 0)
    fun i => h1.mono fun y hy => (hu y hy).2.2.2 i, curvature_zero] at h2
  have h3 : u x ≠ 0 := norm_ne_zero_iff.1 ((hu x hx).2.1.symm ▸ one_ne_zero)
  simpa [h3] using h2.symm

variable {X Y : TwistedSpace} {φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y}
  {e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x} (h : IsFrameDiffeo (Fin 2 → ℤˣ) e' Y.frame φ)
  (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ)

/-- Far out on the second space is far out on the first. -/
private theorem exists_forall_lt (φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y) (T : ℝ) :
    ∃ T', ∀ x, T' < Y.time (φ x) → T < X.time x := by
  obtain ⟨T', hT'⟩ := ((X.isEndSystem.isCompact_le T).image
    (Y.isEndSystem.contMDiff.comp φ.contMDiff).continuous).bddAbove
  exact ⟨T', fun x hx => lt_of_not_ge fun h1 => (hT' ⟨x, h1, rfl⟩).not_gt hx⟩

/-- Operators on the empty space have index `0`. -/
private theorem index_eq_zero_of_isEmpty [IsEmpty X]
    (D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)) :
    D.toLinearMap.index = 0 := by
  have h1 : Subsingleton (TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn) :=
    ⟨fun _ _ => Subtype.ext (Subtype.ext (Lp.ext (.of_forall isEmptyElim)))⟩
  have h2 : Subsingleton (TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)) :=
    ⟨fun _ _ => Subtype.ext (Lp.ext (.of_forall isEmptyElim))⟩
  rw [Subsingleton.elim D.toLinearMap 0, LinearMap.index_zero, Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton, sub_self]

include h

/-- **Free parts** are carried to free parts. -/
theorem IsFreePart.image {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {P' : Perturbation (I := 𝓡 4) Y.frame pairTwist} {W : Set X} (hW : IsFreePart X P W)
    (hP : P'.support = φ '' P.support) : IsFreePart Y P' (φ '' W) where
  isOpen := φ.toHomeomorph.isOpenMap _ hW.isOpen
  isPreconnected := hW.isPreconnected.image _ φ.continuous.continuousOn
  smul_mem g y := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, hW.smul_mem g hx, h.map_smul g x⟩
  disjoint := hP ▸ (disjoint_image_iff φ.injective).2 hW.disjoint
  exists_subset := by
    obtain ⟨T, hT⟩ := hW.exists_subset
    obtain ⟨T', hT'⟩ := exists_forall_lt φ T
    exact ⟨T', fun y hy => ⟨φ.symm y, hT (hT' _ (by rwa [φ.apply_symm_apply])),
      φ.apply_symm_apply y⟩⟩

variable (ht' : IsTwist e' pairTwist) {K : Set X} (hK : IsCompact K)
  (hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn e' x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  {A : Fin 4 → X → ℍ[ℝ]} (hA : IsTrivialFarOut X A)

include he' ht' hK hO hA

/-- **Connections which are trivial far out** are carried to such connections. -/
theorem IsTrivialFarOut.push : IsTrivialFarOut Y (pushForm X.isLocalFrameOn e' φ A) where
  isConnection := h.isConnection_pushForm X.isTwist ht' he' hA.isConnection
  exists_norm_le := by
    have hA' := hA.isConnection.formIn X.isTwist ht' X.isLocalFrameOn he'
    obtain ⟨L, hL⟩ := hA.exists_norm_le
    have h3 : ∀ i, ∃ C, ∀ x ∈ K, ‖formIn X.isLocalFrameOn e' A i x‖ ≤ C := fun i =>
      hK.exists_bound_of_continuousOn (hA' i).1.continuous.continuousOn
    choose C hC using h3
    refine ⟨max (∑ _ : Fin 4, L) (∑ i, |C i|), fun i y => ?_⟩
    by_cases hx : φ.symm y ∈ K
    · exact (hC i _ hx).trans (((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
          (le_max_right _ _))
    · have h4 : ‖formIn X.isLocalFrameOn e' A i (φ.symm y)‖ ≤ ∑ _ : Fin 4, L :=
        norm_sum_le_of_le _ fun j _ => by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary
            (Matrix.mem_specialOrthogonalGroup_iff.1 (hO _ hx)).1 i j)).trans (hL j _)
      exact h4.trans (le_max_left _ _)
  exists_gaugeTransform := by
    obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
    obtain ⟨R', hR'⟩ := exists_forall_lt φ R
    refine ⟨fun y => u (φ.symm y), R', fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu x (hR' x hy)
    have h5 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => u (φ.symm y)) (φ x) :=
      ContMDiffAt.comp (φ x) (by rwa [φ.symm_apply_apply]) φ.symm.contMDiff.contMDiffAt
    simp only [h.symm_smul, φ.symm_apply_apply]
    refine ⟨h5, h2, h3, fun i => ?_⟩
    have h6 : frameDeriv Y.frame i (fun y => u (φ.symm y)) (φ x) = frameDeriv e' i u x := by
      refine (h.isFrameIdentification.frameDeriv_comp (x := x) (mem_univ x) i
        (f := fun y => u (φ.symm y)) (h5.mdifferentiableAt (by simp))).symm.trans ?_
      congr 1
      funext z
      exact congrArg u (φ.symm_apply_apply z)
    have h7 : gaugeTransform e' u (formIn X.isLocalFrameOn e' A) i x = 0 := by
      rw [gaugeTransform_formIn]
      exact Finset.sum_eq_zero fun j _ => by rw [h4, smul_zero]
    rwa [gaugeTransform, pushForm_apply, h6, φ.symm_apply_apply]

/-- **The index of the linearised equation** is the same for the image of the connection. -/
theorem IsFrameDiffeo.exists_index_pushForm_eq
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det)
    {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}
    (hD : IsLinearization X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A D) :
    ∃ D', IsLinearization Y.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) Y.frame pairTwist)
      (pushForm X.isLocalFrameOn e' φ A) D' ∧ D'.toLinearMap.index = D.toLinearMap.index := by
  obtain ⟨g, g', hgg⟩ : ∃ g g', pairTwist g * pairTwist g' = -(pairTwist g' * pairTwist g) :=
    ⟨![-1, 1], ![1, -1], by simp [pairTwist, unitJ_mul_unitI]⟩
  have hj := h.isFrameIdentification
  let Ψ : Fin Y.card → TorusEnd e' (Fin 2 → ℤˣ) := fun k =>
    (Y.ends k).map hj.symm (fun g y _ => h.symm_smul g y) fun _ _ _ => mem_univ _
  have hΨ : IsEndSystem (fun x => Y.time (φ x)) Ψ :=
  { contMDiff := Y.isEndSystem.contMDiff.comp φ.contMDiff
    smul := fun g x => by rw [h.map_smul, Y.isEndSystem.smul]
    height := fun k t x ht => (congrArg Y.time (φ.apply_symm_apply _)).trans
      (Y.isEndSystem.height k t x ht)
    exists_eq := fun x hx => by
      obtain ⟨k, y, hy⟩ := Y.isEndSystem.exists_eq (φ x) hx
      exact ⟨k, y, (congrArg φ.symm hy).trans (φ.symm_apply_apply x)⟩
    disjoint := fun k l t x y ht hk => Y.isEndSystem.disjoint k l t x y ht (φ.symm.injective hk)
    isCompact_le := fun R =>
      φ.toHomeomorph.isClosedEmbedding.isCompact_preimage (Y.isEndSystem.isCompact_le R) }
  set A' := formIn X.isLocalFrameOn e' A
  have h1 : ∀ x, frameMatrix he' e' x = 1 := fun x =>
    frameMatrix_eq he' fun i => by simp [Matrix.one_apply]
  have h2 : formIn he' e' A' = A' := by
    funext i x
    simp [formIn, h1, Matrix.one_apply]
  have hA' : IsConnection (𝓡 4) pairTwist A' :=
    hA.isConnection.formIn X.isTwist ht' X.isLocalFrameOn he'
  have hb : ∃ L, ∀ i x, ‖A' i x‖ ≤ L := by
    obtain ⟨L, hL⟩ := (hA.push h he' ht' hK hO).exists_norm_le
    exact ⟨L, fun i x => (congrArg norm (pushForm_apply (φ := φ) A i x)).symm.trans_le (hL i (φ x))⟩
  obtain ⟨R, hR⟩ := hA.exists_curvature_eq_zero
  obtain ⟨R', hR'⟩ := exists_forall_lt φ R
  have hF : ∀ x, R' < Y.time (φ x) → ∀ i j, curvature he' A' i j x = 0 := fun x hx i j => by
    rw [curvature_formIn fun i => (hA.isConnection i).1.mdifferentiableAt (by simp)]
    simp [rotated, hR x (hR' x hx)]
  cases isEmpty_or_nonempty X
  · have := φ.toEquiv.symm.isEmpty
    exact ⟨0, fun _ _ _ => .of_forall isEmptyElim, by
      rw [index_eq_zero_of_isEmpty, index_eq_zero_of_isEmpty]⟩
  obtain ⟨-, -, -, D₁, hD₁, hD₁'⟩ := hΨ.exists_isFredholm (f := e') ht' hgg hA' hb
    (fun ε hε => ⟨R', fun x hx i j => by
      rw [hF x hx, norm_zero]
      exact hε.le⟩) he' ht' isCompact_empty fun _ _ _ => rfl
  rw [h2] at hD₁
  have h3 : D₁.toLinearMap.index = D.toLinearMap.index :=
    X.isEndSystem.index_eq_of_frames hΨ X.isTwist ht' hgg hK hO hdet hA.isConnection
      hA.exists_norm_le (fun ε hε => ⟨R, fun x hx i j => by
        rw [hR x hx, norm_zero]
        exact hε.le⟩) hD hD₁
  have h4 : IsIsometry (Fin 2 → ℤˣ) he' e' Y.frame φ := ⟨h, fun x => h1 x ▸ one_mem _⟩
  have hR : ∀ i j, IsBoundedFunction e' fun x => frameMatrix he' e' x i j := fun i j =>
    (isBoundedFunction_iff he').2 fun n => by
      simp only [h1]
      exact .const _
  obtain ⟨S, hS⟩ := h4.exists_pushLp ht' ht' fun i j => isBoundedFunction_valueTurn he' hR i j
  obtain ⟨T, hT⟩ := h4.exists_pushJets he' ht' ht' Y.isLocalFrameOn hR
  have h5 : IsPushedTerm he' e' φ (0 : Perturbation (I := 𝓡 4) e' pairTwist)
      (0 : Perturbation (I := 𝓡 4) Y.frame pairTwist) :=
    ⟨fun i x _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm,
      fun i x _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm⟩
  have h6 := (h4.isLinearization_push_iff he' h5 ht' Y.isTwist hT hS hA').2 hD₁
  have h7 : pushForm he' e' φ A' = pushForm X.isLocalFrameOn e' φ A :=
    funext fun i => funext fun y => congrFun (congrFun h2 i) (φ.symm y)
  rw [h7] at h6
  exact ⟨_, h6, (EllipticFredholm.isFredholm_conj hD₁' T S).2.1.trans h3⟩

omit hA in
/-- **Data on another framed manifold**: the images of data for the number of solutions are such
data if they are in general position. -/
theorem IsFrameDiffeo.exists_isCountData
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det) :
    ∃ T, ∀ {l : List (Place X.toPiece)} {l' : List (Place Y.toPiece)}
      (σ : Fin l'.length ≃ Fin l.length),
      (∀ i, Place.IsImage (X := X.toPiece) (Y := Y.toPiece) φ (l.get (σ i)) (l'.get i)) →
      ∀ {κ : Type} [Fintype κ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
        {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}
        {P' : Perturbation (I := 𝓡 4) Y.frame pairTwist} {R : X → Matrix (Fin 3) (Fin 3) ℝ},
      IsCountData X l P C A₀ → (∃ (r a b : ℝ) (hr : 0 ≤ r) (ha : r < a), T ≤ r ∧ P.IsSlicedBy
        ((default : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r).withEnds
          X.isEndSystem.toIsTorusTime hr ha b)) →
      P'.HasCompactDomain → P'.support = φ '' P.support →
      (∀ {A a : Fin 4 → X → ℍ[ℝ]}, IsConnection (𝓡 4) pairTwist A → IsConnection (𝓡 4) pairTwist a →
        ∀ i x, P'.deriv (pushForm X.isLocalFrameOn e' φ A) (pushForm X.isLocalFrameOn e' φ a) i
          (φ x) = ∑ k, R x i k • P.deriv A a k x) →
      IsInGeneralPosition Y.isLocalFrameOn P' ((C.push h X.isLocalFrameOn he').reindex σ) →
        IsCountData Y l' P' ((C.push h X.isLocalFrameOn he').reindex σ)
          (pushForm X.isLocalFrameOn e' φ A₀) := by
  obtain ⟨T, hT⟩ := h.exists_isSlicedBy X.isLocalFrameOn he' Y.isLocalFrameOn X.isTwist ht'
    X.isEndSystem Y.isEndSystem hK hO
  refine ⟨T, fun {l l'} σ hσ {κ} _ {P C A₀ P' R} hC hP hd hsupp hderiv hgen => ?_⟩
  obtain ⟨r, a, b, hr, ha, hTr, hP⟩ := hP
  obtain ⟨r', S', hS'⟩ := hT (b := b) hr ha hTr
  obtain ⟨W, hW, hCW⟩ := hC.exists_isFreePart
  obtain ⟨D, hD, hD1⟩ := hC.exists_index_eq
  obtain ⟨D', hD', hD'1⟩ := h.exists_index_pushForm_eq he' ht' hK hO hC.isTrivialFarOut hdet hD
  exact
  { hasCompactDomain := hd
    exists_isSlicedBy := ⟨r', S', hS' hsupp hderiv hP⟩
    isAdmissible := (hC.isAdmissible.push h X.isLocalFrameOn he' hsupp).reindex σ
    isAt := hC.isAt.push h he' σ hσ
    exists_isFreePart := ⟨φ '' W, hW.image h hsupp, fun i y hy =>
      ⟨φ.symm y, hCW (σ i) hy, φ.apply_symm_apply y⟩⟩
    isInGeneralPosition := hgen
    isTrivialFarOut := hC.isTrivialFarOut.push h he' ht' hK hO
    exists_index_eq := ⟨D', hD', by
      rw [hD'1, hD1, show l'.length = l.length by simpa using Fintype.card_congr σ]⟩ }

end FurtherProofs.PropertyP
