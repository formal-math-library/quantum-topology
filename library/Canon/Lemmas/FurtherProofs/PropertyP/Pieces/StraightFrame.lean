/-
The frame and the complex structure of a twisted space may be prescribed on a compact part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Frames and complex structures prescribed on a compact part

Let the map `φ` from a piece `P` to a twisted space respect the spin structures and, up to a
homotopy, the complex structures.  Then the twisted space has another frame and another complex
structure which are the images of those of `P` near a given compact subset of `P`, if its complement
has no bounded component.

The unit functions which compare the two frames extend, since their zeros can be moved out along the
ends.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isReflAt`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedSpace

variable (X : TwistedSpace) {P : Piece (Fin 2 → ℤˣ) pairTwist} {φ : P → X.toPiece}
  (hφ : Piece.IsPart φ) {C : Set P} (hC : IsCompact C)
  (hCG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C) {C' : Set X.toPiece} (hC' : IsCompact C')
  (hCG' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C', g • x ∈ C') (hd : ∀ x ∈ C, φ x ∉ C')
  (hj : ∀ x ∉ φ '' C ∪ C', ∀ t, ∃ y, t < X.time y ∧ JoinedIn (φ '' C ∪ C')ᶜ x y)
include hφ hC hCG hC' hCG' hd hj

/-- A unit function on a part extends to the twisted space, so that it is one near `C'`. -/
theorem exists_unit_extension {u : P → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) (huG : ∀ (g : Fin 2 → ℤˣ) x, u (g • x) = u x) :
    ∃ (w : X → ℍ[ℝ]) (r : ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, ‖w x‖ = 1) ∧
      (∀ (g : Fin 2 → ℤˣ) x, w (g • x) = w x) ∧ (∀ᶠ x in 𝓝ˢ C, w (φ x) = u x) ∧
      (∀ᶠ x in 𝓝ˢ C', w x = 1) ∧ ∀ k t t' y, r < t → r < t' →
        w ((X.ends k).toFun (t, y)) = w ((X.ends k).toFun (t', y)) := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨χ, L, hχ, hχG, hL, hLG, hLC, hχL, hχC⟩ := P.isTwist.exists_cutoff hC hCG
    (hC'.isClosed.isOpen_compl.preimage hφc) hd fun g x hx hgx => hx (by
      have h1 := hCG' g⁻¹ _ hgx
      rwa [hφ.map_smul, inv_smul_smul] at h1)
  let v : X.toPiece → ℍ[ℝ] := Function.extend φ (fun x => if 1 / 2 < χ x then u x else 1) fun _ => 1
  have hv1 : ∀ x, 1 / 2 < χ x → v (φ x) = u x := fun x hx => by
    simp only [v, hφ.injective.extend_apply, if_pos hx]
  have hv2 : ∀ y ∉ φ '' L, v y = 1 := fun y hy => by
    by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      simp only [v, hφ.injective.extend_apply]
      rw [hχL x fun hx => hy ⟨x, hx, rfl⟩, if_neg (by norm_num)]
    · exact Function.extend_apply' _ _ _ h
  let O₁ : Set X.toPiece := φ '' {x | 1 / 2 < χ x}
  let O₂ : Set X.toPiece := (φ '' L)ᶜ
  have hO₁ : IsOpen O₁ := hφ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const hχ.continuous)
  have hO₂ : IsOpen O₂ := (hL.image hφc).isClosed.isOpen_compl
  have hLG' : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ O₂, g • y ∈ O₂ := by
    rintro g y hy ⟨x, hx, hxy⟩
    exact hy ⟨g⁻¹ • x, hLG _ _ hx, by rw [hφ.map_smul, hxy, inv_smul_smul]⟩
  have hvc : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v (O₁ ∪ O₂) := by
    rintro y (⟨x, hx, rfl⟩ | hy)
    · refine ContMDiffAt.contMDiffWithinAt ((hφ.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_)
      refine (hu x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hχ.continuous).mem_nhds hx] using hv1
    · refine ((contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hO₂.mem_nhds hy] using hv2
  have hK : IsCompact (φ '' C ∪ C') := (hC.image hφc).union hC'
  have hKG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ φ '' C ∪ C', g • x ∈ φ '' C ∪ C' := by
    rintro g _ (⟨x, hx, rfl⟩ | hx)
    · exact Or.inl ⟨g • x, hCG g x hx, hφ.map_smul g x⟩
    · exact Or.inr (hCG' g _ hx)
  obtain ⟨w, r, hw, hw1, hwG, hwv, hwt⟩ := X.isEndSystem.exists_unit_extension X.isLocalFrameOn
    X.isTwist (by simp) hK hKG hK.isClosed subset_rfl
    ((congrArg IsOpen Set.sdiff_self).mpr isOpen_empty) hKG
    (hK.image X.isEndSystem.contMDiff.continuous).bddAbove hj (hO₁.union hO₂) (by
      rintro y (⟨x, hx, rfl⟩ | hy)
      · refine Or.inl ⟨x, ?_, rfl⟩
        rw [mem_ofPred, hχC.self_of_nhdsSet x hx]
        norm_num
      · refine Or.inr ?_
        rintro ⟨x, hx, rfl⟩
        exact hLC hx hy) (by
      rintro g _ (⟨x, hx, rfl⟩ | hy)
      · exact Or.inl ⟨g • x, (congrArg (1 / 2 < ·) (hχG g x)).mpr hx, hφ.map_smul g x⟩
      · exact Or.inr (hLG' g _ hy)) hvc (by
      rintro _ (⟨x, hx, rfl⟩ | hy)
      · rw [hv1 x hx, hu1]
      · rw [hv2 _ hy, norm_one]) (by
      rintro g _ (⟨x, hx, rfl⟩ | hy)
      · exact (congrArg v (hφ.map_smul g x)).symm.trans ((hv1 _ ((congrArg (1 / 2 < ·)
          (hχG g x)).mpr hx)).trans ((huG g x).trans (hv1 x hx).symm))
      · exact (hv2 _ (hLG' g _ hy)).trans (hv2 _ hy).symm)
  refine ⟨w, r, hw, hw1, hwG, ?_, ?_, hwt⟩
  · have h1 : Tendsto φ (𝓝ˢ C) (𝓝ˢ (φ '' C ∪ C')) :=
      hφc.tendsto_nhdsSet fun x hx => Or.inl (mem_image_of_mem φ hx)
    filter_upwards [h1.eventually hwv, hχC] with x hx h2
    rw [hx, hv1 x (by rw [h2]; norm_num)]
  · have h2 : ∀ y ∈ C', y ∈ O₂ := by
      rintro _ hy ⟨x, hx, rfl⟩
      exact hLC hx hy
    filter_upwards [hwv.filter_mono (nhdsSet_mono subset_union_right), hO₂.mem_nhdsSet.2 h2]
      with y hy h3
    rw [hy, hv2 y h3]

/-- **The frame may be prescribed on a compact part**: the change `T` of the frame by the map `φ` is
undone near `C`, and the frame stays near `C'`.  The complex structure is changed with the frame. -/
theorem exists_isReflAt (T : SpinTurn P) :
    ∃ (Y : TwistedSpace) (f : X.toPiece → Y.toPiece) (U : SpinTurn X.toPiece), Y.card = X.card ∧
      Piece.IsPart f ∧ Function.Surjective f ∧ U.IsTurn f ∧
      (∀ x, Y.complexField (f x) = star (U.left x) * X.complexField x * U.left x) ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, U.matrix x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      (∀ᶠ x in 𝓝ˢ C', U.IsReflAt x) ∧
      ∀ᶠ x in 𝓝ˢ C, (U.comp hφ.contMDiff hφ.map_smul T).IsReflAt x := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨u, r, hu, hu1, huG, huC, huC', hut⟩ := X.exists_unit_extension hφ hC hCG hC' hCG' hd hj
    T.contMDiff_left T.norm_left T.left_smul
  obtain ⟨v, r', hv, hv1, hvG, hvC, hvC', hvt⟩ := X.exists_unit_extension hφ hC hCG hC' hCG' hd hj
    T.contMDiff_right T.norm_right T.right_smul
  set c : ℝ := max 0 (max r r')
  have hc : 0 ≤ c := le_max_left _ _
  have hcr : r ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcr' : r' ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  let X₁ := X.reframe X.isLocalFrameOn X.isTwist hc fun _ _ _ => rfl
  have hD : X₁.IsEndRotation fun x => pairTurn (u x) (v x) :=
    ⟨fun i j x => contMDiffAt_pairTurn (hu x) (hv x) i j, fun x => pairTurn_mem (hu1 x) (hv1 x),
      fun g x => congrArg₂ pairTurn (huG g x) (hvG g x), fun k t y ht => congrArg₂ pairTurn
        (hut k (t + (c + 2)) (1 + (c + 2)) y (by linarith) (by linarith))
        (hvt k (t + (c + 2)) (1 + (c + 2)) y (by linarith) (by linarith))⟩
  let X₂ := X₁.turned hD
  obtain ⟨χ, L, hχ, hχG, hL, -, hLC, hχL, hχC⟩ := P.isTwist.exists_cutoff hC hCG
    (hC'.isClosed.isOpen_compl.preimage hφc) hd fun g x hx hgx => hx (by
      have h1 := hCG' g⁻¹ _ hgx
      rwa [hφ.map_smul, inv_smul_smul] at h1)
  obtain ⟨m, hm, hdet, hmG, hmφ, hm1⟩ := hφ.exists_path T hχ hχG
    (hL.image hφc).isClosed hχL
  let e (i : Fin 4) (x : X₂) : TangentSpace (𝓡 4) x := ∑ j, m (1, x) i j • X₂.frame j x
  have he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ :=
    (isLocalFrameOn_sum_smul X₂.isLocalFrameOn (fun i j => (hm i j).comp
      (contMDiff_const.prodMk contMDiff_id)) fun x => hdet (1, x)).1
  have ht : IsTwist e pairTwist := ⟨X₂.isTwist.contMDiff_smul, X₂.isTwist.eq_one_of_smul_eq,
    fun g i x => by
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [_root_.map_smul, X₂.isTwist.mfderiv_smul]
      exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j • X₂.frame j (g • x))
        (hmG g 1 x).symm,
    X₂.isTwist.norm_eq_one, X₂.isTwist.mul⟩
  obtain ⟨b, hb⟩ := ((hL.image hφc).image X₂.isEndSystem.contMDiff.continuous).bddAbove
  let Y := X₂.reframe he ht (le_max_right b 0) fun x hx i => by
    have h1 : x ∉ φ '' L := fun h =>
      not_lt.2 (hb (mem_image_of_mem _ h)) ((le_max_left _ _).trans_lt hx)
    simp [e, hm1 1 x h1, Matrix.one_apply]
  have hm0 : ∀ x, m (0, x) = 1 := fun x => by
    by_cases h : x ∈ φ '' L
    · obtain ⟨y, -, rfl⟩ := h
      rw [hmφ, zero_mul, T.path_zero]
    · exact hm1 0 x h
  let W : SpinTurn Y.toPiece :=
    { left := u
      right := v
      path := m
      contMDiff_left := hu
      contMDiff_right := hv
      contMDiff_path := hm
      norm_left := hu1
      norm_right := hv1
      det_ne_zero := fun p => (hdet p).ne'
      left_smul := huG
      right_smul := hvG
      path_smul := hmG
      path_zero := hm0 }
  have hW : W.IsTurn (Y := X.toPiece) (id : X → X) := fun i x => by
    refine (congrArg (fun B => B (e i x)) (mfderiv_id (M := X))).trans ?_
    exact sum_smul_sum_smul (V := EuclideanSpace ℝ (Fin 4)) (m (1, x)) (pairTurn (u x) (v x))
      (fun j => X.frame j x) i
  have hid : ContMDiff (𝓡 4) (𝓡 4) ∞ (id : X → X) := contMDiff_id
  let U : SpinTurn X.toPiece := W.symm (Y := X.toPiece) (g := (id : X → X)) hid fun _ _ => rfl
  have hU : U.IsTurn (Y := Y.toPiece) (id : X → X) := hW.symm (Y := X.toPiece) (g := (id : X → X))
    hid (fun _ _ => rfl) hid (fun _ => rfl) fun _ => rfl
  have hUp : ∀ x ∉ φ '' L, ∀ t, U.path (t, x) = 1 := fun x hx t => by
    show pairTurn (star (u x)) (star (v x)) * (m (t, x))⁻¹ * pairTurn (u x) (v x) = 1
    rw [hm1 t x hx, inv_one, mul_one, pairTurn_star_mul (hu1 x) (hv1 x)]
  refine ⟨Y, (id : X → X), U, rfl, hU.isPart Function.injective_id hid fun _ _ => rfl,
    Function.surjective_id, hU, fun x => ?_, ⟨_, hL.image hφc, fun x hx => ?_⟩, ?_, ?_⟩
  · show quaternionTurn (pairTurn (u x) (v x)) (X.complexField x) =
      star (star (u x)) * X.complexField x * star (u x)
    rw [quaternionTurn_pairTurn (hu1 x) (hv1 x), star_star]
  · rw [SpinTurn.matrix, hUp x hx, one_mul]
    exact pairTurn_mem (U.norm_left x) (U.norm_right x)
  · have h1 : ∀ y ∈ C', y ∈ (φ '' L)ᶜ := by
      rintro _ hy ⟨x, hx, rfl⟩
      exact hLC hx hy
    filter_upwards [huC', hvC', (hL.image hφc).isClosed.isOpen_compl.mem_nhdsSet.2 h1]
      with x h2 h3 h4
    refine ⟨?_, ?_, hUp x h4⟩
    · show star (u x) = 1
      rw [h2, star_one]
    · show star (v x) = 1
      rw [h3, star_one]
  · filter_upwards [huC, hvC, hχC] with x h2 h3 h4
    refine ⟨?_, ?_, fun t => ?_⟩
    · show T.left x * star (u (φ x)) = 1
      rw [h2, self_mul_star_of_norm_eq_one (T.norm_left x)]
    · show T.right x * star (v (φ x)) = 1
      rw [h3, self_mul_star_of_norm_eq_one (T.norm_right x)]
    · show T.path (t, x) * (pairTurn (T.left x) (T.right x) * (pairTurn (star (u (φ x)))
        (star (v (φ x))) * (m (t, φ x))⁻¹ * pairTurn (u (φ x)) (v (φ x))) *
          (pairTurn (T.left x) (T.right x))ᵀ) = 1
      have h5 := pairTurn_mul_star (T.norm_left x) (T.norm_right x)
      rw [h2, h3, hmφ, h4, mul_one, transpose_pairTurn, mul_assoc _ _ (pairTurn (T.left x) _),
        ← mul_assoc (pairTurn (T.left x) _), h5, one_mul, mul_assoc, h5, mul_one,
        Matrix.mul_nonsing_inv _ (T.det_ne_zero _).isUnit]

end FurtherProofs.PropertyP.TwistedSpace
