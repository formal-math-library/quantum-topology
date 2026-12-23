import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.HantzscheWendt.Group

/-!
# The action of `ℤ/2 × ℤ/2` on the three-torus

The screw motions in coordinates, and the properties of the action on the torus that make its
quotient a manifold.

## Main results

All in the namespace `Published2.HantzscheWendt`.

* `screw_apply`: the screw motions in coordinates.
* `exists_vadd_proj`: the group `ℤ/2 × ℤ/2` acts on the torus by elements of the Hantzsche–Wendt
  group.
* `isCancelVAdd`, `contMDiff_vadd`: the action is free and smooth.
* `isManifold_quotient`, `isLocalDiffeomorph_mk`: its quotient is a manifold, and the projection of
  the torus to it is a local diffeomorphism.
* `preserves_euclidean`: the elements of the Hantzsche–Wendt group preserve the orientation of `ℝ³`.
* `exists_eq_constVAdd`: the elements of the Hantzsche–Wendt group are the integral translations,
  alone or after a screw motion.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HantzscheWendt

/-- The half-turn about a coordinate axis, in coordinates. -/
theorem halfTurn_apply (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection x j = if j = i then x j else -x j := by
  rw [Submodule.reflection_apply, Submodule.starProjection_unit_singleton ℝ (by simp)]
  by_cases h : j = i
  · subst h
    simp [EuclideanSpace.inner_single_left]
    ring
  · simp [h]

/-- The screw motions in coordinates. -/
theorem screw_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    screw i x = WithLp.toLp 2 (![![x 0 + 1 / 2, -x 1 + 1 / 2, -x 2],
      ![-x 0, x 1 + 1 / 2, -x 2 + 1 / 2], ![-x 0 + 1 / 2, -x 1, x 2 + 1 / 2]] i) := by
  ext j
  have h : screw i x j = (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection x j +
      (1 / 2 : ℝ) * ((EuclideanSpace.single i (1 : ℝ)) j +
        (EuclideanSpace.single (i + 1) (1 : ℝ)) j) := add_comm _ _
  rw [h, halfTurn_apply]
  fin_cases i <;> fin_cases j <;> simp

attribute [local instance] torusAction

private theorem half : ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [ZMod.toAddCircle_apply, ZMod.val_one]
  norm_num

private theorem one_smul_coe (t : ℝ) :
    (-1 : ℤˣ) ^ (1 : ZMod 2) • (t : UnitAddCircle) = ((-t : ℝ) : UnitAddCircle) := by
  rw [uzpow_one, Units.neg_smul, one_smul, AddCircle.coe_neg]

/-- The element `(1, 0)` acts on the torus by the first screw motion, `(0, 1)` by the second one and
`(1, 1)` by the third one. -/
theorem vadd_proj (x : EuclideanSpace ℝ (Fin 3)) :
    ((1, 0) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 0 x) ∧
      ((0, 1) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 1 x) ∧
      ((1, 1) : ZMod 2 × ZMod 2) +ᵥ FlatTorus.proj x = FlatTorus.proj (screw 2 x) := by
  have z : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;> rw [screw_apply] <;>
    fin_cases i <;>
    · simp [HVAdd.hVAdd, VAdd.vadd, FlatTorus.proj, half, z]

/-- The group `ℤ/2 × ℤ/2` acts on the torus by elements of the Hantzsche–Wendt group. -/
theorem exists_vadd_proj (g : ZMod 2 × ZMod 2) : ∃ A ∈ deckGroup, ∀ x : EuclideanSpace ℝ (Fin 3),
    g +ᵥ FlatTorus.proj x = FlatTorus.proj (A x) := by
  have h (i : Fin 3) : screw i ∈ deckGroup := Subgroup.subset_closure (.inl ⟨i, rfl⟩)
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b
  · exact ⟨1, one_mem _, fun x => zero_vadd _ _⟩
  · exact ⟨_, h 1, fun x => (vadd_proj x).2.1⟩
  · exact ⟨_, h 0, fun x => (vadd_proj x).1⟩
  · exact ⟨_, h 2, fun x => (vadd_proj x).2.2⟩

/-- The group `ℤ/2 × ℤ/2` acts on the torus by smooth maps. -/
theorem contMDiff_vadd (n : WithTop ℕ∞) (g : ZMod 2 × ZMod 2) :
    ContMDiff (𝓡 3) (𝓡 3) n (g +ᵥ · : FlatTorus 3 → FlatTorus 3) := by
  obtain ⟨A, -, hA⟩ := exists_vadd_proj g
  refine ((FlatTorus.isLocalDiffeomorph_proj n).contMDiff_comp_iff FlatTorus.proj_surjective).1 ?_
  have h : (g +ᵥ · : FlatTorus 3 → FlatTorus 3) ∘ FlatTorus.proj = FlatTorus.proj ∘ A :=
    funext hA
  rw [h]
  exact (FlatTorus.contMDiff_proj n).comp
    A.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff

/-- The group `ℤ/2 × ℤ/2` acts on the torus by homeomorphisms. -/
theorem continuousConstVAdd : ContinuousConstVAdd (ZMod 2 × ZMod 2) (FlatTorus 3) where
  continuous_const_vadd g := (contMDiff_vadd 0 g).continuous

/-- The group `ℤ/2 × ℤ/2` acts freely on the torus. -/
theorem isCancelVAdd : IsCancelVAdd (ZMod 2 × ZMod 2) (FlatTorus 3) := by
  refine isCancelVAdd_iff_eq_zero_of_vadd_eq.2 fun g q h => ?_
  have key {s c : ZMod 2} (t : UnitAddCircle)
      (h : (-1 : ℤˣ) ^ s • t + ZMod.toAddCircle c = t) (hs : s = 0) : c = 0 := by
    rw [hs, uzpow_zero, one_smul] at h
    exact ZMod.toAddCircle_eq_zero.1 (add_eq_left.1 h)
  have h0 := key (q 0) (congrFun h 0)
  have h1 := key (q 1) (congrFun h 1)
  have h2 := key (q 2) (congrFun h 2)
  clear h
  revert g
  decide

attribute [local instance] continuousConstVAdd isCancelVAdd

private theorem isLocalHomeomorph_mk : IsLocalHomeomorph
    (Quotient.mk (AddAction.orbitRel (ZMod 2 × ZMod 2) (FlatTorus 3))) :=
  isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd.isCoveringMap.isLocalHomeomorph

private theorem hasContMDiffTransitions_mk (n : WithTop ℕ∞) : HasContMDiffTransitions (𝓡 3) n
    (Quotient.mk (AddAction.orbitRel (ZMod 2 × ZMod 2) (FlatTorus 3))) := by
  intro x y h
  obtain ⟨g, rfl⟩ := Quotient.exact h.symm
  exact ⟨(g +ᵥ ·), contMDiff_vadd n g x, rfl, .of_forall fun z => Quotient.sound ⟨g, rfl⟩⟩

/-- The quotient of the torus by `ℤ/2 × ℤ/2` is a manifold. -/
theorem isManifold_quotient (n : WithTop ℕ∞) :
    IsManifold (𝓡 3) n (AddAction.orbitRel.Quotient (ZMod 2 × ZMod 2) (FlatTorus 3)) :=
  isManifold_chartedSpace isLocalHomeomorph_mk Quotient.mk_surjective (hasContMDiffTransitions_mk n)

/-- The projection of the torus to its quotient by `ℤ/2 × ℤ/2` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk (n : WithTop ℕ∞) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) n
    (Quotient.mk (AddAction.orbitRel (ZMod 2 × ZMod 2) (FlatTorus 3)) :
      FlatTorus 3 → AddAction.orbitRel.Quotient (ZMod 2 × ZMod 2) (FlatTorus 3)) :=
  isLocalDiffeomorph_chartedSpace isLocalHomeomorph_mk Quotient.mk_surjective
    (hasContMDiffTransitions_mk n)

/-- The linear parts of the elements of the Hantzsche–Wendt group have positive determinant. -/
theorem det_linear_pos {A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ deckGroup) : (0 : ℝ) < A.linearIsometryEquiv.toLinearEquiv.det := by
  let φ : (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) →* ℝˣ :=
    .mk' (fun A => A.linearIsometryEquiv.toLinearEquiv.det) fun A B =>
      map_mul LinearEquiv.det A.linearIsometryEquiv.toLinearEquiv
        B.linearIsometryEquiv.toLinearEquiv
  refine (Subgroup.closure_le ((Units.posSubgroup ℝ).comap φ)).2 ?_ hA
  rintro _ (⟨i, rfl⟩ | ⟨n, rfl⟩)
  · change (0 : ℝ) < (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).reflection.toLinearEquiv.det
    have h := (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by simp), finrank_euclideanSpace_fin, add_comm] at h
    rw [Submodule.linearEquiv_det_reflection, Nat.succ_injective h]
    simp
  · change (0 : ℝ) < (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).det
    simp

/-- The elements of the Hantzsche–Wendt group preserve the standard orientation of `ℝ³`. -/
theorem preserves_euclidean {A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ deckGroup) : (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) A := by
  have h : ⇑A = fun x => A.linearIsometryEquiv x + A 0 := funext fun x => by
    simpa using A.map_vadd 0 x
  have hd := det_linear_pos hA
  rw [LinearEquiv.coe_det] at hd
  refine fun x => Orientation.preservesAt_of_det_mfderiv_pos
    (D := (A.linearIsometryEquiv.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] _))
    rfl rfl ?_ hd
  rw [mfderiv_eq_fderiv, h]
  exact (A.linearIsometryEquiv.toContinuousLinearEquiv.hasFDerivAt.add_const (A 0)).fderiv

/-- An isometry that moves every point of `ℝ³` by an integral vector is a translation. -/
private theorem eq_constVAdd {B : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ y i, ∃ n : ℤ, B y i - y i = n) :
    ∃ n : Fin 3 → ℤ, B = .constVAdd ℝ _ (WithLp.toLp 2 fun i => (n i : ℝ)) := by
  choose n hn using hB 0
  refine ⟨n, AffineIsometryEquiv.ext fun y => ?_⟩
  have hL : ∀ y, B y = B.linearIsometryEquiv y + B 0 := fun y => by simpa using B.map_vadd 0 y
  ext i
  have key : B.linearIsometryEquiv y i - y i = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hB ((2 * (B.linearIsometryEquiv y i - y i))⁻¹ • y) i
    have h0 := hn i
    rw [hL, map_smul] at hm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero] at hm h0
    rw [h0] at hm
    have h2 : (1 / 2 : ℝ) = (m - n i : ℤ) := by
      push_cast
      rw [← hm]
      field_simp
      ring
    have h3 : (1 : ℤ) = 2 * (m - n i) := by
      exact_mod_cast (by linarith : (1 : ℝ) = 2 * (m - n i : ℤ))
    lia
  have h0 := hn i
  rw [hL]
  simp at h0 ⊢
  linarith

/-- Every element of the Hantzsche–Wendt group is a translation by an integral vector, or such a
translation after one of the screw motions. -/
theorem exists_eq_constVAdd {A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : A ∈ deckGroup) : ∃ n : Fin 3 → ℤ, A = .constVAdd ℝ _ (WithLp.toLp 2 fun i => (n i : ℝ)) ∨
      ∃ i, A = .constVAdd ℝ _ (WithLp.toLp 2 fun i => (n i : ℝ)) * screw i := by
  obtain ⟨g, hg⟩ : ∃ g : ZMod 2 × ZMod 2, ∀ x, g +ᵥ FlatTorus.proj x = FlatTorus.proj (A x) := by
    induction hA using Subgroup.closure_induction with
    | mem A hA =>
      obtain ⟨i, rfl⟩ | ⟨n, rfl⟩ := hA
      · fin_cases i
        · exact ⟨_, fun x => (vadd_proj x).1⟩
        · exact ⟨_, fun x => (vadd_proj x).2.1⟩
        · exact ⟨_, fun x => (vadd_proj x).2.2⟩
      · exact ⟨0, fun x => (zero_vadd _ _).trans
          (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨n i, by simp⟩)⟩
    | one => exact ⟨0, fun x => zero_vadd _ _⟩
    | mul A B _ _ hA hB =>
      obtain ⟨g, hg⟩ := hA
      obtain ⟨h, hh⟩ := hB
      exact ⟨g + h, fun x => by rw [add_vadd, hh, hg]; rfl⟩
    | inv A _ hA =>
      obtain ⟨g, hg⟩ := hA
      exact ⟨-g, fun x => by rw [neg_vadd_eq_iff, hg]; exact congrArg _ (A.apply_symm_apply x).symm⟩
  have key (S : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hS : ∀ x, g +ᵥ FlatTorus.proj x = FlatTorus.proj (S x)) :
      ∃ n : Fin 3 → ℤ, A = .constVAdd ℝ _ (WithLp.toLp 2 fun i => (n i : ℝ)) * S := by
    obtain ⟨n, hn⟩ := eq_constVAdd (B := A * S⁻¹) fun y i => by
      have h := FlatTorus.proj_eq_proj_iff.1 ((hS (S⁻¹ y)).symm.trans (hg (S⁻¹ y))) i
      rwa [show S (S⁻¹ y) = y from S.apply_symm_apply y] at h
    exact ⟨n, by rw [← hn, inv_mul_cancel_right]⟩
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b
  · obtain ⟨n, hn⟩ := key 1 fun x => zero_vadd _ _
    exact ⟨n, .inl (by rw [hn, mul_one])⟩
  · obtain ⟨n, hn⟩ := key _ fun x => (vadd_proj x).2.1
    exact ⟨n, .inr ⟨_, hn⟩⟩
  · obtain ⟨n, hn⟩ := key _ fun x => (vadd_proj x).1
    exact ⟨n, .inr ⟨_, hn⟩⟩
  · obtain ⟨n, hn⟩ := key _ fun x => (vadd_proj x).2.2
    exact ⟨n, .inr ⟨_, hn⟩⟩

end Published2.HantzscheWendt
