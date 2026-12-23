/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.ReflectedTube
import Canon.Lemmas.KTheory.PushForward.ClassPullback

/-!
# Signs of permutations of coordinates

A twisted class in degree `-n` is a class over `X × ℝ^n`.  A reflection of `ℝ^n` takes it to the
opposite class, since it is isotopic to a reflection of the plane after multiplication with the
Bott class.  So a permutation of the coordinates multiplies it by its sign.

## Main results

* `KTheory.CompactOperatorBundle.pushOpen_reflection`: a reflection acts as `-1`.
* `KTheory.CompactOperatorBundle.pushOpen_permuteCoordinates`: a permutation of the coordinates
  acts by its sign.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X H P E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product of the vectors `(c v, s)` and `(w, z)` of the sum of a space with a plane. -/
def turnedForm (v : E) (u : Circle) (w : E) (z : ℂ) : ℝ :=
  inner ℝ v w * (u : ℂ).re + z.re * (u : ℂ).im

/-- The reflection that takes `(c v, s)` to its opposite. -/
def turnedReflection (v : E) (u : Circle) (q : E × ℂ) : E × ℂ :=
  (q.1 - (2 * turnedForm v u q.1 q.2 * (u : ℂ).re) • v,
    q.2 - ((2 * turnedForm v u q.1 q.2 * (u : ℂ).im : ℝ) : ℂ))

/-- The reflections depend continuously on the angle and the point. -/
theorem continuous_turnedReflection (v : E) :
    Continuous fun q : (E × ℂ) × Circle => turnedReflection v q.2 q.1 := by
  have h : Continuous fun q : (E × ℂ) × Circle => (q.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hr := Complex.continuous_re.comp h
  have hi := Complex.continuous_im.comp h
  have hf : Continuous fun q : (E × ℂ) × Circle => turnedForm v q.2 q.1.1 q.1.2 :=
    ((continuous_const.inner (continuous_fst.comp continuous_fst)).mul hr).add
      ((Complex.continuous_re.comp (continuous_snd.comp continuous_fst)).mul hi)
  exact ((continuous_fst.comp continuous_fst).sub
    (((continuous_const.mul hf).mul hr).smul continuous_const)).prodMk
      ((continuous_snd.comp continuous_fst).sub
        (Complex.continuous_ofReal.comp ((continuous_const.mul hf).mul hi)))

/-- The reflections are their own inverses. -/
theorem turnedReflection_involutive {v : E} (hv : ‖v‖ = 1) (u : Circle) :
    Function.Involutive (turnedReflection v u) := fun q => by
  have hu : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hv' : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h : turnedForm v u (turnedReflection v u q).1 (turnedReflection v u q).2 =
      -turnedForm v u q.1 q.2 := by
    simp only [turnedForm, turnedReflection, inner_sub_right, inner_smul_right, hv',
      Complex.sub_re, Complex.ofReal_re]
    linear_combination (-2 * (inner ℝ v q.1 * (u : ℂ).re + q.2.re * (u : ℂ).im)) * hu
  refine Prod.ext ?_ ?_
  · change (turnedReflection v u q).1 - (2 * turnedForm v u (turnedReflection v u q).1
      (turnedReflection v u q).2 * (u : ℂ).re) • v = q.1
    rw [h]
    simp [turnedReflection]
  · change (turnedReflection v u q).2 - ((2 * turnedForm v u (turnedReflection v u q).1
      (turnedReflection v u q).2 * (u : ℂ).im : ℝ) : ℂ) = q.2
    rw [h]
    simp [turnedReflection]

variable (τ : CompactOperatorBundle G X H P)

/-- **A reflection of the coordinates takes a class to the opposite class.** -/
theorem pushOpen_reflection {v : E} (hv : ‖v‖ = 1)
    (j : EquivariantMap G (X × WithTrivialAction G E) (X × WithTrivialAction G E))
    (hj : ∀ y, j.1 y = (y.1, WithTrivialAction.mk (y.2.out - (2 * inner ℝ v y.2.out) • v)))
    (hab : ∀ y, (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G E) X).1 (j.1 y) =
      (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G E) X).1 y)
    (ho : IsOpenEmbedding j.1)
    {x : equivariantK0 (τ.pullback
      (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G E) X)).action}
    (hx : x ∈ (τ.pullback
      (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G E) X)).twistedK) :
    τ.pushOpen EquivariantMap.fst EquivariantMap.fst j hab ho x = -x := by
  let a : EquivariantMap G (X × WithTrivialAction G E) X := EquivariantMap.fst
  let b : EquivariantMap G ((X × WithTrivialAction G E) × WithTrivialAction G ℂ) X := compFst a
  let e : WithTrivialAction G ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.refl ℝ ℂ
  let S := planeSpinors (G := G) e (fun _ _ => rfl) fun _ => rfl
  let S' := planeSpinors (G := G) (reflectedCoordinate e) (fun _ _ => rfl)
    fun v => (normSq_reflectedCoordinate e v).symm
  have hS : S'.thomClass = -S.thomClass := thomClass_planeSpinors_reflected e _ _ _
  obtain ⟨z, hz, -⟩ := (τ.scalarPairing (V := WithTrivialAction G ℂ) a).existsUnique_isProduct
    IsHomeomorph.id hx S.augmentation_thomClass_eq_zero
  -- the isotopy between the two reflections
  let r : (X × WithTrivialAction G E) × WithTrivialAction G ℂ → E × ℂ := fun y =>
    (y.1.2.out, y.2.out)
  have hr : Continuous r := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hJc : Continuous fun q : ((X × WithTrivialAction G E) × WithTrivialAction G ℂ) × Circle =>
      turnedReflection v q.2 (r q.1) :=
    (continuous_turnedReflection v).comp ((hr.comp continuous_fst).prodMk continuous_snd)
  let J : Circle → EquivariantMap G ((X × WithTrivialAction G E) × WithTrivialAction G ℂ)
      ((X × WithTrivialAction G E) × WithTrivialAction G ℂ) := fun u =>
    ⟨⟨fun y => ((y.1.1, WithTrivialAction.mk (turnedReflection v u (r y)).1),
      WithTrivialAction.mk (turnedReflection v u (r y)).2), by
        have h := hJc.comp (continuous_id.prodMk (continuous_const (y := u)))
        exact ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp h)).prodMk
          (continuous_snd.comp h)⟩, fun _ _ => rfl⟩
  have hJJ : ∀ u y, (J u).1 ((J u).1 y) = y := fun u y =>
    have h := turnedReflection_involutive hv u (r y)
    Prod.ext (Prod.ext rfl (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  let h₀ : ((X × WithTrivialAction G E) × WithTrivialAction G ℂ) × Circle ≃ₜ
      ((X × WithTrivialAction G E) × WithTrivialAction G ℂ) × Circle :=
    { toFun := fun q => ((J q.2).1 q.1, q.2)
      invFun := fun q => ((J q.2).1 q.1, q.2)
      left_inv := fun q => Prod.ext (hJJ q.2 q.1) rfl
      right_inv := fun q => Prod.ext (hJJ q.2 q.1) rfl
      continuous_toFun := (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp hJc)).prodMk (continuous_snd.comp hJc)).prodMk continuous_snd
      continuous_invFun := (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp hJc)).prodMk (continuous_snd.comp hJc)).prodMk continuous_snd }
  have hJo : ∀ u, IsOpenEmbedding (J u).1 := fun u => (Homeomorph.mk
    ⟨(J u).1, (J u).1, hJJ u, hJJ u⟩ (J u).1.continuous (J u).1.continuous).isOpenEmbedding
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hiso := τ.pushOpen_eq_of_isotopy b b J (fun _ _ => rfl) hJo h₀.isOpenEmbedding
    (z := z) hz.augmentation_product
  have hid : IsBundleMap (trivialTwisting G (WithTrivialAction G ℂ) ℂ)
      (trivialTwisting G (WithTrivialAction G ℂ) ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid' : IsBundleMap (τ.pullback a) (τ.pullback a) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  -- the reflection of the coordinates
  have hJ₁ : ∀ y w, (J 1).1 (y, w) = (j.1 y, w) := fun y w => by
    rw [hj]
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change y.2.out - (2 * (inner ℝ v y.2.out * (1 : ℂ).re + w.out.re * (1 : ℂ).im) *
        (1 : ℂ).re) • v = y.2.out - (2 * inner ℝ v y.2.out) • v
      simp
    · change w.out - ((2 * (inner ℝ v y.2.out * (1 : ℂ).re + w.out.re * (1 : ℂ).im) *
        (1 : ℂ).im : ℝ) : ℂ) = w.out
      simp
  have h₁ : τ.IsThomImage a S (τ.pushOpen a a j hab ho x)
      (τ.pushOpen b b (J 1) (fun _ => rfl) (hJo 1) z) := by
    have h := hz.push (μ' := τ.scalarPairing (V := WithTrivialAction G ℂ) a)
      (τ.isBundleMap_frameMap a a j hab) hid
      (τ.isBundleMap_frameMap b b (J 1) fun _ => rfl) ho IsOpenEmbedding.id
      (hJo 1) rfl rfl (fun p q => Subtype.ext (Prod.ext (hJ₁ p.1.1 q.1).symm rfl)) IsHomeomorph.id
      fun y => (hJ₁ y.1 y.2).symm
    rw [push_id] at h
    exact h
  -- the reflection of the plane
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have hJi : ∀ y w, (J i).1 (y, w) = (y, (reflectedCoordinate e).symm (e w)) := fun y w => by
    refine Prod.ext (Prod.ext rfl ?_) ((reflectedCoordinate e).injective ?_)
    · change y.2.out - (2 * (inner ℝ v y.2.out * Complex.I.re + w.out.re * Complex.I.im) *
        Complex.I.re) • v = y.2.out
      simp
    · rw [ContinuousLinearEquiv.apply_symm_apply]
      change -(starRingEnd ℂ) (w.out - ((2 * (inner ℝ v y.2.out * Complex.I.re +
        w.out.re * Complex.I.im) * Complex.I.im : ℝ) : ℂ)) = w.out
      apply Complex.ext <;> simp
      ring
  have h₂ : (τ.scalarPairing (V := WithTrivialAction G ℂ) a).IsProduct x (-S.thomClass)
      (τ.pushOpen b b (J i) (fun _ => rfl) (hJo _) z) := by
    have h := hz.push (μ' := τ.scalarPairing (V := WithTrivialAction G ℂ) a) hid'
      (isBundleMap_plane e (reflectedCoordinate e) (fun _ _ => rfl) fun _ _ => rfl)
      (τ.isBundleMap_frameMap b b (J i) fun _ => rfl) IsOpenEmbedding.id
      (e.trans (reflectedCoordinate e).symm).toHomeomorph.isOpenEmbedding
      (hJo i) rfl rfl (fun p q => Subtype.ext (Prod.ext (hJi p.1.1 q.1).symm rfl)) IsHomeomorph.id
      fun y => (hJi y.1 y.2).symm
    rw [push_id, push_thomClass_plane e (reflectedCoordinate e) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) fun v => (normSq_reflectedCoordinate e v).symm] at h
    exact hS ▸ h
  have h₃ := (h₂.zsmul_snd (-1)).zsmul_fst (-1)
  simp only [neg_smul, one_smul, neg_neg] at h₃
  rw [← hiso 1 i] at h₃
  exact isThomImage_left_unique τ a S (χ := fun _ : Fin 1 => 1)
    (e.trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm) (fun g w i => by simp)
    (fun w => by simp [linesNorm, Complex.normSq_eq_norm_sq]) h₁ h₃

variable (G X) in
/-- A permutation of the coordinates of `X × ℝ^n`. -/
def permuteCoordinates {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EquivariantMap G (Suspended G X n) (Suspended G X n) :=
  ⟨⟨fun y => (y.1, WithTrivialAction.mk (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π y.2.out)),
    continuous_fst.prodMk
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).continuous.comp continuous_snd)⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
  [ContinuousSMul G X] in
/-- A permutation of the coordinates is a homeomorphism. -/
theorem isHomeomorph_permuteCoordinates {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsHomeomorph (permuteCoordinates G X π).1 :=
  ((Homeomorph.refl X).prodCongr
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toHomeomorph).isHomeomorph

/-- A transposition of coordinates is a reflection. -/
theorem exists_piLpCongrLeft_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ∀ w,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) w = w - (2 * inner ℝ v w) • v := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ * 2 = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, inv_mul_cancel₀ two_ne_zero]
  have hv : ∀ w : EuclideanSpace ℝ (Fin n), inner ℝ ((√2)⁻¹ •
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1)) w = (√2)⁻¹ * (w i - w j) :=
    fun w => by
      simp [inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left]
  refine ⟨(√2)⁻¹ • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1), ?_, fun w => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hv]
    simp [hij, hij.symm]
    linear_combination h2
  · ext k
    rw [hv]
    rcases eq_or_ne k i with rfl | hki
    · simp [LinearIsometryEquiv.piLpCongrLeft_apply, hij]
      linear_combination (w k - w j) * h2
    rcases eq_or_ne k j with rfl | hkj
    · simp [LinearIsometryEquiv.piLpCongrLeft_apply, hij.symm]
      linear_combination (w k - w i) * h2
    · simp [LinearIsometryEquiv.piLpCongrLeft_apply, hki, hkj, Equiv.swap_apply_of_ne_of_ne]

/-- **A permutation of the coordinates multiplies a class by its sign.** -/
theorem pushOpen_permuteCoordinates {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : equivariantK0 (τ.suspension n).action} (hx : x ∈ (τ.suspension n).twistedK) :
    τ.pushOpen EquivariantMap.fst EquivariantMap.fst (permuteCoordinates G X π) (fun _ => rfl)
      (isHomeomorph_permuteCoordinates π).isOpenEmbedding x = (Equiv.Perm.sign π : ℤ) • x := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [Equiv.Perm.sign_one, Units.val_one, one_smul]
    exact τ.pushOpen_eq_self _ _ _ (fun y => rfl) x
  | swap_mul π i j hij ih =>
    obtain ⟨v, hv, h⟩ := exists_piLpCongrLeft_swap hij
    have e := τ.pushOpen_reflection hv (permuteCoordinates G X (Equiv.swap i j))
      (fun y => Prod.ext rfl (h y.2.out)) (fun _ => rfl)
      (isHomeomorph_permuteCoordinates _).isOpenEmbedding (zsmul_mem hx (Equiv.Perm.sign π : ℤ))
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, neg_smul, ← e, ← ih]
    exact (τ.pushOpen_pushOpen _ _ _ (permuteCoordinates G X π)
      (permuteCoordinates G X (Equiv.swap i j)) _ _ _ _ _ (fun _ => rfl) _ _ x).symm

/-- A permutation of the coordinates acts by its sign also when classes are pulled back. -/
theorem pullClass_permuteCoordinates {n : ℕ} (π : Equiv.Perm (Fin n))
    (hab : ∀ y, (EquivariantMap.fst : EquivariantMap G (Suspended G X n) X).1
      ((permuteCoordinates G X π).1 y) = EquivariantMap.fst.1 y)
    (hb : IsBundleMapAlong (MonoidHom.id G) (τ.suspension n) (τ.suspension n)
      (permuteCoordinates G X π).1 (τ.frameMap EquivariantMap.fst EquivariantMap.fst
        (permuteCoordinates G X π) hab))
    {x : equivariantK0 (τ.suspension n).action} (hx : x ∈ (τ.suspension n).twistedK) :
    hb.pullClass (isHomeomorph_permuteCoordinates π).isProperMap continuous_id x =
      (Equiv.Perm.sign π : ℤ) • x := by
  have hid : IsBundleMapAlong (MonoidHom.id G) (τ.suspension n) (τ.suspension n) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid' : IsBundleMap (τ.suspension n) (τ.suspension n) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hb.pullClass_push (isHomeomorph_permuteCoordinates π).isProperMap continuous_id hid
    isProperMap_id (τ.isBundleMap_frameMap EquivariantMap.fst EquivariantMap.fst
      (permuteCoordinates G X π) hab) (isHomeomorph_permuteCoordinates π).isOpenEmbedding
    hid' IsOpenEmbedding.id (fun _ => rfl) (fun y _ => ⟨y, rfl⟩) x
  rw [pullClass_self, hid'.push_eq_self _ (fun _ => rfl), ← pushOpen_eq_push,
    pushOpen_permuteCoordinates τ π hx, map_zsmul] at h
  have hs : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  conv_rhs => rw [← h]
  rw [smul_smul, hs, one_smul]

end KTheory.CompactOperatorBundle
