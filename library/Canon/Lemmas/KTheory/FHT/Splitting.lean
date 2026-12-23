/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusCharacter
import Canon.Lemmas.KTheory.Sections.Maps

/-!
# Splittings of a twisting over a point fixed by a torus

A torus in the group of a twisting, given by a map `a` of `ℝ^ι`, acts on the frames over a point
that it fixes; a splitting is a frame together with a unitary representation of the torus that
moves it alike.  Up to a change of the frame the splittings over a point are a torsor for the
weights, and an element of the group that normalises the torus maps them affinely.

A shift by `μ` multiplies the representation by the inverse of the character of `μ`: the twisted
characters, the eigenvalues of a lift relative to the representation, are then multiplied by it.

## Main results

* `KTheory.CompactOperatorBundle.TorusSplitting`: splittings, with their shifts and translates.
* `KTheory.CompactOperatorBundle.SplittingClass`: splittings up to a change of frame.
* `KTheory.CompactOperatorBundle.existsUnique_shift_eq`: the torsor of the classes over a point.
* `KTheory.CompactOperatorBundle.SplittingClass.map_shift`: translates are affine.
-/

open LieStrata

noncomputable section

namespace KTheory

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Scalars

variable [Fintype ι]

/-- The scalar unitary operator of the inverse of the character of a weight. -/
def weightUnitary (μ : ι → ℤ) (y : ι → ℝ) : unitary (H →L[ℂ] H) :=
  ⟨(weightExp (-μ) y : ℂ) • 1, Unitary.mem_iff.2 ⟨by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul], by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩

/-- The operator of the scalar of a weight. -/
theorem coe_weightUnitary (μ : ι → ℤ) (y : ι → ℝ) :
    (weightUnitary (H := H) μ y : H →L[ℂ] H) = (weightExp (-μ) y : ℂ) • 1 := rfl

/-- The scalar of zero is one. -/
@[simp]
theorem weightUnitary_zero (y : ι → ℝ) : weightUnitary (H := H) 0 y = 1 :=
  Subtype.ext (by simp [coe_weightUnitary])

/-- The scalars of weights add. -/
theorem weightUnitary_add_weight (μ ν : ι → ℤ) (y : ι → ℝ) :
    weightUnitary (H := H) (μ + ν) y = weightUnitary μ y * weightUnitary ν y :=
  Subtype.ext (by
    simp [coe_weightUnitary, weightExp_add_weight, smul_smul, mul_comm])

/-- The scalars are a representation. -/
theorem weightUnitary_add (μ : ι → ℤ) (y y' : ι → ℝ) :
    weightUnitary (H := H) μ (y + y') = weightUnitary μ y * weightUnitary μ y' :=
  Subtype.ext (by simp [coe_weightUnitary, weightExp_add, smul_smul, mul_comm])

/-- A scalar commutes with every unitary operator. -/
theorem weightUnitary_mul_comm (μ : ι → ℤ) (y : ι → ℝ) (w : unitary (H →L[ℂ] H)) :
    weightUnitary μ y * w = w * weightUnitary μ y :=
  Subtype.ext (by simp [coe_weightUnitary])

end Scalars

namespace CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (a : (ι → ℝ) → G)

/-- A frame over a point fixed by the torus `a`, with a unitary representation of the torus that
moves it as the torus does. -/
structure TorusSplitting where
  /-- The frame. -/
  frame : P
  /-- The representation. -/
  rep : (ι → ℝ) → unitary (H →L[ℂ] H)
  /-- It is strongly continuous. -/
  continuous_rep : ∀ v : H, Continuous fun y => (rep y : H →L[ℂ] H) v
  /-- It is a representation of `ℝ^ι`. -/
  rep_add : ∀ y y', rep (y + y') = rep y * rep y'
  /-- It descends to the torus. -/
  rep_int : ∀ m : ι → ℤ, rep (fun i => (m i : ℝ)) = 1
  /-- It moves the frame as the torus does. -/
  smul_frame : ∀ y, a y • frame = τ.act frame (rep y)

variable {τ a}

namespace TorusSplitting

/-- Splittings with the same frame and representation are equal. -/
@[ext]
theorem ext' {S T : τ.TorusSplitting a} (h₁ : S.frame = T.frame) (h₂ : S.rep = T.rep) : S = T := by
  cases S; cases T; simp_all

/-- The point of a splitting. -/
def point (S : τ.TorusSplitting a) : X :=
  τ.proj S.frame

/-- The torus fixes the point of a splitting. -/
theorem smul_point (S : τ.TorusSplitting a) (y : ι → ℝ) : a y • S.point = S.point := by
  rw [point, ← τ.proj_smul, S.smul_frame, τ.proj_act]

/-- A splitting moved by a unitary operator. -/
def move (S : τ.TorusSplitting a) (w : unitary (H →L[ℂ] H)) : τ.TorusSplitting a where
  frame := τ.act S.frame w
  rep y := w⁻¹ * S.rep y * w
  continuous_rep v :=
    show Continuous fun y => ((w⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
      ((S.rep y : H →L[ℂ] H) ((w : H →L[ℂ] H) v)) from
    (ContinuousLinearMap.continuous _).comp (S.continuous_rep _)
  rep_add y y' := by rw [S.rep_add]; group
  rep_int m := by simp [S.rep_int]
  smul_frame y := by
    rw [τ.smul_act, S.smul_frame, τ.act_mul, τ.act_mul]
    group

/-- The frame of a moved splitting. -/
@[simp]
theorem move_frame (S : τ.TorusSplitting a) (w : unitary (H →L[ℂ] H)) :
    (S.move w).frame = τ.act S.frame w := rfl

/-- The representation of a moved splitting. -/
@[simp]
theorem move_rep (S : τ.TorusSplitting a) (w : unitary (H →L[ℂ] H)) (y : ι → ℝ) :
    (S.move w).rep y = w⁻¹ * S.rep y * w := rfl

/-- Moving by one does nothing. -/
theorem move_one (S : τ.TorusSplitting a) : S.move 1 = S :=
  ext' (τ.act_one _) (funext fun y => by simp)

/-- Moving twice is moving by the product. -/
theorem move_move (S : τ.TorusSplitting a) (v w : unitary (H →L[ℂ] H)) :
    (S.move v).move w = S.move (v * w) :=
  ext' (τ.act_mul _ _ _) (funext fun y => by simp only [move_rep]; group)

/-- A moved splitting has the same point. -/
theorem point_move (S : τ.TorusSplitting a) (w : unitary (H →L[ℂ] H)) :
    (S.move w).point = S.point :=
  τ.proj_act _ _

variable [Fintype ι]

/-- The shift of a splitting by a weight. -/
def shift (S : τ.TorusSplitting a) (μ : ι → ℤ) : τ.TorusSplitting a where
  frame := S.frame
  rep y := weightUnitary μ y * S.rep y
  continuous_rep v := by
    simp only [Submonoid.coe_mul, coe_weightUnitary, smul_mul_assoc, one_mul,
      FunLike.coe_smul, Pi.smul_apply]
    exact (continuous_subtype_val.comp (continuous_weightExp (-μ))).smul (S.continuous_rep v)
  rep_add y y' := by
    rw [weightUnitary_add, S.rep_add, mul_assoc, mul_assoc,
      ← mul_assoc (weightUnitary μ y'), weightUnitary_mul_comm μ y' (S.rep y), mul_assoc]
  rep_int m := Subtype.ext (by simp [S.rep_int, coe_weightUnitary, weightExp_intCast])
  smul_frame y := by
    rw [← τ.act_mul, τ.act_eq_self_of_eq_smul_one _ _ _ (coe_weightUnitary μ y), S.smul_frame]

/-- The representation of a shifted splitting. -/
@[simp]
theorem shift_rep (S : τ.TorusSplitting a) (μ : ι → ℤ) (y : ι → ℝ) :
    (S.shift μ).rep y = weightUnitary μ y * S.rep y := rfl

/-- The frame of a shifted splitting. -/
@[simp]
theorem shift_frame (S : τ.TorusSplitting a) (μ : ι → ℤ) : (S.shift μ).frame = S.frame := rfl

/-- The shift by zero does nothing. -/
theorem shift_zero (S : τ.TorusSplitting a) : S.shift 0 = S :=
  ext' rfl (funext fun y => by simp)

/-- Shifts add. -/
theorem shift_shift (S : τ.TorusSplitting a) (μ ν : ι → ℤ) :
    (S.shift μ).shift ν = S.shift (ν + μ) :=
  ext' rfl (funext fun y => by simp [weightUnitary_add_weight, mul_assoc])

/-- Shifts commute with changes of frame. -/
theorem shift_move (S : τ.TorusSplitting a) (μ : ι → ℤ) (w : unitary (H →L[ℂ] H)) :
    (S.shift μ).move w = (S.move w).shift μ := by
  refine ext' rfl (funext fun y => ?_)
  simp only [move_rep, shift_rep]
  rw [← mul_assoc, ← weightUnitary_mul_comm μ y w⁻¹]
  group

/-- Two splittings with one frame differ by a weight. -/
theorem exists_shift_eq {S T : τ.TorusSplitting a} (h : T.frame = S.frame) :
    ∃ μ, T = S.shift μ := by
  have hex : ∀ y, ∃ z : ℂ, (T.rep y : H →L[ℂ] H) = z • (S.rep y : H →L[ℂ] H) := fun y =>
    (τ.act_eq_act_iff S.frame _ _).1 (by rw [← S.smul_frame, ← h, T.smul_frame])
  choose z hz using hex
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  have hval : ∀ y, z y = inner ℂ ((S.rep y : H →L[ℂ] H) f) ((T.rep y : H →L[ℂ] H) f) := fun y => by
    rw [hz, FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, hf]), mul_one]
  have hnorm : ∀ y, ‖z y‖ = 1 := fun y => by
    have h₁ := congrArg (fun A : H →L[ℂ] H => ‖A f‖) (hz y)
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Unitary.norm_map, Unitary.norm_map, hf,
      mul_one] at h₁
    exact h₁.symm
  let c : (ι → ℝ) → Circle := fun y => ⟨z y, mem_sphere_zero_iff_norm.2 (hnorm y)⟩
  have hzc : Continuous z :=
    ((S.continuous_rep f).inner (T.continuous_rep f)).congr fun y => (hval y).symm
  have hinv : ∀ y (w w' : ℂ), w • (S.rep y : H →L[ℂ] H) = w' • (S.rep y : H →L[ℂ] H) → w = w' :=
    fun y w w' e => by
      by_contra hne
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
      have h0 := e.resolve_left (sub_ne_zero.2 hne)
      simpa [h0, hf] using Unitary.norm_map (S.rep y) f
  have hadd : ∀ y y', c (y + y') = c y * c y' := fun y y' => Subtype.ext <| hinv (y + y') _ _ <| by
    show z (y + y') • (S.rep (y + y') : H →L[ℂ] H) = (z y * z y') • _
    rw [← hz, T.rep_add, S.rep_add, Submonoid.coe_mul, Submonoid.coe_mul, hz, hz,
      smul_mul_smul_comm]
  have hint : ∀ m : ι → ℤ, c (fun i => (m i : ℝ)) = 1 := fun m => Subtype.ext <| hinv _ _ _ <| by
    show z _ • (S.rep _ : H →L[ℂ] H) = (1 : ℂ) • _
    rw [one_smul, ← hz, T.rep_int, S.rep_int]
  have hc : Continuous c := hzc.subtype_mk _
  obtain ⟨μ, hμ, -⟩ := existsUnique_weightExp_eq hc hadd hint
  refine ⟨-μ, ext' h (funext fun y => Subtype.ext ?_)⟩
  rw [shift_rep, Submonoid.coe_mul, coe_weightUnitary, neg_neg, smul_mul_assoc, one_mul, hμ]
  exact hz y

/-- A shift that is a change of frame is trivial. -/
theorem eq_zero_of_shift_eq_move {S : τ.TorusSplitting a} {μ : ι → ℤ}
    {w : unitary (H →L[ℂ] H)} (h : S.shift μ = S.move w) : μ = 0 := by
  obtain ⟨z, hz⟩ := (τ.act_eq_self_iff S.frame w).1 (congrArg frame h).symm
  refine neg_eq_zero.1 (eq_zero_of_weightExp_eq_one fun y => Circle.ext ?_)
  have h₁ : (S.shift μ).rep y = S.rep y := by
    rw [h, move_rep, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact Subtype.ext (by simp [hz])
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  have hne : (S.rep y : H →L[ℂ] H) f ≠ 0 := fun h0 => by
    simpa [h0, hf] using Unitary.norm_map (S.rep y) f
  have h₂ := congrArg (fun A : unitary (H →L[ℂ] H) => (A : H →L[ℂ] H) f) h₁
  simp only [shift_rep, Submonoid.coe_mul, coe_weightUnitary, smul_mul_assoc, one_mul,
    FunLike.coe_smul, Pi.smul_apply] at h₂
  exact smul_left_injective ℂ hne (h₂.trans (one_smul ℂ _).symm)

/-- The translate of a splitting by an element `g` that normalises the torus, acting on it by
the linear automorphism `A`. -/
def map (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hg : ∀ y, a (A y) = g * a y * g⁻¹)
    (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ))
    (S : τ.TorusSplitting a) : τ.TorusSplitting a where
  frame := g • S.frame
  rep y := S.rep (A.symm y)
  continuous_rep v :=
    (S.continuous_rep v).comp A.symm.toLinearMap.continuous_of_finiteDimensional
  rep_add y y' := by rw [map_add, S.rep_add]
  rep_int m := by
    obtain ⟨m', hm'⟩ := hA m
    rw [hm', S.rep_int]
  smul_frame y := by
    have h := hg (A.symm y)
    rw [A.apply_symm_apply] at h
    rw [h, mul_smul, mul_smul, inv_smul_smul, S.smul_frame, τ.smul_act]

variable {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}

/-- The representation of a translate. -/
@[simp]
theorem map_rep (S : τ.TorusSplitting a) (y : ι → ℝ) :
    (map g A hg hA S).rep y = S.rep (A.symm y) := rfl

/-- The frame of a translate. -/
@[simp]
theorem map_frame (S : τ.TorusSplitting a) : (map g A hg hA S).frame = g • S.frame := rfl

/-- Translation commutes with the changes of frame. -/
theorem map_move (S : τ.TorusSplitting a) (w : unitary (H →L[ℂ] H)) :
    map g A hg hA (S.move w) = (map g A hg hA S).move w :=
  ext' (τ.smul_act _ _ _) rfl

/-- Translation turns a shift into the shift by the transformed weight. -/
theorem map_shift (S : τ.TorusSplitting a) {μ μ' : ι → ℤ}
    (hμ : ∀ y, weightForm μ' (A y) = weightForm μ y) :
    map g A hg hA (S.shift μ) = (map g A hg hA S).shift μ' := by
  refine ext' rfl (funext fun y => ?_)
  have he : ∀ ν ν' : ι → ℤ, (∀ y, weightForm ν' (A y) = weightForm ν y) → ∀ z,
      weightExp ν (A.symm z) = weightExp ν' z := fun ν ν' h z => by
    simp [weightExp, ← h (A.symm z)]
  simp only [map_rep, shift_rep]
  congr 1
  refine Subtype.ext ?_
  rw [coe_weightUnitary, coe_weightUnitary, he (-μ) (-μ')]
  intro z
  have h := hμ z
  simp only [weightForm_apply, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h ⊢
  rw [h]

end TorusSplitting

/-- Two splittings are equivalent when one is moved to the other. -/
def splittingSetoid (τ : CompactOperatorBundle G X H P) (a : (ι → ℝ) → G) :
    Setoid (τ.TorusSplitting a) where
  r S T := ∃ w, T = S.move w
  iseqv := ⟨fun S => ⟨1, S.move_one.symm⟩,
    fun ⟨w, h⟩ => ⟨w⁻¹, by rw [h, TorusSplitting.move_move, mul_inv_cancel,
      TorusSplitting.move_one]⟩,
    fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v * w, by rw [hw, hv, TorusSplitting.move_move]⟩⟩

variable (τ a) in
/-- A splitting up to a change of frame. -/
def SplittingClass : Type _ :=
  Quotient (splittingSetoid τ a)

/-- The class of a splitting. -/
def TorusSplitting.toClass (S : τ.TorusSplitting a) : τ.SplittingClass a :=
  Quotient.mk (splittingSetoid τ a) S

/-- Splittings have the same class when one is moved to the other. -/
theorem TorusSplitting.toClass_eq_iff {S T : τ.TorusSplitting a} :
    S.toClass = T.toClass ↔ ∃ w, T = S.move w :=
  Quotient.eq (r := splittingSetoid τ a)

namespace SplittingClass

/-- Every class is that of a splitting. -/
theorem exists_toClass_eq (C : τ.SplittingClass a) : ∃ S : τ.TorusSplitting a, S.toClass = C :=
  Quotient.exists_rep C

/-- The point of a class. -/
def point : τ.SplittingClass a → X :=
  Quotient.lift TorusSplitting.point fun S T ⟨w, h⟩ => by rw [h, TorusSplitting.point_move]

/-- The point of the class of a splitting. -/
@[simp]
theorem point_toClass (S : τ.TorusSplitting a) : point S.toClass = S.point := rfl

variable [Fintype ι]

/-- The shift of a class. -/
def shift (μ : ι → ℤ) : τ.SplittingClass a → τ.SplittingClass a :=
  Quotient.lift (fun S => (S.shift μ).toClass) fun S T ⟨w, h⟩ =>
    TorusSplitting.toClass_eq_iff.2 ⟨w, by rw [h, TorusSplitting.shift_move]⟩

/-- The shift of the class of a splitting. -/
@[simp]
theorem shift_toClass (μ : ι → ℤ) (S : τ.TorusSplitting a) :
    shift μ S.toClass = (S.shift μ).toClass := rfl

/-- A shift has the same point. -/
@[simp]
theorem point_shift (μ : ι → ℤ) (C : τ.SplittingClass a) : (C.shift μ).point = C.point := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  rfl

/-- The shift by zero is the identity. -/
@[simp]
theorem shift_zero (C : τ.SplittingClass a) : C.shift 0 = C := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  rw [shift_toClass, TorusSplitting.shift_zero]

/-- Shifts add. -/
@[simp]
theorem shift_shift (μ ν : ι → ℤ) (C : τ.SplittingClass a) :
    (C.shift μ).shift ν = C.shift (ν + μ) := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  rw [shift_toClass, shift_toClass, TorusSplitting.shift_shift]
  rfl

/-- Shifts are free. -/
theorem shift_injective (C : τ.SplittingClass a) :
    Function.Injective fun μ => C.shift μ := fun μ ν h => by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  have h' : (S.shift (ν - μ)).toClass = S.toClass := by
    have h₁ := congrArg (shift (-μ)) h
    simp only [shift_shift, neg_add_cancel, shift_zero] at h₁
    rw [← shift_toClass, sub_eq_add_neg, add_comm]
    exact h₁.symm
  obtain ⟨w, hw⟩ := TorusSplitting.toClass_eq_iff.1 h'.symm
  exact (sub_eq_zero.1 (TorusSplitting.eq_zero_of_shift_eq_move hw)).symm

/-- The translate of a class. -/
def map (g : G) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hg : ∀ y, a (A y) = g * a y * g⁻¹)
    (hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)) :
    τ.SplittingClass a → τ.SplittingClass a :=
  Quotient.lift (fun S => (TorusSplitting.map g A hg hA S).toClass) fun S T ⟨w, h⟩ =>
    TorusSplitting.toClass_eq_iff.2 ⟨w, by rw [h, TorusSplitting.map_move]⟩

variable {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}

/-- The translate of the class of a splitting. -/
@[simp]
theorem map_toClass (S : τ.TorusSplitting a) :
    map g A hg hA S.toClass = (TorusSplitting.map g A hg hA S).toClass := rfl

/-- The point of a translate is the translate of the point. -/
@[simp]
theorem point_map (C : τ.SplittingClass a) : (C.map g A hg hA).point = g • C.point := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  exact τ.proj_smul g S.frame

/-- **Translation is affine**, with the transformation of the weights as linear part. -/
theorem map_shift (C : τ.SplittingClass a) {μ μ' : ι → ℤ}
    (hμ : ∀ y, weightForm μ' (A y) = weightForm μ y) :
    (C.shift μ).map g A hg hA = (C.map g A hg hA).shift μ' := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  rw [shift_toClass, map_toClass, map_toClass, shift_toClass, TorusSplitting.map_shift S hμ]

end SplittingClass

variable [Fintype ι] in
/-- **The classes over a point are a torsor for the weights.** -/
theorem existsUnique_shift_eq {C D : τ.SplittingClass a} (h : D.point = C.point) :
    ∃! μ, C.shift μ = D := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  obtain ⟨T, rfl⟩ := D.exists_toClass_eq
  obtain ⟨w, hw⟩ := τ.exists_act_eq S.frame T.frame h.symm
  obtain ⟨μ, hμ⟩ := TorusSplitting.exists_shift_eq (S := S.move w) (T := T) hw.symm
  refine ⟨μ, TorusSplitting.toClass_eq_iff.2 ⟨w, hμ.trans (S.shift_move μ w).symm⟩,
    fun ν hν => S.toClass.shift_injective (hν.trans ?_)⟩
  exact (TorusSplitting.toClass_eq_iff.2 ⟨w, hμ.trans (S.shift_move μ w).symm⟩).symm

end CompactOperatorBundle

end KTheory
