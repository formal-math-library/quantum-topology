/-
The classes of the torus which vanish on a coordinate line.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Lines of the first cohomology of the torus

A curve in a surface gives the subspace of the classes which vanish on it.  A homeomorphism
carries these subspaces as it carries the curves.  For the two coordinate lines `x = 1/2` and
`y = 1/2` of the torus they are the lines of `dx` and of `dy`.

## Main definitions

* `BordismPresentation.ModularFunctor.classesVanishingOn c`: the classes which vanish on `c`.
* `BordismPresentation.ModularFunctor.coordinateLine i`: the points whose coordinate `i` is `1/2`.

## Main results

* `BordismPresentation.ModularFunctor.comap_classesVanishingOn`: the image of a curve.
* `BordismPresentation.ModularFunctor.classesVanishingOn_line_zero`,
  `classesVanishingOn_line_one`: the two lines of the torus.
* `BordismPresentation.ModularFunctor.maslovIndexB_lines_swap`: the index
  of the three lines.
-/

open AlgebraicTopology Set Manifold.FlatTorus QuadraticMap
open scoped Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

section Curves

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of a subset. -/
def subsetIncl (c : Set X) : C(c, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The classes of degree one which vanish on the subset `c`. -/
def classesVanishingOn (c : Set X) : Submodule ℝ (singularCohomologyB ℝ X ℝ 1) :=
  LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (subsetIncl c))

/-- A class vanishing on the image of a curve is one whose pull-back vanishes on the curve. -/
theorem comap_classesVanishingOn (h : X ≃ₜ Y) (c : Set X) :
    (classesVanishingOn c).comap (singularCohomologyB.map ℝ ℝ 1 (h : C(X, Y))) =
      classesVanishingOn (h '' c) := by
  let e : c ≃ₜ (h '' c) := h.image c
  have hfac : (h : C(X, Y)).comp (subsetIncl c) = (subsetIncl (h '' c)).comp (e : C(c, h '' c)) :=
    rfl
  have hinj : Function.Injective (singularCohomologyB.map ℝ ℝ 1 (e : C(c, h '' c))) := by
    refine Function.LeftInverse.injective
      (g := singularCohomologyB.map ℝ ℝ 1 (e.symm : C(h '' c, c))) fun v => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (e : C(c, h '' c)).comp (e.symm : C(h '' c, c)) = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  ext v
  rw [Submodule.mem_comap, classesVanishingOn, classesVanishingOn, LinearMap.mem_ker,
    LinearMap.mem_ker, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hfac,
    singularCohomologyB.map_comp, LinearMap.comp_apply, map_eq_zero_iff _ hinj]

/-- The classes which vanish on a set retracted to are those killed by the retraction read in the
whole space. -/
theorem classesVanishingOn_eq_ker {c : Set X} (k : C(X, X)) (hk : ∀ x, k x ∈ c)
    (hfix : ∀ x ∈ c, k x = x) :
    classesVanishingOn c = LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 k) := by
  let r : C(X, c) := ⟨fun x => ⟨k x, hk x⟩, k.continuous.subtype_mk hk⟩
  have h1 : k = (subsetIncl c).comp r := rfl
  have h2 : subsetIncl c = k.comp (subsetIncl c) := ContinuousMap.ext fun x => (hfix x x.2).symm
  refine le_antisymm (fun v hv => ?_) fun v hv => ?_
  · rw [LinearMap.mem_ker, h1, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hv, map_zero]
  · rw [classesVanishingOn, LinearMap.mem_ker, h2, singularCohomologyB.map_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero]

end Curves

/-- The points of the torus whose coordinate `i` is `1/2`. -/
def coordinateLine (i : Fin 2) : Set (Manifold.FlatTorus 2) :=
  {q | q i = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}

/-- The matrix of the projection which forgets the coordinate `i`. -/
def forgetMatrix (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal fun j => if j = i then 0 else 1

/-- The map which puts `1/2` in the coordinate `i`. -/
def toLine (i : Fin 2) : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) :=
  ⟨fun q => Function.update q i ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
    continuous_id.update i continuous_const⟩

/-- It moves to the projection which forgets that coordinate. -/
theorem homotopic_toLine (i : Fin 2) :
    (matrixContinuousMap (forgetMatrix i)).Homotopic (toLine i) := by
  refine ⟨{ toFun := fun p => Function.update p.2 i (((p.1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
            continuous_toFun := continuous_snd.update i
              ((AddCircle.continuous_mk' (1 : ℝ)).comp
                ((continuous_subtype_val.comp continuous_fst).div_const 2))
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_ }⟩
  · funext j
    show _ = ∑ k, forgetMatrix i j k • q k
    rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [forgetMatrix, Matrix.diagonal_apply_ne _ hk.symm, zero_smul]) (by simp),
      forgetMatrix, Matrix.diagonal_apply_eq]
    by_cases h : j = i
    · subst h
      rw [if_pos rfl, zero_smul]
      exact (Function.update_self _ _ _).trans (by simp)
    · rw [if_neg h, one_smul]
      exact Function.update_of_ne h _ _
  · show Function.update q i _ = Function.update q i _
    norm_num

/-- The classes vanishing on a coordinate line are those without the period of the other one. -/
theorem mem_classesVanishingOn_line_iff (i : Fin 2)
    (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    v ∈ classesVanishingOn (coordinateLine i) ↔
      (forgetMatrix i) 0 0 • periodOne ℝ v = 0 ∧ (forgetMatrix i) 1 1 • periodTwo ℝ v = 0 := by
  rw [classesVanishingOn_eq_ker (toLine i) (fun q => Function.update_self _ _ _)
      (fun q hq => by
        exact Function.update_eq_self_iff.2
          (show q i = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) from hq).symm),
    LinearMap.mem_ker, ← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 (homotopic_toLine i)]
  set w := singularCohomologyB.map ℝ ℝ 1 (matrixContinuousMap (forgetMatrix i)) v with hw
  have h1 : periodOne ℝ w = (forgetMatrix i) 0 0 • periodOne ℝ v := by
    rw [hw, periodOne_map_matrixContinuousMap]
    simp [forgetMatrix]
  have h2 : periodTwo ℝ w = (forgetMatrix i) 1 1 • periodTwo ℝ v := by
    rw [hw, periodTwo_map_matrixContinuousMap]
    simp [forgetMatrix]
  rw [← h1, ← h2]
  exact ⟨fun h => by simp [h],
    fun h => eq_of_periodOne_eq_of_periodTwo_eq ℝ (by simp [h.1]) (by simp [h.2])⟩

/-- The classes vanishing on `x = 1/2` form the line of `dx`. -/
theorem classesVanishingOn_line_zero :
    classesVanishingOn (coordinateLine 0) = ℝ ∙ windingClassOne ℝ := by
  ext v
  rw [mem_classesVanishingOn_line_iff, Submodule.mem_span_singleton]
  simp only [forgetMatrix, Matrix.diagonal_apply_eq, if_true, zero_smul, true_and,
    show ((1 : Fin 2) = 0) = False from eq_false (by decide), if_false, one_smul]
  refine ⟨fun h => ⟨periodOne ℝ v, ?_⟩, ?_⟩
  · conv_rhs => rw [eq_periodOne_smul_add_periodTwo_smul ℝ v, h, zero_smul, add_zero]
  · rintro ⟨a, rfl⟩
    simp [periodTwo_windingClassOne]

/-- The classes vanishing on `y = 1/2` form the line of `dy`. -/
theorem classesVanishingOn_line_one :
    classesVanishingOn (coordinateLine 1) = ℝ ∙ windingClassTwo ℝ := by
  ext v
  rw [mem_classesVanishingOn_line_iff, Submodule.mem_span_singleton]
  simp only [forgetMatrix, Matrix.diagonal_apply_eq, if_true, zero_smul, and_true,
    show ((0 : Fin 2) = 1) = False from eq_false (by decide), if_false, one_smul]
  refine ⟨fun h => ⟨periodTwo ℝ v, ?_⟩, ?_⟩
  · conv_rhs => rw [eq_periodOne_smul_add_periodTwo_smul ℝ v, h, zero_smul, zero_add]
  · rintro ⟨a, rfl⟩
    simp [periodOne_windingClassTwo]

/-- The classes whose pull-back by a shear `(x, y) ↦ (x + y, y)` vanishes on `x = 1/2` form the
line of `dx - dy`. -/
theorem comap_dehnTwist_line_zero :
    (classesVanishingOn (coordinateLine 0)).comap (singularCohomologyB.map ℝ ℝ 1
        (matrixContinuousMap dehnTwistMatrix.1)) =
      ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ) := by
  ext v
  rw [classesVanishingOn_line_zero, Submodule.mem_comap, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  have h1 := map_dehnTwist_windingClassOne ℝ
  have h2 := map_dehnTwist_windingClassTwo ℝ
  constructor
  · rintro ⟨a, ha⟩
    have p1 := congrArg (periodOne ℝ) ha
    have p2 := congrArg (periodTwo ℝ) ha
    rw [periodOne_map_matrixContinuousMap] at p1
    rw [periodTwo_map_matrixContinuousMap] at p2
    simp [dehnTwistMatrix, periodOne_windingClassOne, periodTwo_windingClassOne] at p1 p2
    refine ⟨periodOne ℝ v, ?_⟩
    conv_rhs => rw [eq_periodOne_smul_add_periodTwo_smul ℝ v,
      show periodTwo ℝ v = -periodOne ℝ v by linarith, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  · rintro ⟨a, rfl⟩
    refine ⟨a, eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_⟩
    · rw [periodOne_map_matrixContinuousMap]
      simp [dehnTwistMatrix, periodOne_windingClassOne, periodOne_windingClassTwo]
    · rw [periodTwo_map_matrixContinuousMap]
      simp [dehnTwistMatrix, periodTwo_windingClassOne, periodTwo_windingClassTwo,
        periodOne_windingClassOne, periodOne_windingClassTwo]

section Index

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) {x y : V}

/-- The pairs of the lines of `x`, `y` and `x + y` for vectors with `B x y ≠ 0` form one line, on
which the quadratic form is `-B x y` times a square. -/
theorem maslov_pairs_lines (hB : ∀ v, B v v = 0) (hxy : B x y ≠ 0) :
    LinearMap.BilinForm.maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = ℝ ∙ ((x, y) : V × V) ∧
      ∀ q : LinearMap.BilinForm.maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)),
        ∃ a : ℝ, (q : V × V) = a • (x, y) ∧
          LinearMap.BilinForm.maslovForm B _ _ _ q = -(B x y * (a * a)) := by
  have hdom : LinearMap.BilinForm.maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) =
      ℝ ∙ ((x, y) : V × V) := by
    ext q
    simp only [LinearMap.BilinForm.maslovDomain, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_comap, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, c, hc⟩
      rw [← ha, ← hb] at hc
      have h1 := congrArg (fun v => B v y) hc
      have h2 := congrArg (fun v => B x v) hc
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB, mul_zero, add_zero, zero_add] at h1 h2
      obtain rfl : c = a := mul_right_cancel₀ hxy h1
      obtain rfl : c = b := mul_right_cancel₀ hxy h2
      exact ⟨c, Prod.ext ha hb⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨a, rfl⟩, a, rfl⟩, a, smul_add a x y⟩
  refine ⟨hdom, fun q => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hdom ▸ q.2 : (q : V × V) ∈ ℝ ∙ (x, y))
  refine ⟨a, ha.symm, ?_⟩
  have hyx : B y x = -B x y := (LinearMap.IsAlt.neg (B := B) hB x y).symm
  simp [LinearMap.BilinForm.maslovForm, ← ha, hB, hyx]
  ring

/-- The index of the lines of `x`, `y` and `x + y` is `-1` for `B x y > 0`. -/
theorem maslovIndexB_lines_of_pos (hB : ∀ v, B v v = 0) (hxy : 0 < B x y) :
    B.maslovIndexB (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = -1 := by
  obtain ⟨hdom, hval⟩ := maslov_pairs_lines B hB hxy.ne'
  have hp : ((x, y) : V × V) ≠ 0 := fun h => by
    rw [show x = 0 from congrArg Prod.fst h, map_zero, LinearMap.zero_apply] at hxy
    exact lt_irrefl _ hxy
  have hrank : Module.finrank ℝ ↥(LinearMap.BilinForm.maslovDomain (ℝ ∙ x) (ℝ ∙ y)
      (ℝ ∙ (x + y))) = 1 := by
    rw [hdom]
    exact finrank_span_singleton hp
  have : FiniteDimensional ℝ ↥(LinearMap.BilinForm.maslovDomain (ℝ ∙ x) (ℝ ∙ y)
      (ℝ ∙ (x + y))) := FiniteDimensional.of_finrank_eq_succ hrank
  have hle := le_sigPos_of_posDef (V := ⊤)
    (-LinearMap.BilinForm.maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) fun q hq => by
      obtain ⟨a, ha, h⟩ := hval q.1
      rw [QuadraticMap.restrict_apply, _root_.neg_apply, h, neg_neg]
      refine mul_pos hxy (mul_self_pos.2 fun h0 => hq (Subtype.ext (Subtype.ext ?_)))
      rw [ha, h0, zero_smul]
      rfl
  have hge := sigPos_le_finrank (-LinearMap.BilinForm.maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)))
  rw [finrank_top, hrank] at hle
  rw [hrank] at hge
  rw [LinearMap.BilinForm.maslovIndexB, Goeritz.sigPos_eq_zero_of_nonpos _ fun q => by
      obtain ⟨a, -, h⟩ := hval q
      rw [h]
      nlinarith [mul_self_nonneg a],
    ← sigPos_neg, le_antisymm hge hle]
  norm_num

/-- Changing the sign of the form changes the sign of the index. -/
theorem maslovIndexB_neg (L₁ L₂ L₃ : Submodule ℝ V) :
    (-B).maslovIndexB L₁ L₂ L₃ = -B.maslovIndexB L₁ L₂ L₃ := by
  have h : LinearMap.BilinForm.maslovForm (-B) L₁ L₂ L₃ =
      -LinearMap.BilinForm.maslovForm B L₁ L₂ L₃ := by
    ext q
    simp [LinearMap.BilinForm.maslovForm]
  have h' : sigNeg (-LinearMap.BilinForm.maslovForm B L₁ L₂ L₃) =
      sigPos (LinearMap.BilinForm.maslovForm B L₁ L₂ L₃) := by
    rw [← sigPos_neg]
    exact congrArg sigPos (QuadraticMap.ext fun q => by simp)
  rw [LinearMap.BilinForm.maslovIndexB, LinearMap.BilinForm.maslovIndexB, h, h', sigPos_neg]
  ring

/-- The index of the lines of `x`, `y` and `x + y` is `1` for `B x y < 0`. -/
theorem maslovIndexB_lines_of_neg (hB : ∀ v, B v v = 0) (hxy : B x y < 0) :
    B.maslovIndexB (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = 1 := by
  have h := maslovIndexB_lines_of_pos (-B) (fun v => by simp [hB]) (x := x) (y := y) (by simpa)
  rw [maslovIndexB_neg] at h
  linarith

end Index

/-- The index of the lines of `dy`, of `dx - dy` and of `dx` is `1`. -/
theorem maslovIndexB_lines_swap :
    (periodForm ℝ).maslovIndexB (ℝ ∙ windingClassTwo ℝ)
      (ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ)) (ℝ ∙ windingClassOne ℝ) = 1 := by
  conv_lhs =>
    arg 4
    rw [← add_sub_cancel (windingClassTwo ℝ) (windingClassOne ℝ)]
  refine maslovIndexB_lines_of_neg _ (periodForm_self ℝ) ?_
  rw [map_sub, periodForm_self, periodForm_windingClassTwo_windingClassOne]
  norm_num

end BordismPresentation.ModularFunctor

end
