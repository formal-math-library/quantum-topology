/-
A projective resolution of the value of a cup on the ground field, for three fundamental ends.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.KhovanovStudies.WebsterCupValue
import Canon.Lemmas.KhovanovStudies.WebsterDerived.ProjectiveValue
import Canon.Lemmas.KhovanovStudies.WebsterSMove.CupSimple
import Canon.Lemmas.KhovanovStudies.WebsterSMove.IdemProj
import Canon.Lemmas.KhovanovStudies.WebsterSMove.ThreeEnds

/-!
# A resolution of the value of a cup

For three red strands of weight one the cup that joins the second and the third sends the ground
field to the simple module `S` of the middle position, in homological degree `1` and internal
degree `-d_i`.  The complex `T e₂ → T (e₁ + e₃) → T e₂`, in the degrees `-1`, `0`, `1`, is a
complex of projectives of `C↑` with a quasi-isomorphism to it.

## Main definitions

* `KhovanovStudies.WebsterSMove.resolution`: the complex of projectives.

## Main results

* `KhovanovStudies.WebsterSMove.nonempty_iso_resolution_cupComplex`
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterSMove

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open WebsterCapBeside (allOnes)
open FloerLinks.Webster (IsProjectiveCplx)
open KLR.TensorProductAlgebra (idem_mem_grading idem_mul_idem mk_mem_grading FMod.forget)

/-- The action of a module is associative. -/
theorem mul_smul_module {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (a b : R) (x : V) :
    (a * b) • x = a • b • x :=
  mul_smul a b x

variable {I k : Type u} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (C : CartanDatum I)
  (D : ℕ) [Fact (IsParameterPolynomials C Q)] (i : I)

omit [Fact (IsParameterPolynomials C Q)] in
/-- A diagram has the degree of its dots and of the red strands that it crosses. -/
theorem arc_mem_grading (a : ℕ) {p q : ℕ} (hp : p ≤ 3) (hq : q ≤ 3) :
    arc Q 1 i a p q ∈ grading C Q D (allOnes (I := I) 1) ({i} : Multiset I)
      (symmetrizer C D i * (2 * a + |(q : ℤ) - p|)) := by
  have h := mk_mem_grading Q (allOnes (I := I) 1) (form C D) (symmetrizer C D)
    (StendhalAlgebra.word_mem_grading Q (allOnes (I := I) 1) i (form C D) (symmetrizer C D) a
      hp hq)
  rw [lamSum_allOnes 1 i hp, lamSum_allOnes 1 i hq,
    show 2 * symmetrizer C D i * (a : ℤ) + symmetrizer C D i * |(q : ℤ) - p| =
      symmetrizer C D i * (2 * a + |(q : ℤ) - p|) by ring] at h
  exact h

omit [Fact (IsParameterPolynomials C Q)] in
/-- The middle idempotent has degree `0`. -/
theorem middle_mem_grading :
    posIdem Q 1 i 2 ∈ grading C Q D (allOnes (I := I) 1) ({i} : Multiset I) 0 :=
  idem_mem_grading (form C D) (symmetrizer C D) Q _ _

omit [Fact (IsParameterPolynomials C Q)] in
/-- The outer idempotent has degree `0`. -/
theorem outer_mem_grading :
    outer Q i ∈ grading C Q D (allOnes (I := I) 1) ({i} : Multiset I) 0 :=
  add_mem (idem_mem_grading (form C D) (symmetrizer C D) Q _ _)
    (idem_mem_grading (form C D) (symmetrizer C D) Q _ _)

omit [Fact (IsParameterPolynomials C Q)] in
/-- The inward crossings have degree `d_i`. -/
theorem inward_mem_grading : inward Q i ∈
    grading C Q D (allOnes (I := I) 1) ({i} : Multiset I) (symmetrizer C D i - 0) := by
  have h1 := arc_mem_grading Q C D i 0 (p := 1) (q := 2) (by omega) (by omega)
  have h2 := arc_mem_grading Q C D i 0 (p := 3) (q := 2) (by omega) (by omega)
  norm_num at h1 h2
  rw [sub_zero]
  exact sub_mem h1 h2

omit [Fact (IsParameterPolynomials C Q)] in
/-- The outward crossings have degree `d_i`. -/
theorem outward_mem_grading : outward Q i ∈
    grading C Q D (allOnes (I := I) 1) ({i} : Multiset I) (0 - -symmetrizer C D i) := by
  have h1 := arc_mem_grading Q C D i 0 (p := 2) (q := 1) (by omega) (by omega)
  have h2 := arc_mem_grading Q C D i 0 (p := 2) (q := 3) (by omega) (by omega)
  norm_num at h1 h2
  rw [zero_sub, neg_neg]
  exact add_mem h1 h2

/-- The projective of the middle position, in degree `a`. -/
abbrev middleProj (a : ℤ) : Mod C Q D (allOnes (I := I) 1) ({i} : Multiset I) :=
  idemProj (idem_mul_idem Q _ _) (middle_mem_grading Q C D i) a

/-- The projective of the two outer positions. -/
abbrev outerProj : Mod C Q D (allOnes (I := I) 1) ({i} : Multiset I) :=
  idemProj (outer_mul_outer Q i) (outer_mem_grading Q C D i) 0

/-- The terms of the resolution. -/
def resolutionX : ℤ → Mod C Q D (allOnes (I := I) 1) ({i} : Multiset I)
  | 1 => middleProj Q C D i (-symmetrizer C D i)
  | 0 => outerProj Q C D i
  | -1 => middleProj Q C D i (symmetrizer C D i)
  | _ => GradedModuleCatB.fdZero k _

/-- The map into the middle degree. -/
abbrev inwardHom : middleProj Q C D i (symmetrizer C D i) ⟶ outerProj Q C D i :=
  mulHom (idem_mul_idem Q _ _) (middle_mem_grading Q C D i) (symmetrizer C D i)
    (outer_mul_outer Q i) (outer_mem_grading Q C D i) (inward_mul_outer Q i)
    (inward_mem_grading Q C D i)

/-- The map out of the middle degree. -/
abbrev outwardHom : outerProj Q C D i ⟶ middleProj Q C D i (-symmetrizer C D i) :=
  mulHom (outer_mul_outer Q i) (outer_mem_grading Q C D i) 0
    (idem_mul_idem Q _ _) (middle_mem_grading Q C D i) (outward_mul_middle Q i)
    (outward_mem_grading Q C D i)

/-- Its value on coordinates. -/
theorem idemVal_inwardHom (v : (middleProj Q C D i (symmetrizer C D i)).obj.carrier) :
    idemVal (hf := outer_mul_outer Q i) (hdeg := outer_mem_grading Q C D i) (a := 0)
      ((inwardHom Q C D i).hom.1 v) = idemVal v * inward Q i :=
  idemVal_mulHom _ _ _ _ v

/-- Its value on coordinates. -/
theorem idemVal_outwardHom (v : (outerProj Q C D i).obj.carrier) :
    idemVal (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i)
      (a := -symmetrizer C D i) ((outwardHom Q C D i).hom.1 v) = idemVal v * outward Q i :=
  idemVal_mulHom _ _ _ _ v

/-- The differentials of the resolution. -/
def resolutionD : ∀ n : ℤ, resolutionX Q C D i n ⟶ resolutionX Q C D i (n + 1)
  | -1 => inwardHom Q C D i
  | 0 => outwardHom Q C D i
  | _ => 0

/-- They square to zero. -/
theorem resolutionD_comp (n : ℤ) :
    resolutionD Q C D i n ≫ resolutionD Q C D i (n + 1) = 0 := by
  match n with
  | -1 =>
    refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun v => idemVal_injective
      (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i)
      (a := -symmetrizer C D i) ?_)
    show idemVal (((outwardHom Q C D i).hom.1 ((inwardHom Q C D i).hom.1 v))) = 0
    refine (idemVal_outwardHom Q C D i _).trans ?_
    refine (congrArg (· * outward Q i) (idemVal_inwardHom Q C D i v)).trans ?_
    exact (mul_assoc _ _ _).trans ((congrArg _ (inward_mul_outward Q i)).trans (mul_zero _))
  | 0 => exact comp_zero
  | (_ + 1 : ℕ) => exact zero_comp
  | Int.negSucc (_ + 1) => exact zero_comp

/-- The complex of projectives. -/
def resolutionComplex :
    CochainComplex (Mod C Q D (allOnes (I := I) 1) ({i} : Multiset I)) ℤ :=
  CochainComplex.of (resolutionX Q C D i) (resolutionD Q C D i) (resolutionD_comp Q C D i)

/-- Its differentials. -/
theorem resolutionComplex_d (n : ℤ) :
    (resolutionComplex Q C D i).d n (n + 1) = resolutionD Q C D i n :=
  CochainComplex.of_d _ _ _

/-- It lies in `C↑`. -/
theorem scaledComplexes_resolutionComplex :
    scaledComplexes C Q D (allOnes (I := I) 1) ({i} : Multiset I)
      (resolutionComplex Q C D i) := by
  obtain ⟨b, hb⟩ := FloerLinks.Webster.exists_grading_lower_bound C Q D (allOnes (I := I) 1)
    ({i} : Multiset I)
  have hs : (0 : ℤ) ≤ symmetrizer C D i := mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg _)
  refine ⟨-(2 * (b : ℤ) + 2 * symmetrizer C D i + 2 * D + 1), 2, fun n j hnj => ?_⟩
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun v hv => ?_
  have low : ∀ {f : TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)}
      {hf : f * f = f}
      {hdeg : f ∈ grading C Q D (allOnes (I := I) 1) ({i} : Multiset I) 0} {a : ℤ}
      (v : (idemProj (C := C) (D := D) hf hdeg a).obj.carrier),
      v ∈ (idemProj (C := C) (D := D) hf hdeg a).obj.deg j → j - a < -(b : ℤ) → v = 0 :=
    fun v hv h => idemVal_injective ((Submodule.mem_bot k).1 (hb _ h ▸ mem_deg_iff.1 hv))
  change v ∈ (resolutionX Q C D i n).obj.deg j at hv
  match n, hnj, v, hv with
  | 1, hnj, v, hv =>
    exact low (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i) v hv (by omega)
  | 0, hnj, v, hv =>
    exact low (hf := outer_mul_outer Q i) (hdeg := outer_mem_grading Q C D i) v hv (by omega)
  | -1, hnj, v, hv =>
    exact low (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i) v hv (by omega)
  | (_ + 2 : ℕ), _, v, _ => exact rfl
  | Int.negSucc (_ + 1), _, v, _ => exact rfl

/-- The resolution, as an object of `C↑`. -/
def resolution : Cplx C Q D (allOnes (I := I) 1) ({i} : Multiset I) :=
  ⟨resolutionComplex Q C D i, scaledComplexes_resolutionComplex Q C D i⟩

/-- Its terms are projective. -/
theorem isProjectiveCplx_resolution : IsProjectiveCplx (resolution Q C D i) := fun n => by
  show Projective (resolutionX Q C D i n)
  match n with
  | 1 | -1 =>
    exact projective_idemProj (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i)
  | 0 => exact projective_idemProj (hf := outer_mul_outer Q i) (hdeg := outer_mem_grading Q C D i)
  | (_ + 2 : ℕ) => exact WebsterDerived.isZero_fdZero.projective
  | Int.negSucc (_ + 1) => exact WebsterDerived.isZero_fdZero.projective

section Augmentation

variable {M : GradedModuleCatB (grading C Q D (allOnes (I := I) 1) ({i} : Multiset I))} {x : M}
  (hx0 : x ∈ M.deg 0) (hxe : posIdem Q 1 i 2 • x = x)

include hxe in
/-- The outward crossings kill an element of a line at the middle position. -/
theorem outward_smul_eq_zero
    (hspan : ∀ y : M, ∃ r : k, algebraMap k
      (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) r • x = y) :
    outward Q i • x = 0 := by
  obtain ⟨r, hr⟩ := hspan (outward Q i • x)
  have h : outward Q i • x = outer Q i • outward Q i • x := by
    rw [← mul_smul_module, outer_mul_outward]
  rw [h, ← hr, GradedModuleCatB.smul_algebraMap_smul, ← hxe, ← mul_smul_module (outer Q i),
    outer_mul_middle, zero_smul, smul_zero]

/-- The map of the projective of the middle position onto an element at that position, with the
degrees moved down by `d_i`. -/
def augmentation : (middleProj Q C D i (-symmetrizer C D i)).obj ⟶
    M⟦-symmetrizer C D i⟧ :=
  GradedModuleCatB.ofLinearMap
    { toFun := fun v => (idemVal v • x : M.carrier)
      map_add' := fun v w => add_smul (idemVal v) (idemVal w) x
      map_smul' := fun a v => mul_smul_module a (idemVal v) x }
    fun n v hv => by
      show (idemVal v • x : M.carrier) ∈ M.deg (n - -symmetrizer C D i)
      have h := M.smul_mem (mem_deg_iff.1 hv) hx0
      rwa [add_zero] at h

variable (hspan : ∀ y : M, ∃ r : k, algebraMap k
  (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) r • x = y)

include hxe hspan in
/-- The outward crossings go to zero. -/
theorem augmentation_outwardHom (v : (outerProj Q C D i).obj.carrier) :
    (augmentation Q C D i (M := M) (x := x) hx0).1 ((outwardHom Q C D i).hom.1 v) = 0 := by
  show idemVal (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i)
    (a := -symmetrizer C D i) ((outwardHom Q C D i).hom.1 v) • x = 0
  rw [idemVal_outwardHom, mul_smul_module, outward_smul_eq_zero Q C D i hxe hspan, smul_zero]

include hxe hspan in
/-- It is onto. -/
theorem surjective_augmentation :
    Function.Surjective (augmentation Q C D i (M := M) (x := x) hx0).1 := fun y => by
  obtain ⟨r, hr⟩ := hspan y
  refine ⟨idemElem (idem_mul_idem Q _ _) (middle_mem_grading Q C D i) (-symmetrizer C D i)
    (algebraMap k _ r), ?_⟩
  show (algebraMap k _ r * posIdem Q 1 i 2) • x = y
  rw [mul_smul_module, hxe]
  exact hr

include hxe hspan in
/-- What it kills comes from the outer positions. -/
theorem exists_of_augmentation_eq_zero (hne : x ≠ 0)
    (v : (middleProj Q C D i (-symmetrizer C D i)).obj.carrier)
    (hv : (augmentation Q C D i (M := M) (x := x) hx0).1 v = 0) :
    ∃ w, (outwardHom Q C D i).hom.1 w = v := by
  change idemVal v • x = 0 at hv
  obtain ⟨c, w, hw, hcw⟩ := exists_smul_add_mul_outward Q i (v := idemVal v) (idemVal_mul _)
  rw [← hcw, add_smul, mul_smul_module w, outward_smul_eq_zero Q C D i hxe hspan, smul_zero,
    add_zero, Algebra.smul_def, mul_smul_module, hxe] at hv
  have hc : c = 0 := by
    by_contra hc
    refine hne ?_
    have h := congrArg (fun z : M.carrier => algebraMap k
      (TensorProductAlgebra Q (allOnes (I := I) 1) ({i} : Multiset I)) c⁻¹ • z) hv
    rw [← mul_smul_module, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul, smul_zero] at h
    exact h
  refine ⟨idemElem (outer_mul_outer Q i) (outer_mem_grading Q C D i) 0 w, ?_⟩
  refine idemVal_injective (hf := idem_mul_idem Q _ _)
    (hdeg := middle_mem_grading Q C D i) (a := -symmetrizer C D i) ?_
  refine (idemVal_outwardHom Q C D i _).trans ?_
  show w * outer Q i * outward Q i = _
  refine Eq.trans ?_ hcw
  rw [hw, hc, zero_smul, zero_add]

end Augmentation

/-- The resolution is exact in the degrees other than `1`. -/
theorem exactAt_resolution {n : ℤ} (hn : n ≠ 1) :
    ((FMod.forget (form C D) (symmetrizer C D) Q (allOnes (I := I) 1)
      ({i} : Multiset I)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (resolutionComplex Q C D i) |>.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  match n, hn with
  | 1, h => exact absurd rfl h
  | 0, _ =>
    refine (ShortComplex.moduleCat_exact_iff _).2 fun v hv => ?_
    change ((resolutionComplex Q C D i).d 0 (0 + 1)).hom.1 v = 0 at hv
    rw [resolutionComplex_d] at hv
    have h := (idemVal_outwardHom Q C D i v).symm.trans
      (congrArg (idemVal (hf := idem_mul_idem Q _ _) (hdeg := middle_mem_grading Q C D i)
        (a := -symmetrizer C D i)) hv)
    obtain ⟨w, hw, hwv⟩ := exists_mul_inward Q i (idemVal_mul _) h
    refine ⟨idemElem (idem_mul_idem Q _ _) (middle_mem_grading Q C D i) (symmetrizer C D i) w, ?_⟩
    show ((resolutionComplex Q C D i).d (-1) (-1 + 1)).hom.1 _ = _
    rw [resolutionComplex_d]
    refine idemVal_injective (hf := outer_mul_outer Q i)
      (hdeg := outer_mem_grading Q C D i) (a := 0) ?_
    refine (idemVal_inwardHom Q C D i _).trans ?_
    show w * posIdem Q 1 i 2 * inward Q i = _
    rw [hw]
    exact hwv
  | -1, _ =>
    refine (ShortComplex.moduleCat_exact_iff _).2 fun v hv => ?_
    change ((resolutionComplex Q C D i).d (-1) (-1 + 1)).hom.1 v = 0 at hv
    rw [resolutionComplex_d] at hv
    have h := (idemVal_inwardHom Q C D i v).symm.trans
      (congrArg (idemVal (hf := outer_mul_outer Q i) (hdeg := outer_mem_grading Q C D i)
        (a := 0)) hv)
    refine ⟨0, (map_zero _).trans (Eq.symm ?_)⟩
    exact idemVal_injective (hf := idem_mul_idem Q _ _)
      (hdeg := middle_mem_grading Q C D i) (a := symmetrizer C D i)
      (eq_zero_of_mul_inward Q i (idemVal_mul _) h)
  | (_ + 2 : ℕ), _ =>
    exact ShortComplex.exact_of_isZero_X₂ _
      ((FMod.forget _ _ Q _ _).map_isZero WebsterDerived.isZero_fdZero)
  | Int.negSucc (_ + 1), _ =>
    exact ShortComplex.exact_of_isZero_X₂ _
      ((FMod.forget _ _ Q _ _).map_isZero WebsterDerived.isZero_fdZero)

/-- A complex without differentials, zero outside degree `1`, that the projective of the middle
position covers with the image of the outer ones for kernel, is isomorphic to the resolution. -/
theorem nonempty_iso_of_augmentation
    (L : Cplx C Q D (allOnes (I := I) 1) ({i} : Multiset I)) (hd : ∀ p q, L.obj.d p q = 0)
    (hz : ∀ n : ℤ, n ≠ 1 → IsZero (L.obj.X n))
    (ε : middleProj Q C D i (-symmetrizer C D i) ⟶ L.obj.X 1)
    (hcomp : ∀ v, ε.hom.1 ((outwardHom Q C D i).hom.1 v) = 0)
    (hsurj : Function.Surjective ε.hom.1)
    (hker : ∀ v, ε.hom.1 v = 0 → ∃ w, (outwardHom Q C D i).hom.1 w = v) :
    Nonempty ((scaledQuasiIso C Q D _ _).Q.obj (resolution Q C D i) ≅
      (scaledQuasiIso C Q D _ _).Q.obj L) := by
  let f : ∀ n : ℤ, resolutionX Q C D i n ⟶ L.obj.X n
    | 1 => ε
    | _ => 0
  let φ : resolution Q C D i ⟶ L := ObjectProperty.homMk
    { f := f
      comm' := fun p q hpq => by
        obtain rfl : p + 1 = q := hpq
        refine ((congrArg (f p ≫ ·) (hd _ _)).trans comp_zero).trans (Eq.symm ?_)
        show (resolutionComplex Q C D i).d p (p + 1) ≫ f (p + 1) = 0
        rw [resolutionComplex_d]
        match p with
        | 0 => exact ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun v => hcomp v)
        | (_ + 1 : ℕ) => exact comp_zero
        | Int.negSucc 0 => exact comp_zero
        | Int.negSucc (_ + 1) => exact comp_zero }
  have hφ : scaledQuasiIso C Q D _ _ φ := by
    show QuasiIso _
    let F := FMod.forget (form C D) (symmetrizer C D) Q (allOnes (I := I) 1) ({i} : Multiset I)
    refine ⟨fun n => ?_⟩
    by_cases hn : n = 1
    · subst hn
      rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros']
      rotate_left
      · show F.map ((resolutionComplex Q C D i).d 1 (1 + 1)) = 0
        rw [resolutionComplex_d]
        exact F.map_zero _ _
      · exact (congrArg F.map (hd _ _)).trans (F.map_zero _ _)
      · exact (congrArg F.map (hd _ _)).trans (F.map_zero _ _)
      refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun v hv => ?_,
        (ModuleCat.epi_iff_surjective _).2 hsurj⟩
      obtain ⟨w, hw⟩ := hker v hv
      refine ⟨w, ?_⟩
      show ((resolutionComplex Q C D i).d 0 (0 + 1)).hom.1 _ = _
      rw [resolutionComplex_d]
      exact hw
    · rw [quasiIsoAt_iff_exactAt']
      · exact exactAt_resolution Q C D i hn
      · exact HomologicalComplex.ExactAt.of_isZero (F.map_isZero (hz n hn))
  have := Localization.inverts (scaledQuasiIso C Q D _ _).Q (scaledQuasiIso C Q D _ _) φ hφ
  exact ⟨asIso ((scaledQuasiIso C Q D _ _).Q.map φ)⟩

variable [Fintype I] [DecidableEq I]

/-- The value of the cup on the ground field, as a complex. -/
abbrev cupTarget : Cplx C Q D (allOnes (I := I) 1) ({i} : Multiset I) :=
  WebsterCupValue.cupComplex C D [i] Q (allOnes (I := I) 1) (1 : Fin 2) (symmetrizer C D i) (-1)

omit [Fintype I] in
/-- Outside degree `1` it is zero. -/
theorem isZero_cupTarget_X {n : ℤ} (hn : n ≠ 1) :
    IsZero ((cupTarget Q C D i).obj.X n) := by
  have := finite_cupBimodule C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) 0
  refine (gradingShift C Q D _ _ _).map_isZero ((tensorWith _).map_isZero ?_)
  show IsZero (if n + -1 = 0 then _ else GradedModuleCatB.fdZero k _)
  rw [if_neg (by omega)]
  exact WebsterDerived.isZero_fdZero

omit [Fintype I] in
/-- **The resolution maps to the value of the cup by a quasi-isomorphism.** -/
theorem nonempty_iso_resolution_cupComplex :
    Nonempty ((scaledQuasiIso C Q D _ _).Q.obj (resolution Q C D i) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (cupTarget Q C D i)) := by
  have := finite_cupBimodule C D Q [i] (allOnes (I := I) 1) (1 : Fin 2) 0
  obtain ⟨x, hx0, hxe, hxne, hxspan⟩ := exists_cupGenerator C D Q i
  let M : GradedModuleCatB (grading C Q D (allOnes (I := I) 1) ({i} : Multiset I)) :=
    (cupSimple C D Q i).obj
  let x' : M.carrier := x
  let ε : middleProj Q C D i (-symmetrizer C D i) ⟶ (cupTarget Q C D i).obj.X 1 :=
    ObjectProperty.homMk (augmentation Q C D i (M := M) (x := x') hx0)
  exact nonempty_iso_of_augmentation Q C D i (cupTarget Q C D i)
    (fun _ _ => WebsterCupValue.cupComplex_d C D [i] Q (allOnes (I := I) 1) _ _ _ _)
    (fun _ hn => isZero_cupTarget_X Q C D i hn) ε
    (augmentation_outwardHom Q C D i (M := M) (x := x') hx0 hxe hxspan)
    (surjective_augmentation Q C D i (M := M) (x := x') hx0 hxe hxspan)
    (exists_of_augmentation_eq_zero Q C D i (M := M) (x := x') hx0 hxe hxspan hxne)

end KhovanovStudies.WebsterSMove

end
