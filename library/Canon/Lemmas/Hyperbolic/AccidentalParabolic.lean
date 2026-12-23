/-
A closed surface group with a parabolic curve: discrete, faithful and not quasi-Fuchsian.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FareySet.TorusGroupFree
import Canon.Lemmas.GroupTheory.KleinMaskitCombination
import Canon.Lemmas.Hyperbolic.BentSurfaceGroup
import Canon.Lemmas.Hyperbolic.SurfaceSubgroupExamples
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetConj
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# A closed surface group with a parabolic curve

The group of the torus with one puncture acts on hyperbolic space over the real line, and its
conjugate by the translation `4 i` acts over the parallel line.  Both contain the translation by
`6`, the curve around the puncture, and away from its powers they play ping-pong with the two
halves of the space.  So together they are the amalgam of two free groups over that curve, which is
the group of the closed surface of genus two.  It is discrete, its matrices having Gaussian
entries; its limit set contains both lines and hence is no Jordan curve.

## Main definitions

* `Hyperbolic.AccidentalParabolic.accidentalGroup`: the group.
* `Hyperbolic.AccidentalParabolic.accidentalStructure`: the hyperbolic manifold of the group.

## Main results

* `Hyperbolic.AccidentalParabolic.isSurfaceGroup_accidentalGroup`: it is a closed surface group.
* `Hyperbolic.AccidentalParabolic.not_isSimpleClosedCurve_limitSet`: its limit set is no Jordan
  curve.

This file contains examples and lemmas only.
-/

noncomputable section

open Filter Topology Matrix Monoid Set
open scoped MatrixGroups OnePoint

namespace Hyperbolic.AccidentalParabolic

open QuasiFuchsianExamples FareySet.Modular UpperHalfSpace

/-! ### The two tori -/

/-- The group of the torus with one puncture, as a group of isometries over the real line. -/
def torusIsometry : torusGroup →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (moebius.comp (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp torusGroup.subtype

/-- The translation by `4 i`. -/
def shift : SL(2, ℂ) := ⟨!![1, 4 * Complex.I; 0, 1], by rw [det_fin_two_of]; ring⟩

/-- The isometry of the translation. -/
theorem shift_smul (p : UpperHalfSpace) : shift • p = mk (p.z + 4 * Complex.I) p.t p.t_pos := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z]; simp [shift, denom]
  · rw [smul_t]; simp [shift, denom]

/-- The isometry of the inverse translation. -/
theorem shift_inv_smul (p : UpperHalfSpace) :
    shift⁻¹ • p = mk (p.z - 4 * Complex.I) p.t p.t_pos := by
  rw [inv_smul_eq_iff, shift_smul]
  exact UpperHalfSpace.ext (by simp) rfl

/-- The two copies of the group of the torus: over the real line and over its translate. -/
def side : Fin 2 → torusGroup →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  ![torusIsometry, (MulAut.conj (moebius shift)).toMonoidHom.comp torusIsometry]

/-- The action of the second copy. -/
theorem side_one_apply (k : torusGroup) (p : UpperHalfSpace) :
    side 1 k p = shift • torusIsometry k (shift⁻¹ • p) := rfl

/-- An integer matrix divides the distance from the plane over the real line by the denominator. -/
theorem im_torusIsometry (k : torusGroup) (p : UpperHalfSpace) :
    (torusIsometry k p).z.im = p.z.im /
      denom (SpecialLinearGroup.map (Int.castRingHom ℂ) (k : SL(2, ℤ))) p := by
  have hdet := (k : SL(2, ℤ)).det_coe
  rw [det_fin_two] at hdet
  have hdet' : ((k : SL(2, ℤ)) 0 0 : ℝ) * (k : SL(2, ℤ)) 1 1 -
    (k : SL(2, ℤ)) 0 1 * (k : SL(2, ℤ)) 1 0 = 1 := by exact_mod_cast hdet
  change (SpecialLinearGroup.map (Int.castRingHom ℂ) (k : SL(2, ℤ)) • p).z.im = _
  rw [smul_z, Complex.div_ofReal_im]
  congr 1
  simp [map_entry, sq]
  linear_combination p.z.im * hdet'

/-- An element that moves `∞` brings the far part of the space near the plane over the real
line. -/
theorem abs_im_torusIsometry_le {k : torusGroup} (hk : (k : SL(2, ℤ)) 1 0 ≠ 0) {p : UpperHalfSpace}
    (hp : 2 ≤ |p.z.im|) : |(torusIsometry k p).z.im| ≤ 1 / 2 := by
  have hc : (1 : ℝ) ≤ ((k : SL(2, ℤ)) 1 0 : ℝ) ^ 2 := by
    have : 0 < ((k : SL(2, ℤ)) 1 0) ^ 2 := by positivity
    exact_mod_cast this
  have hd : |p.z.im| ^ 2 ≤ denom (SpecialLinearGroup.map (Int.castRingHom ℂ) (k : SL(2, ℤ))) p := by
    rw [denom, Complex.normSq_apply, sq_abs]
    simp [map_entry]
    nlinarith [mul_self_nonneg (((k : SL(2, ℤ)) 1 0 : ℝ) * p.z.re + (k : SL(2, ℤ)) 1 1),
      mul_nonneg (sq_nonneg ((k : SL(2, ℤ)) 1 0 : ℝ)) (sq_nonneg p.t),
      mul_le_mul_of_nonneg_right hc (sq_nonneg p.z.im)]
  have h0 : 0 < |p.z.im| := by linarith
  rw [im_torusIsometry, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hd),
    div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hd) two_pos]
  nlinarith

/-! ### The curve around the puncture -/

/-- The commutator of the two side pairings: the curve around the puncture. -/
def curve : torusGroup := (sidePairing 1)⁻¹ * (sidePairing 0)⁻¹ * sidePairing 1 * sidePairing 0

/-- The matrix of the curve. -/
theorem coe_curve : (curve : SL(2, ℤ)) = -ModularGroup.T ^ (6 : ℤ) := by
  simp only [curve, Subgroup.coe_mul, Subgroup.coe_inv]
  decide

/-- The elements that fix `∞` are the powers of the curve around the puncture. -/
theorem exists_eq_zpow {k : torusGroup} (hk : (k : SL(2, ℤ)) 1 0 = 0) :
    ∃ n : ℤ, k = curve ^ n := by
  obtain ⟨k, hk'⟩ := k
  replace hk : k 1 0 = 0 := hk
  have hdet := k.det_coe
  rw [det_fin_two, hk, mul_zero, sub_zero] at hdet
  have hsq : (curve : SL(2, ℤ)) ^ 2 = ModularGroup.T ^ (12 : ℤ) := by
    rw [coe_curve]; decide
  obtain ⟨h3, h4⟩ := mem_torusGroup.1 hk'
  have hT : ∀ m : ℤ, ((curve ^ (2 * m) : torusGroup) : SL(2, ℤ)) = ModularGroup.T ^ (12 * m) :=
      fun m => by
    rw [Subgroup.coe_zpow, _root_.zpow_mul, _root_.zpow_mul, ← hsq]; rfl
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · have h3' : (3 : ℤ) ∣ k 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by
      revert h3
      rw [h00, h11, hk]
      generalize ((k 0 1 : ℤ) : ZMod 3) = x
      revert x
      decide)
    have h4' : (4 : ℤ) ∣ k 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (by
      revert h4
      rw [h00, h11, hk]
      generalize ((k 0 1 : ℤ) : ZMod 4) = x
      revert x
      decide)
    obtain ⟨m, hm⟩ : (12 : ℤ) ∣ k 0 1 := by omega
    refine ⟨2 * m, Subtype.ext ?_⟩
    rw [hT]
    ext i j
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hk, hm]
  · have h3' : (3 : ℤ) ∣ k 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by
      revert h3
      rw [h00, h11, hk]
      generalize ((k 0 1 : ℤ) : ZMod 3) = x
      revert x
      decide)
    have h4' : (4 : ℤ) ∣ k 0 1 - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (by
      revert h4
      rw [h00, h11, hk]
      push_cast
      generalize ((k 0 1 : ℤ) : ZMod 4) = x
      revert x
      decide)
    obtain ⟨m, hm⟩ : (12 : ℤ) ∣ -k 0 1 - 6 := by omega
    refine ⟨2 * m + 1, Subtype.ext ?_⟩
    rw [_root_.zpow_add_one, Subgroup.coe_mul, hT, coe_curve, mul_neg, ← _root_.zpow_add]
    ext i j
    rw [SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hk]
    omega

/-- The curve around the puncture acts as the translation by `6`. -/
theorem torusIsometry_curve (p : UpperHalfSpace) :
    torusIsometry curve p = mk (p.z + 6) p.t p.t_pos := by
  change SpecialLinearGroup.map (Int.castRingHom ℂ) (curve : SL(2, ℤ)) • p = _
  have e : ∀ i j, (SpecialLinearGroup.map (Int.castRingHom ℂ) (curve : SL(2, ℤ))) i j =
      (((-ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) i j : ℤ) : ℂ) := fun i j => by rw [coe_curve]; rfl
  simp only [SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow] at e
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z]
    simp [e, denom, add_comm]
  · rw [smul_t]
    simp [e, denom]

/-- The powers of the curve act as the translations by the multiples of `6`. -/
theorem torusIsometry_curve_zpow (n : ℤ) (p : UpperHalfSpace) :
    (torusIsometry curve ^ n) p = mk (p.z + 6 * n) p.t p.t_pos := by
  induction n using Int.induction_on generalizing p with
  | zero => exact UpperHalfSpace.ext (by simp) rfl
  | succ n ih =>
    rw [_root_.zpow_add_one, IsometryEquiv.mul_apply, ih, torusIsometry_curve]
    exact UpperHalfSpace.ext (by simp; ring) rfl
  | pred n ih =>
    rw [_root_.zpow_sub_one, IsometryEquiv.mul_apply, ih]
    have h : (torusIsometry curve)⁻¹ p = mk (p.z - 6) p.t p.t_pos := by
      refine (torusIsometry curve).injective (((torusIsometry curve).apply_symm_apply p).trans ?_)
      rw [torusIsometry_curve]
      exact UpperHalfSpace.ext (by simp) rfl
    rw [h]
    exact UpperHalfSpace.ext (by simp; ring) rfl

/-- The two copies have the curve around the puncture in common. -/
theorem side_curve (i : Fin 2) : side i curve = torusIsometry curve := by
  fin_cases i
  · rfl
  · refine IsometryEquiv.ext fun p => ?_
    change side 1 curve p = _
    rw [side_one_apply, torusIsometry_curve, torusIsometry_curve, shift_inv_smul, shift_smul]
    exact UpperHalfSpace.ext (by simp; ring) rfl

/-! ### The combination of the two tori -/

/-- The space is cut along the plane halfway between the two copies. -/
def half : Fin 2 → Set UpperHalfSpace := ![{p | 2 ≤ p.z.im}, {p | p.z.im ≤ 2}]

/-- The two copies play ping-pong with the two halves of the space. -/
theorem isCombinationPair : KleinMaskitCombination.IsCombinationPair
    (Subgroup.zpowers (torusIsometry curve)) (fun i => (side i).range) half where
  le i := (Subgroup.zpowers_le).2 ⟨curve, side_curve i⟩
  isClosed i := by
    have h : Continuous fun p : UpperHalfSpace => p.z.im :=
      Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
    fin_cases i
    exacts [isClosed_le continuous_const h, isClosed_le h continuous_const]
  mem_or_mem x := le_total 2 x.z.im
  ne_univ i := by
    fin_cases i
    · exact (ne_univ_iff_exists_notMem _).2 ⟨mk 0 1 one_pos, by simp [half]⟩
    · exact (ne_univ_iff_exists_notMem _).2 ⟨mk (4 * Complex.I) 1 one_pos, by norm_num [half]⟩
  smul_mem i h hh x hx := by
    obtain ⟨n, rfl⟩ := hh
    change (torusIsometry curve ^ n) x ∈ _
    rw [torusIsometry_curve_zpow]
    fin_cases i <;> simpa [half] using hx
  smul_notMem i g hg hgH x hx := by
    obtain ⟨k, rfl⟩ := hg
    have hk : (k : SL(2, ℤ)) 1 0 ≠ 0 := fun h0 => by
      obtain ⟨n, rfl⟩ := exists_eq_zpow h0
      exact hgH ⟨n, by simp only [map_zpow, side_curve]⟩
    change side i k x ∉ half i
    fin_cases i
    · have h := abs_im_torusIsometry_le hk (p := x)
        ((show 2 ≤ x.z.im from hx).trans (le_abs_self _))
      intro hx'
      have hx'' : 2 ≤ (torusIsometry k x).z.im := hx'
      linarith [le_abs_self (torusIsometry k x).z.im]
    · have hx0 : x.z.im ≤ 2 := hx
      have h := abs_im_torusIsometry_le hk (p := shift⁻¹ • x) (by
        rw [shift_inv_smul]
        refine le_trans ?_ (neg_le_abs _)
        simp
        linarith)
      intro hx'
      have hx'' : (side 1 k x).z.im ≤ 2 := hx'
      rw [side_one_apply, shift_smul] at hx''
      simp at hx''
      linarith [neg_le_abs (torusIsometry k (shift⁻¹ • x)).z.im]

/-- The group of the torus acts faithfully. -/
theorem injective_side (i : Fin 2) : Function.Injective (side i) := by
  have h : Function.Injective torusIsometry := by
    refine (injective_iff_map_eq_one _).2 fun k hk => ?_
    have hmap : Function.Injective (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)) :=
      fun a b hab => by
        ext i j
        exact Int.cast_injective (α := ℂ) (congrArg (fun M : SL(2, ℂ) => M i j) hab)
    rcases (moebius_eq_one_iff _).1 hk with h1 | h1
    · exact Subtype.ext (hmap (h1.trans (map_one _).symm))
    · exfalso
      have h2 : (k : SL(2, ℤ)) = -1 := hmap (h1.trans (by ext i j; simp))
      have := (mem_torusGroup.1 k.2).2
      rw [h2] at this
      revert this
      decide
  fin_cases i
  · exact h
  · exact (MulAut.conj (moebius shift)).injective.comp h

/-- The images of the generators of the group of the closed surface of genus two. -/
def generator : Fin 2 ⊕ Fin 2 → (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Sum.elim ![side 0 (sidePairing 1)⁻¹, side 1 (sidePairing 0)⁻¹]
    ![side 0 (sidePairing 0)⁻¹, side 1 (sidePairing 1)⁻¹]

/-- The representation of the group of the closed surface of genus two that restricts to the two
groups of the torus on the halves of the surface. -/
def surfaceMap : PresentedGroup {Surface.surfaceRelator 2} →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  PresentedGroup.toGroup (f := generator) fun r hr => by
    rw [mem_singleton_iff.1 hr, BentSurface.lift_surfaceRelator]
    have h : side 0 curve * (side 1 curve)⁻¹ = 1 := by
      rw [side_curve 0, side_curve 1, mul_inv_cancel]
    simpa [generator, curve, mul_assoc] using h

/-- The representation is faithful. -/
theorem injective_surfaceMap : Function.Injective surfaceMap := by
  have hP := isCombinationPair
  let of : Fin 2 ⊕ Fin 2 → PresentedGroup {Surface.surfaceRelator 2} := PresentedGroup.of
  let e : FreeGroup (Fin 2) ≃* torusGroup :=
    .ofBijective _ ⟨injective_lift_sidePairing, surjective_lift_sidePairing⟩
  have he (j : Fin 2) : e.symm (sidePairing j) = .of j :=
    e.symm_apply_eq.2 (FreeGroup.lift_apply_of (f := sidePairing)).symm
  -- the way back on each of the two halves
  let f (i : Fin 2) : torusGroup →* PresentedGroup {Surface.surfaceRelator 2} := (FreeGroup.lift
    (![![(of (.inr 0))⁻¹, (of (.inl 0))⁻¹], ![(of (.inl 1))⁻¹, (of (.inr 1))⁻¹]] i)).comp
      e.symm.toMonoidHom
  have hrel : f 1 curve = f 0 curve := by
    have h : FreeGroup.lift of (Surface.surfaceRelator 2) = 1 := by
      have h1 : FreeGroup.lift of = PresentedGroup.mk {Surface.surfaceRelator 2} := by
        ext x
        simp [of]
        rfl
      rw [h1]
      exact PresentedGroup.one_of_mem (mem_singleton _)
    rw [BentSurface.lift_surfaceRelator, mul_eq_one_iff_eq_inv] at h
    simpa [f, curve, he, mul_assoc] using h.symm
  -- and on the amalgam
  let s (i : Fin 2) : torusGroup ≃* (side i).range := MonoidHom.ofInjective (injective_side i)
  let Ψ : PushoutI (fun i => Subgroup.inclusion (hP.le i)) →*
      PresentedGroup {Surface.surfaceRelator 2} :=
    PushoutI.lift (fun i => (f i).comp (s i).symm.toMonoidHom)
      (((f 0).comp (s 0).symm.toMonoidHom).comp (Subgroup.inclusion (hP.le 0))) fun i => by
        ext ⟨_, n, rfl⟩
        have hs (i : Fin 2) : (s i).symm (Subgroup.inclusion (hP.le i)
            ⟨torusIsometry curve ^ n, n, rfl⟩) = curve ^ n :=
          (s i).symm_apply_eq.2 (Subtype.ext (by
            change torusIsometry curve ^ n = side i (curve ^ n)
            rw [map_zpow, side_curve]))
        have hf : f i curve = f 0 curve := by fin_cases i; exacts [rfl, hrel]
        change f i ((s i).symm _) = f 0 ((s 0).symm _)
        erw [hs i, hs 0]
        rw [map_zpow, map_zpow, hf]
  have key : ∀ w : FreeGroup (Fin 2 ⊕ Fin 2), ∃ y,
      KleinMaskitCombination.IsCombinationPair.amalgamMap hP.le y =
        surfaceMap (PresentedGroup.mk _ w) ∧ Ψ y = PresentedGroup.mk _ w := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨1, by simp, by simp⟩
    | of x =>
      have hx : ∃ i k, generator x = side i k ∧ f i k = of x := by
        rcases x with x | x <;> fin_cases x
        · exact ⟨0, (sidePairing 1)⁻¹, rfl, by simp [f, he]⟩
        · exact ⟨1, (sidePairing 0)⁻¹, rfl, by simp [f, he]⟩
        · exact ⟨0, (sidePairing 0)⁻¹, rfl, by simp [f, he]⟩
        · exact ⟨1, (sidePairing 1)⁻¹, rfl, by simp [f, he]⟩
      obtain ⟨i, k, h1, h2⟩ := hx
      refine ⟨PushoutI.of i (s i k), ?_, ?_⟩
      · rw [KleinMaskitCombination.IsCombinationPair.amalgamMap_of]
        exact h1.symm.trans (PresentedGroup.toGroup.of _).symm
      · refine (PushoutI.lift_of _ _ _ _).trans ?_
        exact (congrArg (f i) ((s i).symm_apply_apply k)).trans h2
    | inv_of x h =>
      obtain ⟨y, hy, hy'⟩ := h
      exact ⟨y⁻¹, by simp only [map_inv, hy], by simp only [map_inv, hy']⟩
    | mul x y hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a * b, by simp only [map_mul, ha, hb], by simp only [map_mul, ha', hb']⟩
  have : ContinuousConstSMul (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace :=
    ⟨fun g => g.continuous⟩
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨y, hy, hy'⟩ := key w
  rw [hx] at hy
  rw [← hy', hP.amalgamMap_injective (hy.trans (map_one _).symm), map_one]

/-! ### The group and its manifold -/

/-- The group of two tori with one puncture each, put together along their punctures. -/
def accidentalGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := surfaceMap.range

/-- It is the group of a closed surface, of genus two. -/
theorem isSurfaceGroup_accidentalGroup : IsSurfaceGroup accidentalGroup :=
  BentSurface.isSurfaceGroup_range _ injective_surfaceMap

/-- The groups of the two halves of the surface are part of the group. -/
theorem range_side_le (i : Fin 2) : (side i).range ≤ accidentalGroup := by
  have h : ∀ i j, side i (sidePairing j) ∈ accidentalGroup := by
    have hx : ∀ x, generator x ∈ accidentalGroup := fun x => ⟨_, PresentedGroup.toGroup.of _⟩
    intro i j
    rw [← inv_mem_iff, ← map_inv]
    fin_cases i <;> fin_cases j
    exacts [hx (.inr 0), hx (.inl 0), hx (.inl 1), hx (.inr 1)]
  rintro _ ⟨k, rfl⟩
  obtain ⟨w, rfl⟩ := surjective_lift_sidePairing k
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simpa using h i x
  | inv_of x hx => simpa using hx
  | mul x y hx hy => simpa using mul_mem hx hy

/-- The matrices of the group have Gaussian entries. -/
theorem accidentalGroup_le_picard : accidentalGroup ≤ picardMatrices.map moebius := by
  have h0 : ∀ k, torusIsometry k ∈ picardMatrices.map moebius := fun k =>
    Subgroup.mem_map_of_mem _ (modularMatrices_le_picard ⟨k, rfl⟩)
  have hs : moebius shift ∈ picardMatrices.map moebius := by
    let A : SL(2, GaussianInt) := ⟨!![1, ⟨0, 4⟩; 0, 1], by simp⟩
    refine Subgroup.mem_map_of_mem _ ⟨A, ?_⟩
    ext i j
    change GaussianInt.toComplex (A i j) = shift i j
    fin_cases i <;> fin_cases j <;> simp [A, shift, GaussianInt.toComplex_def]
  have h : ∀ i k, side i k ∈ picardMatrices.map moebius := by
    intro i k
    fin_cases i
    exacts [h0 k, mul_mem (mul_mem hs (h0 k)) (inv_mem hs)]
  rw [accidentalGroup, MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of,
    MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [surfaceMap, PresentedGroup.toGroup.of]
  rcases x with x | x <;> fin_cases x
  exacts [h _ _, h _ _, h _ _, h _ _]

/-- Each closed ball meets finitely many of its translates. -/
theorem finite_accidentalGroup (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ accidentalGroup ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite :=
  (finite_of_le_picard le_rfl c r).subset fun _ hg => ⟨accidentalGroup_le_picard hg.1, hg.2⟩

/-- Only the identity has a fixed point. -/
theorem eq_one_of_fixed {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ accidentalGroup)
    {p : UpperHalfSpace} (hp : f p = p) : f = 1 := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_apply_eq_self finite_accidentalGroup hf hp)
  obtain ⟨x, rfl⟩ := hf
  rw [← map_pow, map_eq_one_iff _ injective_surfaceMap] at hpow
  rw [Surface.eq_one_of_pow_eq_one_surfaceRelator le_rfl hk.ne' hpow, map_one]

/-- The hyperbolic manifold of the group. -/
def accidentalStructure :
    CompleteStructure (MulAction.orbitRel.Quotient accidentalGroup UpperHalfSpace) :=
  SurfaceSubgroupExamples.orbitStructure accidentalGroup (fun _ hf _ hp => eq_one_of_fixed hf hp)
    finite_accidentalGroup

/-! ### The limit set -/

/-- The image of a subgroup of finite index has the limit points of the whole group. -/
theorem limitSet_range_subset {K : Type*} [Group K] (φ : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (L : Subgroup K) [L.FiniteIndex] : limitSet φ.range ⊆ limitSet (L.map φ) := by
  intro p hp
  set o : UpperHalfSpace := mk 0 1 one_pos
  obtain ⟨R, hR⟩ := (Set.finite_range fun q : K ⧸ L => dist ((φ q.out)⁻¹ o) o).bddAbove
  have hclose : ∀ x : UpperHalfSpace, ∃ y, dist y x ≤ max R 0 ∧
      ((∃ γ ∈ φ.range, γ o = x) → ∃ γ ∈ L.map φ, γ o = y) := by
    intro x
    by_cases hx : ∃ γ ∈ φ.range, γ o = x
    · obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hx
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L k⁻¹
      refine ⟨φ l o, le_max_of_le_left (le_trans (le_of_eq ?_) (hR ⟨(k⁻¹ : K), rfl⟩)),
        fun _ => ⟨_, Subgroup.mem_map_of_mem _ l.2, rfl⟩⟩
      have h1 : φ l ((φ (QuotientGroup.mk k⁻¹ : K ⧸ L).out)⁻¹ o) = φ k o := by
        rw [← IsometryEquiv.mul_apply, hl, ← map_inv, ← map_mul]
        simp
      rw [← h1, dist_comm]
      exact (φ l).isometry.dist_eq _ _
    · exact ⟨x, by simp, fun h => absurd h hx⟩
  choose u hu hu' using hclose
  exact (tendsto_idealNhds_of_dist_le hu tendsto_id).frequently (hp.mono hu')

/-- The extended real line is in the limit set of the group of the torus over it. -/
theorem realCircle_subset_limitSet : realCircle ⊆ limitSet torusIsometry.range := by
  have h : CongruenceSubgroup.Gamma 12 ≤ torusGroup := by
    intro k hk
    obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.1 hk
    have h (n : ℕ) (hn : n ∣ 12) : ((k 0 0 : ℤ) : ZMod n) = 1 ∧ ((k 0 1 : ℤ) : ZMod n) = 0 ∧
        ((k 1 0 : ℤ) : ZMod n) = 0 ∧ ((k 1 1 : ℤ) : ZMod n) = 1 := by
      have e {x : ℤ} {y : ZMod 12} (hx : (x : ZMod 12) = y) :
          (x : ZMod n) = ZMod.castHom hn (ZMod n) y := by rw [← hx, map_intCast]
      exact ⟨(e h00).trans (map_one _), (e h01).trans (map_zero _), (e h10).trans (map_zero _),
        (e h11).trans (map_one _)⟩
    obtain ⟨a, b, c, d⟩ := h 3 (by norm_num)
    obtain ⟨a', b', c', d'⟩ := h 4 (by norm_num)
    rw [mem_torusGroup, a, b, c, d, a', b', c', d']
    decide
  have : torusGroup.FiniteIndex := Subgroup.finiteIndex_of_le h
  have e := limitSet_range_subset
    (moebius.comp (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ))) torusGroup
  rw [show (moebius.comp (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ))).range =
    modularGroup from MonoidHom.range_comp _ _, limitSet_modularGroup] at e
  refine e.trans_eq (congrArg limitSet ?_)
  rw [torusIsometry, MonoidHom.range_comp, Subgroup.range_subtype]

/-- The limit set of the group is no Jordan curve: it has the extended real line as a proper
part. -/
theorem not_isSimpleClosedCurve_limitSet :
    ¬ Surface.IsSimpleClosedCurve (limitSet accidentalGroup) := by
  have hmono : ∀ i, limitSet (side i).range ⊆ limitSet accidentalGroup := fun i p hp =>
    Frequently.mono hp fun x ⟨γ, hγ, hx⟩ => ⟨γ, range_side_le i hγ, hx⟩
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ limitSet torusIsometry.range :=
    realCircle_subset_limitSet (coe_mem_realCircle.2 Complex.zero_im)
  have h4 : ((4 * Complex.I : ℂ) : OnePoint ℂ) ∈ limitSet accidentalGroup := by
    refine hmono 1 ?_
    have h := Kleinian.Uniformisation.moebiusAtInfinity_mem_limitSet_map shift h0
    have e : moebiusAtInfinity shift ((0 : ℂ) : OnePoint ℂ) =
        ((4 * Complex.I : ℂ) : OnePoint ℂ) := by
      have hs : ∀ i j, shift i j = !![1, 4 * Complex.I; 0, 1] i j := fun _ _ => rfl
      refine OnePoint.smul_some_eq_ite.trans ?_
      simp [hs]
    rwa [e, ← MonoidHom.range_comp] at h
  rintro ⟨γ, hγ, hr⟩
  obtain ⟨δ, hδ, hd⟩ := isSimpleClosedCurve_realCircle
  have h := BordismPresentation.Markings.range_eq_of_subset hγ.continuous hγ.injective
    hδ.continuous hδ.injective (hd ▸ hr ▸ realCircle_subset_limitSet.trans (hmono 0))
  rw [hd, hr] at h
  have := coe_mem_realCircle.1 (h ▸ h4)
  simp at this

end Hyperbolic.AccidentalParabolic

end
