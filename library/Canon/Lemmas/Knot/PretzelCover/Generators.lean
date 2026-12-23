/-
Generators and relations of the fundamental group of the double cover of a pretzel knot.
-/
import Canon.Lemmas.Knot.PretzelCover.Loops
import Canon.Lemmas.Knot.PretzelCover.PairGroup

/-!
# Generators of the fundamental group of the glued space

Based at the origin of the plane, the two circles through it about the projected centres, the
inverse of their product and the fibre represent `centreLoop 0`, `centreLoop 1`, `centreLoop 2`
and `fibreLoop`.  The first two and the fibre generate, the fibre commutes with all, and the
`p i`-th power of the `i`-th times the fibre is one.

## Main results

* `Knot.PretzelCover.exists_generators`.
-/

open Real Metric Set Topology FundamentalGroup
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-- Model circles about the three centres, in the plane. -/
def modelCircle : Fin 3 → C(Circle, pairSet) :=
  Fin.snoc (fun k : Fin 2 =>
    (lollipop k).comp ⟨fun u => Circle.exp (π * (k : ℕ)) * u, by fun_prop⟩) outerCircle

/-- Their classes at the origin. -/
def modelClass : Fin 3 → FundamentalGroup pairSet pairBase :=
  Fin.snoc pairClass (pairClass 0 * pairClass 1)⁻¹

theorem representsLoop_modelClass (i : Fin 3) : RepresentsLoop (modelClass i) (modelCircle i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [modelClass, modelCircle, Fin.snoc_last, Fin.snoc_last]
    exact representsLoop_pairClass_mul_inv
  | cast k =>
    simp only [modelClass, modelCircle, Fin.snoc_castSucc]
    exact (representsLoop_pairClass k).of_homotopic
      (comp_rotation_homotopic (lollipop k) (π * (k : ℕ))).symm

theorem coe_modelCircle_castSucc (k : Fin 2) (u : Circle) :
    (modelCircle k.castSucc u : ℂ) = centre k + (pairRadius : ℂ) * u := by
  simp only [modelCircle, Fin.snoc_castSucc]
  show centre k * (1 - ((Circle.exp (π * (k : ℕ)) * u : Circle) : ℂ)) = _
  rw [Circle.coe_mul, centre_eq]
  fin_cases k
  · norm_num
    ring
  · norm_num [Circle.coe_exp, Complex.exp_pi_mul_I]
    ring

/-- A model circle is on the same sides as the circle round the centre. -/
theorem modelCircle_signs (j : Fin 2) (i : Fin 3) (u : Circle) :
    0 ≤ (u : ℂ).im * ((modelCircle i u : ℂ) - centre j).im ∧
      ((u : ℂ).im = 0 → 0 < ((modelCircle i u : ℂ) - centre j).re * realSign j i u) := by
  have hr := pairRadius_pos
  have hre : (u : ℂ).im = 0 → (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := fun h => by
    refine sq_eq_one_iff.1 ?_
    have := circle_re_sq_add_im_sq u
    rw [h] at this
    linarith
  induction i using Fin.lastCases with
  | last =>
    have e : (modelCircle (Fin.last 2) u : ℂ) = -((2 * pairRadius : ℝ) : ℂ) * conj (u : ℂ) := by
      rw [modelCircle, Fin.snoc_last]
      rfl
    rw [e]
    refine ⟨?_, fun h => ?_⟩
    · simp [im_centre]
      nlinarith [mul_nonneg hr.le (mul_self_nonneg (u : ℂ).im)]
    · have hd : windingNumber j (Fin.last 2) = -1 := by fin_cases j <;> rfl
      rw [realSign, hd, if_neg (by norm_num)]
      rcases hre h with e' | e' <;> fin_cases j <;> simp [e', centre_re] <;> linarith
  | cast k =>
    rw [coe_modelCircle_castSucc]
    refine ⟨?_, fun h => ?_⟩
    · simp [im_centre]
      nlinarith [mul_nonneg hr.le (mul_self_nonneg (u : ℂ).im)]
    · rcases hre h with e' | e' <;> fin_cases j <;> fin_cases k <;>
        simp [realSign, windingNumber, centre_re, h, e'] <;> linarith

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
include hσ hσ1

/-- The model circles deform to the circles round the centres. -/
theorem homotopic_planeCircle (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n m : ℤ) :
    ((pairProdHomeo : C(pairSet × Circle, planeSet)).comp
      (((modelCircle i).comp ⟨fun u : Circle => u ^ n, continuous_zpow n⟩).prodMk
        ⟨fun u : Circle => u ^ m, continuous_zpow m⟩)).Homotopic
      (planeCircle hσ hσ1 i hr n m) := by
  have hmem : ∀ x : unitInterval × Circle,
      ((1 - (x.1 : ℝ) : ℂ) * (modelCircle i (x.2 ^ n) : ℂ) +
        (x.1 : ℂ) * (planeCircle hσ hσ1 i hr n m x.2).1.1, x.2 ^ m) ∈ planeSet := by
    rintro ⟨⟨t, ht0, ht1⟩, u⟩ j h
    have e : (planeCircle hσ hσ1 i hr n m u).1.1 =
        (planeCircle hσ hσ1 i hr 1 0 (u ^ n)).1.1 := by
      simp [planeCircle]
    dsimp only at h
    rw [e] at h
    obtain ⟨hF, hFre⟩ := planeCircle_signs hσ hσ1 j i hr 0 (u ^ n)
    obtain ⟨hG, hGre⟩ := modelCircle_signs j i (u ^ n)
    have hne : (modelCircle i (u ^ n) : ℂ) ≠ centre j := (modelCircle i (u ^ n)).2 j
    set v := u ^ n
    set F := (planeCircle hσ hσ1 i hr 1 0 v).1.1 - centre j
    set G := (modelCircle i v : ℂ) - centre j with hGdef
    have h' : (1 - (t : ℝ) : ℂ) * G + (t : ℂ) * F = 0 := by
      linear_combination h
    have h0 := congrArg Complex.re h'
    have h1 := congrArg Complex.im h'
    simp at h0 h1
    rcases eq_or_ne (v : ℂ).im 0 with hv | hv
    · rcases ht0.eq_or_lt with rfl | ht
      · exact hne (sub_eq_zero.1 (by simpa using h'))
      · nlinarith [mul_pos ht (hFre hv), mul_nonneg (sub_nonneg.2 ht1) (hGre hv).le,
          congrArg (· * realSign j i v) h0]
    · have hF' := hF.resolve_right fun h => hv h.1
      rcases ht0.eq_or_lt with rfl | ht
      · exact hne (sub_eq_zero.1 (by simpa using h'))
      · nlinarith [mul_pos ht hF', mul_nonneg (sub_nonneg.2 ht1) hG,
          congrArg (· * (v : ℂ).im) h1]
  have hF : Continuous fun x : unitInterval × Circle =>
      (planeCircle hσ hσ1 i hr n m x.2).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp
      ((planeCircle hσ hσ1 i hr n m).continuous.comp continuous_snd))
  have hG : Continuous fun x : unitInterval × Circle => (modelCircle i (x.2 ^ n) : ℂ) :=
    continuous_subtype_val.comp
      ((modelCircle i).continuous.comp ((continuous_zpow n).comp continuous_snd))
  have hT : Continuous fun x : unitInterval × Circle => ((x.1 : ℝ) : ℂ) := by fun_prop
  exact ⟨{
    toFun := fun x => ⟨_, hmem x⟩
    continuous_toFun := ((((continuous_const.sub hT).mul hG).add (hT.mul hF)).prodMk
      ((continuous_zpow m).comp continuous_snd)).subtype_mk _
    map_zero_left := fun u => Subtype.ext (Prod.ext (by simp; rfl) rfl)
    map_one_left := fun u => Subtype.ext (Prod.ext (by simp) rfl) }⟩

omit hσ hσ1 in
theorem homotopic_fibre :
    ((pairProdHomeo : C(pairSet × Circle, planeSet)).comp
      ((ContinuousMap.const Circle pairBase).prodMk (ContinuousMap.id Circle))).Homotopic
      planeFibre := by
  have hmem : ∀ x : unitInterval × Circle, (((x.1 : ℝ) : ℂ) * Complex.I, x.2) ∈ planeSet := by
    rintro x k h
    have h0 := congrArg Complex.re h
    simp [centre_re] at h0
    fin_cases k <;> norm_num at h0 <;> linarith [pairRadius_pos]
  exact ⟨{
    toFun := fun x => ⟨_, hmem x⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => Subtype.ext (Prod.ext (by simp; rfl) rfl)
    map_one_left := fun u => Subtype.ext (Prod.ext (by simp; rfl) rfl) }⟩

/-- The classes at the origin of the plane read in the glued space. -/
def originHom (p : Fin 3 → ℤ) :
    FundamentalGroup pairSet pairBase × FundamentalGroup Circle 1 →*
      FundamentalGroup (space σ p) (outerPlane hσ hσ1 p (pairProdHomeo (pairBase, 1))) :=
  (map ((outerPlane hσ hσ1 p).comp (pairProdHomeo : C(pairSet × Circle, planeSet)))
    (pairBase, 1)).comp (prodMulEquiv pairBase (1 : Circle)).symm.toMonoidHom

theorem surjective_originHom : Function.Surjective (originHom hσ hσ1 p) := by
  intro b
  let y : planeSet := pairProdHomeo (pairBase, 1)
  let c := PathConnectedSpace.somePath planeBase y
  obtain ⟨a, ha⟩ := (surjective_and_extension.{0} hσ hσ1).1
    ((fundamentalGroupMulEquivOfPath (c.map (outerPlane hσ hσ1 p).continuous)).symm b)
  have hb : map (outerPlane hσ hσ1 p) y (fundamentalGroupMulEquivOfPath c a) = b :=
    (map_fundamentalGroupMulEquivOfPath (outerPlane hσ hσ1 p) c a).trans
      ((congrArg (fundamentalGroupMulEquivOfPath (c.map (outerPlane hσ hσ1 p).continuous)) ha).trans
        ((fundamentalGroupMulEquivOfPath _).apply_symm_apply b))
  obtain ⟨a', ha'⟩ := (map_homeomorph_bijective pairProdHomeo (pairBase, (1 : Circle))).2
    (fundamentalGroupMulEquivOfPath c a)
  refine ⟨prodMulEquiv pairBase (1 : Circle) a', ?_⟩
  show map ((outerPlane hσ hσ1 p).comp (pairProdHomeo : C(pairSet × Circle, planeSet)))
    (pairBase, 1) ((prodMulEquiv pairBase (1 : Circle)).symm (prodMulEquiv pairBase 1 a')) = b
  rw [MulEquiv.symm_apply_apply]
  exact ((map_comp_apply (outerPlane hσ hσ1 p)
    (pairProdHomeo : C(pairSet × Circle, planeSet)) _ a').trans
      (congrArg (map (outerPlane hσ hσ1 p) y) ha')).trans hb

theorem representsLoop_originHom {a : FundamentalGroup pairSet pairBase}
    {b : FundamentalGroup Circle 1} {γ : C(Circle, pairSet)} {δ : C(Circle, Circle)}
    (ha : RepresentsLoop a γ) (hb : RepresentsLoop b δ) :
    RepresentsLoop (originHom hσ hσ1 p (a, b))
      ((outerPlane hσ hσ1 p).comp ((pairProdHomeo : C(pairSet × Circle, planeSet)).comp
        (γ.prodMk δ))) :=
  (representsLoop_prod ha hb).map
    ((outerPlane hσ hσ1 p).comp (pairProdHomeo : C(pairSet × Circle, planeSet)))

/-- **Generators and relations**: loops at any base point freely homotopic to the circles round
the centres and to the fibre, two of the first and the last generating, the last central, with
the relations of the solid tori and of the sphere. -/
theorem exists_generators (x₀ : space σ p) :
    ∃ (g : Fin 3 → FundamentalGroup (space σ p) x₀) (k : FundamentalGroup (space σ p) x₀),
      (∀ i, RepresentsLoop (g i) (centreLoop hσ hσ1 p i)) ∧
      RepresentsLoop k (fibreLoop hσ hσ1 p) ∧
      Subgroup.closure {g 0, g 1, k} = ⊤ ∧ (∀ i, g i * k = k * g i) ∧
      (∀ i, g i ^ p i * k = 1) ∧ g 0 * g 1 * g 2 = 1 := by
  let b₀ := outerPlane hσ hσ1 p (pairProdHomeo (pairBase, 1))
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  let E := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath b₀ x₀)
  let R := E.toMonoidHom.comp (originHom hσ hσ1 p)
  let cc : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hcc : RepresentsLoop cc (ContinuousMap.id Circle) := representsLoop_circleClass _
  have hone : ∀ {X : Type} [TopologicalSpace X] (x : X),
      RepresentsLoop (1 : FundamentalGroup X x) (ContinuousMap.const Circle x) := fun x =>
    (representsLoop_const_iff x).2 ⟨Joined.refl x, rfl⟩
  have hrep : ∀ {a b γ δ}, RepresentsLoop a γ → RepresentsLoop b δ → RepresentsLoop (R (a, b))
      ((outerPlane hσ hσ1 p).comp ((pairProdHomeo : C(pairSet × Circle, planeSet)).comp
        (γ.prodMk δ))) := fun ha hb =>
    (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_originHom hσ hσ1 ha hb)
  refine ⟨fun i => R (modelClass i, 1), R (1, cc), fun i => ?_, ?_, ?_, fun i => ?_, fun i => ?_,
    ?_⟩
  · refine (hrep (representsLoop_modelClass i) (hone (1 : Circle))).of_homotopic ?_
    refine (ContinuousMap.Homotopic.refl _).comp ?_
    have h := homotopic_planeCircle hσ hσ1 i half_mem 1 0
    have e : ∀ (γ : C(Circle, pairSet)),
        (γ.comp ⟨fun u : Circle => u ^ (1 : ℤ), continuous_zpow 1⟩).prodMk
          (⟨fun u : Circle => u ^ (0 : ℤ), continuous_zpow 0⟩ : C(Circle, Circle)) =
        γ.prodMk (ContinuousMap.const Circle (1 : Circle)) := fun γ => by
      ext u <;> simp
    rwa [e] at h
  · exact (hrep (hone pairBase) hcc).of_homotopic
      ((ContinuousMap.Homotopic.refl _).comp homotopic_fibre)
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨a, b⟩, hab⟩ := surjective_originHom hσ hσ1 (E.symm x)
    obtain rfl : R (a, b) = x := (congrArg E hab).trans (E.apply_symm_apply x)
    rw [show ((a, b) : FundamentalGroup pairSet pairBase × FundamentalGroup Circle 1) =
      (a, 1) * (1, b) by simp, map_mul]
    set S := Subgroup.closure {R (modelClass 0, 1), R (modelClass 1, 1), R (1, cc)}
    refine mul_mem ?_ ?_
    · have h : Subgroup.closure {pairClass 0, pairClass 1} ≤
          S.comap (R.comp (MonoidHom.inl _ _)) := by
        rw [Subgroup.closure_le]
        rintro z (rfl | rfl)
        · exact Subgroup.subset_closure (Or.inl (by rfl))
        · exact Subgroup.subset_closure (Or.inr (Or.inl (by rfl)))
      exact h (closure_pairClass_eq_top ▸ Subgroup.mem_top a)
    · have hb : b = cc ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 b) := by
        refine (Circle.fundamentalGroupEquiv 1).injective (Eq.trans ?_ (map_zpow _ _ _).symm)
        refine Eq.trans ?_ (congrArg (· ^ _) Circle.fundamentalGroupEquiv_circleClass_id).symm
        simp [← ofAdd_zsmul]
      rw [hb]
      have : R.comp (MonoidHom.inr _ _) cc ∈ S :=
        Subgroup.subset_closure (Or.inr (Or.inr rfl))
      have h2 := zpow_mem this (Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 b))
      rwa [← map_zpow] at h2
  · rw [← map_mul, ← map_mul]
    simp
  · rw [← map_zpow, ← map_mul]
    have hpair : ((modelClass i, (1 : FundamentalGroup Circle 1)) ^ p i *
        ((1 : FundamentalGroup pairSet pairBase), cc)) = (modelClass i ^ p i, cc) := by
      rw [Prod.pow_mk, Prod.mk_mul_mk, one_zpow, one_mul, mul_one]
    rw [hpair]
    refine (RepresentsLoop.eq_one_iff_nullhomotopic
      (hrep (representsLoop_zpow (representsLoop_modelClass i) (p i)) hcc)).2 ?_
    obtain ⟨y, hy⟩ := nullhomotopic_meridian hσ hσ1 (p := p) i
    refine ⟨y, ContinuousMap.Homotopic.trans
      ((ContinuousMap.Homotopic.refl _).comp ?_) hy⟩
    have h := homotopic_planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1
    have e : (⟨fun u : Circle => u ^ (1 : ℤ), continuous_zpow 1⟩ : C(Circle, Circle)) =
        ContinuousMap.id Circle := by
      ext u
      simp
    rwa [e] at h
  · rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one]
    rw [show modelClass 0 * modelClass 1 * modelClass 2 = 1 from mul_inv_cancel _]
    exact map_one R

end Knot.PretzelCover
