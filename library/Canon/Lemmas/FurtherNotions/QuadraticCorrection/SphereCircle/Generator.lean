/-
An integral two-cocycle with the value one on the sphere of the product of the 2-sphere and the
disc.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Primitive.PairWinding
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Chern

/-!
# A class with the value one on `S² × 0`

A complex line that turns once over the 2-sphere, together with a constant line, is a family of
planes over `S² × D²`.  It has a section by independent pairs over each of two caps of the sphere,
and along the equator the two sections differ by a single turn.  So the first Chern class of the
family has the value one on the sphere, whereas that of an almost complex structure is even.

## Main results

* `FurtherNotions.SphereDisc.exists_capValue_eq_one`: the cocycle.
-/

open Metric Set Function Kirby Kirby.UnknotZeroTrace AlgebraicTopology FloerAnalysis
  FloerTheory.NegativeDefinite
open scoped ComplexConjugate Real

noncomputable section

namespace FurtherNotions.SphereDisc

section Planes

variable {B : Type} [TopologicalSpace B] {N : ℕ} {T : PlaneFamily B N}

/-- The value of the first Chern cocycle on a disc with a section by independent pairs is that of
its primitive on the rim. -/
theorem discValue_zeroPairs (φ : relativeCocycles ℤ T.Pairs ℤ T.independent 2)
    {s : C(closedBall (0 : ℂ) 1, T.Pairs)} (hs : ∀ a, s a ∈ T.independent) :
    QuadraticCorrection.discValue (singularCochainMap ℤ ℤ 2 T.zeroPairs φ.1)
      ((pairBase T).comp s) = loopValue (pairPrimitive T φ.1) (s.comp discRim) := by
  rw [← (pairBase T |>.comp s).comp_id, ← QuadraticCorrection.discValue_map ℤ,
    ← singularCoboundary_pairPrimitive_section T φ s hs, QuadraticCorrection.discValue_coboundary,
    loopValue_map, ContinuousMap.id_comp]

/-- Sections by independent pairs over a loop that differ by a single turn. -/
theorem loopValue_pairPrimitive_sub (φ : relativeCocycles ℤ T.Pairs ℤ T.independent 2)
    (hφ : T.IsDeterminantClass (Submodule.Quotient.mk φ)) (f g : C(Circle, T.Pairs))
    (hf : ∀ z, f z ∈ T.independent) (hb : ∀ z, (g z).1.1 = (f z).1.1)
    (h : ∀ z : Circle, plucker (g z).1.2.1 (g z).1.2.2 =
      (z : ℂ) • plucker (f z).1.2.1 (f z).1.2.2) :
    loopValue (pairPrimitive T φ.1) g - loopValue (pairPrimitive T φ.1) f = -1 := by
  have e : Circle.exp (2 * π) = Circle.exp 0 := by simp
  refine pairPrimitive_sub_eq_neg_winding φ hφ ((loopPath f).cast rfl (by rw [e]))
    ((loopPath g).cast rfl (by rw [e])) (fun t => hf _) (fun t => hb _)
    ⟨fun t => t * (2 * π * Complex.I), by fun_prop⟩ (fun t => (h _).trans ?_) 1 (by simp)
  refine congrArg (· • _) ((Circle.coe_exp _).trans (congrArg Complex.exp ?_))
  rw [mul_zero, zero_add]
  push_cast
  exact mul_assoc _ _ _

end Planes

/-- The first two coordinates on the sphere, as a complex number. -/
def planar (x : Filling) : ℂ := ⟨(toFilling.symm x).1.1 0, (toFilling.symm x).1.1 1⟩

/-- The third coordinate on the sphere. -/
def height (x : Filling) : ℝ := (toFilling.symm x).1.1 2

/-- The coordinates of the sphere are continuous. -/
theorem continuous_coord (i : Fin 3) : Continuous fun x : Filling => (toFilling.symm x).1.1 i :=
  (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp
    (continuous_fst.comp toFilling.symm.continuous))

/-- The first two coordinates are continuous. -/
theorem continuous_planar : Continuous planar := by
  have h : planar = fun x => ((toFilling.symm x).1.1 0 : ℂ) +
      ((toFilling.symm x).1.1 1 : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im (planar x)).symm
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  rw [h]
  fun_prop

/-- The equation of the sphere. -/
theorem planar_mul_conj (x : Filling) :
    planar x * conj (planar x) = (1 - height x) * (1 + height x) := by
  have h := EuclideanSpace.norm_sq_eq (toFilling.symm x).1.1
  rw [mem_sphere_zero_iff_norm.1 (toFilling.symm x).1.2, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [Complex.mul_conj, Complex.normSq_apply]
  norm_cast
  simp only [planar, height]
  linarith

/-- A line that turns once over the sphere, and a constant line. -/
def linePlanes : PlaneFamily Filling 3 where
  plane x := {v | v 0 * conj (planar x) = v 1 * (1 + height x) ∧
    v 0 * (1 - height x) = v 1 * planar x}
  exists_frame b := by
    have hc := continuous_planar
    have hh : Continuous height := continuous_coord 2
    have hs := planar_mul_conj
    have hp : ∀ a c : ℂ, a ≠ 0 ∨ c ≠ 0 → plucker ![a, c, 0] ![0, 0, 1] ≠ 0 := fun a c h h' => by
      rcases h with h | h
      · exact h (by simpa [plucker] using congrFun (congrFun h' 0) 2)
      · exact h (by simpa [plucker] using congrFun (congrFun h' 1) 2)
    have hv : ∀ {f g : Filling → ℂ}, Continuous f → Continuous g → ∀ U : Set Filling,
        ContinuousOn (fun x => ![f x, g x, 0]) U := fun hf hg U => Continuous.continuousOn <| by
      refine continuous_pi fun i => ?_
      fin_cases i
      exacts [hf, hg, continuous_const]
    by_cases h : (1 + height b : ℂ) = 0
    · have h' : (1 - height b : ℂ) ≠ 0 := fun e =>
        two_ne_zero (α := ℂ) (by linear_combination h + e)
      refine ⟨{x | (1 - height x : ℂ) ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, h',
        fun x => ![planar x, 1 - height x, 0], fun _ => ![0, 0, 1], hv hc (by fun_prop) _,
        continuousOn_const, fun x hx => ⟨hp _ _ (.inr hx), ?_⟩⟩
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(v 1 / (1 - height x), v 2), ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_eq_mul_div, ← h2, mul_div_cancel_right₀ _ hx]
        · simp [div_mul_cancel₀ _ hx]
        · simp
      · rintro ⟨z, rfl⟩
        constructor
        · simp
          linear_combination z.1 * hs x
        · simp
          ring
    · refine ⟨{x | (1 + height x : ℂ) ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, h,
        fun x => ![1 + height x, conj (planar x), 0], fun _ => ![0, 0, 1],
        hv (by fun_prop) (Complex.continuous_conj.comp hc) _, continuousOn_const,
        fun x hx => ⟨hp _ _ (.inl hx), ?_⟩⟩
      ext v
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(v 0 / (1 + height x), v 2), ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ hx]
        · simp [div_mul_eq_mul_div, h1, mul_div_cancel_right₀ _ hx]
        · simp
      · rintro ⟨z, rfl⟩
        constructor
        · simp
          ring
        · simp
          linear_combination -z.1 * hs x

/-- The sphere with a section of the turning line over a cap, and the constant section. -/
def lineSection (s : ℝ) (hs : s ^ 2 = 1) (f g : C(ℂ, ℂ))
    (h : ∀ z, ![f z, g z, 0] ∈ linePlanes.plane (capPoint s hs z)) :
    C(closedBall (0 : ℂ) 1, linePlanes.Pairs) where
  toFun z := ⟨(capPoint s hs z, ![f z, g z, 0], ![0, 0, 1]), h z, by simp [linePlanes]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (((continuous_capPoint s hs).comp continuous_subtype_val).prodMk
      (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const)) _
    have h1 := f.continuous
    have h2 := g.continuous
    fin_cases i
    exacts [h1.comp continuous_subtype_val, h2.comp continuous_subtype_val, continuous_const]

/-- The coordinates of the points of the two caps. -/
theorem coords_capPoint (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    (1 + z * conj z) * planar (capPoint s hs z) = 2 * z ∧
      (1 + z * conj z) * height (capPoint s hs z) = s * (1 - z * conj z) := by
  obtain ⟨h0, h1, h2⟩ := capVec_apply s z
  have e : ∀ i, (toFilling.symm (capPoint s hs z)).1.1 i = capVec s z i := fun i => rfl
  have hn : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hz : (1 + z * conj z : ℂ) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hz, height, e, h2]
  constructor
  · refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      simp [planar, e, h0, mul_inv_cancel_left₀ hn]
    · rw [Complex.im_ofReal_mul]
      simp [planar, e, h1, mul_inv_cancel_left₀ hn]
  · rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl

/-- The denominator of the coordinates is not zero. -/
theorem one_add_mul_conj_ne_zero (z : ℂ) : 1 + z * conj z ≠ 0 := by
  rw [Complex.mul_conj]
  exact_mod_cast (by linarith [Complex.normSq_nonneg z] : 0 < 1 + Complex.normSq z).ne'

/-- The section over the northern cap. -/
theorem mem_north (z : ℂ) : ![1, conj z, 0] ∈ linePlanes.plane (capPoint 1 (by norm_num) z) := by
  obtain ⟨h1, h2⟩ := coords_capPoint 1 (by norm_num) z
  have h3 := congrArg conj h1
  simp only [map_mul, map_add, map_one, Complex.conj_conj, map_ofNat] at h3
  rw [Complex.ofReal_one] at h2
  constructor <;> refine mul_left_cancel₀ (one_add_mul_conj_ne_zero z) ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination h3 - conj z * h2
  · linear_combination -h2 - conj z * h1

/-- The section over the southern cap. -/
theorem mem_south (z : ℂ) :
    ![z, 1, 0] ∈ linePlanes.plane (capPoint (-1) (by norm_num) z) := by
  obtain ⟨h1, h2⟩ := coords_capPoint (-1) (by norm_num) z
  have h3 := congrArg conj h1
  simp only [map_mul, map_add, map_one, Complex.conj_conj, map_ofNat] at h3
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h2
  constructor <;> refine mul_left_cancel₀ (one_add_mul_conj_ne_zero z) ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination z * h3 - h2
  · linear_combination -h1 - z * h2

/-- **An integral cocycle with the value one on the sphere.** -/
theorem exists_capValue_eq_one : ∃ c : relativeCocycles ℤ Filling ℤ (∅ : Set Filling) 2,
    QuadraticCorrection.capValue fillingHomeomorph c.1 0 = 1 := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology Filling :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) Filling
  obtain ⟨τ, hτ⟩ := linePlanes.exists_isDeterminantClass (R := ℤ)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ τ
  let n := lineSection 1 (by norm_num) (.const _ 1) ⟨_, Complex.continuous_conj⟩ mem_north
  let s := lineSection (-1) (by norm_num) (.id _) (.const _ 1) mem_south
  have hn : ∀ a, n a ∈ linePlanes.independent := fun a h => by
    simpa [plucker, n, lineSection] using congrFun (congrFun h 0) 2
  have hs : ∀ a, s a ∈ linePlanes.independent := fun a h => by
    simpa [plucker, s, lineSection] using congrFun (congrFun h 1) 2
  have h := loopValue_pairPrimitive_sub φ hτ (n.comp discRim) (s.comp discRim) (fun z => hn _)
    (fun z => capPoint_equator z) fun z => ?_
  · rw [← discValue_zeroPairs φ hn, ← discValue_zeroPairs φ hs] at h
    have en : (QuadraticCorrection.ballMap fillingHomeomorph).comp
        (QuadraticCorrection.coneDisc (Knot.SphereTube.tube 0) 0 0) =
          (pairBase linePlanes).comp n := by
      ext1 z
      show toFilling (traceHomeomorph (Trace.ball _ _)) = toFilling _
      rw [← traceHomeomorph_ball, coneDisc_apply, ballMap_flat (mem_closedBall_zero_iff.1 z.2)]
    have es : QuadraticCorrection.coreDisc fillingHomeomorph 0
        ⟨0, mem_closedBall_self zero_le_one⟩ = (pairBase linePlanes).comp s := by
      ext1 z
      show toFilling (traceHomeomorph (Trace.handle _ 0 (z, _))) = toFilling _
      rw [← traceHomeomorph_handle]
      have h : stretch 0 = 0 := by
        ext i
        fin_cases i <;> simp [stretch, toPlane]
      rw [handleMap, h]
    rw [← en, ← es] at h
    refine ⟨⟨singularCochainMap ℤ ℤ 2 linePlanes.zeroPairs φ.1, ?_, ?_⟩, ?_⟩
    · exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    · exact mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2.2, map_zero])
    · rw [QuadraticCorrection.capValue]
      linarith
  · rw [← plucker_smul_left]
    refine congrArg (plucker · _) (funext fun i => ?_)
    fin_cases i
    · simp [s, n, lineSection, discRim]
    · simp [s, n, lineSection, discRim, Complex.mul_conj, Circle.normSq_coe]
    · simp [s, n, lineSection]

end FurtherNotions.SphereDisc

end
