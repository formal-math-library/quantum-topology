/-
Pairs of curves of a tube and their linking numbers.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TubePushOff

/-!
# The linking numbers of the curves of a tube

A tube `T` of a link `L` carries, beside the component `i`, the curves `t ↦ T i (t, w)`.  Two such
curves form a link with two components.  If they run beside different components `i ≠ j`, it is
isotopic to the pair of these components; if they run beside the same component, it is isotopic to
the pair `Knot.Tube.corePair` of the component and its parallel.

## Main definitions and results

* `Knot.Tube.curvePair`: the link formed by the curves `t ↦ T i (t, w)` and `t ↦ T j (t, z)`.
* `Knot.Tube.pushOff`: one such curve as a knot.
* `Knot.Tube.sphereLinkingNumber_curvePair_of_ne`,
  `Knot.Tube.sphereLinkingNumber_curvePair_self`: the linking number of a pair in the 3-sphere.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the curves `t ↦ T i (t, w)` and `t ↦ T j (t, z)` of a
tube `T`, labelled `0` and `1`.  The two curves are disjoint as soon as `i ≠ j` or `w ≠ z`. -/
def curvePair (T : Tube L) (i j : Fin n) (w z : ℂ) (h : i ≠ j ∨ w ≠ z) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun a t := T (![i, j] a) (t, ![w, z] a)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff _) contDiff_id contDiff_const
  periodic' _ t := T.periodic _ t _
  mfderiv_ne_zero' a t :=
    mfderiv_comp_ne_zero (T.contMDiff _) (hasDerivAt_id t) (hasDerivAt_const t (![w, z] a))
      (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
  injective' a b _ _ hab := by
    obtain ⟨h1, h2, h3⟩ := T.injective hab
    refine ⟨?_, h3⟩
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      rcases h with h | h
      · exact h h1
      · exact h h2
    · exfalso
      rcases h with h | h
      · exact h h1.symm
      · exact h h2.symm
    · rfl

/-- The component labelled `0` of the pair is the curve `t ↦ T i (t, w)`. -/
@[simp] theorem curvePair_zero (T : Tube L) (i j : Fin n) (w z : ℂ) (h : i ≠ j ∨ w ≠ z) (t : ℝ) :
    T.curvePair i j w z h 0 t = T i (t, w) := rfl

/-- The component labelled `1` of the pair is the curve `t ↦ T j (t, z)`. -/
@[simp] theorem curvePair_one (T : Tube L) (i j : Fin n) (w z : ℂ) (h : i ≠ j ∨ w ≠ z) (t : ℝ) :
    T.curvePair i j w z h 1 t = T j (t, z) := rfl

/-- Two curves of a tube beside different components `i ≠ j` form a link isotopic to the link
formed by the two components: the sublink picked out by the injection of `{0, 1}` with the values
`i` and `j`. -/
theorem exists_curvePair_isotopic_sublink (T : Tube L) {i j : Fin n} (h : i ≠ j) (w z : ℂ) :
    ∃ e : Fin 2 ↪ Fin n, e 0 = i ∧ e 1 = j ∧
      (T.curvePair i j w z (Or.inl h)).IsotopicB (L.sublink e) := by
  have he : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨⟨![i, j], he⟩, rfl, rfl, ?_⟩
  have hF : Link.IsSmoothFamily fun u : ℝ =>
      T.curvePair i j ((u : ℂ) * w) ((u : ℂ) * z) (Or.inl h) := by
    intro a
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ![((x.1 : ℝ) : ℂ) * w, ((x.1 : ℝ) : ℂ) * z] a := by
      fin_cases a
      · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
      · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
    exact (T.contMDiff _).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 h₂))
  have h10 := Link.isotopic_of_isSmoothFamily hF 1 0
  have h1 : T.curvePair i j (((1 : ℝ) : ℂ) * w) (((1 : ℝ) : ℂ) * z) (Or.inl h) =
      T.curvePair i j w z (Or.inl h) := by
    refine Link.ext fun a t => ?_
    show T (![i, j] a) (t, ![((1 : ℝ) : ℂ) * w, ((1 : ℝ) : ℂ) * z] a) =
      T (![i, j] a) (t, ![w, z] a)
    rw [Complex.ofReal_one, one_mul, one_mul]
  have h0 : T.curvePair i j (((0 : ℝ) : ℂ) * w) (((0 : ℝ) : ℂ) * z) (Or.inl h) =
      L.sublink ⟨![i, j], he⟩ := by
    refine Link.ext fun a t => ?_
    show T (![i, j] a) (t, ![((0 : ℝ) : ℂ) * w, ((0 : ℝ) : ℂ) * z] a) = L (![i, j] a) t
    rw [← T.core, Complex.ofReal_zero, zero_mul, zero_mul]
    fin_cases a <;> simp
  rwa [h1, h0] at h10

/-- Two different curves of a tube beside the same component form a link isotopic to the pair of
the component and its parallel: the two points `w ≠ z` of the disc are moved to `0` and `1` by
the affine maps `x ↦ e^{-uλ} (x - u w)`, where `e^λ = z - w`. -/
theorem curvePair_isotopic_corePair (T : Tube L) (i : Fin n) {w z : ℂ} (h : w ≠ z) :
    (T.curvePair i i w z (Or.inr h)).IsotopicB (T.corePair i) := by
  have hzw : z - w ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  set l : ℂ := Complex.log (z - w) with hl
  have hexp : Complex.exp l = z - w := Complex.exp_log hzw
  have hne : ∀ u : ℝ, Complex.exp (-((u : ℂ) * l)) * ((1 - (u : ℂ)) * w) ≠
      Complex.exp (-((u : ℂ) * l)) * (z - (u : ℂ) * w) := by
    intro u hu
    have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) hu
    apply h
    linear_combination h1
  have hF : Link.IsSmoothFamily fun u : ℝ =>
      T.curvePair i i (Complex.exp (-((u : ℂ) * l)) * ((1 - (u : ℂ)) * w))
        (Complex.exp (-((u : ℂ) * l)) * (z - (u : ℂ) * w)) (Or.inr (hne u)) := by
    intro a
    have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((x.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have he : ContDiff ℝ ∞ fun x : ℝ × ℝ => Complex.exp (-(((x.1 : ℝ) : ℂ) * l)) :=
      ((hu.mul contDiff_const).neg).cexp
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        ![Complex.exp (-(((x.1 : ℝ) : ℂ) * l)) * ((1 - ((x.1 : ℝ) : ℂ)) * w),
          Complex.exp (-(((x.1 : ℝ) : ℂ) * l)) * (z - ((x.1 : ℝ) : ℂ) * w)] a := by
      fin_cases a
      · exact he.mul ((contDiff_const.sub hu).mul contDiff_const)
      · exact he.mul (contDiff_const.sub (hu.mul contDiff_const))
    have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ =>
        T (![i, i] a) (p.2,
          ![Complex.exp (-(((p.1 : ℝ) : ℂ) * l)) * ((1 - ((p.1 : ℝ) : ℂ)) * w),
            Complex.exp (-(((p.1 : ℝ) : ℂ) * l)) * (z - ((p.1 : ℝ) : ℂ) * w)] a) :=
      (T.contMDiff _).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
        (Link.contMDiff_prod_iff_contDiff.2 h₂))
    exact h₁
  have h01 := Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : T.curvePair i i (Complex.exp (-(((0 : ℝ) : ℂ) * l)) * ((1 - ((0 : ℝ) : ℂ)) * w))
      (Complex.exp (-(((0 : ℝ) : ℂ) * l)) * (z - ((0 : ℝ) : ℂ) * w)) (Or.inr (hne 0)) =
      T.curvePair i i w z (Or.inr h) := by
    refine Link.ext fun a t => ?_
    show T (![i, i] a) (t, ![Complex.exp (-(((0 : ℝ) : ℂ) * l)) * ((1 - ((0 : ℝ) : ℂ)) * w),
      Complex.exp (-(((0 : ℝ) : ℂ) * l)) * (z - ((0 : ℝ) : ℂ) * w)] a) =
      T (![i, i] a) (t, ![w, z] a)
    simp
  have h1 : T.curvePair i i (Complex.exp (-(((1 : ℝ) : ℂ) * l)) * ((1 - ((1 : ℝ) : ℂ)) * w))
      (Complex.exp (-(((1 : ℝ) : ℂ) * l)) * (z - ((1 : ℝ) : ℂ) * w)) (Or.inr (hne 1)) =
      T.corePair i := by
    refine Link.ext fun a t => ?_
    show T (![i, i] a) (t, ![Complex.exp (-(((1 : ℝ) : ℂ) * l)) * ((1 - ((1 : ℝ) : ℂ)) * w),
      Complex.exp (-(((1 : ℝ) : ℂ) * l)) * (z - ((1 : ℝ) : ℂ) * w)] a) =
      T i (t, ((a : ℕ) : ℂ))
    have e1 : Complex.exp (-(((1 : ℝ) : ℂ) * l)) * (z - ((1 : ℝ) : ℂ) * w) = 1 := by
      rw [Complex.ofReal_one, one_mul, one_mul, Complex.exp_neg, hexp, inv_mul_cancel₀ hzw]
    fin_cases a
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, e1]
      simp
  rwa [h0, h1] at h01

/-- The push-off of the `i`-th component to the point `w` of the disc with respect to a tube:
the knot `t ↦ T i (t, w)`, which runs beside the component in the same direction.  For `w = 1` it
is the parallel `T.parallel i`, for `w = 0` the component itself. -/
def pushOff (T : Tube L) (i : Fin n) (w : ℂ) : Link (𝓡 3) M 1 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun _ t := T i (t, w)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  periodic' _ t := T.periodic i t w
  mfderiv_ne_zero' _ t :=
    mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t w)
      (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, T.exists_int_of_apply_eq h⟩

/-- The points of the push-off. -/
@[simp] theorem pushOff_apply (T : Tube L) (i : Fin n) (w : ℂ) (a : Fin 1) (t : ℝ) :
    T.pushOff i w a t = T i (t, w) := rfl

/-- The push-off to the point `1` of the disc is the parallel. -/
theorem pushOff_one (T : Tube L) (i : Fin n) : T.pushOff i 1 = T.parallel i := rfl

/-- In the 3-sphere two curves of a tube beside different components have the linking number of
these components. -/
theorem sphereLinkingNumber_curvePair_of_ne
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) {i j : Fin n}
    (h : i ≠ j) (w z : ℂ) :
    (T.curvePair i j w z (Or.inl h)).sphereLinkingNumber 0 1 = L.sphereLinkingNumber i j := by
  obtain ⟨e, h0, h1, hiso⟩ := T.exists_curvePair_isotopic_sublink h w z
  rw [hiso.sphereLinkingNumber_eq, Link.sphereLinkingNumber_sublink, h0, h1]

/-- In the 3-sphere two different curves of a tube beside the same component have the linking
number of the component and its parallel. -/
theorem sphereLinkingNumber_curvePair_self
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n)
    {w z : ℂ} (h : w ≠ z) :
    (T.curvePair i i w z (Or.inr h)).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 :=
  (T.curvePair_isotopic_corePair i h).sphereLinkingNumber_eq 0 1

end Tube

end Knot

end
