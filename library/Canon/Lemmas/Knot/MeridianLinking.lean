/-
The Gauss linking integral of a component of a link in Euclidean 3-space with the meridian of a
tube, and the first homology of the complement of the component in terms of linking integrals.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.MeridianHomology
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Meridians, linking integrals and the homology of a knot complement in `ℝ³`

Let `T` be a tube around a link `L` in Euclidean 3-space and `i` a component.

* `Knot.Tube.coreFrameDet`: the determinant of the frame of the tube at the point of parameter
  `0` of the component; it does not vanish (`Knot.Tube.coreFrameDet_ne_zero`), and its sign tells
  whether the tube preserves the orientation of space.
* `Knot.Tube.linkingIntegral_meridian`: the Gauss linking integral of the component with the
  meridian of the tube is `4π` times the sign of the frame: the meridian links the component
  once.
* `Knot.Tube.abelianization_eq_meridian_zpow_iff`: in the abelianised fundamental group of the
  complement of the component, the class of a differentiable loop `γ` is the `k`-th power of the
  class of the meridian if and only if the Gauss linking integral of the component with `γ` is
  `k` times that of the component with the meridian.  So the first homology of the complement is
  infinite cyclic, and the class of a loop is its linking number with the component.
* `Knot.Tube.abelianization_eq_one_iff`: a differentiable loop is null-homologous in the
  complement of the component if and only if its Gauss linking integral with the component
  vanishes.
* `Knot.Tube.abelianization_meridian_zpow_injective`: the class of the meridian has infinite
  order.

The loops are arbitrary loops in the complement of the component that run through prescribed
points, and nothing here depends on the definitions of framings or of linking numbers, so that
the results can be used to test them.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace GaussLinking

/-- Three vectors of `ℝ × ℝ × ℝ` with vanishing determinant are linearly dependent. -/
theorem exists_smul_add_eq_zero_of_det3_eq_zero {a b c : ℝ × ℝ × ℝ} (h : det3 a b c = 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x • a + y • b + z • c = 0 := by
  have hM : (Matrix.of ![![a.1, a.2.1, a.2.2], ![b.1, b.2.1, b.2.2], ![c.1, c.2.1, c.2.2]]).det
      = 0 := by
    rw [Matrix.det_fin_three, ← h]
    simp only [det3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
  refine ⟨v 0, v 1, v 2, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply hv0
    funext j
    fin_cases j
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  · have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply] at h0 h1 h2
    ext
    · simpa using h0
    · simpa using h1
    · simpa using h2

end GaussLinking

namespace Knot

/-- For a map of `ℝ × ℂ` into Euclidean 3-space with injective derivative at a point, the
derivatives at that point in the directions `(1, 0)`, `(0, 1)` and `(0, i)` have non-zero
determinant. -/
theorem det3_fderiv_ne_zero {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℂ}
    (h : Function.Injective (fderiv ℝ F p)) :
    GaussLinking.det3 (coords3 (fderiv ℝ F p (1, 0))) (coords3 (fderiv ℝ F p (0, 1)))
      (coords3 (fderiv ℝ F p (0, Complex.I))) ≠ 0 := by
  intro h0
  obtain ⟨x, y, z, hxyz, h0⟩ := GaussLinking.exists_smul_add_eq_zero_of_det3_eq_zero h0
  have h1 : fderiv ℝ F p (x, (y : ℂ) + z * Complex.I) = 0 := by
    apply coords3_injective
    have e : ((x, (y : ℂ) + z * Complex.I) : ℝ × ℂ) =
        x • ((1 : ℝ), (0 : ℂ)) + y • ((0 : ℝ), (1 : ℂ)) + z • ((0 : ℝ), Complex.I) := by
      ext <;> simp
    rw [e]
    simp only [map_add, map_smul, map_zero]
    exact h0
  have h2 := h (h1.trans (map_zero _).symm)
  have hx : x = 0 := congrArg Prod.fst h2
  have hyz : (y : ℂ) + z * Complex.I = 0 := congrArg Prod.snd h2
  have hy : y = 0 := by simpa using congrArg Complex.re hyz
  have hz : z = 0 := by simpa using congrArg Complex.im hyz
  rcases hxyz with h | h | h
  · exact h hx
  · exact h hy
  · exact h hz

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Each parametrization of a tube in Euclidean 3-space is smooth in the sense of calculus. -/
theorem contDiff_apply (T : Tube L) (i : Fin n) : ContDiff ℝ ∞ (T i) := by
  have h := T.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-- The determinant of the frame of a tube in Euclidean 3-space at the point of parameter `0` of
the `i`-th component: the derivatives of the parametrization at `(0, 0)` in the direction `(1, 0)`
of the component and in the directions `(0, 1)` and `(0, i)` of the disc. -/
def coreFrameDet (T : Tube L) (i : Fin n) : ℝ :=
  GaussLinking.det3 (coords3 (fderiv ℝ (T i) (0, 0) (1, 0)))
    (coords3 (fderiv ℝ (T i) (0, 0) (0, 1))) (coords3 (fderiv ℝ (T i) (0, 0) (0, Complex.I)))

/-- The frame of a tube in Euclidean 3-space is a basis: its determinant does not vanish. -/
theorem coreFrameDet_ne_zero (T : Tube L) (i : Fin n) : T.coreFrameDet i ≠ 0 := by
  have hinj := T.mfderiv_injective i (0, 0)
  rw [mfderiv_eq_fderiv_of_euclidean] at hinj
  exact det3_fderiv_ne_zero hinj

/-- **The meridian links its component once.**  For a tube in Euclidean 3-space, the Gauss linking
integral of the `i`-th component with the meridian of the tube is `4π` or `-4π`, according to the
sign of the determinant of the frame of the tube. -/
theorem linkingIntegral_meridian (T : Tube L) (i : Fin n) :
    linkingIntegral (L i) (T.meridian i 0) = 4 * Real.pi * Real.sign (T.coreFrameDet i) := by
  have h := linkingIntegral_core_meridian ((T.contDiff_apply i).of_le ENat.LEInfty.out)
    (T.periodic i) (fun s t w w' h => (T.injective h).2) (T.coreFrameDet_ne_zero i)
  have e : (fun s => T i (s, 0)) = L i := funext fun s => T.core i s
  rw [e] at h
  exact h

open FundamentalGroup in
/-- **The homology class of a loop around a component is its linking number.**  Let `T` be a tube
in Euclidean 3-space, `μ` a meridian of the `i`-th component, a loop with
`μ s = T i (0, e^{2πis})`, and `p` a loop in the complement of the component that is the curve
`s ↦ γ (2πs)` for a continuously differentiable curve `γ`.  In the abelianised fundamental group
of the complement, the class of `p` is the `k`-th power of the class of `μ` if and only if the
Gauss linking integral of the component with `γ` is `k` times that of the component with the
meridian, which is `4π` or `-4π` according to the sign of the frame of the tube. -/
theorem abelianization_eq_meridian_zpow_iff (T : Tube L) (i : Fin n)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, L i u ≠ γ t)
    {b : ↥(Set.range (L i))ᶜ} (p μ : Path b b)
    (hpγ : ∀ s : I, (p s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s))
    (hμ : ∀ s : I, (μ s : EuclideanSpace ℝ (Fin 3)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) (k : ℤ) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k ↔
      linkingIntegral (L i) γ = 4 * Real.pi * Real.sign (T.coreFrameDet i) * k := by
  have hK : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
  have hδ : ContDiff ℝ 1 (T.meridian i 0) := ((T.meridian i).contDiff 0).of_le ENat.LEInfty.out
  have hneδ : ∀ u t, L i u ≠ T.meridian i 0 t := fun u t h =>
    T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _) ⟨u, h⟩
  have hqδ : ∀ s : I, (μ s : EuclideanSpace ℝ (Fin 3)) = T.meridian i 0 (2 * Real.pi * s) := by
    intro s
    rw [hμ s]
    show _ = T i (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
    push_cast
    rfl
  have h4 : 4 * Real.pi * Real.sign (T.coreFrameDet i) ≠ 0 := by
    refine mul_ne_zero (by positivity) ?_
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero i) with h | h <;> rw [h] <;>
      norm_num
  have fwd : ∀ m : ℤ, Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ m →
      linkingIntegral (L i) γ = 4 * Real.pi * Real.sign (T.coreFrameDet i) * m := by
    intro m hm
    rw [linkingIntegral_eq_zsmul_of_abelianization_eq hK (L.periodic i) hγ hδ hne hneδ p μ hpγ
      hqδ hm, T.linkingIntegral_meridian i]
    exact mul_comm _ _
  refine ⟨fwd k, fun h => ?_⟩
  obtain ⟨m, hm⟩ := T.exists_abelianization_eq_meridian_zpow i μ hμ
    (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)))
  have hmk : (m : ℝ) = k := mul_left_cancel₀ h4 ((fwd m hm).symm.trans h)
  rw [hm, Int.cast_inj.1 hmk]

open FundamentalGroup in
/-- **A loop is null-homologous in the complement of a knot if and only if it does not link the
knot.**  Let `T` be a tube in Euclidean 3-space and `p` a loop in the complement of the `i`-th
component, based at the point `T i (0, 1)`, that is the curve `s ↦ γ (2πs)` for a continuously
differentiable curve `γ`.  The class of `p` in the abelianised fundamental group of the
complement is trivial if and only if the Gauss linking integral of the component with `γ`
vanishes. -/
theorem abelianization_eq_one_iff (T : Tube L) (i : Fin n)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, L i u ≠ γ t)
    {b : ↥(Set.range (L i))ᶜ} (hb : (b : EuclideanSpace ℝ (Fin 3)) = T i (0, 1)) (p : Path b b)
    (hpγ : ∀ s : I, (p s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) = 1 ↔
      linkingIntegral (L i) γ = 0 := by
  have h := T.abelianization_eq_meridian_zpow_iff i hγ hne p (T.framingLoop i hb 0 1) hpγ
    (T.framingLoop_zero_one_apply i hb) 0
  rw [zpow_zero, Int.cast_zero, mul_zero] at h
  exact h

open FundamentalGroup in
/-- **The meridian has infinite order in the homology of the complement.**  For a tube in
Euclidean 3-space and a meridian `μ` of the `i`-th component, a loop with
`μ s = T i (0, e^{2πis})`, distinct integer powers of the class of `μ` in the abelianised
fundamental group of the complement of the component are distinct. -/
theorem abelianization_meridian_zpow_injective (T : Tube L) (i : Fin n)
    {b : ↥(Set.range (L i))ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : EuclideanSpace ℝ (Fin 3)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Function.Injective fun k : ℤ =>
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k := by
  intro k k' h
  have h1 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (Path.refl b))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ (k - k') := by
    have h2 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ (k - k') = 1 := by
      rw [zpow_sub, show Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k = _ from h,
        mul_inv_cancel]
    rw [h2]
    exact map_one _
  have h3 := (T.abelianization_eq_meridian_zpow_iff i (γ := fun _ => (b : EuclideanSpace ℝ (Fin 3)))
    contDiff_const (fun u _ hu => b.2 ⟨u, hu⟩) (Path.refl b) μ (fun _ => rfl) hμ (k - k')).1 h1
  rw [linkingIntegral_const_right] at h3
  have h4 : 4 * Real.pi * Real.sign (T.coreFrameDet i) ≠ 0 := by
    refine mul_ne_zero (by positivity) ?_
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero i) with h | h <;> rw [h] <;>
      norm_num
  have h5 : ((k - k' : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3.symm with h | h
    · exact absurd h h4
    · exact h
  have h6 : k - k' = 0 := by exact_mod_cast h5
  exact sub_eq_zero.1 h6

end Tube

end Knot
