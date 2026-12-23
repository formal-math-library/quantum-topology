/-
The area of the spheres of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Compatible
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Sphere
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistArea

/-!
# The area of the spheres of representations

The twists of a tuple of unitary matrices form a sphere in the moduli space of flat connections.

## Main result

* `Supplements.exists_isSphere_of_twistTuple`: the spheres and their area.
-/

open FurtherTheory.Faithful FlatConnection Matrix Module QuantumRep.SUn
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

/-- The pullback of a bilinear form to the plane, from its values on the basis. -/
theorem apply_pair {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (T : ℝ × ℝ →L[ℝ] E) {c : ℝ} (h11 : Ω (T (1, 0)) (T (1, 0)) = 0)
    (h22 : Ω (T (0, 1)) (T (0, 1)) = 0) (h12 : Ω (T (1, 0)) (T (0, 1)) = c)
    (h21 : Ω (T (0, 1)) (T (1, 0)) = -c) (v w : ℝ × ℝ) :
    Ω (T v) (T w) = c * (v.1 * w.2 - v.2 * w.1) := by
  have h : ∀ v : ℝ × ℝ, T v = v.1 • T (1, 0) + v.2 • T (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h v, h w]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h11, h22, h12,
    h21]
  ring

variable {g n : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

variable {K : ℝ} {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ}

omit [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] in
/-- The form on the tangent vectors of two curves through a representation. -/
theorem pairingForm_apply_eq (hΩ : IsAtiyahBottForm K Ω) {ρ : IrreducibleRep g n d}
    {γ γ' : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h : γ 0 = ρ) (h' : γ' 0 = ρ) {v w : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hv : mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) = v)
    (hw : mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) = w) :
    Ω ρ.toModuli v w =
      K * atiyahBottPairing (hγ.velocityCocycle h) (hγ'.velocityCocycle h') := by
  subst h hv hw
  exact hΩ γ γ' hγ hγ' h'.symm

/-- The pullback of the form along a family of representations with two parameters. -/
theorem pullTwoForm_pairingForm_eq (hΩ : IsAtiyahBottForm K Ω) (hA : IsModuliAtlas g n d)
    (hg : 0 < g) {F : ℝ × ℝ → IrreducibleRep g n d} {s t : ℝ}
    (hF : IsSmoothFamilyAt 𝓘(ℝ, ℝ × ℝ) F (s, t))
    (h1 : IsSmoothRepCurve fun u => F (s + u, t)) (h2 : IsSmoothRepCurve fun u => F (s, t + u))
    (v w : ℝ × ℝ) :
    pullTwoForm (fun m v w => Ω m v w) (fun y => (F y).toModuli) (s, t) v w =
      K * atiyahBottPairing (h1.velocityCocycle (ρ := F (s, t)) (by simp))
        (h2.velocityCocycle (ρ := F (s, t)) (by simp)) * (v.1 * w.2 - v.2 * w.1) := by
  have hd := (hA.contMDiffAt_toModuli hg hF).mdifferentiableAt (by simp)
  -- the tangent vectors of the coordinate curves
  have hl : ∀ {l : ℝ → ℝ × ℝ} {v : ℝ × ℝ}, l 0 = (s, t) → HasDerivAt l v 0 →
      mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun u => (F (l u)).toModuli) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (moduliDim g n)) (fun y => (F y).toModuli) (s, t) v :=
    fun {l v} h0 hl => by
      generalize (s, t) = y at hd h0
      subst h0
      have h := (hd.hasMFDerivAt.comp 0 hl.hasFDerivAt.hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun h (1 : ℝ)).trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (moduliDim g n))
        (fun y => (F y).toModuli) (l 0)) (one_smul ℝ v))
  have e1 := hl (l := fun u => (s + u, t)) (by simp)
    (((hasDerivAt_id (0 : ℝ)).const_add s).prodMk (hasDerivAt_const (0 : ℝ) t))
  have e2 := hl (l := fun u => (s, t + u)) (by simp)
    ((hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t))
  have h0 : ∀ c : (F (s, t)).tangentCocycles, atiyahBottPairing c c = 0 := fun c => by
    linarith [atiyahBottPairing_swap c c]
  refine apply_pair (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (Ω (F (s, t)).toModuli)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 (moduliDim g n)) (fun y => (F y).toModuli) (s, t)) ?_ ?_ ?_ ?_ v w
  · exact (pairingForm_apply_eq hΩ h1 h1 (by simp) (by simp) e1 e1).trans (by rw [h0, mul_zero])
  · exact (pairingForm_apply_eq hΩ h2 h2 (by simp) (by simp) e2 e2).trans (by rw [h0, mul_zero])
  · exact pairingForm_apply_eq hΩ h1 h2 (by simp) (by simp) e1 e2
  · exact (pairingForm_apply_eq hΩ h2 h1 (by simp) (by simp) e2 e1).trans (by
      rw [atiyahBottPairing_swap, mul_neg])

/-- **The spheres of representations**: the twists of a tuple form a sphere of known area in the
irreducible locus. -/
theorem _root_.Supplements.exists_isSphere_of_twistTuple (hA : IsModuliAtlas g n d)
    (hΩ : IsAtiyahBottForm K Ω) (hg : 2 ≤ g) {A Z X Y : suAlgebra n}
    (hAZ : Commute A.1 (suAd n (suExp Z) A).1) (hX : Commute X.1 (A - suAd n (suExp Z) A).1)
    (hXc : suExp X ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ)) (hY : Commute X.1 Y.1)
    (hL : suExp (A - suAd n (suExp Z) A) = (specialUnitaryCentre n d).1)
    (hi : ∀ y, IsIrreducible (twistTuple g A Z X Y y)) :
    ∃ f : ℝ × ℝ → irreducibleModuli g n d,
      Supplements.IsSphere (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (fun m v w => Ω m v w) f
        (K * (suForm n (A - suAd n (suExp Z) A) X / (8 * Real.pi ^ 2))) := by
  have hg' : 0 < g := two_pos.trans_le hg
  choose F hF using fun y =>
    exists_tuple_eq (d := d) (hi y) ((lift_twistTuple hg hAZ hX y).trans hL)
  have hs : ∀ y, IsSmoothFamilyAt 𝓘(ℝ, ℝ × ℝ) F y := fun y => isSmoothFamilyAt_of_values fun x => by
    simp only [hF]
    exact (contDiff_twistTuple x).contMDiff.contMDiffAt
  have hl : ∀ {l : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ l → IsSmoothRepCurve fun u => F (l u) := fun hl =>
    isSmoothRepCurve_iff.2 fun u => (hs _).comp hl.contMDiff.contMDiffAt
  refine ⟨fun y => (F y).toModuli, fun y => hA.contMDiffAt_toModuli hg' (hs y),
    fun t => congrArg _ (injective_tuple (by rw [hF, hF, twistTuple_zero_left])),
    fun t => (toModuli_eq_iff_tuple.2 ⟨_, by rw [hF, hF, twistTuple_one_left hY t]⟩).symm,
    fun s => congrArg _ (injective_tuple (by rw [hF, hF, twistTuple_one_right hXc])),
    fun s => K * (suForm n (A - suAd n (suExp Z) A) X / (8 * Real.pi ^ 2)) * step 1 s,
    contDiff_const.mul (contDiff_step 1), by
      simp only [step_zero, step_one one_le_two, mul_zero, mul_one, sub_zero], fun ⟨s, t⟩ v w => ?_⟩
  refine (pullTwoForm_pairingForm_eq hΩ hA hg' (hs _) (hl (by fun_prop)) (hl (by fun_prop))
    v w).trans ?_
  rw [atiyahBottPairing_twistTuple hF hg' hAZ hX, deriv_const_mul _
    ((contDiff_step 1).differentiable (by simp) s)]
  ring

end FurtherNotions.PrequantumIntegrality
