/-
Tests for the tangent map of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TangentMap
import Canon.Lemmas.Supplements.TangentMap.Quaternions
import Canon.Lemmas.Supplements.TangentMap.Trace

/-!
# Tests for `FurtherTheory.Faithful.IsTangentMap`

On a surface of positive genus every irreducible flat connection has exactly one tangent map.  It
takes a cocycle to the tangent vector that differentiates the traces of the holonomies as the
cocycle says, it does not depend on the connection within its class, and its kernel has the
dimension of `SU(n)`.  In genus two the connections with the quaternion units on the first handle
and a turning holonomy on the second have a nonzero tangent vector.
-/

noncomputable section

namespace Supplements.TangentMap.Sanity

open FurtherTheory.Faithful FlatConnection Module QuantumRep.SUn
open scoped ContDiff Manifold

variable {g n : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

section Atlas

variable [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **Every irreducible connection has exactly one tangent map**, for every smooth structure whose
smooth functions are those that are smooth along the smooth curves of connections. -/
theorem existsUnique (hA : IsModuliAtlas g n d) (hg : 0 < g) (ρ : IrreducibleRep g n d) :
    ∃! L, IsTangentMap ρ L := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  refine ⟨L, hL, fun L' hL' => LinearMap.ext fun c => ?_⟩
  obtain ⟨γ, hγ, h, hv⟩ := exists_curve ρ c
  rw [← show hγ.velocityCocycle h = c from Subtype.ext hv, ← hL.mfderiv_eq, ← hL'.mfderiv_eq]

/-- **The tangent vector of a cocycle** `c` differentiates the trace `f` of the holonomy around a
loop `w` to the trace of `c(w)` times the holonomy. -/
theorem exists_mfderiv_trace (hA : IsModuliAtlas g n d) (hg : 0 < g) (ρ : IrreducibleRep g n d) :
    ∃ L, IsTangentMap ρ L ∧ ∀ w, ∃ f : irreducibleModuli g n d → ℝ,
      (∀ σ : IrreducibleRep g n d, f σ.toModuli = (σ.holonomy w).trace.re) ∧
        ∀ c, (mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f ρ.toModuli (L c) : ℝ) =
          (c.1 w * ρ.holonomy w).trace.re := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  refine ⟨L, hL, fun w => ?_⟩
  obtain ⟨f, hf⟩ := exists_traceFunction (d := d) w
  refine ⟨f, hf, fun c => ?_⟩
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  rw [← show hγ.velocityCocycle rfl = c from Subtype.ext hv, ← hL.mfderiv_eq]
  exact mfderiv_traceFunction hA hg hf hγ

/-- The zero map is the tangent map only where the moduli space is a point, in genus one or rank
one. -/
theorem isTangentMap_zero_iff (hA : IsModuliAtlas g n d) (hg : 0 < g) (ρ : IrreducibleRep g n d) :
    IsTangentMap ρ 0 ↔ g = 1 ∨ n = 1 := by
  have hn : 0 < n := ρ.2.1
  have h : moduliDim g n = 0 ↔ g = 1 ∨ n = 1 := by
    rw [moduliDim, mul_eq_zero, mul_eq_zero, Nat.sub_eq_zero_iff_le, Nat.sub_eq_zero_iff_le,
      Nat.pow_le_one_iff two_ne_zero]
    omega
  rw [← h]
  refine ⟨fun h₀ => ?_, fun h₀ => ?_⟩
  · by_contra hd
    obtain ⟨c, hc⟩ := h₀.surjective (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1)
    simpa using congrArg (fun v => v ⟨0, Nat.pos_of_ne_zero hd⟩) hc
  · obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
    have : Subsingleton (EuclideanSpace ℝ (Fin (moduliDim g n))) := by
      rw [h₀]
      infer_instance
    rwa [show (0 : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))) = L from
      LinearMap.ext fun c => Subsingleton.elim _ _]

end Atlas

variable {ρ : IrreducibleRep g n d}
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The kernel consists of the velocities of conjugations, and has the dimension of `SU(n)`. -/
theorem finrank_ker (hL : IsTangentMap ρ L) : finrank ℝ (LinearMap.ker L) = n ^ 2 - 1 := by
  let T : skewTraceFree n →ₗ[ℝ] LinearMap.ker L :=
    { toFun := fun X => ⟨coboundary ρ X, (hL.eq_zero_iff _).2 ⟨X.1, X.2.1, X.2.2, fun w => rfl⟩⟩
      map_add' := fun X Y => Subtype.ext (Subtype.ext (funext fun w => congrArg Subtype.val (by
        rw [map_add]
        abel : X + Y - adjointAction ρ w (X + Y) =
          X - adjointAction ρ w X + (Y - adjointAction ρ w Y))))
      map_smul' := fun r X => Subtype.ext (Subtype.ext (funext fun w => congrArg Subtype.val (by
        rw [map_smul, smul_sub] : r • X - adjointAction ρ w (r • X) =
          r • (X - adjointAction ρ w X)))) }
  have hT : Function.Bijective T := by
    refine ⟨(injective_iff_map_eq_zero T).2 fun X hX => Subtype.ext ?_, fun c => ?_⟩
    · refine congrArg Subtype.val ((isIrreducible_iff ρ.2.1 (tuple ρ)).1 (isIrreducible_tuple ρ)
        ⟨X.1, X.2⟩ fun x => Subtype.ext (sub_eq_zero.1 ?_).symm)
      have h := congrFun (congrArg (fun c => c.1.1) hX) (FreeGroup.of x)
      rw [coe_suAd]
      change X.1 - (values (tuple ρ) x) * X.1 * star (values (tuple ρ) x) = 0
      rw [values_tuple]
      exact h
    · obtain ⟨X, hX, hX₀, h⟩ := (hL.eq_zero_iff _).1 c.2
      exact ⟨⟨X, hX, hX₀⟩, Subtype.ext (Subtype.ext (funext fun w => (h w).symm))⟩
  rw [← (LinearEquiv.ofBijective T hT).finrank_eq]
  exact finrank_suAlgebra n

/-- Conjugate connections give the same tangent vectors. -/
theorem conjugate_apply (hL : IsTangentMap ρ L) (k : Matrix.specialUnitaryGroup (Fin n) ℂ)
    {L' : (conjugate k ρ).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL' : IsTangentMap (conjugate k ρ) L') (c : ρ.tangentCocycles) :
    L' (conjugateCocycle k c) = L c := by
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  have h (F : ℝ → irreducibleModuli g n d) (hF : F = fun t => (γ t).toModuli) :
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))) =
        L (hγ.velocityCocycle rfl) := by
    subst hF
    exact hL.mfderiv_eq γ hγ rfl
  rw [← show hγ.velocityCocycle rfl = c from Subtype.ext hv,
    ← h _ (funext fun t => toModuli_conjugate k (γ t)),
    hL'.mfderiv_eq _ (isSmoothRepCurve_conjugate hγ k) rfl]
  exact congrArg L' (Subtype.ext (funext fun w => (velocity_conjugate hγ k w).symm))

/-- **A nonzero tangent vector.**  In genus two take the quaternion units `i` and `j` as holonomies
of the first handle, a rotation by the angle `t` and `1` as holonomies of the second, and let `t`
grow. -/
theorem exists_turning_ne_zero
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (irreducibleModuli 2 2 1)] :
    ∃ (γ : ℝ → IrreducibleRep 2 2 1) (hγ : IsSmoothRepCurve γ),
      (∀ t, (γ t).holonomy (FreeGroup.of (0, 0)) = !![Complex.I, 0; 0, -Complex.I] ∧
        (γ t).holonomy (FreeGroup.of (0, 1)) = !![0, 1; -1, 0] ∧
        (γ t).holonomy (FreeGroup.of (1, 0)) =
          !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))] ∧
        (γ t).holonomy (FreeGroup.of (1, 1)) = 1) ∧
      ∀ L, IsTangentMap (γ 0) L → L (hγ.velocityCocycle rfl) ≠ 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_turningCurve 1
  refine ⟨γ, hγ, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2 1 one_ne_zero⟩, fun L hL h₀ => ?_⟩
  obtain ⟨X, -, -, hX⟩ := (hL.eq_zero_iff _).1 h₀
  have hc (w) : X * (γ 0).holonomy w - (γ 0).holonomy w * X =
      Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0 := by
    rw [← velocity_mul_holonomy, show velocity γ w = _ from hX w, sub_mul, mul_assoc _ (star _),
      mul_eq_one_comm.1 ((γ 0).holonomy_mul_star w), mul_one]
  have hA (w) (A) (hA : ∀ t, (γ t).holonomy w = A) : X * A = A * X := by
    have h := hc w
    simp only [hA, deriv_const] at h
    exact sub_eq_zero.1 h
  have h₁ := congrFun₂ (hc (FreeGroup.of (1, 0))) 0 0
  rw [eq_smul_one_of_commute (hA _ _ fun t => (h t).1) (hA _ _ fun t => (h t).2.1),
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self] at h₁
  simp only [((h _).2.2 1 one_ne_zero).1] at h₁
  have h₂ : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp
  exact Complex.I_ne_zero (h₂.deriv.symm.trans h₁.symm)

end Supplements.TangentMap.Sanity

end
