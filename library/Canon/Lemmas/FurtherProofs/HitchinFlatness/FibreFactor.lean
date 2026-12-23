/-
The factor in Hitchin's connection at one point of Teichmüller space.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.PrintedFactor
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothStructure

/-!
# The factor in Hitchin's connection at one point of Teichmüller space

If the complex structure varies along a path in Teichmüller space at the time `t`, then operators
`(Δ_G s + a ∇_{G∂F} s + b k f s) / r(k + l)` at the levels `k` and `2k` satisfy the equation for the
derivative of a section of the Verlinde bundle at the time `t` only when `r = -4`.  Here the
equation is needed only on the holomorphic sections at this time.

## Main result

* `FurtherProofs.HitchinFlatness.variation_eq_zero_of_isBivectorOperator`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherProofs.HitchinFlatness

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The value of the bivector satisfies the equation that the deformation equations of the operators
at the levels `k` and `2k` give, in which the terms with the operators drop out. -/
theorem cov_quadraticValue {k : ℕ+} {s U B : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hU : U ∈ Q.smoothSections k) (hB : B ∈ Q.smoothSections (k + k)) (r : ℂ) (l : ℕ)
    {q : IrrTotal Q} {w w' w'' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h1 : Q.cov k s q w' = Complex.I * Q.cov k s q w)
    (h2 : Q.cov k s q w'' + Q.cov k U q w' - Complex.I * Q.cov k U q w = 0)
    (h3 : Q.cov (k + k) (fun q => s q * s q) q w'' + Q.cov (k + k) B q w' -
      Complex.I * Q.cov (k + k) B q w = 0) :
    let A : IrrTotal Q → ℂ := fun p =>
      2 * Real.pi * (r * (k + k + l) / 2 * B p - r * (k + l) * s p * U p)
    Q.cov (k + k) A q w' - Complex.I * Q.cov (k + k) A q w =
      -(2 * Real.pi * r * k * s q * Q.cov k s q w'') := by
  intro A
  have hsd := hs.1.mdifferentiableAt (by simp) (x := q)
  have hsU : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q => s q * U q :=
    contDiff_mul.contMDiff.comp (hs.1.prodMk_space hU.1)
  have hA : A = (2 * Real.pi * (r * (k + k + l) / 2)) • B +
      (-(2 * Real.pi * (r * (k + l)))) • fun q => s q * U q := by
    funext p
    simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : ∀ v, Q.cov (k + k) A q v = 2 * Real.pi * (r * (k + k + l) / 2) * Q.cov (k + k) B q v -
      2 * Real.pi * (r * (k + l)) * (s q * Q.cov k U q v + Q.cov k s q v * U q) := fun v => by
    have h6 : Q.cov (k + k) (fun q => s q * U q) q v = s q * Q.cov k U q v + Q.cov k s q v * U q :=
      covDeriv_mul_apply Q.θ hsd (hU.1.mdifferentiableAt (by simp)) k k v
    have h7 : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
        ((-(2 * Real.pi * (r * (k + l)))) • fun q => s q * U q) :=
      (ContinuousLinearMap.mul ℝ ℂ (-(2 * Real.pi * (r * (k + l))))).contMDiff.comp hsU
    rw [hA, Q.cov_add (k + k) (Submodule.smul_mem _ _ hB).1 h7, Q.cov_smul _ hB.1,
      Q.cov_smul _ hsU, h6]
    ring
  have h5 : Q.cov (k + k) (fun q => s q * s q) q w'' = 2 * s q * Q.cov k s q w'' :=
    (covDeriv_mul_apply Q.θ hsd hsd k k w'').trans (by
      change s q * Q.cov k s q w'' + Q.cov k s q w'' * s q = _
      ring)
  rw [h5] at h3
  rw [h4, h4, h1]
  linear_combination (2 * Real.pi * (r * (k + k + l) / 2)) * h3 -
    2 * Real.pi * (r * (k + l)) * s q * h2

/-- The operator `U` takes the holomorphic sections of the `k`-th power at the time `t` to smooth
solutions of the equation for the derivative of a section of the Verlinde bundle. -/
def SolvesDeformationEquation (Q : QuantumModuli g n d)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ) (k : ℕ+)
    (U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) : Prop :=
  ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), U s ∈ Q.smoothSections k ∧
    ∀ p, SatisfiesDeformationEquation (Q.dproj p)
      (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k s p) (Q.cov k (U s) p)

/-- **The factor in Hitchin's connection.**  Let the holomorphic sections of the `k`-th power at the
time `t` have no common zero and separate the points, and let `J' = G·ω` be the derivative of the
complex structure.  If the operators `(Δ_G s + a ∇_{G∂F} s + b j f s) / r(j + l)` at the levels
`j = k` and `j = 2k` solve the equation for the derivative of a section of the Verlinde bundle, and
`r` is not `-4`, then `J' = 0`. -/
theorem variation_eq_zero_of_isBivectorOperator {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {k : ℕ+}
    (hnz : ∀ p, ∃ s ∈ Q.verlindeFibre k (c t) (hc.1 t), s p ≠ 0)
    (hsep : ∀ p q, Q.projIrr p ≠ Q.projIrr q →
      ∃ s ∈ Q.verlindeFibre k (c t) (hc.1 t), s p = 0 ∧ s q ≠ 0)
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (complexCovector (curvatureBilin Q m)) (G m))
    {F : irreducibleModuli g n d → ℝ} {f : irreducibleModuli g n d → ℂ} {r a b : ℂ} {l : ℕ}
    (hr0 : r ≠ 0) (hr : r ≠ -4) {U U' : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hf : IsBivectorOperator Q r a b l G F f k U)
    (hf' : IsBivectorOperator Q r a b l G F f (k + k) U')
    (hU : SolvesDeformationEquation Q hc t k U) (hU' : SolvesDeformationEquation Q hc t (k + k) U')
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.complexStructureVariation c hc t m X = 0 := by
  let := Q.charted
  have := Q.isManifold
  have := t2Space_irreducibleModuli Q
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective m.1
  have hpm : Q.projIrr ⟨p, hp ▸ m.2⟩ = m := Subtype.ext hp
  rw [← hpm]
  refine variation_eq_zero_of_separates (π := Q.projIrr) (θ := Q.θ) (Ω := formBilin Q)
    (J := Q.complexStructure (c t) (hc.1 t)) (J' := Q.complexStructureVariation c hc t)
    (G := fun m => (2 * Real.pi : ℂ) • G m) (k := k) (V := Q.verlindeFibre k (c t) (hc.1 t))
    (κ := 2 * Real.pi * r * k) Q.contMDiff_proj Q.surjective_mfderiv_proj Q.contMDiff_θ Q.curvature
    ?_ (fun X hX => contMDiff_complexStructure hX (hc.1 t))
    (fun X hX => contMDiff_complexStructureVariation hX hc t)
    (fun m => (Q.complexStructureData (c t) (hc.1 t) m).2.1)
    (form_complexStructure Q (c t) (hc.1 t)) ?_ k.pos.ne' (fun s hs => hs.1.1)
    (fun s hs q w w' hw => hs.2.1 q w w' hw) hnz hsep ?_ ?_ _ X
  · intro m v hv
    by_contra hne
    exact (form_complexStructure_pos Q (c t) (hc.1 t) m hne).ne' (hv _)
  · intro m
    have h1 : ∀ Y, complexCovector (curvatureBilin Q m) Y =
        (2 * Real.pi : ℂ) • complexCovector (formBilin Q m) Y := fun Y => by
      ext v
      simp [complexCovector, curvatureBilin]
    refine ⟨fun α β => congrArg (_ * ·) ((hG m).symm α β), fun α β h =>
      (congrArg (_ * ·) ((hG m).vanish α β h)).trans (mul_zero _), fun α Y => ?_⟩
    rw [← (hG m).contract α Y, h1, map_smul]
    rfl
  · intro h
    refine hr (mul_left_cancel₀ (a := (2 * Real.pi * k : ℂ)) ?_ ?_)
    · simp [Real.pi_ne_zero]
    · linear_combination h
  · intro s hs
    have hk : ((k + k : ℕ+) : ℕ) = 2 * k := by rw [PNat.add_coe, two_mul]
    obtain ⟨h1, h1'⟩ := hU s hs
    obtain ⟨h2, h2'⟩ := hU' _ (mul_self_mem_verlindeFibre Q hs)
    refine ⟨_, ?_, isQuadraticValue_of_isBivectorOperator Q hr0 hf hf' hs.1,
      fun q w w' w'' hw' hw'' => ?_⟩
    · have h3 : ContDiff ℝ ∞ fun z : ℂ × ℂ × ℂ => 2 * Real.pi *
          (r * (k + k + l) / 2 * z.1 - r * (k + l) * z.2.1 * z.2.2) := by fun_prop
      exact h3.contMDiff.comp (h2.1.prodMk_space (hs.1.1.prodMk_space h1.1))
    · rw [← hk]
      exact cov_quadraticValue hs.1 h1 h2 r l (hs.2.1 q w w' hw') (h1' q w w' w'' hw' hw'')
        (h2' q w w' w'' hw' hw'')

end FurtherProofs.HitchinFlatness
