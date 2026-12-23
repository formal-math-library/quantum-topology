/-
Sections of the powers of the prequantum line bundle: products, and holomorphy on open sets.
-/
import Canon.QuantumRep.SUn.Representation

/-!
# Sections over the irreducible locus

* `FurtherTheory.Faithful.IrrTotal`: the circle bundle over the irreducible locus.
* `FurtherTheory.Faithful.covDeriv_mul`, `FurtherTheory.Faithful.mul_mem_verlindeFibre`: products
  of sections, the levels adding up.
* `FurtherTheory.Faithful.holomorphicOn`: the smooth sections that are holomorphic on a set.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The circle bundle over the irreducible locus. -/
abbrev IrrTotal (Q : QuantumModuli g n d) : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}

/-- The rule of Leibniz for covariant derivatives of products, the levels adding up. -/
theorem covDeriv_mul {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (θ : Π x : X, TangentSpace I x →L[ℝ] ℝ) (k l : ℕ) {s s' : X → ℂ} {x : X}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s x) (hs' : MDifferentiableAt I 𝓘(ℝ, ℂ) s' x) (v : E) :
    covDeriv I θ (k + l) (s * s') x v =
      covDeriv I θ k s x v * s' x + s x * covDeriv I θ l s' x v := by
  simp only [covDeriv, (hs.hasMFDerivAt.mul hs'.hasMFDerivAt).mfderiv]
  change s x * (id (mfderiv I 𝓘(ℝ, ℂ) s' x v) : ℂ) + s' x * (id (mfderiv I 𝓘(ℝ, ℂ) s x v) : ℂ) +
    (((k + l : ℕ) : ℝ) * θ x v : ℝ) * Complex.I * (s x * s' x) = _
  push_cast
  ring

variable (Q : QuantumModuli g n d)

variable {Q} in
/-- Products of holomorphic sections are holomorphic, the levels adding up. -/
theorem mul_mem_verlindeFibre {k l : ℕ+} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {s s' : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k h hh)
    (hs' : s' ∈ Q.verlindeFibre l h hh) : s * s' ∈ Q.verlindeFibre (k + l) h hh := by
  obtain ⟨⟨hsm, hse⟩, hol, F, hF, hFs⟩ := hs
  obtain ⟨⟨hsm', hse'⟩, hol', F', hF', hFs'⟩ := hs'
  refine ⟨⟨contDiff_mul.contMDiff.comp (hsm.prodMk_space hsm'), fun c p q hpq => ?_⟩,
    fun p v w hvw => ?_, F * F', hF.mul hF', fun q => by simp [hFs, hFs']⟩
  · rw [PNat.add_coe, pow_add, Pi.mul_apply, Pi.mul_apply, ← hse c p q hpq, ← hse' c p q hpq]
    ring
  · have e := covDeriv_mul Q.θ k l (hsm.mdifferentiableAt (by simp) (x := p))
      (hsm'.mdifferentiableAt (by simp) (x := p))
    simp only [PNat.add_coe, e, hol p v w hvw, hol' p v w hvw]
    ring

/-- The smooth sections that are holomorphic at the points of `U`. -/
def holomorphicOn (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (U : Set (IrrTotal Q)) : Set (IrrTotal Q → ℂ) :=
  {s | s ∈ Q.smoothSections k ∧ ∀ p ∈ U, Q.IsHolomorphicAt h hh k s p}

end FurtherTheory.Faithful

end
