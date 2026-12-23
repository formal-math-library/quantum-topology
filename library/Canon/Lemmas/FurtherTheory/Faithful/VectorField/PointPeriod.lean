/-
The vector fields of points along a torus of representations are periodic.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PeriodicForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointField

/-!
# Periodic vector fields of points

A translation of the parameter by a period twists the representations of a torus by a character, up
to conjugation with a diagonal matrix.  It carries the vector fields of the points of the surface to
multiples of themselves.

## Main result

* `FurtherTheory.Faithful.InducedTorus.pointVector_add`
-/

open Complex FlatConnection Matrix MeasureTheory QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {b ψ : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- A twisted form of a conjugate of a twist is the conjugate of one of the representation. -/
theorem isAdjointDifferential_of_twistRep_conjugate {χ : Fin g × Fin 2 → ZMod n}
    {k : specialUnitaryGroup (Fin n) ℂ}
    (hψ : IsAdjointDifferential h (twistRep χ (conjugate k ρ)) ψ) :
    IsAdjointDifferential h ρ fun z => star k.1 * ψ z * k.1 := by
  have h1 : IsAdjointDifferential h (conjugate k ρ) ψ := ⟨hψ.1, hψ.2.1, fun x z => by
    obtain ⟨e, he, h⟩ := exists_holonomy_twistRep (d := d) χ x
    rw [hψ.2.2 x z, h, star_smul, smul_mul, smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]⟩
  have h2 := isAdjointDifferential_conjugate h1 k⁻¹
  have h3 : conjugate k⁻¹ (conjugate k ρ) = ρ :=
    Subtype.ext (inv_smul_smul (ConjAct.toConjAct k) ρ.1)
  have h4 : (k⁻¹).1 = star k.1 := rfl
  rwa [h3, h4, star_star] at h2

/-- The inner product of forms with a conjugate. -/
theorem formInner_conjugate (χ : ℂ → ℝ) (k : specialUnitaryGroup (Fin n) ℂ) :
    formInner χ ψ (fun z => k.1 * b z * star k.1) =
      formInner χ (fun z => star k.1 * ψ z * k.1) b := by
  have hk := mul_eq_one_comm.1 (star_mul_self_special k)
  have h1 : ∀ z, adjointIso k (toVec (star k.1 * ψ z * k.1)) = toVec (ψ z) := fun z => by
    rw [adjointIso_toVec, ← mul_assoc, ← mul_assoc, hk, one_mul, mul_assoc, hk, mul_one]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [← adjointIso_toVec, ← h1 z, ← Complex.coe_smul (χ z)]
  rw [← map_smul, LinearIsometryEquiv.inner_map_map]

namespace InducedTorus

variable {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ₀ : IrreducibleRep g n d} [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d)] [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
  (T : InducedTorus ι σ ρ₀) (a : Fin T.dim → ℂ) {i j : Fin n} {x : ℂ} (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
  (hpc : IsProperCocompact ι)
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))

variable {T} in
/-- The constant of the vector field of the point `x` for a period. -/
def Period.phase (p : T.Period) (i j : Fin n) (x : ℂ) : ℂ :=
  phaseAt (T.weight p.vec i j) x * exp ((p.arg j - p.arg i : ℝ) * I)

include hA hg hι hpc hJ

/-- **The vector fields of points are periodic** up to twists and constants. -/
theorem pointVector_add (p : T.Period) (hx : x ∈ upperHalfPlaneSet) (hij : i ≠ j) :
    T.pointVector h (a + p.vec) i j x =
      complexMul (fun m v => J m v) (twistModuli p.character (T.rep a).toModuli) (p.phase i j x)
        (dSelf (𝓡 (moduliDim g n)) (twistModuli p.character) (T.rep a).toModuli
          (T.pointVector h a i j x)) := by
  obtain ⟨χ, hχ⟩ : ∃ χ, IsCutoff ι χ := by
    obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
    exact ⟨χ, h1, h2, h3, h4, h5⟩
  have hg' : 0 < g := by lia
  have hb := T.isTangentForm_pointVector a hA hg hh hι hpc hx hij
  have hb' := T.isTangentForm_pointVector (a + p.vec) hA hg hh hι hpc hx hij
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg' (conjugate p.matrix (T.rep a))
  have h1 := (hb.conjugate p.matrix hL).twist hA hg' p.character
  rw [toModuli_conjugate] at h1
  have h2 := h1.complex_smul hg hh (J := J (twistModuli p.character (T.rep a).toModuli))
    (by rw [toModuli_twistRep, toModuli_conjugate]; exact hJ _) (p.phase i j x)
  rw [← p.rep_add] at h2
  refine sub_eq_zero.1 ((hb'.sub h2).eq_zero_of_formInner hι hpc hχ hg hh fun ψ hψ => ?_)
  have h3 := hψ
  rw [p.rep_add] at h3
  have h4 := T.formInner_pointVector a hA hg hh hι hpc hχ hx hij
    (isAdjointDifferential_of_twistRep_conjugate h3) hb
  rw [← formInner_conjugate] at h4
  have h5 := T.formInner_pointVector (a + p.vec) hA hg hh hι hpc hχ hx hij hψ hb'
  have h6 := hχ.formInner_add_smul (differentiableOn_of_isAdjointDifferential hψ).continuousOn
    hb'.continuousOn h1.continuousOn (-p.phase i j x)
  have h7 : (star p.matrix.1 * ψ x * p.matrix.1) i j =
      exp ((p.arg j - p.arg i : ℝ) * I) * ψ x i j := by
    have h8 := phaseMatrix_conj_apply (fun j => -p.arg j) (ψ x) i j
    rw [← star_phaseMatrix, star_star] at h8
    refine h8.trans ?_
    push_cast
    ring_nf
  have h8 : phaseAt (T.weight (a + p.vec) i j) x =
      phaseAt (T.weight a i j) x * phaseAt (T.weight p.vec i j) x := by
    rw [phaseAt, phaseAt, phaseAt, ← exp_add, weight, T.potential_add _ _ hx,
      T.potential_add _ _ hx, weight, weight]
    simp only [map_sub, map_add]
    ring_nf
  have h9 : exp ((p.arg j - p.arg i : ℝ) * I) * conj (exp ((p.arg j - p.arg i : ℝ) * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  simp only [neg_smul, ← sub_eq_add_neg] at h6
  rw [h6, h4, h5, h7, h8, map_mul, Period.phase]
  linear_combination -(phaseAt (T.weight a i j) x * phaseAt (T.weight p.vec i j) x *
    conj (ψ x i j)) * h9

end InducedTorus

end FurtherTheory.Faithful
