/-
The volume of a hyperbolic manifold from the shapes of an ideal triangulation.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ClassVolume
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Comparison
import Canon.Lemmas.FurtherNotions.UnorderedGluing.ShapedLifts

/-!
# The volume as a sum of Bloch–Wigner dilogarithms

The Bloch–Wigner dilogarithm of the shape of a tetrahedron changes its sign when two vertices are
exchanged, and satisfies the five-term relation.  So its sum over the tetrahedra of an ideal
triangulation is the volume, also when some of them are flat or negatively oriented and the orders
of their vertices do not agree across the faces.

## Main results

* `FurtherNotions.UnorderedGluing.isAlternatingCocycle_blochWigner`
* `FurtherNotions.ShapedTriangulation.sum_blochWigner`: the sum is the volume.
-/

noncomputable section

open Hyperbolic TuraevViro FiniteTypeFoundations DecoratedSimplex FurtherNotions.UnorderedGluing
open scoped Manifold OnePoint

namespace FurtherNotions

namespace UnorderedGluing

/-- The Bloch–Wigner dilogarithm of a shape as the value of its symbol. -/
theorem blochWignerHom_symbol_eq (z : PreBloch.Shape) :
    blochWignerHom (PreBloch.Group.symbol z) = Complex.blochWigner z.1 := by
  rw [blochWignerHom_symbol]
  by_cases h : 1 - z.1 ∈ Complex.slitPlane
  · rw [wignerShape_eq_dilog z h, Complex.blochWigner, Complex.log_re, Complex.log_im, mul_comm]
  · have him : z.1.im = 0 := by
      by_contra hne
      exact h (Complex.mem_slitPlane_iff.2 (.inr (by simpa using hne)))
    have hz : z.1 = ((z.1.re : ℝ) : ℂ) := Complex.ext rfl him
    rw [wignerShape_eq_zero him, hz, FurtherTheory.QuadType.blochWigner_ofReal]

/-- The dilogarithm is zero at `0` and `1` as well. -/
theorem blochWignerHom_symbolOrZero (z : ℂ) :
    blochWignerHom (symbolOrZero z) = Complex.blochWigner z := by
  by_cases h : z ≠ 0 ∧ z ≠ 1
  · rw [symbolOrZero, dif_pos h, blochWignerHom_symbol_eq]
  · rw [symbolOrZero, dif_neg h, map_zero]
    have hz : z = ((z.re : ℝ) : ℂ) := by
      rcases not_and_or.1 h with h | h <;> simp [not_not.1 h]
    rw [hz, FurtherTheory.QuadType.blochWigner_ofReal]

/-- The dilogarithm of a decorated tetrahedron does not change its absolute value when the vertices
are permuted. -/
theorem abs_blochWigner_permute (f : Equiv.Perm (Fin 4)) (σ : Simplex 4) :
    |Complex.blochWigner (permute f σ).shape| = |Complex.blochWigner σ.shape| := by
  have key : ∀ σ : Simplex 4, ENNReal.ofReal |Complex.blochWigner σ.shape| =
      MeasureTheory.volume (idealSimplex fun i => pointOf (σ.vertex i).rep) := fun σ => by
    rw [volume_idealSimplex _ σ.injective_pointOf, blochWignerHom_symbol_eq, σ.shape_eq_crossRatio]
    rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).1 <|
    (key (permute f σ)).trans <| (congrArg MeasureTheory.volume
      (idealSimplex_comp_equiv (fun i => pointOf (σ.vertex i).rep) f)).trans (key σ).symm

/-- The dilogarithm changes its sign when the shape passes to the other side of the real line. -/
theorem blochWigner_permute_eq_neg {f : Equiv.Perm (Fin 4)} {σ : Simplex 4}
    (h : SignType.sign (permute f σ).shape.im = -SignType.sign σ.shape.im) :
    Complex.blochWigner (permute f σ).shape = -Complex.blochWigner σ.shape := by
  have hs : ∀ σ : Simplex 4, SignType.sign (Complex.blochWigner σ.shape) =
      SignType.sign σ.shape.im := fun σ => by
    rw [← sign_blochWignerHom_symbol ⟨σ.shape, σ.shape_ne_zero, σ.shape_ne_one⟩,
      blochWignerHom_symbol_eq]
  rw [← hs, ← hs] at h
  rcases abs_eq_abs.1 (abs_blochWigner_permute f σ) with e | e
  · rw [e] at h ⊢
    have h0 : SignType.sign (Complex.blochWigner σ.shape) = 0 := by
      revert h
      generalize SignType.sign (Complex.blochWigner σ.shape) = s
      revert s
      decide
    rw [sign_eq_zero_iff.1 h0, neg_zero]
  · exact e

/-- The Bloch–Wigner dilogarithm changes by the sign of a permutation of the vertices. -/
theorem blochWigner_permute (f : Equiv.Perm (Fin 4)) (σ : Simplex 4) :
    Complex.blochWigner (permute f σ).shape =
      (Equiv.Perm.sign f : ℤ) • Complex.blochWigner σ.shape := by
  refine apply_permute (fun σ => Complex.blochWigner σ.shape)
    (fun σ => blochWigner_permute_eq_neg ?_) (fun σ => blochWigner_permute_eq_neg ?_)
    (fun σ => ?_) f σ
  · rw [shape_swap_one_three, Complex.sub_im, Complex.one_im, zero_sub, Left.sign_neg]
  · have h : 0 < Complex.normSq (1 - σ.shape) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 σ.shape_ne_one.symm)
    rw [shape_swap_one_two, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im,
      Complex.sub_im, Complex.one_im, zero_sub, neg_neg, Left.sign_neg, div_eq_mul_inv, sign_mul,
      sign_pos (inv_pos.2 h), mul_one]
  · exact congrArg Complex.blochWigner
      (congrArg (fun F => F.z.1) (flattening_swap_mul_swap σ))

/-- **The Bloch–Wigner dilogarithm is an alternating function of shapes** with the five-term
relation. -/
theorem isAlternatingCocycle_blochWigner :
    IsAlternatingCocycle fun (z : ℂ) (_ _ : ℤ) => Complex.blochWigner z where
  fiveTerm x p q h := by
    simp only [← blochWignerHom_symbolOrZero, ← map_zsmul, ← map_sum, symbolOrZero_fiveTerm x p q h,
      map_zero]
  permute := blochWigner_permute

end UnorderedGluing

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} {x : M}
  {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The volume is the sum of the Bloch–Wigner dilogarithms of the shapes.** -/
theorem ShapedTriangulation.sum_blochWigner (K : ShapedTriangulation.{u, v} o ρ)
    (hρ : S.IsHolonomy ρ) (hS : S.IsPositive o) (hvol : S.volume < ⊤) :
    ∑ t, Complex.blochWigner (K.shape t) = S.volume.toReal := by
  obtain ⟨str, q, hL, hq, hz, hdeg⟩ := K.exists_isLifted hρ hS
  have hΓ : (S.transport K.homeo).IsOriented := hS.isOriented
  obtain ⟨k, m, l, g, a, b, h⟩ := Checks.ChernSimonsMetric.exists_isCuspCoordinates hΓ hvol.ne
  obtain ⟨A⟩ := CompleteStructure.exists_admissibleData hΓ h
  have hφ := A.hasDegreeOne hΓ h
  obtain ⟨F, hF, hs⟩ := h.exists_flattenings hΓ A.homeo.continuous A.idealization hφ.isOrientation
  obtain ⟨v, p, hv, hvp, hp, hne, hside⟩ := hL.exists_vectors hq hΓ h
  let D : K.tri.Tet → Simplex 4 := fun t => .ofVertices (fun a => v (p t a)) (hne t)
  have hD : ∀ t, Complex.blochWigner (K.shape t) = -Complex.blochWigner (D t).shape := fun t => by
    have e : (permute (Equiv.swap 2 3) (D t)).shape = K.shape t :=
      (ratio_eq_of_point (fun a => (hvp _).trans (hp t a)) (hne t)).trans (hz t).symm
    rw [← e, blochWigner_permute, Equiv.Perm.sign_swap (by decide)]
    simp
  have e := hL.sum_tetValue isAlternatingCocycle_blochWigner K.isOrientedIdeal hq hΓ h hdeg hv hvp
    hp (D := D) (fun t a => rfl) (fun t i b c hb hc => ?_) hφ A.idealization hF hs
  · have hvol' := hφ.blochWignerHom_eq_volume hΓ h hvol A.idealization
    simp only [map_sum, map_zsmul, blochWignerHom_symbol_eq, ← hF] at hvol'
    rw [Finset.sum_congr rfl fun t _ => hD t, Finset.sum_neg_distrib]
    exact e.symm.trans hvol'
  · obtain ⟨B, hB⟩ := hside t i
    simp only [D, Simplex.ofVertices, EmbeddingLike.apply_eq_iff_eq, ← hB b hb, ← hB c hc,
      areaSq_smul]

end FurtherNotions

end
