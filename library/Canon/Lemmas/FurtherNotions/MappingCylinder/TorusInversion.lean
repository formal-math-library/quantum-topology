/-
The elliptic involution of the Clifford torus in the quantum representation.
-/
import Canon.Lemmas.Export.TQFT.CliffordTorus
import Canon.Lemmas.FurtherNotions.MappingCylinder.TorusTwist
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkConjugation

/-!
# The elliptic involution of the torus

Complex conjugation of both coordinates maps the Clifford torus and the two solid tori to
themselves.  On the torus it is the elliptic involution `(x, y) ↦ (x⁻¹, y⁻¹)`, which maps every
curve of a slope to itself.  So it acts trivially on the space of the torus.

## Main results

* `FurtherNotions.MappingCylinder.apply_inversion_eq_one`: the involution in the quantum representation.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT WRT.Clifford

noncomputable section

namespace FurtherNotions.MappingCylinder

/-- Complex conjugation of both coordinates of `ℝ⁴ = ℂ²`. -/
def conjPair : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 1 ∨ i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The coordinates of the conjugate. -/
theorem conjPair_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    conjPair x i = if i = 1 ∨ i = 3 then -x i else x i := by
  rw [conjPair, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp_all

/-- The conjugation of both coordinates preserves the orientation. -/
theorem det_conjPair : LinearMap.det (conjPair.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (conjPair.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1, -1, 1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [conjPair_apply, Matrix.diagonal]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Complex conjugation of both coordinates, as a diffeomorphism of the 3-sphere. -/
def sphereConj : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv conjPair
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) conjPair).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) conjPair.symm).of_le le_top

/-- The coordinates of the conjugate point. -/
theorem sphereConj_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4) :
    (sphereConj x : EuclideanSpace ℝ (Fin 4)) i =
      if i = 1 ∨ i = 3 then -x.1 i else x.1 i :=
  conjPair_apply _ i

variable {s : HeegaardSplitting Surface.torusOrientation 1} {p : ℕ} {A : ℂˣ}
  {ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
    (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- **The elliptic involution of the torus** acts as the identity. -/
theorem apply_inversion_eq_one (hl : s.lower = lower) (hb : s.bicollar = Clifford.bicollar)
    (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ a b, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a⁻¹, b⁻¹)) :
    ρ (QuotientGroup.mk f) = 1 := by
  have hu := upper_eq s hl hb
  have hmem : ∀ x, x ∉ s.upper ↔ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := fun x => by
    rw [hu, mem_upper_iff, not_lt]
  have hΦ : ∀ x, sphereConj x ∉ s.upper ↔ x ∉ s.upper := fun x => by
    rw [hmem, hmem, normSq₂, normSq₂, sphereConj_apply, sphereConj_apply]
    simp
  have ho : s.orientation.Preserves s.orientation sphereConj := by
    have h := (Manifold.preserves_sphereEquiv_iff 3 conjPair).2 (det_conjPair ▸ one_pos)
    rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) s.orientation with e | e
    · exact e ▸ h
    · exact e ▸ fun x => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h x)
  obtain ⟨T, hT, hTL⟩ := exists_forall_apply_eq (Φ := sphereConj) h.2.2 (f := f)
    (fun x _ => ⟨sphereConj.isLocalDiffeomorph x, ho x⟩)
    ⟨fun x hx => (hΦ x).2 hx, sphereConj.injective.injOn, fun x hx =>
      ⟨sphereConj.symm x, (hΦ _).1 (by rwa [sphereConj.apply_symm_apply]),
        sphereConj.apply_symm_apply x⟩⟩
    ⟨1, one_pos, fun x t _ _ => by
      rw [hb, hf]
      refine Subtype.ext ?_
      ext i
      rw [sphereConj_apply]
      fin_cases i <;> simp [Clifford.bicollar, Complex.spherePair]⟩
  have hcomm : ∀ {p q : ℤ}, IsCoprime p q → ∀ w,
      T (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve p q)) w) =
        skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve p q)) (T w) := by
    intro p q hpq w
    have hK := coe_ofSet_torusCurve_prod_Icc hpq (one_pos : (0 : ℝ) < 1)
    rw [curveClass_torusCurve_eq_mk ℂ A hpq one_pos hK]
    refine LinearMap.congr_fun (IsBHMVRepresentation.comp_skeinOperator h hT.symm ?_) w
    rw [hK, prodMap_image_prod, image_id]
    refine congrArg (· ×ˢ _) ((torusCurve_neg_neg p q).symm.trans (Eq.trans ?_ (range_comp _ _)))
    exact congrArg range (funext fun z => by simp [hf])
  have hA : (A : ℂ) ^ 4 ≠ 1 := fun h4 => by
    have := Nat.le_of_dvd (by norm_num) (h.2.1.dvd_of_pow_eq_one 4 (Units.ext (by simpa using h4)))
    have := three_le h
    omega
  have htop := Export.CliffordTorus.eq_top_of_invariant s hl hb hA
    (W := LinearMap.eqLocus T.toLinearMap LinearMap.id) (hTL ∅ ∅ (by simp))
    (fun w hw => (hcomm (isCoprime_zero_left.2 isUnit_one) w).trans (congrArg _ hw))
    (fun w hw => (hcomm isCoprime_one_left w).trans (congrArg _ hw))
  have hT1 : T = 1 := LinearEquiv.ext fun w =>
    (htop ▸ Submodule.mem_top : w ∈ LinearMap.eqLocus T.toLinearMap LinearMap.id)
  rw [hT, hT1, QuotientGroup.mk_one]

end FurtherNotions.MappingCylinder
