import Canon.Lemmas.LanglandsSatake.GraphComposition.GraphPoints

/-!
# The points of a change of coordinates

The map of disjoint unions of Grassmannians given by a map of rings and an invertible matrix `C`
takes the span of the rows of `M` to that of `M C`; in equations, `N` to its preimage under `C`.

## Main results

* `LanglandsSatake.isPointOf_latticeFactorMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

variable {A : Type u} [CommRing A] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The preimage under an invertible matrix commutes with base change. -/
theorem extendSubmodule_comap_mulVecLin {C D : Matrix ι ι A} (hCD : C * D = 1) (B : Type u)
    [CommRing B] [Algebra A B] (N : Submodule A (ι → A)) :
    extendSubmodule B (N.comap C.mulVecLin) =
      (extendSubmodule B N).comap (C.map (algebraMap A B)).mulVecLin := by
  have hmap : ∀ (X : Matrix ι ι A) (v : ι → A),
      X.map (algebraMap A B) *ᵥ vectorMap B v = vectorMap B (X *ᵥ v) := fun X v =>
    funext fun i => (RingHom.map_mulVec (algebraMap A B) X v i).symm
  refine le_antisymm ?_ ?_
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hmap]
    exact vectorMap_mem_extendSubmodule hv
  intro x hx
  have hD : extendSubmodule B N ≤ (extendSubmodule B (N.comap C.mulVecLin)).comap
      (D.map (algebraMap A B)).mulVecLin := by
    rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hmap]
    refine vectorMap_mem_extendSubmodule ?_
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec]
  have hx' := hD (Submodule.mem_comap.1 hx)
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, mul_eq_one_comm.1 hCD, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec] at hx'

omit [DecidableEq ι] in
/-- The kernel of `M C` is the preimage of that of `M`. -/
theorem ker_mul_mulVecLin {m : Type*} (M : Matrix m ι A) (C : Matrix ι ι A) :
    LinearMap.ker (M * C).mulVecLin = (LinearMap.ker M.mulVecLin).comap C.mulVecLin := by
  ext v
  simp

variable {K K' : Type u} [CommRing K] [CommRing K'] [Algebra K A] [Algebra K' A]

/-- **The value of a change of coordinates.** -/
theorem isPointOf_latticeFactorMap {φ : K →+* K'}
    (hφ : (algebraMap K' A).comp φ = algebraMap K A) (C : Matrix ι ι K')
    (hC : ∃ D, C * D = 1) {z : Spec (CommRingCat.of A) ⟶ (latticeFactor K' ι).left}
    {N : Submodule A (ι → A)} (hz : IsPointOf z N) :
    IsPointOf (z ≫ (latticeFactorMap φ C hC).left)
      (N.comap (C.map (algebraMap K' A)).mulVecLin) := by
  classical
  obtain ⟨D, hD⟩ := hC
  have hCD : C.map (algebraMap K' A) * D.map (algebraMap K' A) = 1 := by
    rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨d, χ, rfl, rfl⟩ := hz
  have hloc : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ (M : Matrix (Fin d) ι (Localization.Away g)) (J J' : Fin d → ι)
        (h : IsUnit (M.submatrix id J).det)
        (_ : IsUnit ((M * C.map (algebraMap K' (Localization.Away g))).submatrix id J').det),
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ χ.1 =
          chartPoint M J h ∧
        extendSubmodule (Localization.Away g) (pointsEquiv K' ι d A χ).1 =
          LinearMap.ker M.mulVecLin := by
    intro p
    obtain ⟨g, hg, M, hM⟩ := (pointsEquiv K' ι d A χ).2 p
    obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    obtain ⟨S, hS⟩ := exists_rightInverse hJ
    have hT : M * C.map (algebraMap K' (Localization.Away g)) *
        (D.map (algebraMap K' (Localization.Away g)) * S) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.map _), ← Matrix.map_mul, hD,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hS]
    obtain ⟨q, hq⟩ := exists_comap_eq p hg
    obtain ⟨J', hJ'⟩ := exists_minor_notMem hT q.asIdeal q.2.ne_top
    obtain ⟨h, hh, β, hβ⟩ := exists_away_isUnit p hg q hq hJ'
    have hu : ∀ {X : Matrix (Fin d) ι (Localization.Away g)} {K₀ : Fin d → ι},
        IsUnit (β (X.submatrix id K₀).det) → IsUnit ((X.map β).submatrix id K₀).det :=
      fun {X K₀} hX => by
        rw [Matrix.submatrix_map]
        convert hX using 1
        exact (RingHom.map_det β.toRingHom _).symm
    have eC : (C.map (algebraMap K' (Localization.Away g))).map β =
        C.map (algebraMap K' (Localization.Away h)) := by
      rw [Matrix.map_map]
      congr 1
      funext c
      exact (β.restrictScalars K').commutes c
    refine ⟨h, hh, M.map β, J, J', hu (hJ.map β), ?_, ?_, extendSubmodule_algHom β hS hM.eq_ker⟩
    · rw [← eC, ← Matrix.map_mul]
      exact hu hβ
    · have hv : IsUnit ((M.map β).submatrix id J).det := hu (hJ.map β)
      refine classifies_pointsEquiv χ (Localization.Away h) (M.map β) J hv ?_
      exact ⟨⟨J, hv⟩, extendSubmodule_algHom β hS hM.eq_ker⟩
  obtain ⟨w, hw⟩ := exists_isPointOf_of_local (k := K) (n := Fin d)
    (N := ((pointsEquiv K' ι d A χ).1).comap (C.map (algebraMap K' A)).mulVecLin) fun p => by
    obtain ⟨g, hg, M, J, J', hJ, hJ', -, hker⟩ := hloc p
    obtain ⟨S, hS⟩ := exists_rightInverse hJ'
    refine ⟨g, hg, _, S, hS, ?_⟩
    rw [extendSubmodule_comap_mulVecLin hCD, hker, Matrix.map_map, ← RingHom.coe_comp,
      ← IsScalarTower.algebraMap_eq, ker_mul_mulVecLin]
  convert hw using 1
  refine specHom_ext_away fun p => ?_
  obtain ⟨g, hg, M, J, J', hJ, hJ', e, hker⟩ := hloc p
  refine ⟨g, hg, ?_⟩
  have hwm := hw.map (Localization.Away g)
  rw [extendSubmodule_comap_mulVecLin hCD, hker, Matrix.map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq, ← ker_mul_mulVecLin] at hwm
  refine IsPointOf.unique ⟨d, ⟨chartPoint (k := K) _ J' hJ', point_toBase _ _ _ _⟩,
    pointsEquiv_chartPoint _ _ _ _, ?_⟩ hwm
  rw [← Category.assoc, ← Category.assoc, e]
  refine chartPoint_latticeFactorMap ?_ C ⟨D, hD⟩ d M J J' hJ hJ'
  rw [IsScalarTower.algebraMap_eq K' A (Localization.Away g), RingHom.comp_assoc, hφ,
    ← IsScalarTower.algebraMap_eq]

end LanglandsSatake
