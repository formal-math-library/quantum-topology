/-
Coroots are the cocharacters that come from homomorphisms of `SL₂`.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.FurtherNotions.Coroot.Bracket
import Canon.Lemmas.FurtherNotions.Coroot.RootHom

/-!
# Coroots and homomorphisms from `SL₂`

In characteristic zero `HopfAlgebra.BorelTorus.IsCoroot` describes the coroot of a root by its
value at the root and by its differential.  It is the cocharacter of the diagonal matrices under
the homomorphism from `SL₂` whose restrictions to the unitriangular matrices are root homomorphisms
of the root and of its negative.

## Main results

* `FurtherNotions.Coroot.isCoroot_of_hom`: a homomorphism from `SL₂` gives a coroot.
* `FurtherNotions.Coroot.isCoroot_iff_exists_hom`: in a connected reductive group every coroot arises
  in this way.
-/

noncomputable section

universe u

open HopfAlgebra MatrixGroups Matrix.SpecialLinearGroup

namespace FurtherNotions.Coroot

variable (k : Type u) [Field k]

/-- The powers of the variable of the Laurent polynomials are distinct. -/
theorem zpow_universalUnit_injective :
    Function.Injective fun n : ℤ => ((universalUnit k ^ n : (LaurentPolynomial k)ˣ) :
      LaurentPolynomial k) := by
  have h1 : (Units.coeHom (LaurentPolynomial k)).comp (zpowersHom _ (universalUnit k)) =
      AddMonoidAlgebra.of k ℤ := MonoidHom.ext_mint (by
    rw [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rfl)
  have h2 (n : ℤ) : ((universalUnit k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      AddMonoidAlgebra.single n 1 := DFunLike.congr_fun h1 (Multiplicative.ofAdd n)
  intro m n h
  simp only [h2] at h
  exact Finsupp.single_left_injective one_ne_zero (congrArg AddMonoidAlgebra.coeff h)

/-- The diagonal matrix with the entries `t` and `t⁻¹`. -/
def diagonal {R : Type*} [CommRing R] (t : Rˣ) : SL(2, R) := ⟨!![(t : R), 0; 0, ↑t⁻¹], by simp⟩

/-- The entries of the diagonal matrix. -/
theorem coe_diagonal {R : Type*} [CommRing R] (t : Rˣ) :
    (diagonal t : Matrix (Fin 2) (Fin 2) R) = !![(t : R), 0; 0, ↑t⁻¹] := rfl

variable {k} [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) {α : X} {l : X →+ ℤ}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The tangent vector of a root homomorphism. -/
theorem exists_toForm_eq {φ : H →ₐc[k] AddMonoidAlgebra k X} {u : H →ₐ[k] Polynomial k}
    (hu : IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) α u) :
    ∃ ξ : PointDerivation k H, ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1 :=
  ⟨PointDerivation.mk (Polynomial.lcoeff k 1 ∘ₗ u.toLinearMap) fun a b => by
    simp [Polynomial.mul_coeff_one, hu.coeff_zero], fun _ => rfl⟩

/-- A homomorphism from `SL₂` whose restrictions to the unitriangular matrices are root
homomorphisms of a character and of its negative gives a coroot. -/
theorem isCoroot_of_hom {F : ∀ (R : Type u) [CommRing R] [Algebra k R], SL(2, R) →* Points k H R}
    {u v : H →ₐ[k] Polynomial k} (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u)
    (hv : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (-α) v)
    (hFu : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : SL(2, R)), g 0 0 = 1 → g 1 0 = 0 →
      F R g = rootPoint u (g 0 1))
    (hFv : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : SL(2, R)), g 0 0 = 1 → g 0 1 = 0 →
      F R g = rootPoint v (g 1 0))
    (hFl : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : SL(2, R)) (t : Rˣ), g 0 0 = t →
      g 0 1 = 0 → g 1 0 = 0 → F R g = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint l.toIntLinearMap t)) : P.IsCoroot α l := by
  have hU {R : Type u} [CommRing R] [Algebra k R] (x : R) :
      rootPoint u x = F R (transvection zero_ne_one x) := by
    rw [hFu R _ (by simp [transvection_coe]) (by simp [transvection_coe])]
    simp [transvection_coe]
  have hV {R : Type u} [CommRing R] [Algebra k R] (x : R) :
      rootPoint v x = F R (transvection one_ne_zero x) := by
    rw [hFv R _ (by simp [transvection_coe]) (by simp [transvection_coe])]
    simp [transvection_coe]
  have hD {R : Type u} [CommRing R] [Algebra k R] (t : Rˣ) :
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint l.toIntLinearMap t) = F R (diagonal t) := (hFl R _ t rfl rfl rfl).symm
  have h2 : l α = 2 := by
    let t := universalUnit k
    have h := hu.conj_rootPoint (cocharacterPoint l.toIntLinearMap t) (1 : LaurentPolynomial k)
    have h1 : (diagonal t * transvection zero_ne_one 1 : SL(2, LaurentPolynomial k)) =
        transvection zero_ne_one ((t : LaurentPolynomial k) ^ 2) * diagonal t := by
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [coe_diagonal, transvection_coe, Matrix.mul_apply, pow_two, mul_assoc]
    rw [hD, hU, mul_inv_eq_iff_eq_mul, ← map_mul, h1, map_mul, ← hU, mul_left_inj, mul_one] at h
    obtain ⟨a, ha⟩ := hu.1 Polynomial.X
    have h3 := congrArg (fun p => Points.toAlgHom p a) h
    simp only [rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, ha, Polynomial.aeval_X] at h3
    refine zpow_universalUnit_injective k (h3.symm.trans ?_)
    simp [t]
  obtain ⟨ξ, hξ⟩ := exists_toForm_eq hu
  obtain ⟨η, hη⟩ := exists_toForm_eq hv
  have h3 : ⁅ξ, η⁆ = torusLie P.torus ((Int.castAddHom k).comp l) := by
    refine lie_eq_torusLie (c := l.toIntLinearMap) hu hv hξ hη fun R _ _ x y b hx hy hb => ?_
    rw [hU, hV, hD, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hb' : (↑b⁻¹ : R) = 1 - x * y :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -y * y * hx)
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [coe_diagonal, transvection_coe, Matrix.mul_apply, hb, hb']
    · linear_combination -y * hx
    · linear_combination -x * hy
    · linear_combination -y * y * hx
  have h4 : ξ ∈ P.weightSpace α := P.mem_weightSpace_iff_forall_lie.2 (hu.lie_torusLie hξ)
  refine ⟨⟨fun h => ?_, (Submodule.ne_bot_iff _).2 ⟨ξ, h4, fun h => ?_⟩⟩, h2, ?_⟩
  · simp [h] at h2
  · obtain ⟨a, ha⟩ := hu.1 Polynomial.X
    simpa [h, ha] using hξ a
  · rw [P.cocharacterDerivation_eq_torusLie, torusLieHom_apply, ← h3]
    exact Submodule.subset_span
      ⟨ξ, h4, η, P.mem_weightSpace_iff_forall_lie.2 (hv.lie_torusLie hη), rfl⟩

omit [Algebra.FiniteType k H] in
/-- **The coroots of a connected reductive group** are the cocharacters of the diagonal matrices
under the homomorphisms from `SL₂` whose restrictions to the unitriangular matrices are root
homomorphisms of a character and of its negative. -/
theorem isCoroot_iff_exists_hom [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (α : X)
    (l : X →+ ℤ) : P.IsCoroot α l ↔
      ∃ (F : ∀ (R : Type u) [CommRing R] [Algebra k R], SL(2, R) →* Points k H R)
        (u v : H →ₐ[k] Polynomial k), IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u ∧
          IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (-α) v ∧
            ∀ (R : Type u) [CommRing R] [Algebra k R] (g : SL(2, R)),
              (∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
                pointsMap k H f (F R g) = F S (map (f : R →+* S) g)) ∧
              (g 0 0 = 1 → g 1 0 = 0 → F R g = rootPoint u (g 0 1)) ∧
              (g 0 0 = 1 → g 0 1 = 0 → F R g = rootPoint v (g 1 0)) ∧
              ∀ t : Rˣ, g 0 0 = t → g 0 1 = 0 → g 1 0 = 0 →
                F R g = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
                  (cocharacterPoint l.toIntLinearMap t) := by
  have := hH.1
  refine ⟨fun h => ?_, fun ⟨F, u, v, hu, hv, h⟩ => isCoroot_of_hom P hu hv
    (fun R _ _ g => (h R g).2.1) (fun R _ _ g => (h R g).2.2.1) fun R _ _ g => (h R g).2.2.2⟩
  obtain ⟨ι, _, D, b, F, hT, -, -, -, -, -, -, -, hP, -⟩ := P.exists_cellDatum hH
  obtain ⟨i, rfl⟩ := hP.range_root.ge h.1
  have hl : D.P.coroot' i = l.toIntLinearMap := by
    rw [h.unique P (hP.isCoroot i)]
    rfl
  have h1 {R : Type u} [CommRing R] [Algebra k R] : D.cotor i (1 : Rˣ) = 1 := by
    have h := D.cotor_mul i (1 : Rˣ) 1
    rwa [mul_one, left_eq_mul] at h
  refine ⟨fun R _ _ => MonoidHom.mk' (rootMap D i) (rootMap_mul D i), D.root i, D.root (D.opp i),
    hT ▸ D.isRootHom i, ?_, fun R _ _ g => ⟨fun S _ _ f => pointsMap_rootMap D i f g, ?_, ?_, ?_⟩⟩
  · rw [← hT, ← show D.P.root (D.opp i) = -D.P.root i by simp [CellDatum.opp]]
    exact D.isRootHom (D.opp i)
  · exact fun h0 h2 => (rootMap_of_fst D i (a := 1) h0).trans
      (show _ = D.x i (g 0 1) by simp [cellFst, D.x_zero, h1, h2])
  · exact fun h0 h2 => (rootMap_of_fst D i (a := 1) h0).trans
      (show _ = D.x (D.opp i) (g 1 0) by simp [cellFst, D.x_zero, h1, h2])
  · exact fun t h0 h2 h3 => (rootMap_of_fst D i (a := t) h0).trans
      (by simp [cellFst, D.x_zero, h2, h3, CellDatum.cotor, CellDatum.tor, hT, hl])

end FurtherNotions.Coroot
