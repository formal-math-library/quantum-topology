import Canon.Lemmas.Links2.LocalHomologySequence
import Canon.Lemmas.SingularHomology.DetectionTransport
import Canon.Lemmas.SingularHomology.LocalChart
import Canon.Lemmas.SingularHomology.RelativeEmpty
import Canon.Lemmas.SingularHomology.RelativeUniv

/-!
# Local homology of the line and of a point

The local homology of the line along a half-line is zero, and along a point it is free of rank one
in degree one. So the connecting homomorphism of the half-lines `x ≤ 0` and `x ≥ 0` is an
isomorphism from `H₁(ℝ, ℝ − 0)` to `H₀(ℝ)`.
-/

open CategoryTheory Limits TopCat Set

namespace Published2.RelativeMayerVietoris

/-- The restriction of local homology between equal sets is an isomorphism. -/
theorem isIso_localHomologyRestrict (R : Type) [CommRing R] (M : TopCat.{0}) {K L : Set M} (h : K ⊆ L)
    (h' : L ⊆ K) (n : ℤ) : IsIso (localHomologyRestrict R M h n) := by
  obtain rfl := h.antisymm h'
  have e : localHomologyRestrict R M h n = 𝟙 _ :=
    (congrArg _ (Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl))).trans
      ((relativeSingularHomologyFunctor R n).map_id _)
  rw [e]
  infer_instance

/-- Restricting from `K ∪ K` to `K` and then to `K ∩ K` is not of order two on local homology, in
the case of a space with one point. -/
theorem exists_restrict_add_restrict_ne_zero :
    ∃ x : (relativeSingularHomologyFunctor ℤ 0).obj (pair (of PUnit) (univ ∪ univ)ᶜ),
      (localHomologyRestrict ℤ (of PUnit) (inter_subset_left : univ ∩ univ ⊆ univ) 0).hom
          ((localHomologyRestrict ℤ (of PUnit) (subset_union_left : univ ⊆ univ ∪ univ) 0).hom x) +
        (localHomologyRestrict ℤ (of PUnit) (inter_subset_left : univ ∩ univ ⊆ univ) 0).hom
          ((localHomologyRestrict ℤ (of PUnit) (subset_union_left : univ ⊆ univ ∪ univ) 0).hom x) ≠
      0 := by
  have : IsEmpty ↥((univ ∩ univ)ᶜ : Set (of PUnit.{1})) := ⟨fun x => x.2 (by simp)⟩
  have : Unique (of PUnit.{1}) := inferInstanceAs (Unique PUnit)
  let e := (relativeSingularHomologyZeroIsoOfUnique ℤ (X := of PUnit) (univ ∩ univ)ᶜ).toLinearEquiv
  have h₁ := isIso_localHomologyRestrict ℤ (of PUnit) (inter_subset_left : univ ∩ univ ⊆ univ)
    (by simp) 0
  have h₂ := isIso_localHomologyRestrict ℤ (of PUnit) (subset_union_left : univ ⊆ univ ∪ univ)
    (by simp) 0
  obtain ⟨y, hy⟩ := (asIso (localHomologyRestrict ℤ (of PUnit)
    (inter_subset_left : univ ∩ univ ⊆ univ) 0)).toLinearEquiv.surjective (e.symm (1 : ℤ))
  obtain ⟨x, rfl⟩ := (asIso (localHomologyRestrict ℤ (of PUnit)
    (subset_union_left : univ ⊆ univ ∪ univ) 0)).toLinearEquiv.surjective y
  refine ⟨x, fun h => ?_⟩
  have h' := congrArg e ((congrArg₂ (· + ·) hy hy).symm.trans h)
  rw [map_add, e.apply_symm_apply, map_zero] at h'
  exact absurd h' (by decide)

section Line

variable (R : Type) [CommRing R]

/-- The local homology of the line along a set with convex nonempty complement is zero. -/
theorem subsingleton_of_convex_compl {K : Set ℝ} (hK : Convex ℝ Kᶜ) (hK' : Kᶜ.Nonempty) (n : ℤ) :
    Subsingleton ((relativeSingularHomologyFunctor R n).obj (pair (of ℝ) Kᶜ)) := by
  obtain h | h := lt_or_ge n 0
  · exact ModuleCat.subsingleton_of_isZero
      (isZero_relativeSingularHomologyFunctor_obj_pair_of_neg R _ _ h)
  lift n to ℕ using h
  have : ContractibleSpace ↥Kᶜ := hK.contractibleSpace hK'
  have : ContractibleSpace ↥(univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  exact ModuleCat.subsingleton_of_isZero
    ((AlgebraicTopology.relativeHomology.isZero_of_contractibleSpace R (subset_univ Kᶜ) n).of_iso
      (relativeSingularHomologyPairIso R (of ℝ) Kᶜ n))

/-- The local homology of the line along the half-line `x ≤ 0` is zero. -/
theorem subsingleton_Iic (n : ℤ) :
    Subsingleton ((relativeSingularHomologyFunctor R n).obj (pair (of ℝ) (Iic (0 : ℝ))ᶜ)) :=
  subsingleton_of_convex_compl R (by rw [compl_Iic]; exact convex_Ioi 0) ⟨1, by simp⟩ n

/-- The local homology of the line along the half-line `x ≥ 0` is zero. -/
theorem subsingleton_Ici (n : ℤ) :
    Subsingleton ((relativeSingularHomologyFunctor R n).obj (pair (of ℝ) (Ici (0 : ℝ))ᶜ)) :=
  subsingleton_of_convex_compl R (by rw [compl_Ici]; exact convex_Iio 0) ⟨-1, by simp⟩ n

/-- The local homology of the line along the half-line `x < 0` is zero. -/
theorem subsingleton_Iio (n : ℤ) :
    Subsingleton ((relativeSingularHomologyFunctor R n).obj (pair (of ℝ) (Iio (0 : ℝ))ᶜ)) :=
  subsingleton_of_convex_compl R (by rw [compl_Iio]; exact convex_Ici 0) ⟨1, by simp⟩ n

/-- The local homology of the line along the empty intersection of complementary half-lines is
zero. -/
theorem subsingleton_Iio_inter_Ici (n : ℤ) : Subsingleton ((relativeSingularHomologyFunctor R n).obj
    (pair (of ℝ) (Iio (0 : ℝ) ∩ Ici (0 : ℝ))ᶜ)) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_relativeSingularHomologyFunctor_obj_pair_of_forall_mem R (X := of ℝ)
      (Iio (0 : ℝ) ∩ Ici (0 : ℝ))ᶜ
      (fun (_ : ℝ) hp => absurd (mem_Iio.1 hp.1) (not_lt.2 (mem_Ici.1 hp.2))) n)

/-- `H₁(ℝ, ℝ − 0)` is free of rank one. -/
theorem nonempty_linearEquiv_of_eq_singleton {S : Set ℝ} (hS : S = {0}) : Nonempty (R ≃ₗ[R]
    (relativeSingularHomologyFunctor R 1).obj (pair (of ℝ) Sᶜ)) := by
  obtain ⟨e⟩ := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl ℝ) (x := 0) (mem_univ _) (A := Sᶜ) (by rw [hS])
  rw [Module.finrank_self] at e
  exact ⟨e.symm.toLinearEquiv⟩

/-- The connecting homomorphism `H₁(ℝ, ℝ − 0) → H₀(ℝ)` of the half-lines `x ≤ 0` and `x ≥ 0` is
bijective. -/
theorem bijective_δ_halfLines
    [QuasiIso (mayerVietorisComparison R (of ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)))] :
    have δ := inv (HomologicalComplex.homologyMap (mayerVietorisComparison R (of ℝ) (Iic (0 : ℝ))
      (Ici (0 : ℝ))) (0 + 1)) ≫ (mayerVietorisShortComplex_shortExact R (of ℝ) (Iic (0 : ℝ))
        (Ici (0 : ℝ))).δ (0 + 1) 0 rfl
    Function.Bijective δ.hom := by
  intro δ
  have h₁ := subsingleton_Iic R
  have h₂ := subsingleton_Ici R
  obtain ⟨-, e₂, e₃⟩ := exact_localHomology R (of ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) 0
  refine ⟨(injective_iff_map_eq_zero δ.hom).2 fun x hx => ?_,
    fun y => (e₃ y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨z, rfl⟩ := (e₂ x).1 hx
  exact (congrArg _ (Subsingleton.elim z 0)).trans (map_zero _)

/-- `H₀(ℝ)` is free of rank one. -/
theorem nonempty_linearEquiv_of_eq_univ {S : Set ℝ} (hS : S = univ) : Nonempty (R ≃ₗ[R]
    (relativeSingularHomologyFunctor R 0).obj (pair (of ℝ) Sᶜ)) := by
  obtain rfl : S = Iic (0 : ℝ) ∪ Ici (0 : ℝ) := by rw [hS, Iic_union_Ici]
  obtain ⟨e⟩ := nonempty_linearEquiv_of_eq_singleton R (S := Iic (0 : ℝ) ∩ Ici (0 : ℝ))
    (by rw [Iic_inter_Ici, Icc_self])
  have := quasiIso_mayerVietorisComparison R (of ℝ) (K₁ := Iic (0 : ℝ)) (K₂ := Ici (0 : ℝ))
    isClosed_Iic isClosed_Ici
  exact ⟨e.trans (LinearEquiv.ofBijective _ (bijective_δ_halfLines R))⟩

/-- A class of `H₁(ℝ, ℝ − 0; ℤ)` whose image under the connecting homomorphism of the two half-lines
is not of order two. -/
theorem exists_δ_add_δ_ne_zero
    [QuasiIso (mayerVietorisComparison ℤ (of ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)))] :
    have δ := inv (HomologicalComplex.homologyMap (mayerVietorisComparison ℤ (of ℝ) (Iic (0 : ℝ))
      (Ici (0 : ℝ))) (0 + 1)) ≫ (mayerVietorisShortComplex_shortExact ℤ (of ℝ) (Iic (0 : ℝ))
        (Ici (0 : ℝ))).δ (0 + 1) 0 rfl
    ∃ x, δ.hom x + δ.hom x ≠ 0 := by
  intro δ
  obtain ⟨e⟩ := nonempty_linearEquiv_of_eq_univ ℤ (S := Iic (0 : ℝ) ∪ Ici (0 : ℝ)) Iic_union_Ici
  obtain ⟨x, hx⟩ := (bijective_δ_halfLines ℤ).2 (e 1)
  refine ⟨x, fun h => ?_⟩
  have h' := (congrArg₂ (· + ·) hx hx).symm.trans h
  exact absurd (e.injective ((map_add e 1 1).trans (h'.trans (map_zero e).symm))) (by decide)

end Line

end Published2.RelativeMayerVietoris
