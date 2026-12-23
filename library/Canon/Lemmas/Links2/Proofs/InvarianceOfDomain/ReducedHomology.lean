/-
The homology of a point and of a sphere, in terms of reduced homology.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Models.PuncturedEuclideanTools

/-!
# The homology of a point and of a sphere, in terms of reduced homology

A nonempty space has the homology of a point when its reduced homology vanishes, and the homology of
the sphere `S^d` when its reduced homology is that of `S^d`: the coefficients in degree `d` and zero
in the other degrees.

## Main results

* `Published2.Links.InvarianceOfDomain.hasHomologyOfPoint_iff_reduced`
* `Published2.Links.InvarianceOfDomain.hasHomologyOfSphere_iff_reduced`
-/

open CategoryTheory AlgebraicTopology MayerVietorisExact PuncturedEuclidean

noncomputable section

namespace Published2.Links.InvarianceOfDomain

universe u

/-- The reduced homology in degree zero is the kernel of the augmentation `H_0(X; R) → R`. -/
def reducedZeroEquivKer (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X] :
    TopCat.reducedSingularHomology R (TopCat.of X) 0 ≃ₗ[R]
      LinearMap.ker (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R R)).hom :=
  (TopCat.reducedSingularHomologyZeroIso R (TopCat.of X) ≪≫
    ModuleCat.kernelIsoKer _).toLinearEquiv.trans
  (kerEquivOfSquare (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R R)).hom
    (Limits.Sigma.desc fun _ : (TopCat.toSSet.obj (TopCat.of X)).π₀ => 𝟙 (ModuleCat.of R R)).hom
    ((TopCat.toSSet.obj (TopCat.of X)).homology₀Iso (ModuleCat.of R R)).toLinearEquiv
    LinearMap.id Function.injective_id rfl).symm

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- For a nonempty space, `H_0(X; R)` is the sum of the reduced homology in degree zero and the
coefficients. -/
theorem nonempty_homology_zero_equiv_prod [Nonempty X] : Nonempty (H R 0 X ≃ₗ[R]
    TopCat.reducedSingularHomology R (TopCat.of X) 0 × R) := by
  obtain ⟨s, hs⟩ := SingularHomology.exists_section_singularHomology₀ε (ModuleCat.of R R) X
  let ε := (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R R)).hom
  have e := (Function.Exact.splitSurjectiveEquiv (f := (LinearMap.ker ε).subtype) (g := ε)
    (LinearMap.exact_subtype_ker_map ε) Subtype.val_injective
    ⟨s.hom, congrArg ModuleCat.Hom.hom hs⟩).1
  exact ⟨e.trans ((reducedZeroEquivKer R X).symm.prodCongr (LinearEquiv.refl R R))⟩

variable {X} in
/-- Spaces with equally many path components have isomorphic reduced homology in degree zero. -/
theorem nonempty_reducedZero_equiv {Y : Type} [TopologicalSpace Y]
    (σ : ZerothHomotopy X ≃ ZerothHomotopy Y) :
    Nonempty (TopCat.reducedSingularHomology R (TopCat.of X) 0 ≃ₗ[R]
      TopCat.reducedSingularHomology R (TopCat.of Y) 0) := by
  let A := ModuleCat.of R R
  let e := (TopCat.of X).singularHomology₀Iso A ≪≫ (Limits.sigmaConst.obj A).mapIso σ.toIso ≪≫
    ((TopCat.of Y).singularHomology₀Iso A).symm
  have he : e.hom ≫ (TopCat.of Y).singularHomology₀ε A = (TopCat.of X).singularHomology₀ε A := by
    rw [← TopCat.singularHomology₀Iso_sigma_desc_id, ← TopCat.singularHomology₀Iso_sigma_desc_id]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    simp
  exact ⟨(reducedZeroEquivKer R X).trans ((kerEquivOfSquare _ _ e.toLinearEquiv LinearMap.id
    Function.injective_id (congrArg ModuleCat.Hom.hom he)).trans (reducedZeroEquivKer R Y).symm)⟩

/-- The homology of the official predicates, whose coefficients are lifted to the universe of the
space, is the homology with coefficients in `R`. -/
def homologyEquiv (n : ℕ) : singularHomology R n X ≃ₗ[R] H R n X :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of R (ULift.{0} R))
    (B := ModuleCat.of R R) ULift.moduleEquiv n X

/-- Two nonempty spaces have isomorphic homology in degree `n` exactly when they have isomorphic
reduced homology in degree `n`. -/
theorem nonempty_homology_equiv_iff [Nontrivial R] [Nonempty X] {Y : Type} [TopologicalSpace Y]
    [Nonempty Y] (n : ℕ) :
    Nonempty (singularHomology R n X ≃ₗ[R] singularHomology R n Y) ↔
      Nonempty (TopCat.reducedSingularHomology R (TopCat.of X) n ≃ₗ[R]
        TopCat.reducedSingularHomology R (TopCat.of Y) n) := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨e⟩
      obtain ⟨σ⟩ := nonempty_zerothHomotopy_equiv_of_singularHomologyZero
        (A := ModuleCat.of R (ULift.{0} R)) (B := ModuleCat.of R (ULift.{0} R))
        ULift.moduleEquiv ULift.moduleEquiv e
      exact nonempty_reducedZero_equiv R σ
    · rintro ⟨e⟩
      obtain ⟨a⟩ := nonempty_homology_zero_equiv_prod R X
      obtain ⟨b⟩ := nonempty_homology_zero_equiv_prod R Y
      exact ⟨(homologyEquiv R X 0).trans (a.trans ((e.prodCongr (LinearEquiv.refl R R)).trans
        (b.symm.trans (homologyEquiv R Y 0).symm)))⟩
  | succ n =>
    let a := (homologyEquiv R X (n + 1)).trans
      (TopCat.reducedSingularHomologySuccLinearEquiv R X n).symm
    let b := (homologyEquiv R Y (n + 1)).trans
      (TopCat.reducedSingularHomologySuccLinearEquiv R Y n).symm
    exact ⟨fun ⟨e⟩ => ⟨a.symm.trans (e.trans b)⟩, fun ⟨e⟩ => ⟨a.trans (e.trans b.symm)⟩⟩

/-- A nonempty space has the homology of a point exactly when its reduced homology vanishes. -/
theorem hasHomologyOfPoint_iff_reduced [Nontrivial R] [Nonempty X] : HasHomologyOfPoint R X ↔
    ∀ n, Subsingleton (TopCat.reducedSingularHomology R (TopCat.of X) n) := by
  refine forall_congr' fun n => (nonempty_homology_equiv_iff R X n).trans ?_
  have := TopCat.subsingleton_reducedSingularHomology_of_unique R Unit n
  exact ⟨fun ⟨e⟩ => e.toEquiv.subsingleton, fun _ => ⟨LinearEquiv.ofSubsingleton _ _⟩⟩

/-- A nonempty space has the homology of the sphere `S^d` exactly when its reduced homology is the
module of coefficients in degree `d` and zero in the other degrees. -/
theorem hasHomologyOfSphere_iff_reduced [Nontrivial R] [Nonempty X] (d : ℕ) :
    HasHomologyOfSphere R d X ↔ ∀ n,
      (n = d → Nonempty (TopCat.reducedSingularHomology R (TopCat.of X) n ≃ₗ[R] R)) ∧
        (n ≠ d → Subsingleton (TopCat.reducedSingularHomology R (TopCat.of X) n)) := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine forall_congr' fun n => (nonempty_homology_equiv_iff R X n).trans ?_
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl
      exact (TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv R n).map e.trans
    · have := TopCat.subsingleton_reducedSingularHomology_sphere R h
      exact e.toEquiv.subsingleton
  · rintro ⟨h₁, h₂⟩
    rcases eq_or_ne n d with rfl | h
    · obtain ⟨a⟩ := h₁ rfl
      obtain ⟨b⟩ := TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv R n
      exact ⟨a.trans b.symm⟩
    · have := TopCat.subsingleton_reducedSingularHomology_sphere R h
      have := h₂ h
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Published2.Links.InvarianceOfDomain

end
