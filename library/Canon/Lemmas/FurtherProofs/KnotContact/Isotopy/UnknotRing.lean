/-
Maps of the rings of unknots to commutative rings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CommutingClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Top.CoefficientUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Top.UnknotAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests

/-!
# The ring of an unknot

Where the polynomial of the unknot vanishes, its Legendrian algebra has an augmentation.  So the
ring of enhanced data for an unknot has a map to each commutative ring with any unit as the value of
the meridian.

## Main results

* `KnotContact.exists_isAugmentation_unknot`: augmentations of unknots.
* `KnotContact.LinkChoices.exists_ringHom_unknot`: maps of their rings.
-/

noncomputable section

namespace KnotContact

open NgDGA Windows

section Unknot

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (lam μ U V : Rˣ)

/-- The differential of the empty word on one strand. -/
private theorem differentialGen_unknot :
    let D := differentialGen 1 lam μ U V []
    D (.c 0 0) = algebraMap R _ ((U - μ : R) - lam * (1 - V * μ)) ∧
      D (.d 0 0) = algebraMap R _ ((1 - V * μ : R) - (U - μ) * (lam⁻¹ : Rˣ)) ∧
      D (.e 0 0) = -FreeAlgebra.ι R (.c 0 0) - (lam : R) • FreeAlgebra.ι R (.d 0 0) ∧
      D (.f 0 0) = -FreeAlgebra.ι R (.d 0 0) - ((lam⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (.c 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk]
  · simp [differentialGen, triangleMatrix, rightMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk]
  · simp only [differentialGen]
    erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk, Algebra.smul_def]
  · simp only [differentialGen]
    erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [triangleMatrix, rightMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk, Algebra.smul_def,
      Algebra.commutes]

private theorem forall_generator {P : Generator (Fin 1) → Prop} (hc : P (.c 0 0)) (hd : P (.d 0 0))
    (he : P (.e 0 0)) (hf : P (.f 0 0)) (g : Generator (Fin 1)) : P g := by
  rcases g with p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · exact absurd (Subsingleton.elim _ _) p.2
  · exact absurd (Subsingleton.elim _ _) p.2
  all_goals
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    assumption

theorem isSemifree_unknot :
    IsSemifree Generator.degree (differentialGen 1 lam μ U V []) := by
  obtain ⟨h1, h2, h3, h4⟩ := differentialGen_unknot lam μ U V
  have h0 : (lam : R) * (lam⁻¹ : Rˣ) = 1 := lam.mul_inv
  have hc : FreeAlgebra.ι R (.c 0 0) ∈ homog R (Generator.degree (ι := Fin 1)) 1 :=
    ι_mem_homog (R := R) Generator.degree (.c 0 0)
  have hd : FreeAlgebra.ι R (.d 0 0) ∈ homog R (Generator.degree (ι := Fin 1)) 1 :=
    ι_mem_homog (R := R) Generator.degree (.d 0 0)
  refine ⟨forall_generator ?_ ?_ ?_ ?_, forall_generator ?_ ?_ ?_ ?_, forall_generator ?_ ?_ ?_ ?_⟩
  · rw [h1]
    exact algebraMap_mem_homog _
  · rw [h2]
    exact algebraMap_mem_homog _
  · rw [h3]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hc) (Submodule.smul_mem _ _ hd)
  · rw [h4]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hd) (Submodule.smul_mem _ _ hc)
  · simp [Generator.degree]
  · simp [Generator.degree]
  · simp [Generator.degree]
  · simp [Generator.degree]
  · rw [h1, signedDer_algebraMap]
  · rw [h2, signedDer_algebraMap]
  · rw [h3, map_sub, map_neg, map_smul, signedDer_ι, signedDer_ι, h1, h2, Algebra.smul_def,
      ← map_neg, ← map_mul, ← map_sub,
      ← map_zero (algebraMap R (FreeAlgebra R (Generator (Fin 1))))]
    congr 1
    linear_combination (U - μ : R) * h0
  · rw [h4, map_sub, map_neg, map_smul, signedDer_ι, signedDer_ι, h1, h2, Algebra.smul_def,
      ← map_neg, ← map_mul, ← map_sub,
      ← map_zero (algebraMap R (FreeAlgebra R (Generator (Fin 1))))]
    congr 1
    linear_combination (1 - V * μ : R) * h0

/-- Where the polynomial of the unknot vanishes there is an augmentation. -/
theorem isAugmentation_unknot
    (h : algebraMap R S ((U : R) - lam - μ + lam * μ * V) = 0) :
    IsAugmentation Generator.degree (differentialGen 1 lam μ U V [])
      (FreeAlgebra.lift R fun _ => (0 : S)) := by
  obtain ⟨h1, h2, h3, h4⟩ := differentialGen_unknot lam μ U V
  have h0 : (lam : R) * (lam⁻¹ : Rˣ) = 1 := lam.mul_inv
  refine ⟨fun _ _ => FreeAlgebra.lift_ι_apply .., forall_generator ?_ ?_ ?_ ?_⟩
  · rw [h1, AlgHom.commutes, ← h]
    congr 1
    ring
  · rw [h2, AlgHom.commutes, show (1 - V * μ : R) - (U - μ) * (lam⁻¹ : Rˣ) =
      -(lam⁻¹ : Rˣ) * ((U : R) - lam - μ + lam * μ * V) by linear_combination -(1 - V * μ : R) * h0,
      map_mul, h, mul_zero]
  · rw [h3]; simp
  · rw [h4]; simp

end Unknot

/-- **Augmentations of an unknot.** -/
theorem exists_isAugmentation_unknot {S : Type} [CommRing S] [Algebra Coefficient S]
    (h0 : (1 + algebraMap Coefficient S (coefficientUnit 0)) *
      (1 + algebraMap Coefficient S (coefficientUnit 1)) = 0)
    (h2 : algebraMap Coefficient S (coefficientUnit 2) = 1) {K : SpaceKnot}
    {J : Phase → Phase →L[ℝ] Phase} {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : IsFramedDifferential K J d) (hK : K.IsotopicB Knot.unknot) :
    ∃ g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] S,
      IsAugmentation ReebChord.degree d g := by
  refine (isAugmentation_unknot (S := S) _ _ _ _ ?_).exists (isSemifree_unknot _ _ _ _)
    hd.isSemifree (isStableTameIsomorphic_symm (isStableTameIsomorphic_unknot hK hd))
  refine Eq.trans ?_ h0
  simp only [map_add, map_sub, map_mul, Units.val_neg, map_neg, h2, Units.val_one, map_one]
  ring

/-- **Maps of the ring of an unknot** to a commutative ring, where one of the two classes of the
torus goes to `-1` and the other one to any unit. -/
theorem LinkChoices.exists_ringHom_unknot {S : Type} [CommRing S] {u v : Sˣ}
    (huv : (1 + u : S) * (1 + v) = 0) {K : SpaceKnot} (hK : K.IsotopicB Knot.unknot)
    {D : LinkChoices K} (hD : D.HasFiniteCounts) :
    ∃ φ : ChordAlgebra (PureChord K D.point 0) →+* S, (∀ c, φ (dA hD c) = 0) ∧
      ∀ γ, φ (wordElement (Monoid.Coprod.inl γ)) = (u ^ γ.toAdd.1 * v ^ γ.toAdd.2 : Sˣ) := by
  obtain ⟨f, hf⟩ := exists_ringHom_coefficientUnit ![u, v, 1]
  let := f.toAlgebra
  obtain ⟨d, hd, h⟩ := exists_forall_map_dA_eq hD
  have h0 : (1 + f (coefficientUnit 0)) * (1 + f (coefficientUnit 1)) = 0 := by
    rw [hf 0, hf 1]
    exact huv
  obtain ⟨g, hg⟩ := exists_isAugmentation_unknot (S := S) h0 (hf 2) hd hK
  refine ⟨_, fun c => (h (hf 2) g c).trans (hg.map_d _), fun γ => (commutingMap_inl _ _ _).trans ?_⟩
  have h1 (i : Fin 3) : Units.map f.toMonoidHom (weightUnit i) = ![u, v, 1] i := Units.ext (hf i)
  have h2 := congrArg Units.val (map_mul (Units.map f.toMonoidHom) (weightUnit 0 ^ γ.toAdd.1)
    (weightUnit 1 ^ γ.toAdd.2))
  rw [map_zpow, map_zpow, h1, h1] at h2
  exact h2

end KnotContact

end
