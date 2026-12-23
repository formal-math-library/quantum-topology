import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitShiftHomology
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension

/-!
# Split sequences of modules over a map of algebras, and their pullback squares

Along a map of algebras `φ : R → R'`, a split sequence consists of an `R`-module `M`, two
`R'`-modules `M₁` and `M₀`, a semilinear map `M → M₁` and a linear map `M₁ → M₀` that split as a
short exact sequence of `R`-modules.  It gives the square of dg algebras that presents
`R ⊕ M[n]` as the pullback of `R' ⊕ M₁[n] → R' ⊕ M₀[n] ← R`.

## Main definitions

* `LanglandsSpectral.SplitSemilinearSequence`: the sequences.
* `LanglandsSpectral.SplitSemilinearSequence.cone`: the square.

## Main results

* `LanglandsSpectral.SplitSemilinearSequence.existsUnique_cone`: it is a pullback of sets, with
  `LanglandsSpectral.SplitSemilinearSequence.surjective_leftLeg` its surjective leg.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat

noncomputable section

open DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A sequence `M → M₁ → M₀` over a map of algebras `φ : R → R'`, of a semilinear and a linear
map, split short exact over `R`. -/
structure SplitSemilinearSequence {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') (M M₁ M₀ : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup M₁] [Module R' M₁] [AddCommGroup M₀] [Module R' M₀] where
  /-- The first map. -/
  incl : M →+ M₁
  incl_smul : ∀ (r : R) (m : M), incl (r • m) = φ r • incl m
  /-- The second map. -/
  proj : M₁ →+ M₀
  proj_smul : ∀ (r : R') (m : M₁), proj (r • m) = r • proj m
  /-- A retraction of the first map over `R`. -/
  retraction : M₁ →+ M
  retraction_smul : ∀ (r : R) (m : M₁), retraction (φ r • m) = r • retraction m
  /-- A section of the second map over `R`. -/
  lift : M₀ →+ M₁
  lift_smul : ∀ (r : R) (m : M₀), lift (φ r • m) = φ r • lift m
  retraction_incl : ∀ m, retraction (incl m) = m
  proj_lift : ∀ m, proj (lift m) = m
  incl_retraction_add_lift_proj : ∀ m, incl (retraction m) + lift (proj m) = m

namespace SplitSemilinearSequence

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {φ : R →ₐ[k] R'}
  {M M₁ M₀ : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R' M₁]
  [AddCommGroup M₀] [Module R' M₀] (Q : SplitSemilinearSequence φ M M₁ M₀)

/-- The maps compose to zero. -/
theorem proj_incl (m : M) : Q.proj (Q.incl m) = 0 := by
  have h := Q.incl_retraction_add_lift_proj (Q.incl m)
  rw [Q.retraction_incl, add_eq_left] at h
  rw [← Q.proj_lift (Q.proj (Q.incl m)), h, map_zero]

variable [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M]
  [Module k M₁] [Module R'ᵐᵒᵖ M₁] [IsCentralScalar R' M₁] [IsScalarTower k R' M₁]
  [Module k M₀] [Module R'ᵐᵒᵖ M₀] [IsCentralScalar R' M₀] [IsScalarTower k R' M₀] (n : ℤ)

/-- The left leg `R' ⊕ M₁[n] → R' ⊕ M₀[n]`. -/
abbrev leftLeg : squareZeroShift k R' M₁ n ⟶ squareZeroShift k R' M₀ n :=
  shiftNat (AlgHom.id k R') Q.proj Q.proj_smul n

variable (φ M₀) in
/-- The right leg `R → R' ⊕ M₀[n]`. -/
def rightLeg : CommDGAlgCat.ofAlgebra k R ⟶ squareZeroShift k R' M₀ n :=
  CommDGAlgCat.ofZeroCyclesHom
    { (shiftBaseCycle k R' M₀ n).comp φ.toRingHom with
      commutes' := fun c => Subtype.ext (congrArg inl (φ.commutes c)) }

/-- The values of the right leg. -/
theorem rightLeg_apply (r : R) :
    (rightLeg φ M₀ n).hom.toAlgHom r = (inl (φ r) : TrivSqZeroExt R' M₀) :=
  rfl

variable (R M) in
/-- The map `R ⊕ M[n] → R`. -/
def apexFst : squareZeroShift k R M n ⟶ CommDGAlgCat.ofAlgebra k R :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom k R M
      map_mem := fun {i x} hx => by
        by_cases hi : i = 0
        · subst hi
          exact mem_degreeZeroDeg_zero _
        · show TrivSqZeroExt.fst x ∈ degreeZeroDeg k R i
          rw [hx.1 hi]
          exact zero_mem _
      map_d := fun x => TrivSqZeroExt.fst_zero (R := R) (M := M) }

/-- The square commutes. -/
theorem shiftNat_leftLeg : shiftNat φ Q.incl Q.incl_smul n ≫ Q.leftLeg n =
    apexFst R M n ≫ rightLeg φ M₀ n := by
  refine hom_ext_apply fun x => ?_
  show extensionMap (AlgHom.id k R') Q.proj Q.proj_smul (extensionMap φ Q.incl Q.incl_smul x) =
    (inl (φ (TrivSqZeroExt.fst (x : TrivSqZeroExt R M))) : TrivSqZeroExt R' M₀)
  exact TrivSqZeroExt.ext
    ((fst_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul _).trans
      ((fst_extensionMap φ Q.incl Q.incl_smul x).trans (fst_inl M₀ _).symm))
    ((snd_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul _).trans
      ((congrArg Q.proj (snd_extensionMap φ Q.incl Q.incl_smul x)).trans
        ((Q.proj_incl _).trans (snd_inl M₀ _).symm)))

/-- **The square of a split sequence.** -/
abbrev cone : PullbackCone (Q.leftLeg n) (rightLeg φ M₀ n) :=
  PullbackCone.mk (shiftNat φ Q.incl Q.incl_smul n) (apexFst R M n) (Q.shiftNat_leftLeg n)

/-- **The square is a pullback of sets.** -/
theorem existsUnique_cone (x : (squareZeroShift k R' M₁ n).obj.carrier)
    (r : (CommDGAlgCat.ofAlgebra k R).obj.carrier)
    (h : (Q.leftLeg n).hom.toAlgHom x = (rightLeg φ M₀ n).hom.toAlgHom r) :
    ∃! z : (squareZeroShift k R M n).obj.carrier,
      (shiftNat φ Q.incl Q.incl_smul n).hom.toAlgHom z = x ∧
        (apexFst R M n).hom.toAlgHom z = r := by
  let x' : TrivSqZeroExt R' M₁ := x
  let r' : R := r
  replace h : extensionMap (AlgHom.id k R') Q.proj Q.proj_smul x' = inl (φ r') := h
  have h₁ : x'.fst = φ r' :=
    ((fst_extensionMap _ _ _ x').symm.trans (congrArg TrivSqZeroExt.fst h)).trans (fst_inl _ _)
  have h₂ : Q.proj x'.snd = 0 :=
    ((snd_extensionMap _ _ _ x').symm.trans (congrArg TrivSqZeroExt.snd h)).trans (snd_inl _ _)
  have h₃ : Q.incl (Q.retraction x'.snd) = x'.snd := by
    have := Q.incl_retraction_add_lift_proj x'.snd
    rwa [h₂, map_zero, add_zero] at this
  refine ⟨(inl r' + inr (Q.retraction x'.snd) : TrivSqZeroExt R M), ⟨?_, ?_⟩, ?_⟩
  · show extensionMap φ Q.incl Q.incl_smul _ = x'
    exact TrivSqZeroExt.ext (by simp [h₁]) (by simp [h₃])
  · show TrivSqZeroExt.fst (inl r' + inr (Q.retraction x'.snd) : TrivSqZeroExt R M) = r'
    simp
  · rintro z ⟨hz₁, hz₂⟩
    let z' : TrivSqZeroExt R M := z
    replace hz₁ : extensionMap φ Q.incl Q.incl_smul z' = x' := hz₁
    replace hz₂ : z'.fst = r' := hz₂
    refine TrivSqZeroExt.ext (by simpa using hz₂) ?_
    have hz : Q.incl z'.snd = x'.snd :=
      (snd_extensionMap _ _ _ z').symm.trans (congrArg TrivSqZeroExt.snd hz₁)
    simpa [← hz] using (Q.retraction_incl z'.snd).symm

omit [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] in
/-- The left leg is surjective. -/
theorem surjective_leftLeg : Function.Surjective (Q.leftLeg n).hom.toAlgHom := fun y => by
  let y' : TrivSqZeroExt R' M₀ := y
  refine ⟨(inl y'.fst + inr (Q.lift y'.snd) : TrivSqZeroExt R' M₁), ?_⟩
  show extensionMap (AlgHom.id k R') Q.proj Q.proj_smul _ = y'
  exact TrivSqZeroExt.ext ((fst_extensionMap _ _ _ _).trans (by simp))
    ((snd_extensionMap _ _ _ _).trans (by simp [Q.proj_lift]))

end SplitSemilinearSequence

end LanglandsSpectral

end
