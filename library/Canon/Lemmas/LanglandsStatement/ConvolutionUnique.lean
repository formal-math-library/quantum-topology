/-
Convolution on the Satake category of a connected reductive group is one monoidal structure.
-/
import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.Lemmas.CategoryTheory.Monoidal.LevelTensorator.Isomorphism
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.Identity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SatakeSemisimple
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.ConvolutionCohomology

/-!
# Convolution on the Satake category is unique

Let `c` and `c'` be convolution structures on the Satake category of a connected reductive group.
The identity is a monoidal functor from `c` to `c'`, whose tensorators take the universal classes
`μ^* L (A ⋆ B) → L A ⊠ L B` of one to those of the other, and it is so in one way only, up to
isomorphism of monoidal functors.

The classes of a convolution structure at different levels are related by no law: for automorphisms
`θ a b` of the identity functor, one for every two levels, they can be changed by `θ b c` on `A`,
`θ a b` on `B` and `θ a c` on `A ⋆ B`.  So the classes are compared up to such automorphisms.

## Main definitions

* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.RespectsConvolution`

## Main results

* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_unique_monoidal_identity`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory LanglandsSatake

namespace LanglandsStatement.MatrixRealisation.ConvolutionStructure

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- The Satake category with a given convolution. -/
def Convolved (_ : ρ.ConvolutionStructure P) := ρ.SatakeCategory P

variable (c c' : ρ.ConvolutionStructure P)

instance : Category (Convolved c) := inferInstanceAs (Category (ρ.SatakeCategory P))

instance : Preadditive (Convolved c) := inferInstanceAs (Preadditive (ρ.SatakeCategory P))

instance : Linear k (Convolved c) := inferInstanceAs (Linear k (ρ.SatakeCategory P))

instance : MonoidalCategory (Convolved c) := c.toMonoidalCategory

/-- The identity as a functor between the two monoidal categories. -/
def identity : Convolved c ⥤ Convolved c' := 𝟭 (ρ.SatakeCategory P)

instance : (identity c c').Additive := inferInstanceAs (𝟭 (ρ.SatakeCategory P)).Additive

open Functor.OplaxMonoidal in
/-- The map of products given by a monoidal structure on the identity functor, changed at three
levels by automorphisms `θ a b` of the functor. -/
def comparison [(identity c c').Monoidal] (θ : ℕ → ℕ → (identity c c' ≅ identity c c'))
    (A B : Convolved c) (l m n : ℕ) :
    (identity c c').obj (A ⊗ B) ⟶ (identity c c').obj A ⊗ (identity c c').obj B :=
  (θ l n).hom.app (A ⊗ B) ≫ δ (identity c c') A B ≫ ((θ m n).inv.app A ⊗ₘ (θ l m).inv.app B)

/-- A monoidal structure on the identity functor from one convolution to another **respects
convolution** when its tensorators take the universal classes `μ^* L (A ⋆ B) → L A ⊠ L B` of one to
those of the other, for levels far apart and up to automorphisms `θ a b` of the functor. -/
def RespectsConvolution (_ : (identity c c').Monoidal) : Prop :=
  ∃ θ : ℕ → ℕ → (identity c c' ≅ identity c c'), ∀ A B : Convolved c, ∃ n₀, ∀ l m n,
    n₀ ≤ l → l + n₀ ≤ m → m + n₀ ≤ n → ∀ hT hT',
      SatakeTheory.classAlong (Y := c.tensorObj A B) (T := c'.tensorObj A B) hT hT'
        (comparison c c' θ A B l m n) (c'.pairing A B l m n) = c.pairing A B l m n

/-- The endomorphisms of the unit of a convolution are the scalars. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (Convolved c)))) :=
  SatakePackage.LanglandsSatake.bijective_algebraMap_end_of_isDeltaAtBasePoint c.unit

section Reductive

variable {c c'} [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

variable (c) in
/-- Convolution is linear. -/
theorem exists_monoidalLinear_convolved :
    ∃ _ : MonoidalPreadditive (Convolved c), MonoidalLinear k (Convolved c) :=
  letI := c.toMonoidalCategory
  SatakePackage.LanglandsSatake.monoidalLinear_of_isConvolutionPairing hG c.isConvolutionPairing

variable (ρ P) in
/-- The Satake category of a connected reductive group is semisimple. -/
theorem isSemisimpleCategory_of_isReductive : IsSemisimpleCategory (ρ.SatakeCategory P) :=
  SatakePackage.LanglandsSatake.isSemisimpleCategory_of_forall_monoidal hG P ρ fun d γ hγ => by
    obtain ⟨M, -, -, μ, -, hwt, hcup, hswap, -⟩ :=
      SatakePackage.SatakeTheory.exists_convolution_monoidal_cohomology hG P ρ γ hγ
    exact ⟨M, μ, hwt, hcup, hswap⟩

variable (c c') in
/-- The identity is a monoidal functor between two convolutions that respects convolution. -/
theorem exists_respectsConvolution : ∃ F, RespectsConvolution c c' F := by
  have := isSemisimpleCategory_of_isReductive ρ P hG
  have := fun A => SatakePackage.LanglandsSatake.finite_hom_satakeCategory (ρ := ρ) (P := P) hG A A
  obtain ⟨_, S, oS, bS, dS⟩ :=
    IsPresemisimple.exists_homOrthogonal_family k (C := ρ.SatakeCategory P)
  obtain ⟨_, _⟩ := exists_monoidalLinear_convolved c' hG
  obtain ⟨i, hi, hn, ha⟩ := SatakePackage.LanglandsSatake.exists_comparison_classAlong_eq hG
    c.isConvolutionPairing c'.isConvolutionPairing
  let T : LevelTensorator (identity c c') := ⟨i, hn, ha⟩
  let u : (identity c c').obj (𝟙_ (Convolved c)) ≅ 𝟙_ (Convolved c') :=
    (c'.rightUnitor _).symm ≪≫ (i c.tensorUnit c'.tensorUnit 0 0 0).symm ≪≫ c.leftUnitor _
  let S' : _ → Convolved c := S
  have dS' : ∀ A : Convolved c, Nonempty (Semisimple.Decomposition S' A) := dS
  have oS' : HomOrthogonal S' := oS
  have bS' : ∀ i, Function.Bijective (algebraMap k (End ((identity c c').obj (S' i)))) := bS
  obtain ⟨F, θ, h⟩ := T.exists_monoidal_twist u oS' bS' (bijective_algebraMap_end_unit c) dS'
  refine ⟨F, θ, fun A B => ?_⟩
  obtain ⟨n₁, h₁⟩ := hi A B
  obtain ⟨n₂, h₂⟩ := h A B
  refine ⟨n₁ + n₂, fun l m n hl hm hn hT hT' => ?_⟩
  have e : comparison c c' θ A B l m n = (T.iso A B l m n).hom := by
    rw [comparison, ← h₂ l m n (by omega) (by omega) (by omega), LevelTensorator.twist]
    simp [tensorHom_comp_tensorHom]
  rw [e]
  exact h₁ l m n (by omega) (by omega) hT hT'

/-- Two monoidal structures on the identity functor that respect convolution are isomorphic. -/
theorem RespectsConvolution.exists_isMonoidal {F F' : (identity c c').Monoidal}
    (h : RespectsConvolution c c' F) (h' : RespectsConvolution c c' F') :
    ∃ τ : identity c c' ≅ identity c c', @NatTrans.IsMonoidal _ _ _ _ _ _ (identity c c')
      (identity c c') τ.hom F.toLaxMonoidal F'.toLaxMonoidal := by
  obtain ⟨_, _⟩ := exists_monoidalLinear_convolved c' hG
  have h₁ : Function.Bijective (algebraMap k (End ((identity c c').obj (𝟙_ (Convolved c))))) :=
    bijective_algebraMap_end_unit c
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  refine @exists_isMonoidal_of_levels _ _ _ _ _ _ (identity c c') (identity c c') F F' k _ _ _ _ _
    (fun a b => (θ a b).symm ≪≫ θ' a b) h₁ fun A B => ?_
  obtain ⟨n₁, h₁⟩ := hθ A B
  obtain ⟨n₂, h₂⟩ := hθ' A B
  obtain ⟨n₃, h₃⟩ := SatakeTheory.exists_comparison_tensorObj c.toMonoidalCategory
    c'.toMonoidalCategory c.isConvolutionPairing c'.isConvolutionPairing A B
  refine ⟨n₁ + n₂ + n₃, fun l m n hl hm hn => ?_⟩
  obtain ⟨hT, hT', f, -, -, hf⟩ := h₃ l m n (by omega) (by omega)
  have e := (hf _ (h₁ l m n (by omega) (by omega) (by omega) hT hT')).trans
    (hf _ (h₂ l m n (by omega) (by omega) (by omega) hT hT')).symm
  have e' := congrArg (fun t : (identity c c').obj (A ⊗ B) ⟶
    (identity c c').obj A ⊗ (identity c c').obj B => (θ l n).inv.app (A ⊗ B) ≫ t ≫
      ((θ' m n).hom.app A ⊗ₘ (θ' l m).hom.app B)) e
  simpa [comparison, tensorHom_comp_tensorHom] using e'.symm

/-- **Convolution is unique.**  For a connected reductive group and two convolution structures on
its Satake category the identity is a monoidal functor from one to the other that respects
convolution, in one way up to isomorphism of monoidal functors. -/
theorem exists_unique_monoidal_identity (c c' : ρ.ConvolutionStructure P) :
    ∃ F, RespectsConvolution c c' F ∧ ∀ F', RespectsConvolution c c' F' →
      ∃ τ : identity c c' ≅ identity c c', @NatTrans.IsMonoidal _ _ _ _ _ _ (identity c c')
        (identity c c') τ.hom F.toLaxMonoidal F'.toLaxMonoidal :=
  (exists_respectsConvolution c c' hG).imp fun _ h => ⟨h, fun _ h' => h.exists_isMonoidal hG h'⟩

end Reductive

end LanglandsStatement.MatrixRealisation.ConvolutionStructure

end
