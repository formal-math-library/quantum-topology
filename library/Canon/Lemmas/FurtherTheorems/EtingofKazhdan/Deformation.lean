/-
Deformations of bimonoids of coinvariants.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.InfBraidedReduction
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.ReductionFunctor
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.TwistedFunctor

/-!
# Deformations given by a braided category that is symmetric modulo a scalar

Let `C` be a braided category that is symmetric modulo `h`, let `F` be an oplax braided functor from
`C` to a symmetric monoidal category, and let `M` be a cocommutative comonoid in `C`.  The reduction
of the bimonoid `F (M ⊗ M)` modulo `h` has a deformation over the formal series in a new variable.
To first order the deformation fails to be cocommutative as `F (M ⊗ M)` does.

## Main results

* `FurtherTheorems.EtingofKazhdan.Reduction.exists_deformation`: the deformation.
-/

noncomputable section

universe v u v' u' w w'

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Quantization
open scoped ComonObj Polynomial

namespace FurtherTheorems.EtingofKazhdan.Reduction

attribute [local instance] Functor.obj.instComonObj

variable {R : Type w'} [CommRing R] {h : R} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Additive] [F.Linear R] [F.OplaxMonoidal] (M : C) [ComonObj M]

section Reduction

variable [MonoidalPreadditive C] [MonoidalLinear R C] [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The class of the product of `F (M ⊗ M)`. -/
theorem mul_map [IsIso (split F M M M)] [IsIso (split (map h F) ⟨M⟩ ⟨M⟩ ⟨M⟩)] :
    mul (map h F) ⟨M⟩ = red h (mul F M) :=
  (cancel_epi (split (map h F) ⟨M⟩ ⟨M⟩ ⟨M⟩)).1
    ((split_mul _ _).trans (congrArg (red h) (split_mul F M)).symm)

/-- The class of the unit of `F (M ⊗ M)`. -/
theorem one_map [IsIso ε[F.obj M]] [IsIso ε[(map h F).obj ⟨M⟩]] :
    one (map h F) ⟨M⟩ = red h (one F M) :=
  (cancel_epi ε[(map h F).obj ⟨M⟩]).1 ((IsIso.hom_inv_id_assoc _ _).trans
    (congrArg (red h) (IsIso.hom_inv_id_assoc ε[F.obj M] (F.map Δ[M]))).symm)

variable [BraidedCategory C]

/-- The class of the comultiplication of `F (M ⊗ M)`. -/
theorem comul_map_tensor :
    Δ[(map h F).obj ((⟨M⟩ : Reduction h C) ⊗ ⟨M⟩)] = red h Δ[F.obj (M ⊗ M)] := by
  rw [Functor.obj.Δ_def, Comon.tensorObj_comul, Functor.obj.Δ_def, Comon.tensorObj_comul]
  exact congrArg (fun f => (map h F).map (f ≫ _) ≫ _) (red_tensorHom _ _).symm

/-- The class of the counit of `F (M ⊗ M)`. -/
theorem counit_map_tensor :
    ε[(map h F).obj ((⟨M⟩ : Reduction h C) ⊗ ⟨M⟩)] = red h ε[F.obj (M ⊗ M)] := by
  rw [Functor.obj.ε_def, Comon.tensorObj_counit, Functor.obj.ε_def, Comon.tensorObj_counit]
  exact congrArg (fun f => (map h F).map (f ≫ _) ≫ _) (red_tensorHom _ _).symm

/-- The class of the cobracket of `F (M ⊗ M)`. -/
theorem coinvariantCobracket_red (p : M ⊗ M ⟶ M ⊗ M) :
    coinvariantCobracket (⟨M⟩ : Reduction h C) (map h F) (red h p) =
      red h (coinvariantCobracket M F p) := by
  have e : twistedComul (⟨M⟩ : Reduction h C) (red h p) = red h (twistedComul M p) := by
    rw [twistedComul, twistedComul, red_comp, red_comp, red_comp, red_tensorHom, red_tensorHom]
    rfl
  exact congrArg (fun f => (map h F).map f ≫ _) e

end Reduction

variable [BraidedCategory C] {p : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y}
  (hp : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) + h • p X Y)
  (hC : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0) [SymmetricCategory D]
  (hD : ∀ {X Y : D} {f : X ⟶ Y}, h • f = 0 → f = 0) (hF : IsBraidedOplax F)
include hp

include hD hF in
/-- A functor to a symmetric monoidal category does not see the double braiding. -/
theorem map_square_δ (X Y : C) : F.map (p X Y) ≫ δ F X Y = 0 := by
  refine hD ?_
  have h₁ : F.map ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ δ F X Y = δ F X Y := by
    rw [Functor.map_comp, Category.assoc, hF, reassoc_of% hF, SymmetricCategory.symmetry,
      Category.comp_id]
  rwa [hp, F.map_add, F.map_smul, Preadditive.add_comp, F.map_id, Category.id_comp,
    Linear.smul_comp, add_eq_left] at h₁

variable [IsCommComonObj M]
include hC

/-- A cocommutative comultiplication does not see the double braiding. -/
theorem comul_square : Δ[M] ≫ p M M = 0 := by
  refine hC ?_
  have h₁ : Δ[M] ≫ (β_ M M).hom ≫ (β_ M M).hom = Δ[M] := by
    rw [reassoc_of% IsCommComonObj.comul_comm M, IsCommComonObj.comul_comm]
  rwa [hp, Preadditive.comp_add, Category.comp_id, Linear.comp_smul, add_eq_left] at h₁

variable {k : Type w} [CommRing k] [Algebra ℚ k] (Φ : LieBialgebra.UnitAssociator k)
  [Algebra k R] [MonoidalPreadditive C] [MonoidalLinear R C] [MonoidalPreadditive D]
  [MonoidalLinear R D]
include Φ hD

/-- The reduction of the bimonoid `F (M ⊗ M)` has a deformation, and to first order the deformation
fails to be cocommutative as `F (M ⊗ M)` does. -/
theorem exists_deformation [IsIso (split F M M M)] [IsIso (split F M (M ⊗ M) M)]
    [IsIso ε[F.obj M]] :
    letI := coinvariantBimon F M hF
    ∃ _ : BimonObj (⟨⟨F.obj (M ⊗ M)⟩⟩ : Series (Reduction h D)),
      Series.IsDeformation (⟨⟨F.obj (M ⊗ M)⟩⟩ : Series (Reduction h D)) ∧
      ∃ d : (⟨⟨F.obj (M ⊗ M)⟩⟩ : Series (Reduction h D)) ⟶ _, (Polynomial.X : k[X]) • d =
          Δ[(⟨⟨F.obj (M ⊗ M)⟩⟩ : Series (Reduction h D))] ≫ (β_ _ _).hom - Δ ∧
        d.coeff 0 = red h (coinvariantCobracket M F (p M M)) := by
  let := coinvariantBimon F M hF
  let := symmetricOfSquare hp
  let := infBraidedOfSquare hp hC
  have h₁ (X Y : Reduction h C) : (map h F).map (InfBraided.t X Y) ≫ δ (map h F) X Y = 0 :=
    congrArg (red h) (map_square_δ hp hD hF X.of Y.of)
  have h₂ : Δ[(⟨M⟩ : Reduction h C)] ≫ InfBraided.t (⟨M⟩ : Reduction h C) ⟨M⟩ = 0 :=
    congrArg (red h) (comul_square M hp hC)
  have : IsCommComonObj (⟨M⟩ : Reduction h C) := ⟨congrArg (red h) (IsCommComonObj.comul_comm M)⟩
  have : IsIso (split (map h F) ⟨M⟩ ⟨M⟩ ⟨M⟩) := (functor h D).map_isIso (split F M M M)
  have : IsIso (split (map h F) ⟨M⟩ (⟨M⟩ ⊗ ⟨M⟩) ⟨M⟩) :=
    (functor h D).map_isIso (split F M (M ⊗ M) M)
  have : IsIso ε[(map h F).obj ⟨M⟩] := (functor h D).map_isIso ε[F.obj M]
  have hF' := isBraidedOplax_map h F hF
  let B : BimonObj (⟨⟨F.obj (M ⊗ M)⟩⟩ : Series (Reduction h D)) :=
    Twisted.bimonObj Φ (F := map h F) h₁ (⟨M⟩ : Reduction h C) h₂ hF'
  obtain ⟨one, mul, counit, comul⟩ :=
    Twisted.isDeformation_bimonObj Φ (F := map h F) h₁ (⟨M⟩ : Reduction h C) h₂ hF'
  obtain ⟨d, hd, hd'⟩ :=
    Twisted.exists_cobracket Φ (F := map h F) h₁ (⟨M⟩ : Reduction h C) h₂ hF'
  exact ⟨B, ⟨one.trans (one_map M), mul.trans (mul_map M), counit.trans (counit_map_tensor M),
    comul.trans (comul_map_tensor M)⟩, d, hd, hd'.trans (coinvariantCobracket_red M (p M M))⟩

end FurtherTheorems.EtingofKazhdan.Reduction

end
