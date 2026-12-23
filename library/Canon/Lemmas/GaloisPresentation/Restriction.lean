import Canon.Lemmas.GaloisPresentation.Res
import Canon.Lemmas.GaloisPresentation.HomDimension
import Canon.Lemmas.GaloisPresentation.GaloisTwistFree
import Canon.Lemmas.GaloisPresentation.PowerSum
import Canon.Lemmas.Bimod.FreeLinear
import Canon.Lemmas.Bimod.Rigid
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Restriction to the part of degree one for the bimodules of a Galois presentation

Let `𝔇` be a fusion category over an algebraically closed field of characteristic zero with a
grading `γ` by the cyclic group with `p` elements, `p` a prime, and `𝔅` a connected special
Frobenius algebra of `𝔇` whose category of bimodules is a fusion category and whose underlying
object is the sum of the powers `z^j`, `j < p`, of an invertible object `z` of degree a
generator.

`TensorCat.BimodCatB.exists_res_of_galois`: taking the part of degree `1` of the underlying
object is a tensor functor `Res` from the bimodules over `𝔅` to the component of degree `1` of
`𝔇`, and there is an invertible bimodule `Z`, not the unit object, with `Z^p` the unit object
and `Res Z` the unit object, such that the free bimodule on the unit object of `𝔇` is the sum
of the powers `Z^j`, `j < p`. Hence `Res` is surjective on the morphisms `N ⟶ N'` when there is
no non-zero morphism `Z^j ⊗ N ⟶ N'` for `0 < j < p`, and a non-zero morphism
`Res N ⟶ Res N'` gives a non-zero morphism `Z^j ⊗ N ⟶ N'` for some `j < p`.

The functor is `TensorCat.BimodCatB.res` with the monoidal structure
`TensorCat.BimodCatB.resMonoidal`, and `Z` is the regular bimodule with its left action twisted
by the character `d ↦ ζ ^ d` of the grading group, for a primitive `p`-th root of unity `ζ`
(`TensorCat.BimodCatB.galoisTwist`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- For a connected special Frobenius algebra `𝔅` of a fusion category graded by the cyclic
group with `p` elements, `p` a prime, whose bimodules form a fusion category and which is the
sum of the powers `z^j`, `j < p`, of an invertible object of degree a generator: there are a
tensor functor `Res` from the bimodules over `𝔅` to the component of degree `1` and an
invertible bimodule `Z`, not the unit object, with `Z^p` and `Res Z` the unit objects, such that
the free bimodule on the unit object is the sum of the powers `Z^j`, `j < p`; `Res` is
surjective on the morphisms `N ⟶ N'` when every morphism `Z^j ⊗ N ⟶ N'` with `0 < j < p` is
zero, and a non-zero morphism `Res N ⟶ Res N'` gives a non-zero morphism `Z^j ⊗ N ⟶ N'` for
some `j < p`. -/
theorem BimodCatB.exists_res_of_galois {𝔇 : Type (max u v)} [Category.{v} 𝔇] [Preadditive 𝔇]
    [Linear k 𝔇] [MonoidalCategory 𝔇] [IsFusion k 𝔇] [MonoidalPreadditive 𝔇]
    [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
    [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (p : ℕ) (hp : p.Prime) (γ : Grading (Multiplicative (ZMod p)) 𝔇) (hγ : γ.IsFaithful)
    (𝔅 : Mon 𝔇) (hfrob : IsSpecialFrobenius 𝔅.X)
    (hconn : Module.finrank k (𝟙_ 𝔇 ⟶ 𝔅.X) = 1) (hfus : IsFusion k (BimodCatB 𝔅)) (z : 𝔇)
    (hz : γ.component (Multiplicative.ofAdd 1) z) (hinv : IsInvertible z)
    (b : Bicone fun j : Fin p => BraidRep.tensorPow z j) (hb : b.IsBilimit) (e : 𝔅.X ≅ b.pt) :
    ∃ (Res : BimodCatB 𝔅 ⥤ (γ.component 1).FullSubcategory) (_ : Res.Monoidal)
      (Z : BimodCatB 𝔅),
      IsTensorFunctor k Res ∧ IsInvertible Z ∧ IsEmpty (Z ≅ 𝟙_ (BimodCatB 𝔅)) ∧
      Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ (BimodCatB 𝔅)) ∧
      Nonempty (Res.obj Z ≅ 𝟙_ (γ.component 1).FullSubcategory) ∧
      (∃ c : Bicone fun j : Fin p => BraidRep.tensorPow Z j, Nonempty c.IsBilimit ∧
          Nonempty (c.pt ≅ (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇) : BimodCatB 𝔅))) ∧
      (∀ N N' : BimodCatB 𝔅,
          (∀ j : ℕ, 0 < j → j < p → ∀ f : BraidRep.tensorPow Z j ⊗ N ⟶ N', f = 0) →
          Function.Surjective fun f : N ⟶ N' => Res.map f) ∧
      (∀ N N' : BimodCatB 𝔅, (∃ f : Res.obj N ⟶ Res.obj N', f ≠ 0) →
          ∃ j : ℕ, j < p ∧ ∃ g : BraidRep.tensorPow Z j ⊗ N ⟶ N', g ≠ 0) := by
  have _ := hγ
  have : NeZero p := ⟨hp.ne_zero⟩
  have hic : IsIdempotentComplete 𝔇 := by
    let _ := IsLocallyFinite.toAbelian k 𝔇
    infer_instance
  have : NeZero ((p : ℕ) : k) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hprim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hζ : ζ ^ p = 1 := hprim.pow_eq_one
  have hfrob' := hfrob
  obtain ⟨ε, cop, -, -, hc, hd⟩ := hfrob
  obtain ⟨ε₀, he1, he2⟩ := exists_counit_of_bicone_tensorPow k p hp γ hconn z hz b hb e
  have hne : ∀ j : ZMod p, j ≠ 0 → γ.twistAt (gradingChar hζ j) 𝔅.X ≠ 𝟙 𝔅.X := fun j hj =>
    twistAt_ne_id_of_bicone_tensorPow k p hp hζ hprim γ z hz hinv b e hj
  have h1ne : (1 : ZMod p) ≠ 0 := by
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  -- the algebra has a non-zero part in some degree other than `1`
  obtain ⟨i, hi1, hi⟩ : ∃ i : Multiplicative (ZMod p), i ≠ 1 ∧ γ.proj i 𝔅.X ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ a : Multiplicative (ZMod p), a ≠ 1 → γ.proj a 𝔅.X = 0 := fun a ha => by
      by_contra h0
      exact hcon ⟨a, ha, h0⟩
    apply hne 1 h1ne
    have hs := γ.sum_proj 𝔅.X
    rw [Finset.sum_eq_single (1 : Multiplicative (ZMod p)) (fun a _ ha => hcon' a ha)
      (fun h => absurd (Finset.mem_univ _) h)] at hs
    rw [Grading.twistAt_eq, Finset.sum_eq_single (1 : Multiplicative (ZMod p))
      (fun a _ ha => by rw [hcon' a ha, smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      map_one, Units.val_one, one_smul, hs]
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨hp0, hGS'⟩ := γ.copairing_proj_whiskerRight_mul_of_prime (k := k)
    (by rw [hcard]; exact hp) hconn hc hd hi1 hi
  rw [hcard] at hp0
  have hGS : ∀ a : Multiplicative (ZMod p),
      cop ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = (p : k)⁻¹ • η[𝔅.X] := fun a => by
    have h := (hGS' a).1
    rwa [hcard] at h
  have hfusD : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  have hmp : MonoidalPreadditive (BimodCatB 𝔅) := BimodCatB.monoidalPreadditiveB 𝔅
  have hml : MonoidalLinear k (BimodCatB 𝔅) := BimodCatB.monoidalLinear k 𝔅
  obtain ⟨hrig⟩ := BimodCatB.nonempty_rigidCategory k 𝔅 hfrob'
  let M := BimodCatB.resMonoidal γ 𝔅 cop hc ε₀ he1 he2 (p : k)⁻¹ (inv_ne_zero hp0) hGS
  have hfaith : (BimodCatB.res γ 𝔅).Faithful :=
    BimodCatB.res_faithful γ 𝔅 cop (p : k)⁻¹ (inv_ne_zero hp0) hGS
  have hadd : (BimodCatB.res γ 𝔅).Additive := ⟨fun {N N' f g} => by
    apply ObjectProperty.hom_ext
    change γ.onePartι N.X ≫ (f.hom + g.hom) ≫ γ.onePartπ N'.X =
      γ.onePartι N.X ≫ f.hom ≫ γ.onePartπ N'.X + γ.onePartι N.X ≫ g.hom ≫ γ.onePartπ N'.X
    rw [Preadditive.add_comp, Preadditive.comp_add]⟩
  have hlin : (BimodCatB.res γ 𝔅).Linear k := ⟨fun {N N'} f r => by
    apply ObjectProperty.hom_ext
    change γ.onePartι N.X ≫ (r • f.hom) ≫ γ.onePartπ N'.X =
      r • (γ.onePartι N.X ≫ f.hom ≫ γ.onePartπ N'.X)
    rw [Linear.smul_comp, Linear.comp_smul]⟩
  have hfl : PreservesFiniteLimits (BimodCatB.res γ 𝔅) :=
    preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k (BimodCatB.res γ 𝔅)
  have hfc : PreservesFiniteColimits (BimodCatB.res γ 𝔅) :=
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (BimodCatB.res γ 𝔅)
  have hη : η[𝔅.X] ≠ 0 := Grading.one_ne_zero_of_finrank_eq_one (k := k) 𝔅.X hconn
  have hconn' : ∀ f : 𝟙_ 𝔇 ⟶ 𝔅.X, ∃ t : k, f = t • η[𝔅.X] :=
    Grading.exists_eq_smul_one_of_finrank_eq_one 𝔅.X hconn hη
  let F : BimodCatB 𝔅 := Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)
  have hF : ∀ M : BimodCatB 𝔅, Module.finrank k (F ⟶ M) =
      Module.finrank k (𝟙_ (γ.component 1).FullSubcategory ⟶ (BimodCatB.res γ 𝔅).obj M) :=
    fun M => (Bimod.finrank_free_hom k 𝔅 𝔅 (𝟙_ 𝔇) M).trans
      (Grading.unitHomOnePartLinearEquiv k γ M.X).finrank_eq
  obtain ⟨c, ⟨hcb⟩, ⟨ec⟩⟩ := BimodCatB.exists_bicone_tensorPow_galoisTwist hζ γ 𝔅 hprim hp hconn
    cop hc hd ε₀ he1 he2 hi1 hi
  have ec' : c.pt ≅ F := ec
  have hfinE : ∀ X Y : BimodCatB 𝔅, Module.Finite k (X ⟶ Y) := fun X Y =>
    IsLocallyFinite.finite_hom X Y
  have hfinD : ∀ X Y : (γ.component 1).FullSubcategory, Module.Finite k (X ⟶ Y) := fun X Y =>
    IsLocallyFinite.finite_hom X Y
  refine ⟨BimodCatB.res γ 𝔅, M, BimodCatB.galoisTwist hζ γ 𝔅 1, ⟨hadd, hlin, hfaith, hfl, hfc⟩,
    BimodCatB.isInvertible_galoisTwist hζ γ 𝔅 1,
    BimodCatB.isEmpty_galoisTwist_iso_unit hζ γ 𝔅 hconn' hη (hne 1 h1ne), ?_, ?_,
    ⟨c, ⟨hcb⟩, ⟨ec⟩⟩, ?_, ?_⟩
  · obtain ⟨e1⟩ := BimodCatB.nonempty_tensorPow_galoisTwist_iso hζ γ 𝔅 p
    obtain ⟨e2⟩ := BimodCatB.nonempty_galoisTwist_zero_iso hζ γ 𝔅
    rw [ZMod.natCast_self] at e1
    exact ⟨e1 ≪≫ e2⟩
  · exact ⟨(Functor.Monoidal.εIso (BimodCatB.res γ 𝔅)).symm⟩
  · intro N N' h
    exact forall_map_surjective_of_forall_eq_zero (BimodCatB.res γ 𝔅) hcb ec' hF hp.pos N N' h
  · intro N N' h
    exact forall_exists_ne_zero_of_map_hom_ne_zero (BimodCatB.res γ 𝔅) hcb ec' hF N N' h

end TensorCat
