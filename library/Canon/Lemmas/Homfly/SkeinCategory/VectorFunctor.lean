/-
A functor from framed tangles to the vector category with the skein relations of one point.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Homfly.SkeinCategory.CrossingRelation
import Canon.Lemmas.Homfly.SkeinCategory.VectorPower

/-!
# The vector functor on framed tangles

For an odd number `M` of colours the universal property of framed tangles gives a braided functor
to the category of strands coloured by the vector representation of quantum `sl(M)` in which, at
`x = v⁻²`, `q = v ^ (2 M)`, the three relations of the HOMFLY-PT skein hold and in which the
Hecke algebra acts faithfully on at most `M` upward strands.

## Main results

* `Homfly.heckeEnd_congr`: the action on isomorphic objects.
* `Homfly.exists_vectorFunctor`: the functor.
-/

open CategoryTheory MonoidalCategory BraidRep SLnSkein Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB (FT)

noncomputable section

universe w v u

namespace Homfly

section General

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The action of the Hecke algebra on an isomorphic object is conjugate. -/
theorem heckeEnd_congr {x : Rˣ} {z : R} {X Y : C} (e : X ≅ Y)
    (hX : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X))
    (hY : (↑x⁻¹ : R) • (β_ Y Y).hom - (x : R) • (β_ Y Y).inv = z • 𝟙 (Y ⊗ Y)) (k : ℕ)
    (h : HeckeAlgebraB R z 1 k) :
    (tensorPowCongr e k).inv ≫ heckeEnd x z X hX k h ≫ (tensorPowCongr e k).hom =
      heckeEnd x z Y hY k h := by
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    show _ ≫ (r • 𝟙 _) ≫ _ = r • 𝟙 _
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  | gen i =>
    rw [heckeEnd_T, heckeEnd_T]
    cases k with
    | zero => exact i.elim0
    | succ m =>
      show _ ≫ ((↑x⁻¹ : R) • (rep X (m + 1) (Braid.BraidGroup.σ i)).hom) ≫ _ =
        (↑x⁻¹ : R) • (rep Y (m + 1) (Braid.BraidGroup.σ i)).hom
      rw [Linear.smul_comp, Linear.comp_smul, rep_σ, rep_σ, tensorPowCongr_gen e m i,
        Iso.inv_hom_id_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← ha, ← hb]
    show _ ≫ (heckeEnd x z X hX k b ≫ heckeEnd x z X hX k a) ≫ _ = (_ ≫ _ ≫ _) ≫ _ ≫ _ ≫ _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end General

/-- **The vector functor.**  For odd `M` a braided functor on framed tangles satisfies the skein
relations at `x = v⁻²`, `q = v ^ (2 M)`, a kink `(v²) ^ (M² - 1)` and a circle `[M]`, and the
Hecke algebra acts faithfully on at most `M` upward strands. -/
theorem exists_vectorFunctor {K : Type} [Field K] (v : Kˣ) {M : ℕ} (hM : Odd M) :
    ∃ (F : FT ⥤ VectorCat K M v) (_ : F.Braided)
      (hY : (↑((v ^ 2)⁻¹)⁻¹ : K) • (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).hom -
        (((v ^ 2)⁻¹ : Kˣ) : K) • (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).inv =
          ((qParam M v : K) - (↑(qParam M v)⁻¹ : K)) •
            𝟙 (F.obj (FT.of [false]) ⊗ F.obj (FT.of [false]))),
      F.map (FT.twist.hom.app (FT.of [false])) =
          (((v ^ 2) ^ (M ^ 2 - 1) : Kˣ) : K) • 𝟙 (F.obj (FT.of [false])) ∧
      F.map circle = (∑ i ∈ Finset.range M,
          (((qParam M v) ^ ((M : ℤ) - 1 - 2 * i) : Kˣ) : K)) • 𝟙 (F.obj (FT.of [])) ∧
      ∀ k ≤ M, Function.Injective
        (heckeEnd ((v ^ 2)⁻¹) _ (F.obj (FT.of [false])) hY k) := by
  let _ : RigidCategory (VectorCat K M v) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hθ := VectorCat.isRibbon_twist (R := K) (n := M) v
  obtain ⟨F, iF, hF, hX⟩ := TangleB.FT.exists_isRibbonFunctor (VectorCat.twist K M v) hθ
    (⟨.gen true⟩ : VectorCat K M v)
  let p : ExactPairing (FT.of [true]) (FT.of [false]) := TangleB.FT.strandPairing true
  let p₁ : ExactPairing (F.obj (FT.of [true])) (F.obj (FT.of [false])) :=
    Functor.Monoidal.mapExactPairing F (FT.of [true]) (FT.of [false])
  let p₂ : ExactPairing (⟨.gen true⟩ : VectorCat K M v) ⟨.gen false⟩ :=
    VectorCat.genPairing v true
  let p₁' : ExactPairing (⟨.gen true⟩ : VectorCat K M v) (F.obj (FT.of [false])) :=
    hX ▸ p₁
  let e : F.obj (FT.of [false]) ≅ (⟨.gen false⟩ : VectorCat K M v) := rightDualIso p₁' p₂
  have hpow : (-1 : K) ^ (M - 1) = 1 := Even.neg_one_pow (Nat.Odd.sub_odd hM odd_one)
  refine ⟨F, iF, crossing_congr e (vector_crossing v false), ?_, ?_, fun k hk a b hab => ?_⟩
  · have h := hF.2.2 (FT.of [false])
    rw [h]
    have h2 : (VectorCat.twist K M v).hom.app (F.obj (FT.of [false])) ≫ e.hom =
        e.hom ≫ (VectorCat.twist K M v).hom.app (⟨.gen false⟩ : VectorCat K M v) :=
      ((VectorCat.twist K M v).hom.naturality e.hom).symm
    rw [VectorCat.twist_gen_eq v hM.pos false, hpow, one_mul] at h2
    rw [← cancel_mono e.hom, h2, Linear.comp_smul, Linear.smul_comp, Category.comp_id]
    exact congrArg _ (Category.id_comp e.hom).symm
  · let _ : ExactPairing (⟨.gen false⟩ : VectorCat K M v) ⟨.gen true⟩ :=
      VectorCat.genPairing v false
    have hc : η_ (⟨.gen false⟩ : VectorCat K M v) ⟨.gen true⟩ ≫
        (VectorCat.twist K M v).hom.app ⟨.gen false⟩ ▷ (⟨.gen true⟩ : VectorCat K M v) ≫
          (β_ (⟨.gen false⟩ : VectorCat K M v) ⟨.gen true⟩).hom ≫
            ε_ (⟨.gen false⟩ : VectorCat K M v) ⟨.gen true⟩ =
        (∑ i ∈ Finset.range M, (((qParam M v) ^ ((M : ℤ) - 1 - 2 * i) : Kˣ) : K)) •
          𝟙 (𝟙_ (VectorCat K M v)) := by
      refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_)
      have h := VectorCat.circle (R := K) (n := M) v false
      rw [hpow, one_mul, ← pow_mul v 2 M] at h
      refine Eq.trans ?_ h
      show (VectorCat.cup v false ≫
        (VectorCat.twist K M v).hom.app ⟨.gen false⟩ ▷ (⟨.gen true⟩ : VectorCat K M v) ≫
          (β_ (⟨.gen false⟩ : VectorCat K M v) ⟨.gen true⟩).hom ≫ VectorCat.cap v false).1.1 =
        (VectorCat.cup v false ≫ (β_ (⟨.gen false⟩ : VectorCat K M v) ⟨.gen !false⟩).hom ≫
          (VectorCat.twist K M v).hom.app ⟨.gen !false⟩ ▷ (⟨.gen false⟩ : VectorCat K M v) ≫
            VectorCat.cap v false).1.1
      rw [VectorCat.twist_gen, VectorCat.twist_gen, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.smul_whiskerRight]
      erw [id_whiskerRight, id_whiskerRight]
      simp only [Linear.smul_comp, Linear.comp_smul]
      erw [Category.id_comp, Category.id_comp]
      rfl
    rw [map_circle F (VectorCat.twist K M v) hF.2.2 e ⟨.gen true⟩, hc, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]
    rfl
  · refine heckeEnd_vector_injective v false hk ?_
    rw [← heckeEnd_congr e (crossing_congr e (vector_crossing v false)) (vector_crossing v false),
      ← heckeEnd_congr e (crossing_congr e (vector_crossing v false)) (vector_crossing v false),
      hab]

end Homfly

end
