import Canon.Lemmas.FurtherNotions.ReverseBraiding
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod

/-!
# A braided fusion category over `sVect` that is not equivalent to its reverse

The double braiding of an object with itself, when it is a scalar, is preserved by braided linear
functors and inverted by reversing the braiding.  Lines graded by `ℤ/3` with a non-trivial
character of the product of the degrees as braiding have a double braiding that is not
the inverse of one, so their product with super vector spaces is not equivalent to its reverse.

## Main definitions

* `FurtherNotions.ReverseBraiding.cubic hχ`: the product of `sVect` with lines graded by `ℤ/3`.

## Main results

* `FurtherNotions.ReverseBraiding.not_nonempty_hom_of_reverse`: no category is equivalent both to it
  and to its reverse.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat HigherFusion

namespace FurtherNotions.ReverseBraiding

section Scalar

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

/-- The double braiding of an object with itself is multiplication by `c`. -/
def HasSelfPairing (c : k) (X : C) : Prop := (β_ X X).hom ≫ (β_ X X).hom = c • 𝟙 (X ⊗ X)

/-- Isomorphic objects have the same double braiding. -/
theorem HasSelfPairing.of_iso {c : k} {X Y : C} (e : X ≅ Y) (h : HasSelfPairing c X) :
    HasSelfPairing c Y := by
  have n : (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (β_ Y Y).hom = c • (e.hom ⊗ₘ e.hom) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
      BraidedCategory.braiding_naturality, ← Category.assoc, show _ = _ from h, Linear.smul_comp,
      Category.id_comp]
  refine (cancel_epi (e.hom ⊗ₘ e.hom)).1 (n.trans ?_)
  rw [Linear.comp_smul, Category.comp_id]

/-- Faithful braided linear functors preserve and reflect the double braiding. -/
theorem hasSelfPairing_map_iff (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    {c : k} {X : C} : HasSelfPairing c (F.obj X) ↔ HasSelfPairing c X := by
  have h : F.map ((β_ X X).hom ≫ (β_ X X).hom) = Functor.OplaxMonoidal.δ F X X ≫
      ((β_ (F.obj X) (F.obj X)).hom ≫ (β_ (F.obj X) (F.obj X)).hom) ≫
        Functor.LaxMonoidal.μ F X X := by
    rw [F.map_comp, Functor.map_braiding]
    simp
  have h' : F.map (c • 𝟙 (X ⊗ X)) = Functor.OplaxMonoidal.δ F X X ≫ (c • 𝟙 _) ≫
        Functor.LaxMonoidal.μ F X X := by
    rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.δ_μ]
  refine Iff.trans ?_ F.map_injective.eq_iff
  rw [h, h', cancel_epi, cancel_mono]
  rfl

/-- Reversing the braiding inverts the double braiding. -/
theorem HasSelfPairing.of_reverse {c : k} (hc : c ≠ 0) {X : C}
    (h : @HasSelfPairing k _ C _ _ _ _ (reverseBraiding C) c X) : HasSelfPairing c⁻¹ X := by
  have e : (β_ X X).inv ≫ (β_ X X).inv = c • 𝟙 (X ⊗ X) := h
  have h' : (β_ X X).hom ≫ ((β_ X X).inv ≫ (β_ X X).inv) ≫ (β_ X X).hom = 𝟙 _ := by simp
  rw [e, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h'
  exact (eq_inv_smul_iff₀ hc).2 h'

end Scalar

section Cubic

open VecG groupCohomology

variable (K : Type 1) [Field K] (χ : ZMod 3 →+ Additive Kˣ)

/-- The braiding of the product of super vector spaces with the lines graded by `ℤ/3`, with
braiding a character of the product of the degrees. -/
def cubicCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 3)) Kˣ :=
  mulAbelianCocycles₃.ofBicharacter
    (fun p q => zsign K (p.toAdd.1 * q.toAdd.1) * (χ (p.toAdd.2 * q.toAdd.2)).toMul)
    (fun a b x => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, add_mul, zsign_add, map_add, toMul_add]
      exact mul_mul_mul_comm _ _ _ _)
    (fun x a b => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add, zsign_add, map_add, toMul_add]
      exact mul_mul_mul_comm _ _ _ _)

/-- Super vector spaces as the first factor. -/
def sVecToCubic : AbelianCocycleHom (sVecCocycle K) (cubicCocycle K χ) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 3))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign K (a.toAdd * b.toAdd) * (χ (0 * 0)).toMul = zsign K (a.toAdd * b.toAdd)
    rw [mul_zero, map_zero, toMul_zero, mul_one]

/-- The double braiding is that of the second factor. -/
theorem cubicCocycle_pairing (p q : Multiplicative (ZMod 2 × ZMod 3)) :
    (cubicCocycle K χ).1.2 p q * (cubicCocycle K χ).1.2 q p =
      (χ (2 * (p.toAdd.2 * q.toAdd.2))).toMul := by
  change zsign K (p.toAdd.1 * q.toAdd.1) * (χ (p.toAdd.2 * q.toAdd.2)).toMul *
    (zsign K (q.toAdd.1 * p.toAdd.1) * (χ (q.toAdd.2 * p.toAdd.2)).toMul) = _
  rw [mul_mul_mul_comm, mul_comm q.toAdd.1, mul_comm q.toAdd.2, ← zsign_add,
    CharTwo.add_self_eq_zero, zsign_zero, one_mul, ← toMul_add, ← map_add, two_mul]

variable {K χ}

/-- A non-trivial character of `ℤ/3` is faithful. -/
theorem eq_zero_of_character (hχ : χ 1 ≠ 0) {x : ZMod 3} (h : χ x = 0) : x = 0 := by
  by_contra hx
  have e : ∀ x : ZMod 3, x ≠ 0 → x.val • x = 1 := by decide
  exact hχ (by rw [← e x hx, map_nsmul, h, smul_zero])

/-- The product of super vector spaces with the lines graded by `ℤ/3`, identified by the first
factor. -/
noncomputable def cubic (hχ : χ 1 ≠ 0) : SVectNondegenerate K where
  carrier := VecG K (mulAbelianCocycles₃.toCocycle (cubicCocycle K χ))
  isFusion := VecG.isFusion
  embedding := VecG.pushforward (sVecToCubic K χ).toCocycleHom
  braided := VecG.pushforward_braided _
  embedding_linear := ⟨VecG.pushforward_additive .., VecG.pushforward_linear ..,
    VecG.pushforward_full _ (fun a b h => Multiplicative.toAdd.injective
      (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 3) => p.toAdd.1) h)),
    VecG.pushforward_faithful ..⟩
  essImage_embedding := by
    ext X
    refine (essImage_pushforward_iff _ _).trans (Iff.trans ?_ (mugerCenter_iff X).symm)
    refine forall_congr' fun i => ⟨?_, fun hg => ?_⟩
    · rintro ⟨a, ha⟩ g
      rw [← ha, cubicCocycle_pairing]
      change (χ (2 * (0 * g.toAdd.2))).toMul = 1
      rw [zero_mul, mul_zero, map_zero, toMul_zero]
    · have h := hg (Multiplicative.ofAdd (0, 2))
      rw [cubicCocycle_pairing] at h
      have e : ∀ x : ZMod 3, 2 * (x * 2) = x := by decide
      have h0 := eq_zero_of_character hχ (Additive.toMul.injective (h.trans toMul_zero.symm))
      exact ⟨Multiplicative.ofAdd (X.deg i).toAdd.1, Multiplicative.toAdd.injective
        (Prod.ext rfl ((e _).symm.trans h0).symm)⟩

/-- No context has endomorphisms of the unit equivalent both to this category and to its reverse:
the double braiding of a line of degree `(0, 1)` with itself tells them apart. -/
theorem not_nonempty_hom_of_reverse (hχ : χ 1 ≠ 0) (B : SVectNondegenerate K)
    (f : cubic hχ ⟶ B) (g : (reverse K).obj (cubic hχ) ⟶ B) : False := by
  let F : SVectNondegenerate.Hom (cubic hχ) B := f
  let G : SVectNondegenerate.Hom (reverseObj (cubic hχ)) B := g
  obtain ⟨_, _, _⟩ := F.equivalence
  obtain ⟨_, _, _⟩ := G.equivalence
  let s : (cubic hχ).carrier := single K _ (Multiplicative.ofAdd (0, 1))
  let u : Kˣ := (χ 2).toMul
  have hs : HasSelfPairing (u : K) s := by
    refine (double_braiding_single _ _).trans ?_
    rw [cubicCocycle_pairing]
    rfl
  have hFs := ((hasSelfPairing_map_iff (k := K) F.functor).2 hs).of_iso
    (G.functor.objObjPreimageIso (F.functor.obj s)).symm
  let t : VecG K (mulAbelianCocycles₃.toCocycle (cubicCocycle K χ)) :=
    G.functor.objPreimage (F.functor.obj s)
  have ht : HasSelfPairing (u : K)⁻¹ t := HasSelfPairing.of_reverse (C := (cubic hχ).carrier)
    u.ne_zero ((hasSelfPairing_map_iff (k := K) G.functor).1 hFs)
  have hi : Nonempty t.ι := by
    by_contra hemp
    have h0 : 𝟙 t = 0 := hom_ext fun i => absurd ⟨i⟩ hemp
    have h1 : 𝟙 (G.functor.obj t) = 0 :=
      (G.functor.map_id _).symm.trans ((congrArg G.functor.map h0).trans (G.functor.map_zero _ _))
    have h2 : 𝟙 (F.functor.obj s) = 0 := (Limits.IsZero.iff_id_eq_zero _).1
      (((Limits.IsZero.iff_id_eq_zero _).2 h1).of_iso (G.functor.objObjPreimageIso _).symm)
    exact id_single_ne_zero (k := K) _ (F.functor.map_injective
      ((F.functor.map_id _).trans (h2.trans (F.functor.map_zero _ _).symm)))
  obtain ⟨i⟩ := hi
  have h := pairing_eq_of_double_braiding_eq_smul _ _ ht i i
  rw [cubicCocycle_pairing, ← Units.val_inv_eq_inv_val, Units.val_inj] at h
  have h' : χ (2 * ((t.deg i).toAdd.2 * (t.deg i).toAdd.2) + 2) = 0 := by
    rw [map_add]
    exact add_eq_zero_iff_eq_neg.2 (Additive.toMul.injective h)
  have e : ∀ x : ZMod 3, 2 * (x * x) + 2 ≠ 0 := by decide
  exact e _ (eq_zero_of_character hχ h')

/-- The field with seven elements has a non-trivial cube root of unity. -/
theorem exists_character : ∃ χ : ZMod 3 →+ Additive (ULift.{1} (ZMod 7))ˣ, χ 1 ≠ 0 := by
  let u : (ULift.{1} (ZMod 7))ˣ := ⟨⟨2⟩, ⟨4⟩, by decide, by decide⟩
  refine ⟨ZMod.lift 3 ⟨zmultiplesHom _ (Additive.ofMul u), ?_⟩, ?_⟩
  · exact congrArg Additive.ofMul (show u ^ 3 = 1 by decide)
  · rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, ZMod.lift_coe]
    exact fun h => absurd (congrArg Additive.toMul h) (show u ^ 1 ≠ 1 by decide)

end Cubic

end FurtherNotions.ReverseBraiding
