import Canon.Lemmas.LatticeConjectures.Modular.PlanarStep
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Exchange
import Canon.Lemmas.LatticeConjectures.Skein.Model.CouponBend
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Kernel

/-!
# Cups and caps of points in a category with splittings

The realisation carries the normalised creation of a label and its antiparticle to the chosen cup
of the category, the creation in the other order to the cup of the other side, and the
annihilations to the two caps, once the object of the antiparticle is identified with the chosen
dual divided by the square root of the quantum dimension.

## Main results

* `LatticeConjectures.Skein.Splittings.Vacuum.exists_pointDual`: the identification.
* `LatticeConjectures.Skein.Splittings.realIncl_realMap_splitting`,
  `LatticeConjectures.Skein.Splittings.realFuse_realMap_adjoint`: splittings and their adjoints
  are realised as splittings and fusions.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory

noncomputable section

namespace LatticeConjectures.Skein.Splittings

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Splittings B θ S)

section Label

variable [HasFiniteBiproducts C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A splitting is realised as the splitting. -/
theorem realIncl_realMap_splitting {a b c : M} (i : T.V a b c) :
    realIncl S (gen T c) ≫ realMap S (splitting i) ≫
        σ.realSplit (simpleObj T a) (simpleObj T b) ≫
          (realProj S (gen T a) ⊗ₘ realProj S (gen T b)) =
      σ.split a b c i := by
  have h : realIncl S (gen T c) ≫ realMap S (splitting i) =
      realIncl S (pairCopy (gen T a) (gen T b) i) :=
    realIncl_realMap_component (S := S) (X := tensor (simpleObj T a) (simpleObj T b))
      (pairCopy (gen T a) (gen T b) i)
  rw [← Category.assoc, h, σ.realIncl_realSplit_assoc, tensorHom_comp_tensorHom,
    realIncl_realProj, if_pos rfl, realIncl_realProj, if_pos rfl, id_tensorHom_id,
    Category.comp_id]

omit [MonoidalLinear ℂ C] in
/-- The adjoint of a splitting is realised as the fusion. -/
theorem realFuse_realMap_adjoint {a b c : M} (i : T.V a b c) :
    (realIncl S (gen T a) ⊗ₘ realIncl S (gen T b)) ≫
        σ.realFuse (simpleObj T a) (simpleObj T b) ≫
          realMap S (adjointHom (splitting i)) ≫ realProj S (gen T c) =
      σ.fuse i := by
  rw [realIncl_realFuse_assoc]
  simp only [Preadditive.sum_comp, Category.assoc]
  rw [Fintype.sum_eq_single c, Fintype.sum_eq_single i]
  · erw [realIncl_realMap_realProj, Linear.comp_smul, Category.comp_id]
    refine (congrArg (· • σ.fuse i) ?_).trans (one_smul ℂ _)
    exact (congrArg star (if_pos rfl)).trans (star_one ℂ)
  · intro j hj
    erw [realIncl_realMap_realProj, Linear.comp_smul, Category.comp_id]
    refine (congrArg (· • σ.fuse j) ?_).trans (zero_smul ℂ _)
    refine (congrArg star (if_neg fun h => hj ?_)).trans (star_zero ℂ)
    exact (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  · intro d hd
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [σ.hom_eq_zero hd (realIncl S _ ≫ realMap S _ ≫ realProj S (gen T c)), comp_zero]

end Label

namespace Vacuum

variable {σ} (ν : Vacuum σ) [RightRigidCategory C]

/-- The object of the antiparticle, identified with the chosen dual so that the normalised
creations and annihilations are the cups and caps of both sides. -/
theorem exists_pointDual (a : M) :
    ∃ j : S (T.dual a) ≅ (S a)ᘁ,
      η_ (S a) (S a)ᘁ = ((√(T.qdim a) : ℂ) • ν.pairCup (T.cup a)) ≫ S a ◁ j.hom ∧
      leftCup θ (S a) = (star (((√(T.qdim a) : ℂ) * zigzagAmplitude T a)⁻¹) •
        ν.pairCup (T.cupRev a)) ≫ j.hom ▷ S a ∧
      ε_ (S a) (S a)ᘁ = j.inv ▷ S a ≫
        (((√(T.qdim a) : ℂ) * zigzagAmplitude T a)⁻¹ • ν.pairCap (T.cupRev a)) ∧
      θ.hom.app (S a) ▷ (S a)ᘁ ≫ (β_ (S a) (S a)ᘁ).hom ≫ ε_ (S a) (S a)ᘁ =
        S a ◁ j.inv ≫ ((√(T.qdim a) : ℂ) • ν.pairCap (T.cup a)) := by
  obtain ⟨j, hη, hε, he⟩ := ν.exists_rightDual_iso (T.cup a) (T.cupRev a)
  set r : ℂ := (√(T.qdim a) : ℂ) with hr
  set z : ℂ := zigzagAmplitude T a with hz
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos a))
  have hrr : r * r = (T.qdim a : ℂ) := by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (T.qdim_pos a).le]
  refine ⟨⟨r⁻¹ • j.hom, r • j.inv, by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul,
      Iso.hom_inv_id], by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul,
      Iso.inv_hom_id]⟩, ?_, ?_, ?_, ?_⟩
  · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hr0, one_smul, hη]
  · have hspin : B.R (T.dual a) a T.one (T.cupRev a) (T.cup a) * T.topologicalSpin B a =
        (T.qdim a : ℂ) * star z := by
      rw [mul_comm, ← B.topologicalSpin_dual a, B.topologicalSpin_mul_R, T.qdim_dual,
        T.F_zigzag_star]
    rw [leftCup, hη, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, BraidedCategory.braiding_inv_naturality_right_assoc]
    erw [← whisker_exchange]
    have := T.subsingleton_V_one (T.dual a) a
    simp only [pairCup, Category.assoc]
    rw [← Category.assoc (σ.split _ _ _ _) (β_ _ _).inv, σ.split_braiding_inv,
      Fintype.sum_subsingleton _ (T.cupRev a), σ.twist_inv a, MonoidalLinear.whiskerLeft_smul]
    simp only [MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, smul_smul]
    congr 1
    have hn : (T.qdim a : ℂ) * z * (T.qdim a * star z) = 1 := by
      have h := T.norm_zigzag (T.cup a) (T.cupRev a)
      rw [show T.F _ _ _ _ _ _ = z from rfl] at h
      rw [mul_mul_mul_comm, Complex.star_def, Complex.mul_conj', h, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have := T.qdim_pos a
      field_simp
    have hz0 : z ≠ 0 := zigzagAmplitude_ne_zero a
    have hR : star (T.topologicalSpin B a) * star (B.R (T.dual a) a T.one (T.cupRev a) (T.cup a)) =
        (T.qdim a : ℂ) * z := by
      rw [← star_mul, hspin, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    rw [star_inv₀, star_mul', Complex.star_def, hr, Complex.conj_ofReal, ← hr,
      ← Complex.star_def]
    have hs0 : star z ≠ 0 := star_ne_zero.2 hz0
    field_simp
    linear_combination (r * r * star z) * hR + hn +
      ((T.qdim a : ℂ) * z * star z) * hrr
  · rw [hε, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, smul_smul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hr0, mul_one]
  · rw [he, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      smul_smul, hrr]

end Vacuum

end LatticeConjectures.Skein.Splittings
