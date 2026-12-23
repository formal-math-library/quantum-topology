/-
The condensable algebra of a boson of the toric code.
-/
import Canon.Lemmas.QuantumSl2.WeaklyIntegralValues
import Canon.Lemmas.Semisimple.PieriRecursion
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension

/-!
# A boson of the toric code

The simple objects of the toric code are lines of degree `(a, b)` in `ℤ/2 × ℤ/2`. The line of degree
`(1, 0)` is a boson, so there is a condensable algebra `A = 𝟙 ⊕ (1, 0)`.

* `FurtherTheorems.ToricBoson.exists_algebra`: a line has a morphism to this algebra exactly if its
  second degree is zero, so the algebra has a two-dimensional space of endomorphisms. The algebra
  itself is the only simple local module.
-/

namespace FurtherTheorems.ToricBoson

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG groupCohomology

/-- The toric code: the vector spaces graded by `ℤ/2 × ℤ/2` with the braiding `(-1) ^ (a * b')`. -/
abbrev Toric : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))

/-- The simple object of the toric code of degree `(a, b)`. -/
noncomputable abbrev anyon (a b : ZMod 2) : Toric :=
  single ℂ _ (Multiplicative.ofAdd (a, b))

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight

/-- The boson of degree `(1, 0)` has a condensable algebra in which a line of degree `(a, b)` occurs
once if `b = 0` and else not at all, so that its endomorphisms as an object have dimension `2`, and
every simple local module over it is isomorphic to the algebra. -/
theorem exists_algebra :
    ∃ (A : Toric) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable ℂ A ∧
      (∀ a b, Module.finrank ℂ (anyon a b ⟶ A) = if b = 0 then 1 else 0) ∧
      Module.finrank ℂ (A ⟶ A) = 2 ∧ Simple (LocalMod.unit A) ∧
      ∀ N : LocalMod A, Simple N → Nonempty (N ≅ LocalMod.unit A) := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) (Multiplicative.ofAdd (1, 0))
    (Multiplicative.ofAdd (1, 0))
  have hβ : (β_ (anyon 1 0) (anyon 1 0)).hom = 𝟙 _ := by
    rw [braiding_hom_single_self, toricCocycle_braid_self, if_neg (by decide), Units.val_one,
      one_smul]
  obtain ⟨A, _, _, hA, B, i, ⟨hB⟩, -⟩ := exists_isCondensable_of_boson ℂ two_ne_zero _ e hβ
    (fun f => ⟨_, single_hom_eq_smul_id f⟩) (id_single_ne_zero 1)
    fun f => single_hom_eq_zero (g := 1) (h := Multiplicative.ofAdd (1, 0)) (by decide) f
  have hM : HasTrivialMugerCenter Toric :=
    hasTrivialMugerCenter (toricCocycle_nondegenerate two_ne_zero)
  have hL : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_isNondegenerate ℂ hM hA
  have hd : FPdimCat ℂ (LocalMod A) = 1 := by
    have h := LocalMod.FPdimCat_mul_FPdim_sq ℂ hM hA
    rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit ℂ B hB,
      FrobeniusPerron.FPdim_unit ℂ, VecG.FPdim_single, VecG.FPdimCat_eq,
      Nat.card_eq_fintype_card] at h
    norm_num [Fintype.card_multiplicative, ZMod.card] at h
    linarith
  have : ∀ Y Z : Toric, Module.Finite ℂ (Y ⟶ Z) := IsLocallyFinite.finite_hom
  have hB' : ∀ V : Toric, Module.finrank ℂ (V ⟶ A) =
      Module.finrank ℂ (V ⟶ 𝟙_ Toric) + Module.finrank ℂ (V ⟶ anyon 1 0) := fun V => by
    rw [(Linear.homCongr ℂ (Iso.refl _) i).finrank_eq]
    exact Semisimple.finrank_hom_of_binary B.inl B.fst B.inr B.snd (by simp) (by simp) (by simp)
      (by simp) (IsBilimit.binary_total hB) _
  have hf : ∀ a b, Module.finrank ℂ (anyon a b ⟶ A) = if b = 0 then 1 else 0 := fun a b => by
    refine (hB' _).trans ((congrArg₂ (· + ·) (finrank_single_hom_single _ 1)
      (finrank_single_hom_single _ _)).trans ?_)
    revert a b
    decide
  have h1 : Simple (𝟙_ Toric) := IsFusion.simple_unit ℂ Toric
  refine ⟨A, inferInstance, inferInstance, hA, hf, ?_, IsFusion.simple_unit ℂ (LocalMod A),
    fun N _ => nonempty_iso_unit_of_FPdimCat_eq_one ℂ hd N⟩
  rw [hB', ← finrank_hom_simple_comm ℂ A (𝟙_ Toric), ← finrank_hom_simple_comm ℂ A (anyon 1 0), hf]
  exact congrArg (· + _) (hf 0 0)

end FurtherTheorems.ToricBoson
