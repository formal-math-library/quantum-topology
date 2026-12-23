/-
The category of modules of a 3-modular Hopf algebra is a 3-modular category.
-/
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.Hopf.ThreeModular
import Canon.Lemmas.TensorCat.FiniteCoend.Completion
import Canon.Lemmas.TensorCat.ThreeModularCompletion
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# The modules of a 3-modular Hopf algebra

Let `A` be a finite-dimensional ribbon Hopf algebra over a field in which every element is a square.
The axioms of a 3-modular Hopf algebra are stated on a coend in the category of modules of `A`, and
those of a 3-modular category on a coend in its cocompletion.

## Main results

* `Hopf.FDRep.isNoetherianAbelianRibbon_twist`: the modules of `A` form a noetherian abelian ribbon
  category.
* `Hopf.isThreeModular_iff_exists_isThreeModular`: `A` is 3-modular exactly when this category is.
-/

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TensorCat

namespace Hopf

universe u v w w'

namespace FDRep

attribute [local instance] rigidCategory

section Pairing

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A} {hR : IsUniversalRMatrix k R} {F : FDRep k A}
  {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F} {e : F.V ≃ₗ[k] Module.Dual k A}

/-- An element of the coend pairs with the coend alike on the left and on the right. -/
theorem pairing_unitHom_comm (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω) (σ : 𝟙_ (FDRep k A) ⟶ F) (b : F.V) :
    ω.1 (σ.1 (1 : k) ⊗ₜ[k] b) = ω.1 (b ⊗ₜ[k] σ.1 (1 : k)) := by
  have hσ := (isAdInvariant_iff_apply_mul_comm _).1 ((exists_unitHom_iff he _).1 ⟨σ, rfl⟩)
  have hS (x : A) : e (σ.1 (1 : k)) (antipode k (antipode k x)) = e (σ.1 (1 : k)) x := by
    simpa using (hσ x 1).symm
  have hM : TensorProduct.map (antipode k) (antipode k)
      (TensorProduct.comm k A A (TensorProduct.comm k A A R * R)) =
        TensorProduct.comm k A A R * R := by
    have h1 : TensorProduct.comm k A A (TensorProduct.comm k A A R * R) =
        R * TensorProduct.comm k A A R := by
      refine (map_mul (Algebra.TensorProduct.comm k A A) _ _).trans ?_
      exact congrArg (· * TensorProduct.comm k A A R)
        ((Algebra.TensorProduct.comm k A A).symm_apply_apply R)
    rw [h1, map_antipode_mul, hR.map_antipode,
      show TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A R) =
        TensorProduct.comm k A A R from by rw [TensorProduct.map_comm, hR.map_antipode]]
  rw [pairing_apply_eq he hω, pairing_apply_eq he hω]
  generalize e (σ.1 (1 : k)) = f at hS
  generalize TensorProduct.comm k A A R * R = Z at hM
  conv_rhs => rw [← hM]
  clear hM
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    obtain ⟨x, rfl⟩ := (antipodeEquiv (k := k) (A := A)).surjective x
    have h1 : ∀ z : A, (antipodeEquiv (k := k) (A := A)).symm (antipode k z) = z := fun z =>
      (antipodeEquiv (k := k) (A := A)).symm_apply_apply z
    have h2 : antipodeEquiv (k := k) x = antipode k x := rfl
    simp [h1, h2, hS, mul_comm]
  | add Z W hZ hW => simp only [map_add, hZ, hW]

end Pairing

variable {k A : Type u} [Field k] [Ring A]

/-- The isomorphism classes of the representations of a finite-dimensional algebra form a set. -/
theorem small_skeleton [Algebra k A] [Module.Finite k A] : Small.{u} (Skeleton (FDRep k A)) := by
  have := IsNoetherianRing.of_finite k A
  obtain ⟨e, -⟩ := exists_equivalence_fgModuleCat k A
  exact ((essentiallySmall_iff.{u} (FDRep k A)).1 ((essentiallySmall_congr e).2 inferInstance)).1

/-- The modules of a finite-dimensional ribbon Hopf algebra over a field in which every element is a
square form a noetherian abelian ribbon category. -/
theorem isNoetherianAbelianRibbon_twist [HopfAlgebra k A] [Module.Finite k A] {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hk : ∀ a : k, IsSquare a) :
    letI := braidedCategory hv.toIsUniversalRMatrix
    IsNoetherianAbelianRibbon k (twist hv) := by
  have := isFiniteAbelian k A
  let _ := abelian k A
  refine ⟨⟨fun M N => hom_ext (hv.tensorRep_inverse M.ρ N.ρ), fun M => hom_ext
    ((rightAdjointMate_val _).trans (hv.dualRep_inverse M.ρ).symm)⟩, ⟨abelian k A, rfl⟩,
    ⟨inferInstance, inferInstance⟩, ⟨fun a b h => ?_, fun f => ⟨f.1 (1 : k), ?_⟩⟩, hk,
    fun _ _ => inferInstance, fun X => ?_, small_skeleton⟩
  · have h1 : a • (1 : k) = b • (1 : k) := LinearMap.congr_fun (congrArg Subtype.val h) (1 : k)
    simpa using h1
  · refine hom_ext (LinearMap.ext_ring ?_)
    change f.1 (1 : k) • (1 : k) = f.1 (1 : k)
    rw [smul_eq_mul, mul_one]
  · exact ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
      (IsLocallyFinite.hasFiniteLength k X)).2

end FDRep

attribute [local instance] FDRep.rigidCategory

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A] {R : A ⊗[k] A}
  {κ : A} {D : Type w} [Category.{w'} D] [MonoidalCategory D] [Abelian D]

/-- A ribbon Hopf algebra is 3-modular exactly when the category of its modules is a 3-modular
category, for any cocompletion of this category. -/
theorem isThreeModular_iff_exists_isThreeModular (hk : ∀ a : k, IsSquare a)
    (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ)
    (h : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) (ι : FDRep k A ⥤ D)
    [ι.Monoidal] (hι : @IsCocompletion _ _ _ (FDRep.braidedCategory hR) _ _ _ _ ι _) :
    IsThreeModular k R κ ↔
      ∃ (F : D) (i : ∀ L : FDRep k A, ι.obj (L ⊗ (ᘁL : FDRep k A)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D)
        (f : D) (π : F ⟶ f) (μ : 𝟙_ D ⟶ f) (l : kˣ),
        @TensorCat.IsThreeModular _ _ _ _ _ _ (FDRep.braidedCategory hR) _ k _ _ _ _ ι _
          (FDRep.twist (hR.isRibbonElement_of_isPivotalElem hκ h)) F i ω _ π μ l := by
  let _ := FDRep.braidedCategory hR
  have hv := hR.isRibbonElement_of_isPivotalElem hκ h
  have hC := FDRep.isNoetherianAbelianRibbon_twist hv hk
  have := hι.full
  have := hι.preservesFiniteColimits
  have hzero : ι.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full ι
  have hadd : ι.Additive :=
    letI := FDRep.abelian k A
    have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts ι
    Functor.additive_of_preservesBinaryBiproducts ι
  have htwist {F : FDRep k A} {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F} {N : F ≅ F}
      (hN : ∀ L, i L ≫ N.hom = (FDRep.twist hv).hom.app L ▷ (ᘁL : FDRep k A) ≫ i L) (L) :
      (i L ≫ N.hom).1 = (i L).1 ∘ₗ (L.ρ (twistElement k R κ)).rTensor _ := by
    rw [hN, twistElement, hR.mul'_comm_mul_tmul_one hκ]
    rfl
  have hfin : TensorCat.IsFiniteTensorCategory k (FDRep k A) :=
    have := FDRep.isFiniteAbelian k A
    ⟨⟨⟨FDRep.rigidCategory⟩, inferInstance, inferInstance⟩, this⟩
  constructor
  · rintro ⟨_, _, _, F, K, i, hF, ω, incl, hω, hK, ⟨N', T, hN', hT⟩, m, e, σ, hm, he, hσ, hσK⟩
    obtain ⟨N, hN, -⟩ := hF.exists_twistAuto (FDRep.twist hv)
    have hNN : N.hom = N' := hF.hom_ext fun L => FDRep.hom_ext ((htwist hN L).trans (hN' L).symm)
    obtain ⟨d, hd⟩ := FDRep.exists_dualEquiv hF
    have hFι := FurtherNotions.isDualCoend_map hfin hF ι
    have hsymm (a : 𝟙_ (FDRep k A) ⟶ F) : (λ_ F).inv ≫ a ▷ F ≫ ω = (ρ_ F).inv ≫ F ◁ a ≫ ω :=
      FDRep.hom_ext (LinearMap.ext fun b => FDRep.pairing_unitHom_comm hd hω a b)
    obtain ⟨f, π, μ, l, hl⟩ := exists_isThreeModular_of_isDualCoend hC hι hF hFι
      (fun X Y => by simpa using hω.2 X Y) hsymm hK hm.isLegMul (fun X => by simpa using he.2 X) hN
      (T := T) (by rw [hNN, hT]) hσ hσK
    exact ⟨_, _, _, f, π, μ, l, hl⟩
  · rintro ⟨F', i', ω', f, π, μ, l, h'⟩
    have hF := FDRep.isDualCoend_modulesCoendLeg (k := k) (A := A)
    obtain ⟨d, hd⟩ := FDRep.exists_dualEquiv hF
    obtain ⟨ω, hω⟩ := FDRep.exists_pairing (hR := hR) hd hF
    obtain ⟨m, e, hm, he⟩ := FDRep.exists_mul_counit (hR := hR) hd hF
    obtain ⟨K, incl, hK, -⟩ := FDRep.exists_isPairingAnnihilator ω
    obtain ⟨N, hN, -⟩ := hF.exists_twistAuto (FDRep.twist hv)
    obtain ⟨⟨T, hT⟩, σ, hσ, hσK⟩ := h'.exists_integral_of_isDualCoend
      (FurtherNotions.isDualCoend_map hfin hF ι) (ω := ω) (fun X Y => by simpa using hω.2 X Y) hK
      hm.isLegMul (fun X => by simpa using he.2 X) hN
    exact ⟨hR, hκ, h, _, K, _, hF, ω, incl, hω, hK, ⟨N.hom, T, htwist hN, hT⟩, m, e, σ, hm, he, hσ,
      hσK⟩

end Hopf
