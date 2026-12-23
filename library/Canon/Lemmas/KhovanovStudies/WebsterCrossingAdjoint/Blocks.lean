/-
A right adjoint of a block diagonal functor is right adjoint block by block.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FloerLinks.Webster.BlockEquivalence
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The functor of a negative crossing on one block

For a product of categories with zero objects, putting an object in one factor and zero in the
others is left and right adjoint to the projection to this factor. So when a functor of products
is block diagonal, each of its right adjoints restricts on every factor to a right adjoint of
that block. The functor of a negative crossing is therefore, on each block, right adjoint to the
derived tensor product with the bimodule of the crossing, and its inverse where that is an
equivalence.

## Main results

* `KhovanovStudies.WebsterCrossingAdjoint.blockAdjunction`: the restriction of an adjunction.
* `KhovanovStudies.WebsterCrossingAdjoint.exists_blockAdjunction_of_isNegativeCrossing`: the
  statement for crossings.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterCrossingAdjoint

open FloerLinks.Webster (insertFactor insertFactorEval)

section Pi

open scoped Classical

variable {J : Type*} {𝒜 ℬ : J → Type*} [∀ j, Category (𝒜 j)] [∀ j, Category (ℬ j)]
  (c : ∀ j, 𝒜 j) (hc : ∀ j, IsZero (c j)) (i : J)

include hc in
/-- Away from the chosen factor the inserted object is zero. -/
theorem isZero_insertFactor (A : 𝒜 i) {j : J} (h : j ≠ i) :
    IsZero ((insertFactor c i).obj A j) := by
  have e : insertFactor c i ⋙ Pi.eval _ j = (Functor.const _).obj (c j) := by
    rw [insertFactor, Functor.pi'_eval, dif_neg h]
  exact (hc j).of_iso (eqToIso (Functor.congr_obj e A))

/-- Maps out of an inserted object are the maps at the chosen factor. -/
def homFromInsert (A : 𝒜 i) (X : ∀ j, 𝒜 j) :
    ((insertFactor c i).obj A ⟶ X) ≃ (A ⟶ (Pi.eval 𝒜 i).obj X) where
  toFun f := (insertFactorEval c i).inv.app A ≫ f i
  invFun g j :=
    if h : j = i then by subst h; exact (insertFactorEval c j).hom.app A ≫ g
    else (isZero_insertFactor c hc i A h).to_ (X j)
  left_inv f := funext fun j => by
    by_cases h : j = i
    · subst h
      exact (dif_pos rfl).trans (Iso.hom_inv_id_app_assoc (insertFactorEval c j) A (f j))
    · exact (isZero_insertFactor c hc i A h).eq_of_src _ _
  right_inv g := (congrArg ((insertFactorEval c i).inv.app A ≫ ·) (dif_pos rfl)).trans
    (Iso.inv_hom_id_app_assoc (insertFactorEval c i) A g)

/-- Maps into an inserted object are the maps at the chosen factor. -/
def homToInsert (X : ∀ j, 𝒜 j) (A : 𝒜 i) :
    ((Pi.eval 𝒜 i).obj X ⟶ A) ≃ (X ⟶ (insertFactor c i).obj A) where
  toFun g j :=
    if h : j = i then by subst h; exact g ≫ (insertFactorEval c j).inv.app A
    else (isZero_insertFactor c hc i A h).from_ (X j)
  invFun f := f i ≫ (insertFactorEval c i).hom.app A
  right_inv f := funext fun j => by
    by_cases h : j = i
    · subst h
      exact (dif_pos rfl).trans ((Category.assoc _ _ _).trans ((congrArg (f j ≫ ·)
        (Iso.hom_inv_id_app (insertFactorEval c j) A)).trans (Category.comp_id _)))
    · exact (isZero_insertFactor c hc i A h).eq_of_tgt _ _
  left_inv g := (congrArg (· ≫ (insertFactorEval c i).hom.app A) (dif_pos rfl)).trans
    ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
      (Iso.inv_hom_id_app (insertFactorEval c i) A)).trans (Category.comp_id _)))

/-- Putting zeros in the other factors is left adjoint to the projection. -/
def insertAdjEval : insertFactor c i ⊣ Pi.eval 𝒜 i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homFromInsert c hc i
      homEquiv_naturality_left_symm := fun f g => (homFromInsert c hc i _ _).injective <| by
        rw [Equiv.apply_symm_apply]
        symm
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          ((insertFactorEval c i).inv.naturality f).symm).trans ((Category.assoc _ _ _).trans
            (congrArg (f ≫ ·) ((homFromInsert c hc i _ _).apply_symm_apply g))))
      homEquiv_naturality_right := fun f g => (Category.assoc _ _ _).symm }

/-- Putting zeros in the other factors is right adjoint to the projection. -/
def evalAdjInsert : Pi.eval 𝒜 i ⊣ insertFactor c i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homToInsert c hc i
      homEquiv_naturality_left_symm := fun f g => Category.assoc _ _ _
      homEquiv_naturality_right := fun f g => (homToInsert c hc i _ _).symm.injective <| by
        rw [Equiv.symm_apply_apply]
        symm
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((insertFactorEval c i).hom.naturality g)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ g) ((homToInsert c hc i _ _).symm_apply_apply f)))) }

variable {c} {c' : ∀ j, ℬ j} (hc' : ∀ j, IsZero (c' j)) {F : (∀ j, 𝒜 j) ⥤ ∀ j, ℬ j}
  {G : (∀ j, ℬ j) ⥤ ∀ j, 𝒜 j} {K : 𝒜 i ⥤ ℬ i}

include hc hc' in
/-- **A right adjoint of a functor that is `K` on the factor `i` restricts there to a right
adjoint of `K`.** -/
def blockAdjunction (a : F ⊣ G) (e : F ⋙ Pi.eval ℬ i ≅ Pi.eval 𝒜 i ⋙ K) :
    K ⊣ (insertFactor c' i ⋙ G) ⋙ Pi.eval 𝒜 i :=
  ((insertAdjEval c hc i).comp (a.comp (evalAdjInsert c' hc' i))).ofNatIsoLeft
    (Functor.isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (insertFactorEval c i) K ≪≫ K.leftUnitor)

end Pi

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {D : ℕ} [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {i : Fin (l - 1)}

/-- **On every block the functor of a negative crossing is right adjoint to the derived tensor
product with the bimodule of the crossing.** The objects of the block go into the product with
zero in all other blocks. -/
theorem exists_blockAdjunction_of_isNegativeCrossing
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) (ν : Multiset I) :
    ∃ K, IsDerivedTensor (crossingBimodule C D Q lam i ν) K ∧
      Nonempty (K ⊣ (insertFactor (fun μ => (scaledQuasiIso C Q D _ μ).Q.obj
        (zeroCplx C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) μ)) ν ⋙ Ψ) ⋙ Pi.eval _ ν) := by
  obtain ⟨Φ, hΦ, ⟨a⟩⟩ := h
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ ν
  exact ⟨K, hK, ⟨blockAdjunction (c := fun μ => (scaledQuasiIso C Q D lam μ).Q.obj
      (zeroCplx C Q D lam μ)) (fun μ => isZero_zeroCplx C Q D lam μ) ν
    (fun μ => isZero_zeroCplx C Q D _ μ) a e⟩⟩

/-- **On a block where derived tensoring with the bimodule is an equivalence, the functor of a
negative crossing is its inverse.** -/
theorem nonempty_iso_inv_of_isNegativeCrossing
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) (ν : Multiset I)
    {K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam i ν) K) [K.IsEquivalence] :
    Nonempty ((insertFactor (fun μ => (scaledQuasiIso C Q D _ μ).Q.obj
      (zeroCplx C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) μ)) ν ⋙ Ψ) ⋙ Pi.eval _ ν ≅ K.inv) := by
  obtain ⟨K', ⟨_, α', hα'⟩, ⟨b⟩⟩ := exists_blockAdjunction_of_isNegativeCrossing h ν
  obtain ⟨_, α, hα⟩ := hK
  let e : K' ≅ K := Functor.leftDerivedUnique (LF := K') (LF' := K) (α := α') (α'₂ := α)
    (W := scaledQuasiIso C Q D lam ν)
  exact ⟨(b.ofNatIsoLeft e).rightAdjointUniq K.asEquivalence.toAdjunction⟩

/-- **A negative crossing takes the value of a positive one back**, on each block where derived
tensoring with the bimodule of the crossing is an equivalence. -/
theorem nonempty_obj_iso_of_isNegativeCrossing
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (h : IsNegativeCrossing C D Q lam i Ψ) (ν : Multiset I)
    {K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν}
    (hK : IsDerivedTensor (crossingBimodule C D Q lam i ν) K) [K.IsEquivalence]
    (X : ScaledDerivedCategory C Q D lam ν) :
    Nonempty (Ψ.obj ((insertFactor (fun μ => (scaledQuasiIso C Q D _ μ).Q.obj
      (zeroCplx C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) μ)) ν).obj (K.obj X)) ν ≅ X) := by
  obtain ⟨e⟩ := nonempty_iso_inv_of_isNegativeCrossing h ν hK
  exact ⟨e.app (K.obj X) ≪≫ (K.asEquivalence.unitIso.app X).symm⟩

end KhovanovStudies.WebsterCrossingAdjoint

end
