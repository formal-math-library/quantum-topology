import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.JoinFamiliesAdjunction
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory
import Canon.Lemmas.InfinityCat.StableBilinear
import Canon.Lemmas.SSet.CompactIso

/-!
# Join-semilattices tensored into the zero stable infinity-category

The join-semilattice with one element is the zero symmetric monoidal stable infinity-category.
Every join-semilattice has the zero category as tensor square among presentable stable
infinity-categories, since no functor out of a preorder to a stable infinity-category preserves
colimits except the zero functor.

## Main results

* `InfinityCat.JoinFam.isPresentablyStableSymmetricMonoidal_of_unique`.
* `InfinityCat.JoinFam.exists_isTensorProduct_isStableTensorProduct`.
-/

universe v w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.JoinFam

open SymmetricMonoidalInfinityCategory

private theorem isHomInitial_app_of_iso {X Y E : SSet.{w}} (e : X ≅ Y) (g : X ⟶ E) (x : X _⦋0⦌)
    (h : IsHomInitial E ((e.inv ≫ g).app _ (e.hom.app _ x))) : IsHomInitial E (g.app _ x) := by
  have he : e.inv.app _ (e.hom.app _ x) = x :=
    ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x
  rwa [NatTrans.comp_app, types_comp_apply, he] at h

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

variable (L) in
/-- The underlying infinity-category of a join-semilattice is its nerve. -/
def nerveIso : (underlying (proj L) : SSet.{w}) ≅ nerve L :=
  (fibreIso 1).symm ≪≫ fibreOneIso

omit [OrderBot L] in
/-- Colimit-preserving functors out of a join-semilattice to stable infinity-categories have
initial values. -/
theorem isHomInitial_app_of_preservesSmallColimits_underlying {E : SSet.{w}} [Quasicategory E]
    (hE : IsStableCategory E) {g : (underlying (proj L) : SSet.{w}) ⟶ E}
    (hg : SSet.PreservesSmallColimits.{v} g) (x : (underlying (proj L) : SSet.{w}) _⦋0⦌) :
    IsHomInitial E (g.app _ x) := by
  obtain ⟨z, hz⟩ := hE.exists_zero
  have hi : SSet.PreservesSmallColimits.{v} ((nerveIso L).inv ≫ g) :=
    PresentableObj.preservesSmallColimits_comp
      (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) hg
  have h := isHomInitial_app_of_preservesSmallColimits_preorder (P := L)
    (F := (nerveIso L).inv ≫ g) hz hi ((nerveIso L).hom.app (op ⦋0⦌) x)
  exact isHomInitial_app_of_iso (nerveIso L) g x h

variable [Unique L]

omit [OrderBot L] in
variable (L) in
/-- With one element there is one map into the underlying infinity-category. -/
theorem hom_ext_underlying {Z : SSet.{w}} (f g : Z ⟶ (underlying (proj L) : SSet.{w})) :
    f = g :=
  (cancel_mono (nerveIso L).hom).1
    (nerve_hom_ext fun _ => nerveEquiv.injective (Subsingleton.elim _ _))

variable (L) in
/-- With one element the underlying infinity-category is terminal. -/
def isTerminalUnderlying : IsTerminal (underlying (proj L) : SSet.{w}) :=
  IsTerminal.ofUniqueHom
    (fun _ => SSet.const ((nerveIso L).inv.app _ (nerveEquiv.symm default)))
    fun _ _ => hom_ext_underlying L _ _

/-- The join-semilattice with one element is presentably stable symmetric monoidal. -/
theorem isPresentablyStableSymmetricMonoidal_of_unique [Small.{v} L] :
    (joinCat L).IsPresentablyStableSymmetricMonoidal.{v} := by
  have hP : IsPresentable.{v} (nerve L) := isPresentable_nerve_of_forall_exists_le
    (fun _ => ⟨default, fun _ _ => le_of_eq (Subsingleton.elim _ _),
      fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩)
    fun _ S _ hS _ _ => hS.imp fun _ hy => ⟨hy, le_of_eq (Subsingleton.elim _ _)⟩
  obtain ⟨hc, hl, κ, S, hκ, hS⟩ := hP
  have hq := (ZeroCategory.isStableCategory_of_isTerminal (isTerminalUnderlying L))
  obtain ⟨S', hS'⟩ := exists_generators_of_iso (nerveIso L).symm ⟨S, hS⟩
  refine ⟨⟨⟨hq.quasicategory, exists_isColimitCocone_of_iso (nerveIso L).symm hc,
    exists_small_isWeakEquivalence_homSpace_of_iso (nerveIso L).symm hl, κ, S', hκ, hS'⟩,
      fun T _ => ⟨fun y => ?_, fun y => ?_⟩⟩, hq⟩ <;>
  · intro K _ p c hc
    rw [hom_ext_underlying L (_ ≫ T) (𝟙 _)]
    exact mapsToColimit_of_isIso _ hc

/-- The zero category with two functors into it from a join-semilattice `M` is the tensor square
of `M` among presentable stable infinity-categories. -/
theorem exists_isTensorProduct_isStableTensorProduct [Small.{v} L] {M : Type w}
    [SemilatticeSup M] [OrderBot M]
    (u₀ u₁ : (underlying (proj M) : SSet.{w}) ⟶ (underlying (proj L) : SSet.{w})) :
    ∃ T, (joinCat L).IsTensorProduct T ∧ IsStableTensorProduct.{v} ((u₀ ⊗ₘ u₁) ≫ T) := by
  obtain ⟨⟨hP, -⟩, hs⟩ := isPresentablyStableSymmetricMonoidal_of_unique.{v} (L := L)
  have hz := fun x => (ZeroCategory.isZeroVertex_of_isTerminal (isTerminalUnderlying L) x).1
  obtain ⟨F, hF⟩ := (isSymmetricMonoidal_proj L).isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{w} 2)
  have hG := fun i : Fin 2 =>
    (isSymmetricMonoidal_proj L).isCoCartesianFibration.exists_isAssociatedFunctor
      (NFin.rho.{w} 2 i)
  choose G hG using hG
  let T : (underlying (proj L) : SSet.{w}) ⊗ (underlying (proj L) : SSet.{w}) ⟶
      (underlying (proj L) : SSet.{w}) := fst _ _
  have e : F = CartesianMonoidalCategory.lift (G 0) (G 1) ≫ T := hom_ext_underlying L _ _
  have := hs.quasicategory
  have hpres : ∀ {Z : SSet.{w}} (f : Z ⟶ (underlying (proj L) : SSet.{w})),
      SSet.PreservesSmallColimits.{v} f := fun f => by
    rw [hom_ext_underlying L f (SSet.const ((nerveIso L).inv.app _ (nerveEquiv.symm default)))]
    exact preservesSmallColimits_const_of_isHomInitial (hz _)
  have hb : PreservesColimitsInEachVariable.{v} ((u₀ ⊗ₘ u₁) ≫ T) :=
    ⟨fun _ => hpres _, fun _ => hpres _⟩
  refine ⟨T, ⟨F, G, hF, hG, e ▸ areNaturallyEquivalent_refl F⟩, hP, hs, hb, fun E _ _ hE => ?_⟩
  exact exists_restriction_of_forall_isHomInitial hb hE
    (fun _ hg => isHomInitial_app_of_preservesSmallColimits_underlying hE hg)
    fun _ hg x => isHomInitial_app_of_preservesSmallColimits hg (hz x)

end InfinityCat.JoinFam

end
