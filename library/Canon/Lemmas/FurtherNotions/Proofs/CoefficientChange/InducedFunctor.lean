/-
The functor that a change of coefficients induces on factorisation homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Assembly
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.Restriction

/-!
# The functor that a change of coefficients induces

A braided functor `H : A ⥤ B` which respects the twists turns values of discs with labels in `B`
into values of discs with labels in `A`, so it induces a functor `Φ` on factorisation homology.  If
a disc with the label `x` has the value `S x` for the coefficients `A`, and one with the label `y`
has the value `T y` for the coefficients `B`, then `Φ (S x)` is `T (H x)`, and `Φ` takes the action
of a motion of two discs to the action of the same motion.

## Main definitions

* `FurtherNotions.CoefficientChange.discIso`: the value of `Φ` at the value of a disc.

## Main results

* `FurtherNotions.CoefficientChange.map_loop`: the value of `Φ` at the action of a motion.
* `FurtherNotions.CoefficientChange.discIso_eq`: the disc does not matter.
-/

open CategoryTheory Limits MonoidalCategory Canon
open Functor.LaxMonoidal Functor.OplaxMonoidal
open FactorizationHomology.Bridge.DiscSystem (piMap)
open ModuleCocone (standard)

noncomputable section

namespace FurtherNotions.CoefficientChange

universe w v u u' uD uE uM

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v} B]
  {E : Type uE} [Category.{v} E] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  [MonoidalCategory A] [MonoidalCategory B] {k : Type w} [CommRing k] [BraidedCategory A]
  [BraidedCategory B] [BalancedBraided A] [BalancedBraided B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]
  {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
  (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)
  {e₁ : DiscEmbeddings o 1}

section OneDisc

variable [Preadditive E] [Linear k E] {τ : DiscCocone k B E o} {T : B ⥤ E}
  (ψ : (τ.value 1).obj ⟨e₁⟩ ≅ Pi.eval (fun _ : Fin 1 => B) 0 ⋙ T)

/-- The value of a restricted cocone at one disc. -/
def restrictOneDisc : (restrict hH τ).oneDisc e₁ ≅ H ⋙ T :=
  DiscCocone.oneDiscIso (σ := restrict hH τ) (Functor.isoWhiskerLeft (piMap H 1) ψ)

/-- A motion of two discs acts on the values of a restricted cocone as it acts on the given
values at the images of the labels. -/
theorem loopMap_restrict (p : standard e₁ 2 ⟶ standard e₁ 2) (x y : A)
    {g : T.obj (H.obj x ⊗ H.obj y) ⟶ T.obj (H.obj x ⊗ H.obj y)}
    (h : ((τ.value 2).map p).app ((piMap H 2).obj ![x, y]) ≫
        ((τ.fuse 0).hom.app (standard e₁ 1)).app ((piMap H 2).obj ![x, y]) ≫
          ψ.hom.app ((DiscTuple.merge B 0).obj ((piMap H 2).obj ![x, y])) =
      ((τ.fuse 0).hom.app (standard e₁ 1)).app ((piMap H 2).obj ![x, y]) ≫
        ψ.hom.app ((DiscTuple.merge B 0).obj ((piMap H 2).obj ![x, y])) ≫ g) :
    (restrict hH τ).loopMap p x y ≫ (restrictOneDisc hH ψ).hom.app (x ⊗ y) =
      (restrictOneDisc hH ψ).hom.app (x ⊗ y) ≫ T.map (δ H x y) ≫ g ≫ T.map (μ H x y) := by
  have key : ∀ {W W' W'' P Q : E} {Vp : W ⟶ W} {fu : W ⟶ W'} {vm : W' ⟶ W''} {ψ₁ : W' ⟶ P}
      {ψ₂ : W'' ⟶ Q} {Tm : P ⟶ Q} {Td : Q ⟶ P} {g : P ⟶ P}, vm ≫ ψ₂ = ψ₁ ≫ Tm → Tm ≫ Td = 𝟙 _ →
      Vp ≫ fu ≫ ψ₁ = fu ≫ ψ₁ ≫ g → Vp ≫ (fu ≫ vm) ≫ ψ₂ = (fu ≫ vm) ≫ ψ₂ ≫ Td ≫ g ≫ Tm := by
    intro W W' W'' P Q Vp fu vm ψ₁ ψ₂ Tm Td g hv hm h
    simp only [Category.assoc]
    rw [hv, reassoc_of% hv, reassoc_of% hm, reassoc_of% h]
  refine DiscCocone.loopMap_comp_oneDiscIso _ p x y _ (key (ψ.hom.naturality _) ?_ h)
  exact (T.map_comp _ _).symm.trans ((congrArg T.map (Functor.Monoidal.μ_δ H x y)).trans
    (T.map_id _))

end OneDisc

section Induced

variable {D E : PresentableLinearCategory.{w, v, uD} k} {σ : DiscCocone k A D o}
  {τ : DiscCocone k B E o} {Φ : D ⟶ E} (ω : (σ.postcompFunctor E).obj Φ ⟶ restrict hH τ)
  {S : A ⥤ D} {T : B ⥤ E} (φ : σ.oneDisc e₁ ≅ S) (ψ : (restrict hH τ).oneDisc e₁ ≅ H ⋙ T)

/-- The induced functor takes the value of a disc to the value at the image of its label. -/
def discIso : S ⋙ Φ.functor ≅ H ⋙ T :=
  (Functor.isoWhiskerRight φ Φ.functor).symm ≪≫
    Functor.isoWhiskerLeft (DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)) ((ω.iso 1).app ⟨e₁⟩) ≪≫ ψ

/-- The induced functor takes the action of a motion of two discs to the action of the same
motion. -/
theorem map_loop (p : standard e₁ 2 ⟶ standard e₁ 2) (x y : A) {g : S.obj (x ⊗ y) ⟶ S.obj (x ⊗ y)}
    (hg : σ.loopMap p x y ≫ φ.hom.app (x ⊗ y) = φ.hom.app (x ⊗ y) ≫ g)
    {g' : T.obj (H.obj (x ⊗ y)) ⟶ T.obj (H.obj (x ⊗ y))}
    (hg' : (restrict hH τ).loopMap p x y ≫ ψ.hom.app (x ⊗ y) = ψ.hom.app (x ⊗ y) ≫ g') :
    Φ.functor.map g ≫ (discIso hH ω φ ψ).hom.app (x ⊗ y) =
      (discIso hH ω φ ψ).hom.app (x ⊗ y) ≫ g' := by
  have := Φ.linear
  have := Φ.preservesColimits
  have key : ∀ {P P' Q R : E} {G : P ⟶ P} {fi : P ⟶ P'} {L : P' ⟶ P'} {W : P' ⟶ Q} {L' : Q ⟶ Q}
      {q : Q ⟶ R} {g' : R ⟶ R}, G ≫ fi = fi ≫ L → W ≫ L' = L ≫ W → L' ≫ q = q ≫ g' →
      G ≫ fi ≫ W ≫ q = (fi ≫ W ≫ q) ≫ g' := by
    intro P P' Q R G fi L W L' q g' h₁ h₂ h₃
    rw [reassoc_of% h₁, ← reassoc_of% h₂, h₃]
    simp only [Category.assoc]
  have hg₁ : g ≫ φ.inv.app (x ⊗ y) = φ.inv.app (x ⊗ y) ≫ σ.loopMap p x y := by
    rw [← cancel_epi (φ.hom.app (x ⊗ y)), ← reassoc_of% hg, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app_assoc, Category.comp_id]
  exact key ((Φ.functor.map_comp _ _).symm.trans
      ((congrArg Φ.functor.map hg₁).trans (Φ.functor.map_comp _ _)))
    ((DiscCocone.atOneDisc_loopMap (σ := σ.postcomp Φ.functor) p
      (DiscCocone.Hom.toTransformation ω) x y).trans
        (congrArg (· ≫ _) (DiscCocone.loopMap_postcomp p Φ.functor x y))) hg'

/-- The comparison does not depend on the disc: it agrees at two discs when a motion from one to the
other preserves the readings of the values. -/
theorem discIso_eq {e₂ : DiscEmbeddings o 1}
    (q : (FundamentalGroupoid.mk e₁ : FundamentalGroupoid (DiscEmbeddings o 1)) ⟶ ⟨e₂⟩)
    {φ' : σ.oneDisc e₂ ≅ S} {ψ' : (restrict hH τ).oneDisc e₂ ≅ H ⋙ T}
    (hφ : ∀ x, ((σ.value 1).map q).app ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj x) ≫
      φ'.hom.app x = φ.hom.app x)
    (hψ : ∀ x, (((restrict hH τ).value 1).map q).app
      ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj x) ≫ ψ'.hom.app x = ψ.hom.app x) :
    discIso hH ω φ ψ = discIso hH ω φ' ψ' := by
  have key : ∀ {P P' Q Q' R : E} {S₁ : R ⟶ P} {S₂ : R ⟶ P'} {m : P ⟶ P'} {W : P ⟶ Q}
      {W' : P' ⟶ Q'} {m' : Q ⟶ Q'} {Z : E} {t : Q ⟶ Z} {t' : Q' ⟶ Z}, S₁ ≫ m = S₂ →
      m ≫ W' = W ≫ m' → m' ≫ t' = t → S₁ ≫ W ≫ t = S₂ ≫ W' ≫ t' := by
    intro P P' Q Q' R S₁ S₂ m W W' m' Z t t' h₁ h₂ h₃
    rw [← h₁, ← h₃, Category.assoc, reassoc_of% h₂]
  have hinv : ∀ {P P' Z : D} {f : P ≅ Z} {f' : P' ≅ Z} {m : P ⟶ P'}, m ≫ f'.hom = f.hom →
      f.inv ≫ m = f'.inv := by
    intro P P' Z f f' m h
    rw [← cancel_mono f'.hom, Category.assoc, h, Iso.inv_hom_id, Iso.inv_hom_id]
  ext x
  exact key (m := Φ.functor.map (((σ.value 1).map q).app _))
    ((Φ.functor.map_comp _ _).symm.trans
      (congrArg Φ.functor.map (hinv (f := φ.app x) (f' := φ'.app x) (hφ x))))
    (congr_app ((ω.iso 1).hom.naturality q) _) (hψ x)

end Induced

end FurtherNotions.CoefficientChange

end
