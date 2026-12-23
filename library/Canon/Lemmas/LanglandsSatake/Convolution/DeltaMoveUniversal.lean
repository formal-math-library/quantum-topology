import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.LanglandsSatake.Convolution.GraphClassCategory

/-!
# The delta move on the right of a product of the windows

In the pairing data of lifted windows the universal classes with one window fixed are natural
universal families.  So for the product of the windows on the graphs given by universal classes the
product with the member of delta is the inclusion of windows.

## Main results

* `LanglandsSatake.AssociatorSystem.exists_universal_families_flip`
* `LanglandsSatake.nonempty_product_delta_iso`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

namespace AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

open PullbackSystem PullbackSystem.Classes

/-- **With one window fixed, universal classes are natural universal families.** -/
theorem exists_universal_families_flip
    (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
    (U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal) {a b c : ℕ} (Y : S a b)
    (heven : ∀ (Z : S a c) (X : S b c), ∀ x ∈ K Z X Y, IsEven x) :
    ∃ ψ : ∀ X : S b c, ∀ n, Ext
        ((Φ.pull (μ a b c)).obj ((L a c).obj (((U.product.tensor a b c).flip.obj Y).obj X)))
        (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n,
      (∀ X Z, Set.BijOn (fun f : Z ⟶ ((U.product.tensor a b c).flip.obj Y).obj X =>
          gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) (ψ X)) Set.univ (K Z X Y)) ∧
      ∀ {X X' : S b c} (g : X ⟶ X'),
        gradedPre ((Φ.pull (μ a b c)).map ((L a c).map
          (((U.product.tensor a b c).flip.obj Y).map g))) (ψ X') =
          gradedPost (ψ X) (E.emap ((L b c).map g) ((L a b).map (𝟙 Y))) := by
  choose ψ hev hK heq using fun X : S b c => (U.class' X Y).2
  refine ⟨ψ, fun X Z => ?_, fun {X X'} g => ?_⟩
  · refine (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost (hev X) (hK X) Z
      fun x hx => heven Z X x hx).1 ?_
    convert U.bijective X Y Z using 2 with f
    exact congrArg (Window.Pairing.pre _ f) (Subtype.ext (heq X).symm)
  · have h : (Φ.moduleMap (O a c)).map ((L a c).map (U.mapL g Y)) ≫ (U.class' X' Y).1 =
        (U.class' X Y).1 ≫ E.prodHom ((Φ.moduleMap (O b c)).map ((L b c).map g))
          ((Φ.moduleMap (O a b)).map ((L a b).map (𝟙 Y))) := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact congrArg Subtype.val (U.pre_lift
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postL g (U.class' X Y)))
    exact eq_of_heq (Hom.mk.inj ((moduleMap_comp_classHom _ _ (hev X')).symm.trans
      ((congrArg (fun p => (Φ.moduleMap (O a c)).map ((L a c).map (U.mapL g Y)) ≫ p)
          (heq X').symm).trans
        (h.trans ((congrArg₂ (fun p q => p ≫ q) (heq X) (E.prodHom_moduleMap _ _)).trans
          (classHom_comp_moduleMap _ (hev X) _)))))).2

end AssociatorSystem

section Windows

open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (N : AssociatorSystem (smoothExternalSystem k))
  (hpent : ∀ X Y Z T : (smoothPullbackSystem k).Classes,
    (smoothExternalSystem k).prodHom (𝟙 X) (N.assoc Y Z T) ≫
        N.assoc X ((smoothExternalSystem k).prodObj Y Z) T ≫
          (smoothExternalSystem k).prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y ((smoothExternalSystem k).prodObj Z T) ≫
        N.assoc ((smoothExternalSystem k).prodObj X Y) Z T)
  (U : (graphClassCategory ρ P N hpent).pairing.Universal)

include hG in
set_option maxHeartbeats 1600000 in
-- the classes of the system are compared with those of the graphs by unfolding
/-- **The product with the member of delta is the inclusion of windows.** -/
theorem nonempty_product_delta_iso {a b : ℕ} (hab : a ≤ b) {one : ρ.SatakeCategory P}
    (hone : satakeLevel ρ P one = 0) (hδ : IsDeltaAtBasePoint ρ P one) :
    Nonempty ((U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b) := by
  rw [satakeMember_eq ρ P (Nat.zero_le a)]
  let D : (windowModules ρ P 0 a).FullSubcategory :=
    (memberFunctor ρ P (Nat.zero_le a)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩
  obtain ⟨ψ, huniv, hnat⟩ := N.exists_universal_families_flip (graphSpace ρ)
    (moduleWindowLift ρ P) (graphMult ρ) _ hpent _ _ U (c := b) D
    fun _ _ _ hx => isEven_of_mem_windowKinds hx
  refine nonempty_windowProduct_delta_iso ρ hG hab hone hδ
    ((U.product.tensor 0 a b).flip.obj D) ψ huniv fun {Y Y'} g => ?_
  refine (hnat g).trans (congrArg (gradedPost (ψ Y)) ?_)
  rfl

end Windows

end LanglandsSatake

end
