import Canon.Lemmas.Checks.HigherCatDuals.Core
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.MonoidalFunctorCategory
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherFusion.Condensation.FreeComparison

/-!
# Functors from a space to an `(∞, n)`-category

A space `K`, regarded as an `∞`-groupoid, is an `(∞, n)`-category. The functors from `K` to an
`(∞, n)`-category `E`, up to isomorphism, are the maps from `K` to the space of objects of `E`, up
to homotopy.

## Main definitions and results

* `HigherCat.InftyNCat.ofSpace n K`: the space `K` as an `(∞, n)`-category.
* `HigherCat.InftyNCat.ofFamily g`: the functor that a map `g` to the space of objects gives.
* `HigherCat.InftyNCat.exists_equiv_ofFamily`: every functor from a space is of this form.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Checks.HigherCatDuals (constComponent constComponent_comap constFamily constFamily_comap
  constFamily_isCoherent homotopyClass_eq_id isInitialZeroIndex)

namespace HigherCat

section Constant

variable {D : Type} [SmallCategory D] {c : D} (hc : Limits.IsInitial c) {A : SSet.{u}}
  {G : D ⥤ SSet.{u}}

/-- The strict family of a natural transformation out of a constant diagram is determined by its
component at an initial object. -/
theorem constFamily_eq_ofNatTrans (α : (Functor.const D).obj A ⟶ G) (g : A ⊗ Δ[0] ⟶ G.obj c)
    (h : g = fst A Δ[0] ≫ α.app c) : constFamily hc g = (coherentNat.ofNatTrans α).1 := by
  subst h
  funext m σ
  have hα : α.app σ.right = α.app c ≫ G.map (hc.to σ.right) :=
    (Category.id_comp _).symm.trans (α.naturality (hc.to σ.right))
  change (A ◁ snd Δ[m] Δ[0]) ≫ (fst A Δ[0] ≫ α.app c) ≫ G.map (hc.to σ.right) =
    fst A (Δ[m] ⊗ Δ[0]) ≫ 𝟙 A ≫ α.app σ.right
  rw [Category.id_comp, hα, Category.assoc, whiskerLeft_fst_assoc]

include hc in
/-- A coherent transformation out of a constant diagram is homotopic to the strict one with the same
component at an initial object. -/
theorem coherentNat.mk_eq_mk_ofNatTrans (φ : (coherentNat ((Functor.const D).obj A) G) _⦋0⦌)
    (α : (Functor.const D).obj A ⟶ G) (h : α.app c = coherentNat.component φ c) :
    SSet.π₀.mk φ = SSet.π₀.mk (coherentNat.ofNatTrans α) := by
  let f : coherentNat ((Functor.const D).obj A) G ⟶ coherentNat ((Functor.const D).obj A) G :=
    { app := fun Δ => ↾fun φ =>
        ⟨constFamily hc (constComponent c φ.1), constFamily_isCoherent hc _⟩
      naturality := fun Δ Δ' g => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext <| by
        change constFamily hc (constComponent c (φ.1.comap (SSet.stdSimplex.map g.unop))) =
          (constFamily hc (constComponent c φ.1)).comap (SSet.stdSimplex.map g.unop)
        rw [constComponent_comap, constFamily_comap] }
  have hf := FurtherTheory.FusionLoops.HigherCat.mapπ₀_eq_of_homotopyClass_mk_eq
    (homotopyClass_eq_id hc f fun _ _ => rfl)
  refine (SSet.mapπ₀_id_apply _).symm.trans ((congrFun hf.symm _).trans
    (congrArg SSet.π₀.mk (Subtype.ext (constFamily_eq_ofNatTrans hc α _ ?_))))
  have e (u v : A ⊗ Δ[0] ⟶ A ⊗ Δ[0] ⊗ Δ[0]) (h : u ≫ fst _ _ = v ≫ fst _ _) : u = v :=
    CartesianMonoidalCategory.hom_ext _ _ h (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [h]
  exact congrArg (fun t => t ≫ φ.1 0 (ComposableArrows.mk₀ c)) (e
    (A ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _))
    (fst A Δ[0] ≫ lift (𝟙 _) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))) rfl)

include hc in
/-- Strict transformations out of a constant diagram are homotopic if their components at an initial
object are. -/
theorem coherentNat.mk_ofNatTrans_eq_of_homotopy {f g : A ⟶ G.obj c} (H : SSet.Homotopy f g)
    {α β : (Functor.const D).obj A ⟶ G} (hα : f = α.app c) (hβ : g = β.app c) :
    SSet.π₀.mk (coherentNat.ofNatTrans α) = SSet.π₀.mk (coherentNat.ofNatTrans β) := by
  have e (i : Fin 2) (γ : (Functor.const D).obj A ⟶ G)
      (h : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.h = γ.app c) :
      (constFamily hc H.h).comap (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
        (coherentNat.ofNatTrans γ).1 := by
    rw [constFamily_comap]
    refine constFamily_eq_ofNatTrans hc γ _ ?_
    rw [← h]
    refine congrArg (· ≫ H.h) (CartesianMonoidalCategory.hom_ext _
      (fst A Δ[0] ≫ lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ?_ ?_)
    · exact whiskerLeft_fst _ _
    · exact whiskerLeft_snd _ _
  refine SSet.π₀.sound (SSet.Edge.mk ⟨constFamily hc H.h, constFamily_isCoherent hc H.h⟩
    (Subtype.ext ?_) (Subtype.ext ?_))
  · refine Eq.trans ?_ (e 0 α (H.h₀.trans hα))
    change (constFamily hc H.h).comap (SSet.stdSimplex.map (SimplexCategory.δ 1)) = _
    rw [SimplexCategory.δ_one_eq_const]
  · refine Eq.trans ?_ (e 1 β (H.h₁.trans hβ))
    change (constFamily hc H.h).comap (SSet.stdSimplex.map (SimplexCategory.δ 0)) = _
    rw [SimplexCategory.δ_zero_eq_const]

end Constant

variable {n : ℕ}

/-- A Kan complex, regarded as an `(∞, n)`-category whose morphisms are all invertible. -/
def InftyNCat.ofSpace (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] : InftyNCat.{u} n :=
  ⟨NUpleSimplicialSpace.const n K, isCompleteNFoldSegal_const_of_kanComplex n K⟩

/-- The functor from a Kan complex to an `(∞, n)`-category that a map to the space of objects
gives. -/
def InftyNCat.ofFamily {K : SSet.{u}} [SSet.KanComplex K] {E : InftyNCat.{u} n}
    (g : K ⟶ E.obj.core) : ofSpace n K ⟶ E :=
  ⟨(Functor.const _).map g ≫ NUpleSimplicialSpace.coreInclusion E.obj⟩

/-- The inclusion of the space of objects is the identity on objects. -/
theorem comp_coreInclusion_app_zeroIndex {X : NUpleSimplicialSpace.{u} n} {K : SSet.{u}}
    (g : K ⟶ X.core) :
    g ≫ (NUpleSimplicialSpace.coreInclusion X).app (op (zeroIndex n)) = g :=
  (congrArg (g ≫ ·) ((congrArg X.map (Quiver.Hom.unop_inj (funext fun _ =>
    SimplexCategory.isTerminalZero.hom_ext _ _))).trans (X.map_id _))).trans (Category.comp_id g)

/-- **Functors from a space to an `(∞, n)`-category.** In the homotopy category of
`(∞, n)`-categories the morphisms from a space `K` to `E` are the homotopy classes of maps from `K`
to the space of objects of `E`. -/
theorem InftyNCat.exists_equiv_ofFamily {H : Type*} [Category* H] (L : InftyNCat.{u} n ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ k, IsWeakEquivalence (f.hom.app k)] (K : SSet.{u})
    [SSet.KanComplex K] (E : InftyNCat.{u} n) :
    ∃ e : HomotopyClass K E.obj.core ≃ (L.obj (ofSpace n K) ⟶ L.obj E),
      ∀ g, e (HomotopyClass.mk g) = L.map (ofFamily g) := by
  have : L.IsLocalization ((Published3.VogtTheorem.levelwise _).inverseImage
    (FurtherTheorems.TangleHypothesis.toSpaces n)) := ‹L.IsLocalization _›
  obtain ⟨c, hc, -⟩ := Checks.DiagramLocalization.exists_equiv
    FurtherTheorems.TangleHypothesis.isReplete_toSpaces L E
  refine ⟨Equiv.ofBijective (Quot.lift (fun g => L.map (ofFamily g)) ?_) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro g g' ⟨H⟩
    refine (c _).injective ((hc _).trans (Eq.trans ?_ (hc _).symm))
    exact coherentNat.mk_ofNatTrans_eq_of_homotopy (isInitialZeroIndex n) H
      (comp_coreInclusion_app_zeroIndex g).symm (comp_coreInclusion_app_zeroIndex g').symm
  · rintro ⟨g⟩ ⟨g'⟩ h
    have h₁ := HigherFusion.Condensation.homotopyClass_component_congr
      ((hc (ofFamily g)).symm.trans ((congrArg (c _) h).trans (hc (ofFamily g'))))
      (op (zeroIndex n))
    rw [HigherFusion.Condensation.component_ofNatTrans,
      HigherFusion.Condensation.component_ofNatTrans] at h₁
    exact (congrArg HomotopyClass.mk (comp_coreInclusion_app_zeroIndex g)).symm.trans
      (h₁.trans (congrArg HomotopyClass.mk (comp_coreInclusion_app_zeroIndex g')))
  · intro F
    obtain ⟨φ, hφ⟩ := SSet.π₀.mk_surjective (c _ F)
    exact ⟨HomotopyClass.mk (coherentNat.component φ (op (zeroIndex n))),
      (c _).injective ((hc _).trans ((coherentNat.mk_eq_mk_ofNatTrans (isInitialZeroIndex n) φ _
        (comp_coreInclusion_app_zeroIndex _)).symm.trans hφ))⟩

end HigherCat
