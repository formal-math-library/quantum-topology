import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneSystem
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExtComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RepresentedSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Twist
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf

/-!
# Extensions of the constant sheaf of rank one

Let `K` be the constant sheaf of rank one on a quotient stack, with a unit `u` by which the
Frobenius automorphism acts. Then the functor `Ext^j(K, L)` of a complex `L` is its cohomology in
degree `j`, twisted by the inverse of `u`.

## Main results

* `WebsterWilliamson.Adic.nonempty_extSystem_rankOneSystem_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {V K L : Sheaf J (ModuleCat.{0} R)} (p : V ⟶ K) [Epi p] {n : C → ℕ}

/-- Let numbers `n Y` kill the sections of `L`. Let `K` be a quotient of `V`, where the sections
that vanish in `K` are multiples of `n Y`. Then the maps from the restriction of `K` to `L` are
those from the restriction of `V`. -/
theorem bijective_extendedRestriction_comp
    (hp : ∀ Y (s : V.obj.obj (op Y)), p.hom.app (op Y) s = 0 → ∃ s', s = n Y • s')
    (hL : ∀ Y (s : L.obj.obj (op Y)), n Y • s = 0) (X : C) : Function.Bijective
      fun f : ((extendedRestriction J R).obj X).obj K ⟶ L ↦
        ((extendedRestriction J R).obj X).map p ≫ f := by
  let E := (extendedRestriction J R).obj X
  refine ⟨fun f g h ↦ (cancel_epi (E.map p)).1 h, fun f ↦ ?_⟩
  have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
  have hE := hS.map E
  have hf : E.map (kernel.ι p) ≫ f = 0 := by
    refine (restrictedMapsEquiv X _ L).map_eq_zero_iff.1 (NatTrans.ext (funext fun Y ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
    refine (restrictedApp_extendedRestriction_map (kernel.ι p) f Y.unop.hom s).trans ?_
    obtain ⟨s', hs'⟩ := hp Y.unop.left ((kernel.ι p).hom.app (op Y.unop.left) s)
      congr(($(kernel.condition p)).hom.app (op Y.unop.left) s)
    rw [hs', map_nsmul, hL]
    rfl
  have : Epi ((ShortComplex.mk (kernel.ι p) p (kernel.condition p)).map E).g :=
    inferInstanceAs (Epi (E.map p))
  exact ⟨hE.desc f hf, hE.g_desc f hf⟩

end

open QuotientStack FurtherNotions.WebsterWilliamson Charts

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

variable (S F) in
/-- The constant sheaf with values in the quotients by the powers of `ℓ`, as a quotient of the
constant sheaf with values in the ring. -/
def toQuotientSheaf (ℓ : ℕ) (u : Rˣ) : valueSheaf S F u ⟶
    locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) ∅ :=
  ⟨{ app p := ModuleCat.ofHom (LocallyConstant.mapₗ R
        ((toQuotients ℓ R).app (op p.unop.level)).hom)
     naturality p q f := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ LocallyConstant.ext fun P ↦ by
      let s' : LocallyConstant (p.unop.locus ∅) R := s
      let x := s' (Chart.locusMap ∅ f.unop P)
      have h₁ := valueMap_scalarAut (M := constantValues R) u f.unop x
      have h₂ := valueMap_scalarAut (M := adicQuotients ℓ R) u f.unop ((toQuotients ℓ R).app _ x)
      exact (congrArg ((toQuotients ℓ R).app (op q.unop.level)) h₁).trans
        ((map_smul ((toQuotients ℓ R).app (op q.unop.level)).hom _ x).trans h₂.symm) }⟩

theorem surjective_toQuotientSheaf (ℓ : ℕ) (u : Rˣ) (p : Chart S F) :
    Function.Surjective ((toQuotientSheaf S F ℓ u).hom.app (op p)) := fun s ↦
  let s' : LocallyConstant (p.locus ∅) ((adicQuotients ℓ R).obj (op p.level)) := s
  ⟨s'.map (Function.surjInv (Submodule.mkQ_surjective _)), LocallyConstant.ext fun _ ↦
    Function.surjInv_eq (Submodule.mkQ_surjective _) _⟩

theorem exists_smul_of_toQuotientSheaf {ℓ : ℕ} {u : Rˣ} {p : Chart S F}
    (s : (valueSheaf S F u).obj.obj (op p)) (hs : (toQuotientSheaf S F ℓ u).hom.app (op p) s = 0) :
    ∃ s', s = ℓ ^ p.level • s' := by
  let t : LocallyConstant (p.locus (∅ : Set (SemiInvariant S))) R := s
  have h (P) : ∃ r : R, t P = ℓ ^ p.level • r := by
    have h : Ideal.Quotient.mk (Ideal.span {(ℓ : R)} ^ p.level) (t P) = 0 := DFunLike.congr_fun
      (F := LocallyConstant (p.locus (∅ : Set (SemiInvariant S))) (R ⧸ _)) hs P
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [hr, nsmul_eq_mul, Nat.cast_pow]⟩
  exact ⟨(t.map (Function.invFun fun r : R ↦ ℓ ^ p.level • r) :), LocallyConstant.ext fun P ↦
    (Function.invFun_eq (f := fun r : R ↦ ℓ ^ p.level • r) ((h P).imp fun _ h ↦ h.symm)).symm⟩

end

namespace Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (u : (IntegerRing E)ˣ)

variable (S F) in
/-- The constant sheaf of rank one on the charts. -/
def chartRankOneIso : locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅ ≅
    (chartSheaf S F E).obj (rankOneSystem S F u) :=
  (toSystem S F (IntegerRing E)).asEquivalence.unitIso.app _ ≪≫
    (toSystem S F (IntegerRing E)).inv.mapIso (toSystemConstantIso _)

variable (S F) in
/-- The constant sheaf of rank one on the charts, as a quotient of the constant sheaf with values in
the ring. -/
def toRankOneSheaf : valueSheaf S F u ⟶ (chartSheaf S F E).obj (rankOneSystem S F u) :=
  toQuotientSheaf S F ℓ u ≫ (chartRankOneIso S F u).hom

instance : Epi (toRankOneSheaf S F u) := by
  have : Presheaf.IsLocallySurjective (etaleTopology S F) (toQuotientSheaf S F ℓ u).hom :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun p ↦ surjective_toQuotientSheaf ℓ u p.unop
  have : Epi (toQuotientSheaf S F ℓ u) := (Sheaf.isLocallySurjective_iff_epi' _ _).1 this
  exact inferInstanceAs (Epi (_ ≫ _))

theorem exists_smul_of_toRankOneSheaf {p : Chart S F} (s : (valueSheaf S F u).obj.obj (op p))
    (hs : (toRankOneSheaf S F u).hom.app (op p) s = 0) : ∃ s', s = ℓ ^ p.level • s' := by
  refine exists_smul_of_toQuotientSheaf s ?_
  have h := congr(($((chartRankOneIso S F u).hom_inv_id)).hom.app (op p)
    ((toQuotientSheaf S F ℓ u).hom.app (op p) s))
  exact h.symm.trans ((congrArg ((chartRankOneIso S F u).inv.hom.app (op p)) hs).trans (map_zero _))

variable (S F) in
/-- The section `1` of the restriction of the constant sheaf to a chart. -/
def chartUnit (X : Chart S F) : ((chartSheaf S F E).obj (((chartRestriction S F E).obj X).obj
    (rankOneSystem S F u))).obj.obj (op X) :=
  ((chartSheafSquare X).hom.app (rankOneSystem S F u)).hom.app (op X)
    ((((extendedRestriction _ _).obj X).map (toRankOneSheaf S F u)).hom.app (op X)
      (restrictedUnit u X))

/-- The maps from the restriction of the constant sheaf of rank one to a chart are the sections. -/
theorem bijective_chartUnit (X : Chart S F) (I : ModuleSystem S F E) : Function.Bijective
    fun f : ((chartRestriction S F E).obj X).obj (rankOneSystem S F u) ⟶ I ↦
      ((chartSheaf S F E).map f).hom.app (op X) (chartUnit S F u X) := by
  have h₁ := (Functor.FullyFaithful.ofFullyFaithful (chartSheaf S F E)).map_bijective
    (((chartRestriction S F E).obj X).obj (rankOneSystem S F u)) I
  have h₂ : Function.Bijective fun g : (chartSheaf S F E).obj (((chartRestriction S F E).obj X).obj
      (rankOneSystem S F u)) ⟶ (chartSheaf S F E).obj I ↦
        (chartSheafSquare X).hom.app (rankOneSystem S F u) ≫ g :=
    (((chartSheafSquare X).app (rankOneSystem S F u)).homFromEquiv
      (Z := (chartSheaf S F E).obj I)).symm.bijective
  have h₃ := bijective_extendedRestriction_comp (L := (chartSheaf S F E).obj I)
    (n := fun Y : Chart S F ↦ ℓ ^ Y.level) (toRankOneSheaf S F u)
      (fun Y s ↦ exists_smul_of_toRankOneSheaf u s) (isModule_toSystem_iff.1
        ((IsModule ℓ).prop_of_iso ((toSystem S F (IntegerRing E)).asEquivalence.counitIso.symm.app
          I.obj) I.property)) X
  exact (bijective_restrictedUnit u X _).comp (h₃.comp (h₂.comp h₁))

theorem map_chartUnit {X Y : Chart S F} (a : X ⟶ Y) :
    ((chartSheaf S F E ⋙ unitTwist S F u⁻¹).obj (((chartRestriction S F E).obj Y).obj
      (rankOneSystem S F u))).obj.map a.op (chartUnit S F u Y) =
        ((chartSheaf S F E ⋙ unitTwist S F u⁻¹).map (((chartRestriction S F E).map a).app
          (rankOneSystem S F u))).hom.app (op X) (chartUnit S F u X) := by
  let E' := extendedRestriction (etaleTopology S F) (IntegerRing E)
  let φ (X : Chart S F) := (E'.obj X).map (toRankOneSheaf S F u) ≫
    (chartSheafSquare X).hom.app (rankOneSystem S F u)
  have h₁ := congr($(((unitTwist S F u⁻¹).map (φ Y)).hom.naturality a.op) (restrictedUnit u Y))
  have h₂ := congrArg ((φ Y).hom.app (op X)) (map_restrictedUnit u a)
  have h₃ : (E'.map a).app (valueSheaf S F u) ≫ φ Y = φ X ≫ (chartSheaf S F E).map
      (((chartRestriction S F E).map a).app (rankOneSystem S F u)) := by
    have h₄ := (E'.map a).naturality (toRankOneSheaf S F u)
    have h₅ := congr_app (chartSheafSquare_naturality a) (rankOneSystem S F u)
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h₄.symm).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) h₅).trans (Category.assoc ..).symm)))
  exact h₁.symm.trans (h₂.trans congr(($h₃).hom.app (op X) (restrictedUnit u X)))

/-- For the constant sheaf `K` of rank one on which the Frobenius automorphism acts by a unit `u`,
the functor `Ext^j(K, L)` of `L` is the cohomology in degree `j`, twisted by the inverse of `u`. -/
theorem nonempty_extSystem_rankOneSystem_iso (j : ℤ) :
    Nonempty ((extSystem S F E j).obj (op ((Plus.singleFunctor _ 0).obj (rankOneSystem S F u))) ≅
      Plus.homologyFunctor _ j ⋙ ObjectProperty.ι _ ⋙ Weil.unitTwist S F u⁻¹) := by
  have : (unitTwist S F u⁻¹).IsEquivalence := (unitTwistEquivalence S F u⁻¹).isEquivalence_functor
  let T := toSystem S F (IntegerRing E)
  have : (unitTwist S F u⁻¹).Linear (IntegerRing E) := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨i⟩ := nonempty_mapsSheaf_represented_iso (E := chartRestriction S F E)
    (T := chartSheaf S F E ⋙ unitTwist S F u⁻¹) (e := chartUnit S F u) (bijective_chartUnit u)
      (map_chartUnit u)
  let H := Plus.homologyFunctor (ModuleSystem S F E)
  exact ⟨Functor.isoWhiskerLeft (shiftFunctor _ j) (Functor.isoWhiskerRight i T) ≪≫
    Functor.isoWhiskerRight ((H 0).shiftIso j 0 j (add_zero j)) (chartSheaf S F E ⋙
      unitTwist S F u⁻¹ ⋙ T) ≪≫
    Functor.isoWhiskerLeft (H j ⋙ chartSheaf S F E) (toSystemTwistIso u⁻¹) ≪≫
    Functor.isoWhiskerLeft (H j ⋙ ObjectProperty.ι _) (Functor.isoWhiskerRight
      T.asEquivalence.counitIso (Weil.unitTwist S F u⁻¹))⟩

end Adic

end WebsterWilliamson
