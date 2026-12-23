import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.CompositeUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.PartRefinement
import Canon.Lemmas.LanglandsSatake.Convolution.ProductBounds
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamilyConverse

/-!
# Composites with a universal family graded by codimension

Let `g : X ⟶ Y` and `f : Y ⟶ Z` be smooth, let `g_* N` be bounded and in degrees at least `-δ'`
and let `z : g^* V ⟶ N` be a universal family graded by codimension. If `f_*` takes every
cohomology module of `g_* N` to degrees at least `-δ`, then `y ↦ z ∘ g^* y` is a bijection from
the families `f^* W ⟶ V` graded by codimension with shift `δ` to the families `(g ≫ f)^* W ⟶ N`
graded by codimension with shift `δ' + δ`: the parts of the composite refine those of `g` and lie
over those of `f`.

## Main results

* `LanglandsSatake.bijOn_gradedComp_codimensionClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory TopologicalSpace
  Opposite ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

universe v' v'' u' u'' w' w'' e''

/-- The restriction to a part of a family universal among those with given degrees is universal
there. -/
private theorem isIso_homology_part_of_bijOn {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasDerivedCategory.{w'} B] {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C]
    [HasDerivedCategory.{w''} C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {R : DerivedCategory C ⥤ DerivedCategory B}
    (adj : F.mapDerivedCategory ⊣ R) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {V : ι → B} {bV : Bicone V} (hbV : bV.IsBilimit) {N : κ → C} {bN : Bicone N}
    (hbN : bN.IsBilimit) (j : κ → ℤ) (over : κ → ι)
    (z : ∀ n, Abelian.Ext (F.obj bV.pt) bN.pt n) (hz : z ∈ partsClasses bN j (F.obj bV.pt))
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE 0] {b : ℤ}
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsLE b]
    (huniv : ∀ Y : B, Set.BijOn (fun f : Y ⟶ bV.pt => gradedPre (F.map f) z) Set.univ
      (partsClasses bN j (F.obj Y)))
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ (F.map (bV.ι i))).comp (z n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0) (i : ι) :
    IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app (V i) ≫ biproduct.lift
        (fun k : {k // over k = i} => familyPart bN j (gradedPre (F.map (bV.ι i)) z) k.1)))) :=
  isIso_homology_partTarget F adj hbV j over z hoff
    (isIso_homology_of_bijOn (b := b) F adj j hbN z hz huniv) i

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  [CompactSpace X.left] [CompactSpace Y.left]
  (g : X ⟶ Y) [Smooth g.left] (f : Y ⟶ Z) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {V : SheafOfModules.{u} (differentialOperatorSheaf Y)}

set_option maxHeartbeats 800000 in
-- the parts and the adjunctions are compared by unfolding
/-- **Following a universal family graded by codimension is a bijection of such families.** -/
theorem bijOn_gradedComp_codimensionClasses (δ δ' : ℕ)
    (z : ∀ n, Abelian.Ext ((modulePullback g).obj V) N n)
    (hz : z ∈ codimensionClasses g δ' V N)
    (huniv : ∀ U, Set.BijOn (fun a : U ⟶ V => gradedPre ((modulePullback g).map a) z) Set.univ
      (codimensionClasses g δ' U N : Set _))
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsGE (-(δ' : ℤ))] {b : ℤ}
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsLE b]
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj N))))).IsGE (-(δ : ℤ)))
    (W : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (γ : (modulePullback (g ≫ f)).obj W ⟶ (modulePullback g).obj ((modulePullback f).obj W))
    [IsIso γ] :
    Set.BijOn (fun y => gradedPre γ (gradedComp (gradedMap (modulePullback g) y) z))
      (codimensionClasses f δ W V : Set _) (codimensionClasses (g ≫ f) (δ' + δ) W N : Set _) := by
  classical
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf X)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  have := (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves
  let F := (transferBimodule g).sheafTensorOnSheaves
  let F₁ := (transferBimodule f).sheafTensorOnSheaves
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (modulePullback g))
  have : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (modulePullback g))
  let adj₀ : F ⊣ (transferBimodule g).sheafHom := (transferBimodule g).sheafTensorAdjunction
  let adj := adj₀.mapDerivedCategory
  let : (kInjectiveDerived (transferBimodule g).sheafHom).CommShift ℤ :=
    adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  let adj₁₀ : F₁ ⊣ (transferBimodule f).sheafHom := (transferBimodule f).sheafTensorAdjunction
  let adj₁ := adj₁₀.mapDerivedCategory
  let : (kInjectiveDerived (transferBimodule f).sheafHom).CommShift ℤ :=
    adj₁.rightAdjointCommShift ℤ
  have : adj₁.CommShift ℤ := adj₁.commShift_of_leftAdjoint ℤ
  have : (kInjectiveDerived (transferBimodule f).sheafHom).IsTriangulated :=
    adj₁.isTriangulated_rightAdjoint
  let : Fintype (PartIndex g) := @Fintype.ofFinite _ (finite_partIndex g)
  let : Fintype (PartIndex f) := @Fintype.ofFinite _ (finite_partIndex f)
  let : Fintype (CompPartIndex g f) := @Fintype.ofFinite _ (finite_compPartIndex g f)
  let over := compPartOver g f
  let Vp : PartIndex f → SheafOfModules.{u} (differentialOperatorSheaf Y) := fun i =>
    (extendFromOpen (relativeDimensionPart f i.1) (differentialOperatorSheaf Y)).obj V
  let Np : CompPartIndex g f → SheafOfModules.{u} (differentialOperatorSheaf X) := fun p =>
    (extendFromOpen (compPart g f p.1) (differentialOperatorSheaf X)).obj N
  let bV : Bicone Vp := partBicone (isClosed_relativeDimensionIndex f)
    (pairwise_disjoint_relativeDimensionIndex f) V
  let bN : Bicone Np := partBicone (fun p : CompPartIndex g f => isClosed_compPart g f p.1)
    (pairwise_disjoint_compPart g f) N
  let d : PartIndex f → ℤ := fun i => i.1 - δ
  let j : CompPartIndex g f → ℤ := fun p => p.1.1 - δ'
  have hcover : ∀ {A B : Over (Spec (CommRingCat.of k))} [Smooth A.hom] [Smooth B.hom] (h : A ⟶ B),
      ⨆ a : PartIndex h, relativeDimensionPart h a.1 = ⊤ := fun h => by
    refine top_le_iff.1 ((iSup_relativeDimensionPart h).ge.trans (iSup_le fun i => ?_))
    by_cases hi : relativeDimensionPart h i = ⊥
    · exact hi.le.trans bot_le
    · exact le_iSup (fun a : PartIndex h => relativeDimensionPart h a.1) ⟨i, hi⟩
  have hbV : bV.IsBilimit := isBilimitPartBicone _ _ (hcover f) V
  have hbN : bN.IsBilimit := isBilimitPartBicone _ _ (iSup_compPart g f) N
  -- the families of `g` are those with the degrees `j` on the finer parts
  have hset : ∀ (U) (x : ∀ n, Abelian.Ext ((modulePullback g).obj U) N n),
      x ∈ codimensionClasses g δ' U N ↔ x ∈ partsClasses bN j ((modulePullback g).obj U) :=
    fun U x => (mem_codimensionClasses_iff_partsClasses (f := g) (δ := δ') (M := U) (N := N)
      (x := x)).trans (mem_partsClasses_partBicone_refine _ _ (hcover g) _ _ (iSup_compPart g f)
        (compPartUnder g f) (fun i => (part_eq_sup_compPart g f i).trans (by
          simp only [Finset.sup_eq_iSup, Finset.mem_filter, Finset.mem_univ, true_and]))
        fun _ => rfl)
  have := isGE_kInjectiveDerived_compParts g f N (δ' : ℤ)
  have := isLE_kInjectiveDerived_compParts g f N (δ' : ℤ) b
  have hu : ∀ U, Set.BijOn (fun a : U ⟶ bV.pt => gradedPre (F.map a) z) Set.univ
      (partsClasses bN j (F.obj U) : Set (∀ n, Abelian.Ext (F.obj U) bN.pt n)) := fun U =>
    ⟨fun a ha => (hset U _).1 ((huniv U).mapsTo ha), (huniv U).injOn,
      fun x hx => (huniv U).surjOn ((hset U x).2 hx)⟩
  -- the projections of the parts of `f` commute with `z`
  have hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ (F.map (bV.ι i))).comp (z n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0 := fun i k hki n => by
    have hW : IsClosed (g.left ⁻¹ᵁ relativeDimensionPart f i.1 : Set X.left) :=
      (isClosed_relativeDimensionPart f i.1).preimage g.left.continuous
    refine comp_part_eq_zero_of_commutes (F.map (bV.ι i)) (F.map (bV.π i ≫ bV.ι i))
      ((F.map_comp _ _).symm.trans (congrArg F.map (by simp)))
      ((clopenProjection _ hW).app N) (bN.π k) ?_ (z n) ?_
    · change (clopenProjection _ hW).app N ≫ (extendFromOpenUnit (compPart g f k.1) _).app N = 0
      rw [← clopenProjection_unit (isClosed_compPart g f k.1) N, ← Category.assoc,
        ← NatTrans.comp_app, clopenProjection_comp,
        clopenProjection_congr (inf_comm _ _ |>.trans (compPart_inf_preimage_eq_bot g f hki)) _
          (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
      exact zero_comp
    · refine Eq.trans ?_ (mk₀_clopenProjection_comp hW (z n))
      exact congrArg (fun t => (Abelian.Ext.mk₀ t).comp (z n) (zero_add n))
        (sheafTensorOnSheaves_map_clopenProjection (transferBimodule g)
          (isClosed_relativeDimensionPart f i.1) hW V)
  have hX : ∀ (i : PartIndex f) (q : ℤ), 1 ≤ q →
      ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj
        ((homologyFunctor _ q).obj ((kInjectiveDerived (transferBimodule g).sheafHom).obj
          (partTarget j over Np i))))).IsGE (d i) := fun i q _ => by
    obtain ⟨e⟩ := nonempty_homology_compParts_iso g f N (δ' : ℤ) q
    have := hq (q - δ')
    have h := isGE_kInjectiveDerived_homology_partTarget g f N (δ : ℤ) (δ' : ℤ) i q
      (TStructure.t.isGE_of_iso ((directImage f).mapIso ((singleFunctor _ 0).mapIso e.symm)) _)
    exact h
  have hb := (bijOn_gradedPre_iso (bN := bN) (fun k => j k + d (over k)) γ).comp
    (bijOn_gradedComp_partsClasses F₁ adj₁ F adj hbV d hbN j over z ((hset V z).1 hz) hoff
      (fun i => isGE_obj_partTarget _ j over i _ 0) (b + δ')
      (fun i => isLE_obj_partTarget _ j over i _ (b + δ')) hX
      (isIso_homology_part_of_bijOn (b := b + δ') F adj hbV hbN j over z ((hset V z).1 hz) hu
        hoff) W)
  have hd : ∀ y : ∀ n, Abelian.Ext ((modulePullback f).obj W) V n,
      y ∈ codimensionClasses f δ W V ↔ y ∈ partsClasses bV d ((modulePullback f).obj W) :=
    fun y => mem_codimensionClasses_iff_partsClasses (f := f) (δ := δ) (M := W) (N := V) (x := y)
  have hc : ∀ x : ∀ n, Abelian.Ext ((modulePullback (g ≫ f)).obj W) N n,
      x ∈ codimensionClasses (g ≫ f) (δ' + δ) W N ↔
        x ∈ partsClasses bN (fun k => j k + d (over k)) ((modulePullback (g ≫ f)).obj W) :=
    fun x => mem_codimensionClasses_comp_iff g f
  exact ⟨fun y hy => (hc _).2 (hb.mapsTo ((hd y).1 hy)),
    fun y hy y' hy' e => hb.injOn ((hd y).1 hy) ((hd y').1 hy') e,
    fun x hx => by
      obtain ⟨y, hy, e⟩ := hb.surjOn ((hc x).1 hx)
      exact ⟨y, (hd y).2 hy, e⟩⟩

end LanglandsSatake

end
