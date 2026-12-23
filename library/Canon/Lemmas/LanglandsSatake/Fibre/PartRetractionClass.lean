import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass

/-!
# The class of a closed subscheme inside an open and closed part

Let `g : Z ⟶ V` be a closed immersion into an open and closed part on which `p : V ⟶ W` has
relative dimension `d`, with `g ≫ p` a closed immersion.  Direct image from the part is exact and
right adjoint to restriction, so the natural classes `τ_M ∈ Ext^d(p^* (g ≫ p)_* M, g_* M)` of the
part give such classes on `V`, with the same universal property.

## Main results

* `LanglandsSatake.bijective_unit_comp_mapExactFunctor`: classes along adjoint exact functors.
* `LanglandsSatake.exists_retractionClass_of_part`
-/

noncomputable section

universe u w w' w'' v v' v'' u' u'' u₀ v₀

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  CategoryTheory.Abelian

namespace LanglandsSatake

section Adjoint

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C] [EnoughInjectives C]
  {D : Type u''} [Category.{v''} D] [Abelian D] [HasExt.{w''} D] [EnoughInjectives D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : D ⥤ C} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)

/-- **Classes along adjoint exact functors.** -/
theorem bijective_unit_comp_mapExactFunctor (A : C) (B : D) (n : ℕ) :
    Function.Bijective fun z : Ext (F.obj A) B n =>
      (Ext.mk₀ (adj.unit.app A)).comp (z.mapExactFunctor G) (zero_add n) := by
  have := comp_preservesFiniteLimits G F
  have := comp_preservesFiniteColimits G F
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  have hη : ∀ {X Y : C} (x : Ext X Y n), (Ext.mk₀ (adj.unit.app X)).comp
      ((x.mapExactFunctor F).mapExactFunctor G) (zero_add n) =
        x.comp (Ext.mk₀ (adj.unit.app Y)) (add_zero n) := fun x => by
    have h := ExtExternal.mapExactFunctor_naturality adj.unit x
    rw [mapExactFunctor_id_of_enoughInjectives, ExtAction.mapExactFunctor_comp_functor F G] at h
    exact h.symm
  have hε : ∀ {X Y : D} (x : Ext X Y n), (Ext.mk₀ (adj.counit.app X)).comp x (zero_add n) =
      ((x.mapExactFunctor G).mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app Y))
        (add_zero n) := fun x => by
    have h := ExtExternal.mapExactFunctor_naturality adj.counit x
    rw [mapExactFunctor_id_of_enoughInjectives, ExtAction.mapExactFunctor_comp_functor G F] at h
    exact h.symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (x.mapExactFunctor F).comp
    (Ext.mk₀ (adj.counit.app B)) (add_zero n), fun z => ?_, fun x => ?_⟩
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      ← hε, Ext.mk₀_comp_mk₀_assoc]
    erw [adj.left_triangle_components]
    exact Ext.mk₀_id_comp z
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      hη, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    erw [adj.right_triangle_components]
    exact Ext.comp_mk₀_id x

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u₀} [Category.{v₀} B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
  {P : A ⥤ C} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {P' : A ⥤ D} [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  (κ : P ⋙ F ≅ P') (H : B ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {T : B ⥤ C} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {T' : B ⥤ D} [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  (c : T' ⋙ G ≅ T) {d : ℕ}

include adj κ c in
/-- **Universal classes move along adjoint exact functors**: natural classes that commute up to
sign with those of short exact sequences and are universal out of the values of `P'` give such
classes out of the values of `P`. -/
theorem exists_universalClass_of_adjunction
    (h : ∃ τ : ∀ M : B, Ext (P'.obj (H.obj M)) (T'.obj M) d,
      (∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (P'.map (H.map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ (T'.map f)) (add_zero d)) ∧
      (∀ {S : ShortComplex B} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor H).mapExactFunctor P').comp (τ S.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor T') rfl) ∧
      ∀ (O : A) (M : B) (m l : ℕ) (hl : m + d = l), Function.Bijective
        fun y : Ext O (H.obj M) m => (y.mapExactFunctor P').comp (τ M) hl) :
    ∃ τ : ∀ M : B, Ext (P.obj (H.obj M)) (T.obj M) d,
      (∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ (T.map f)) (add_zero d)) ∧
      (∀ {S : ShortComplex B} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ S.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor T) rfl) ∧
      ∀ (O : A) (M : B) (m l : ℕ) (hl : m + d = l), Function.Bijective
        fun y : Ext O (H.obj M) m => (y.mapExactFunctor P).comp (τ M) hl := by
  obtain ⟨τ, hτ, hτs, hτb⟩ := h
  have := comp_preservesFiniteLimits P' G
  have := comp_preservesFiniteColimits P' G
  have := comp_preservesFiniteLimits T' G
  have := comp_preservesFiniteColimits T' G
  let σ : P ⟶ P' ⋙ G :=
    { app := fun X => adj.unit.app (P.obj X) ≫ G.map (κ.hom.app X)
      naturality := fun X Y f => by
        have h := κ.hom.naturality f
        have h' := adj.unit.naturality (P.map f)
        dsimp at h h' ⊢
        rw [Category.assoc, ← G.map_comp, ← h, G.map_comp, reassoc_of% h'] }
  have hσ : ∀ {X Y : A} {n : ℕ} (x : Ext X Y n),
      (x.mapExactFunctor P).comp (Ext.mk₀ (σ.app Y)) (add_zero n) =
        (Ext.mk₀ (σ.app X)).comp ((x.mapExactFunctor P').mapExactFunctor G) (zero_add n) :=
    fun x => by
      rw [← ExtAction.mapExactFunctor_comp_functor P' G x]
      exact ExtExternal.mapExactFunctor_naturality σ x
  have hc : ∀ {X Y : B} {n : ℕ} (x : Ext X Y n),
      ((x.mapExactFunctor T').mapExactFunctor G).comp (Ext.mk₀ (c.hom.app Y)) (add_zero n) =
        (Ext.mk₀ (c.hom.app X)).comp (x.mapExactFunctor T) (zero_add n) :=
    fun x => by
      rw [← ExtAction.mapExactFunctor_comp_functor T' G x]
      exact ExtExternal.mapExactFunctor_naturality c.hom x
  let τ₁ : ∀ M : B, Ext (P.obj (H.obj M)) (T.obj M) d := fun M =>
    (Ext.mk₀ (σ.app (H.obj M))).comp (((τ M).mapExactFunctor G).comp (Ext.mk₀ (c.hom.app M))
      (add_zero d)) (zero_add d)
  have key : ∀ {X : A} {M : B} {m l : ℕ} (hl : m + d = l) (y : Ext X (H.obj M) m),
      (y.mapExactFunctor P).comp (τ₁ M) hl = (Ext.mk₀ (σ.app X)).comp
        ((((y.mapExactFunctor P').comp (τ M) hl).mapExactFunctor G).comp
          (Ext.mk₀ (c.hom.app M)) (add_zero l)) (zero_add l) := fun hl y => by
    simp only [τ₁]
    rw [← Ext.comp_assoc_of_second_deg_zero, hσ, Ext.mapExactFunctor_comp,
      Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc _ _ _ (zero_add _) hl (by omega)]
  refine ⟨τ₁, fun {M N} f => ?_, fun {S} hS => ?_, fun O M m l hl => ?_⟩
  · have h1 := key (zero_add d) (Ext.mk₀ (H.map f))
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, hτ, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero] at h1
    refine h1.trans ?_
    simp only [τ₁]
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀]
    rw [show G.map (T'.map f) ≫ c.hom.app N = c.hom.app M ≫ T.map f from c.hom.naturality f]
  · rw [key, hτs]
    have hz : ∀ {X Y : D} {n : ℕ} (a : ℤ) (x : Ext X Y n),
        (a • x).mapExactFunctor G = a • x.mapExactFunctor G := fun a x =>
      map_zsmul (G.mapExtAddHom _ _ _) a x
    rw [hz, Ext.mapExactFunctor_comp]
    have hl : ∀ {X Y Z : C} {i j l : ℕ} (a : ℤ) (x : Ext X Y i) (y : Ext Y Z j) (h : i + j = l),
        (a • x).comp y h = a • x.comp y h := fun a x y h =>
      map_zsmul ((Ext.bilinearComp _ _ _ _ _ _ h).flip y) a x
    have hr : ∀ {X Y Z : C} {i j l : ℕ} (a : ℤ) (x : Ext X Y i) (y : Ext Y Z j) (h : i + j = l),
        x.comp (a • y) h = a • x.comp y h := fun a x y h =>
      map_zsmul (Ext.bilinearComp _ _ _ _ _ _ h x) a y
    rw [hl, hr]
    refine congrArg _ ?_
    simp only [τ₁]
    rw [Ext.comp_assoc_of_third_deg_zero, hc, ← Ext.comp_assoc_of_second_deg_zero,
      ← Ext.comp_assoc _ _ _ (zero_add d) rfl (by omega)]
  · have hcomp : (fun y : Ext O (H.obj M) m => (y.mapExactFunctor P).comp (τ₁ M) hl) =
        (fun z => z.comp (Ext.mk₀ (c.hom.app M)) (add_zero l)) ∘
          (fun z : Ext (F.obj (P.obj O)) (T'.obj M) l =>
            (Ext.mk₀ (adj.unit.app (P.obj O))).comp (z.mapExactFunctor G) (zero_add l)) ∘
            (fun z => (Ext.mk₀ (κ.hom.app O)).comp z (zero_add l)) ∘
              fun y : Ext O (H.obj M) m => (y.mapExactFunctor P').comp (τ M) hl := by
      funext y
      simp only [Function.comp_apply]
      rw [key, Ext.mapExactFunctor_comp _ (Ext.mk₀ _), Ext.mapExactFunctor_mk₀,
        Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]
    rw [hcomp]
    have hpost : Function.Bijective fun z : Ext (P.obj O) ((T' ⋙ G).obj M) l =>
        z.comp (Ext.mk₀ (c.hom.app M)) (add_zero l) := Function.bijective_iff_has_inverse.2
      ⟨fun z => z.comp (Ext.mk₀ (c.inv.app M)) (add_zero l),
        fun z => by simp [Ext.comp_assoc_of_second_deg_zero],
        fun z => by simp [Ext.comp_assoc_of_second_deg_zero]⟩
    have hpre : Function.Bijective fun z : Ext (P'.obj O) (T'.obj M) l =>
        (Ext.mk₀ (κ.hom.app O)).comp z (zero_add l) := Function.bijective_iff_has_inverse.2
      ⟨fun z => (Ext.mk₀ (κ.inv.app O)).comp z (zero_add l), fun z => by simp, fun z => by simp⟩
    exact hpost.comp ((bijective_unit_comp_mapExactFunctor adj _ _ l).comp
      (hpre.comp (hτb O M m l hl)))

end Adjoint

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Z V W : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth V.hom] [Smooth W.hom]
  (g : Z ⟶ V) [IsClosedImmersion g.left] (p : V ⟶ W) (h : Z ⟶ W) [IsClosedImmersion h.left]
  (d : ℕ) [PreservesFiniteLimits (transferBimodule p).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule p).sheafTensorOnSheaves]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [PreservesFiniteLimits (pushforwardDModule h)] [PreservesFiniteColimits (pushforwardDModule h)]

/-- **The retraction classes of an open and closed part.**  Natural classes
`τ_M ∈ Ext^d(p^* h_* M, g_* M)` for `h = g ≫ p`, when `g` lands in an open and closed part on
which `p` has relative dimension `d`, commuting with classes of short exact sequences up to
`(-1)^d`, through which every class into `g_* M` out of an inverse image factors uniquely. -/
theorem exists_retractionClass_of_part (hh : g ≫ p = h) {U : V.left.Opens}
    (hU : IsClosed (U : Set V.left)) (hgU : Set.range g.left ⊆ U)
    (hd : SmoothOfRelativeDimension d (U.ι ≫ p.left)) :
    ∃ τ : ∀ M, Ext ((transferBimodule p).sheafTensorOnSheaves.obj ((pushforwardDModule h).obj M))
        ((pushforwardDModule g).obj M) d,
      (∀ {M N} (f : M ⟶ N), (Ext.mk₀ ((transferBimodule p).sheafTensorOnSheaves.map
          ((pushforwardDModule h).map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero d)) ∧
      (∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf Z))} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor (pushforwardDModule h)).mapExactFunctor
            (transferBimodule p).sheafTensorOnSheaves).comp (τ S.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor (pushforwardDModule g)) rfl) ∧
      ∀ (O : SheafOfModules.{u} (differentialOperatorSheaf W))
        (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) (m l : ℕ) (hl : m + d = l),
        Function.Bijective fun y : Ext O ((pushforwardDModule h).obj M) m =>
          (y.mapExactFunctor (transferBimodule p).sheafTensorOnSheaves).comp (τ M) hl := by
  let V' : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ V.hom)
  let j : V' ⟶ V := Over.homMk U.ι
  have : Smooth V'.hom := inferInstanceAs (Smooth (U.ι ≫ V.hom))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsClosedImmersion j.left :=
    IsClosedImmersion.of_isPreimmersion U.ι (by rw [Scheme.Opens.range_ι]; exact hU)
  let g₀ : Z.left ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι g.left (hgU.trans U.range_ι.ge)
  have hg₀ : g₀ ≫ U.ι = g.left := IsOpenImmersion.lift_fac _ _ _
  let g' : Z ⟶ V' := Over.homMk g₀ (by
    show g₀ ≫ U.ι ≫ V.hom = Z.hom
    rw [reassoc_of% hg₀, Over.w])
  have hgj : g' ≫ j = g := Over.OverMorphism.ext hg₀
  have : IsClosedImmersion (g₀ ≫ U.ι) := hg₀.symm ▸ ‹IsClosedImmersion g.left›
  have : IsClosedImmersion g'.left := IsClosedImmersion.of_comp g₀ U.ι
  have : SmoothOfRelativeDimension d (j ≫ p).left := hd
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g'
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g'
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion j
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion j
  let adj : restrictDModules j ⊣ pushforwardDModule j :=
    (restrictDModulesAdjunction j).ofNatIsoRight (pushforwardDModuleOpenIso j).symm
  let κ : (transferBimodule p).sheafTensorOnSheaves ⋙ restrictDModules j ≅
      (transferBimodule (j ≫ p)).sheafTensorOnSheaves :=
    Functor.isoWhiskerLeft _ (sheafTensorTransferIso j).symm ≪≫
      (transferPullbackCompareIso j p rfl).symm
  have := comp_preservesFiniteLimits (transferBimodule p).sheafTensorOnSheaves (restrictDModules j)
  have := comp_preservesFiniteColimits (transferBimodule p).sheafTensorOnSheaves
    (restrictDModules j)
  have : PreservesFiniteLimits (transferBimodule (j ≫ p)).sheafTensorOnSheaves :=
    preservesFiniteLimits_of_natIso κ
  have : PreservesFiniteColimits (transferBimodule (j ≫ p)).sheafTensorOnSheaves :=
    preservesFiniteColimits_of_natIso κ
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso g' j
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V')
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf W)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Z)
  exact exists_universalClass_of_adjunction adj κ (pushforwardDModule h)
    (c ≪≫ eqToIso (by rw [hgj]))
    (exists_retractionClass g' (j ≫ p) h d (by rw [← Category.assoc, hgj, hh]))

end LanglandsSatake

end
