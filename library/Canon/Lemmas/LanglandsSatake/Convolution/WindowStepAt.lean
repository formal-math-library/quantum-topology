/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.LanglandsSatake.Convolution.StepClasses
import Canon.Lemmas.LanglandsSatake.Convolution.WindowStepLevel

/-!
# The normalised step for universal classes of a window

Universal classes of a product with a module whose lift is that of delta, graded by codimension,
are universal classes into the products with the lift of delta.  So one natural comparison of the
product with the inclusion of windows makes them, followed by one class into the point, move a
class raised by a fundamental class to the product of one nonzero class and the class.

## Main results

* `LanglandsSatake.exists_windowStep_at`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

section Formal

universe w w₁ w₂ w₃ v v₁ v₂ u' u₁ u₂

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasExt.{w₁} D] [EnoughInjectives D]
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A family followed by an isomorphism vanishes only where the family does. -/
theorem eq_zero_of_gradedPost_eq_zero {A B B' : D} (i : B ≅ B') {x : ∀ n, Ext.{w₁} A B n}
    {n : ℕ} (h : gradedPost x i.hom n = 0) : x n = 0 := by
  rw [← Ext.comp_mk₀_id (x n), ← i.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun y => Ext.comp y _ _) h).trans (Ext.zero_comp _ _ _ _ _)

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A family preceded by an isomorphism vanishes only where the family does. -/
theorem eq_zero_of_gradedPre_eq_zero {A A' B : D} (g : A ⟶ A') [IsIso g]
    {x : ∀ n, Ext.{w₁} A' B n} {n : ℕ} (h : gradedPre g x n = 0) : x n = 0 := by
  have h' := congrArg (fun y => (Ext.mk₀ (inv g)).comp y (zero_add n)) h
  simpa [gradedPre, Ext.mk₀_comp_mk₀_assoc] using h'

omit [EnoughInjectives D] [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A natural family of classes followed by a natural isomorphism is natural, degree by degree. -/
theorem natural_gradedPost {S S' N N' M M' : D} {a : S ⟶ S'} {x : ∀ n, Ext.{w₁} S N n}
    {x' : ∀ n, Ext.{w₁} S' N' n} {b : N ⟶ N'} (h : gradedPre a x' = gradedPost x b) {i : N ⟶ M}
    {i' : N' ⟶ M'} {b' : M ⟶ M'} (sq : b ≫ i' = i ≫ b') (n : ℕ) :
    (Ext.mk₀ a).comp (gradedPost x' i' n) (zero_add n) =
      (gradedPost x i n).comp (Ext.mk₀ b') (add_zero n) := by
  have hn := congrFun h n
  simp only [gradedPre, gradedPost] at hn ⊢
  rw [← Ext.comp_assoc_of_third_deg_zero, hn, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, sq]

variable (P : C ⥤ D) (Q : D ⥤ E) [Q.Additive] [PreservesFiniteLimits Q]
  [PreservesFiniteColimits Q]

omit [Abelian C] [HasExt.{w} C] [EnoughInjectives C] in
/-- A class that endomorphisms move bijectively does so after an equivalence. -/
theorem bijective_comp_map_of_equivalence [Q.IsEquivalence] {O : C} {OY : D} {OW : E} {c : ℕ}
    (γ : Ext.{w₁} OY (P.obj O) c) (v : Q.obj OY ≅ OW)
    (hγ : Function.Bijective fun f : O ⟶ O => γ.comp (Ext.mk₀ (P.map f)) (add_zero c)) :
    Function.Bijective fun f : O ⟶ O =>
      ((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)).comp
        (Ext.mk₀ ((P ⋙ Q).map f)) (add_zero c) := by
  have h := (bijective_comp_mapExactFunctor.{w₁, w₂} Q v.inv (𝟙 (Q.obj (P.obj O))) c).comp hγ
  refine cast (congrArg Function.Bijective (funext fun f => ?_)) h
  simp only [Function.comp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.comp_id, Functor.comp_map]

omit [EnoughInjectives D] in
/-- An equation of raised classes read on isomorphic functions is one of the raised classes. -/
theorem eq_of_raise_transport [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [(P ⋙ Q).Additive] [PreservesFiniteLimits (P ⋙ Q)] [PreservesFiniteColimits (P ⋙ Q)]
    {F : Type*} [Category F] [Abelian F] [HasExt.{w₃} F] (G : E ⥤ F) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {O A : C} {OY : D} {OW : E} {c l r d q : ℕ} (γ : Ext.{w₁} OY (P.obj O) c)
    (z : Ext.{w} O A l) (v : Q.obj OY ≅ OW) {T U : F} (u : G.obj (Q.obj OY) ≅ U)
    (a : Ext.{w₃} (G.obj (Q.obj (P.obj A))) T d) (hr : c + l = r) (hq : r + d = q) {m : ℕ}
    (b : Ext.{w₃} U T m) (hm : 0 + m = q)
    (h : ((((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)).comp
        (z.mapExactFunctor (P ⋙ Q)) hr).mapExactFunctor G).comp a hq =
      (Ext.mk₀ ((G.mapIso v).symm ≪≫ u).hom).comp b hm) :
    (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q).mapExactFunctor G).comp a hq =
      (Ext.mk₀ u.hom).comp b hm := by
  obtain rfl : m = q := by omega
  have e : (((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q) (zero_add c)).comp
      (z.mapExactFunctor (P ⋙ Q)) hr).mapExactFunctor G =
      (Ext.mk₀ (G.map v.inv)).comp (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q
        ).mapExactFunctor G) (zero_add r) := by
    rw [ExtAction.mapExactFunctor_comp_functor P Q, Ext.comp_assoc _ _ _ (zero_add c) hr (by omega),
      ← Ext.mapExactFunctor_comp Q, Ext.mapExactFunctor_comp G, Ext.mapExactFunctor_mk₀]
  rw [e, Ext.comp_assoc _ _ _ (zero_add r) hq (by omega)] at h
  have h' := congrArg (fun y => (Ext.mk₀ (G.map v.hom)).comp y (zero_add m)) h
  simpa [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] using h'

omit [EnoughInjectives C] [EnoughInjectives D] [Abelian E] [HasExt.{w₂} E] in
/-- A class preceded by an isomorphism acts as the class after the family preceded by it. -/
theorem comp_mapExactFunctor_of_precomp [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] {Y Δ Dp : C} (e : Y ⟶ Δ) {δ n q : ℕ} (κ : Ext.{w} Δ Dp δ)
    {S T : D} (m : P.obj Dp ⟶ T) (x : Ext.{w₁} S (P.obj Y) n) (hn : n + δ = q) :
    x.comp ((((Ext.mk₀ e).comp κ (zero_add δ)).mapExactFunctor P).comp (Ext.mk₀ m)
        (add_zero δ)) hn =
      (x.comp (Ext.mk₀ (P.map e)) (add_zero n)).comp
        ((κ.mapExactFunctor P).comp (Ext.mk₀ m) (add_zero δ)) hn := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

end Formal

section StepAlgebra

universe w w₁ w₂ w₃ w₄ w₅ v v₀ v₁ v₂ v₃ v₄ v₅ u' u₀ u₁ u₂ u₃ u₄ u₅

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {E : Type u₂} [Category.{v₂} E] [Abelian E] [HasExt.{w₂} E]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D]
  {M₁ : Type u₄} [Category.{v₄} M₁] [Abelian M₁] [HasExt.{w₄} M₁]
  {M₀ : Type u₅} [Category.{v₅} M₀] [Abelian M₀] [HasExt.{w₅} M₀]
  {W : Type u₀} [Category.{v₀} W] (B : M₁ ⥤ M₀ ⥤ D) {L : W ⥤ M₀}

omit [Abelian M₁] [HasExt.{w₄} M₁] [Abelian M₀] [HasExt.{w₅} M₀] in
/-- Natural families into products followed by a map of the first factor are natural. -/
theorem natural_gradedPost_bifunctor {M Δ : M₁} (e : M ≅ Δ) {A A' : W} (g : A ⟶ A') {S S' : D}
    {a : S ⟶ S'} {x : ∀ n, Ext.{w₃} S ((B.obj M).obj (L.obj A)) n}
    {x' : ∀ n, Ext.{w₃} S' ((B.obj M).obj (L.obj A')) n}
    (h : gradedPre a x' = gradedPost x ((B.obj M).map (L.map g))) (n : ℕ) :
    (Ext.mk₀ a).comp (gradedPost x' ((B.mapIso e).app (L.obj A')).hom n) (zero_add n) =
      (gradedPost x ((B.mapIso e).app (L.obj A)).hom n).comp
        (Ext.mk₀ ((B.obj Δ).map (L.map g))) (add_zero n) :=
  natural_gradedPost h ((B.map e.hom).naturality _) n

variable (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (Q' : C' ⥤ E) [Q'.Additive] [PreservesFiniteLimits Q'] [PreservesFiniteColimits Q']
  [(P ⋙ Q').Additive] [PreservesFiniteLimits (P ⋙ Q')] [PreservesFiniteColimits (P ⋙ Q')]
  (G : E ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [∀ M, (B.obj M).Additive] [∀ M, PreservesFiniteLimits (B.obj M)]
  [∀ M, PreservesFiniteColimits (B.obj M)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
  [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  (Q : C ⥤ M₀) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

/-- The equation of the step for families into products with an isomorphic first factor. -/
theorem eq_of_step_transport {O : C} {OY : C'} {OW : E} {U M Δ Dp : M₁} (e : M ≅ Δ)
    [(Q ⋙ B.obj Dp).Additive] [PreservesFiniteLimits (Q ⋙ B.obj Dp)]
    [PreservesFiniteColimits (Q ⋙ B.obj Dp)] {Φ : W ⥤ C} {T : W ⥤ E}
    (ε : T ≅ Φ ⋙ P ⋙ Q') (l₀ : L ≅ Φ ⋙ Q) {c n δ d dd : ℕ} (hn : n + δ = d)
    (ψ : ∀ A m, Ext.{w₃} (G.obj (T.obj A)) ((B.obj M).obj (L.obj A)) m)
    (κ : Ext.{w₄} Δ Dp δ) (w : Ext.{w₄} U Dp dd)
    (γ : Ext.{w₁} OY (P.obj O) c) (v : Q'.obj OY ≅ OW)
    (u : G.obj (Q'.obj OY) ≅ (B.obj U).obj (Q.obj O)) (A : W) {l r q : ℕ}
    (z : Ext.{w} O (Φ.obj A) l) (hr : c + l = r) (hq : r + d = q) (hm : 0 + (dd + l) = q)
    (h : ((((Ext.mk₀ v.inv).comp (γ.mapExactFunctor Q') (zero_add c)).comp
        (z.mapExactFunctor (P ⋙ Q')) hr).mapExactFunctor G).comp
      ((Ext.mk₀ (G.map (ε.inv.app A))).comp
        ((gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n).comp
          ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
            (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
      (Ext.mk₀ ((G.mapIso v).symm ≪≫ u).hom).comp
        ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
          (z.mapExactFunctor (Q ⋙ B.obj Dp)) rfl) hm) :
    (((γ.comp (z.mapExactFunctor P) hr).mapExactFunctor Q').mapExactFunctor G).comp
      ((Ext.mk₀ (G.map (ε.inv.app A))).comp
        ((ψ A n).comp
          ((((Ext.mk₀ e.hom).comp κ (zero_add δ)).mapExactFunctor (B.flip.obj (L.obj A))).comp
            (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn) (zero_add d)) hq =
      (Ext.mk₀ u.hom).comp ((w.mapExactFunctor (B.flip.obj (Q.obj O))).comp
        ((z.mapExactFunctor Q).mapExactFunctor (B.obj Dp)) rfl) hm := by
  have e₁ : (ψ A n).comp
      ((((Ext.mk₀ e.hom).comp κ (zero_add δ)).mapExactFunctor (B.flip.obj (L.obj A))).comp
        (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn =
      (gradedPost (ψ A) ((B.mapIso e).app (L.obj A)).hom n).comp
        ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
          (Ext.mk₀ ((B.obj Dp).map (l₀.hom.app A))) (add_zero δ)) hn :=
    comp_mapExactFunctor_of_precomp (B.flip.obj (L.obj A)) e.hom κ _ (ψ A n) hn
  rw [← ExtAction.mapExactFunctor_comp_functor Q (B.obj Dp), e₁]
  exact eq_of_raise_transport P Q' G γ z v u _ hr hq _ hm h

omit [HasExt.{w} C] [EnoughInjectives C] [Abelian C] [Abelian M₀] [HasExt.{w₅} M₀]
  [∀ M, (B.obj M).Additive]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)] in
/-- Lifts along classes read on the modules are lifts read on the full subcategory. -/
theorem exists_lift_fullSubcategory {Z : ObjectProperty C} {L₀ : C ⥤ M₀} {Q₀ : C ⥤ M₀}
    (l : Z.ι ⋙ L₀ ≅ Z.ι ⋙ Q₀) {L : Z.FullSubcategory ⥤ M₀} (hL : L = Z.ι ⋙ L₀)
    {l' : L ≅ Z.ι ⋙ Q₀} (hl : HEq l' l) (A : Z.FullSubcategory) {S : D} {Δ Dp : M₁} {δ n d : ℕ}
    (κ : Ext.{w₄} Δ Dp δ) (hn : n + δ = d)
    {χ : Ext.{w₃} S ((B.obj Dp).obj (Q₀.obj A.obj)) d}
    (h : ∃ φ : Ext.{w₃} S ((B.obj Δ).obj (L₀.obj A.obj)) n,
      φ.comp ((κ.mapExactFunctor (B.flip.obj (L₀.obj A.obj))).comp
        (Ext.mk₀ ((B.obj Dp).map (l.hom.app A))) (add_zero δ)) hn = χ) :
    ∃ φ : Ext.{w₃} S ((B.obj Δ).obj (L.obj A)) n,
      φ.comp ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
        (Ext.mk₀ ((B.obj Dp).map (l'.hom.app A))) (add_zero δ)) hn = χ := by
  subst hL hl
  exact h

omit [HasExt.{w} C] [EnoughInjectives C] [Abelian C] [HasExt.{w₅} M₀] [Q.Additive]
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Abelian M₀] [∀ M, (B.obj M).Additive]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)] in
/-- A class kills no endomorphism in the full subcategory when it kills none of the module. -/
theorem injective_fullSubcategory {Z : ObjectProperty C} (A : Z.FullSubcategory) {U Dp : M₁}
    {d : ℕ} (w : Ext.{w₄} U Dp d)
    (h : Function.Injective fun f : A.obj ⟶ A.obj => (Ext.mk₀ ((B.obj U).map (Q.map f))).comp
      (w.mapExactFunctor (B.flip.obj (Q.obj A.obj))) (zero_add d)) :
    Function.Injective fun f : Z.ι.obj A ⟶ Z.ι.obj A =>
      (Ext.mk₀ ((Q ⋙ B.obj U).map f)).comp
        (w.mapExactFunctor (B.flip.obj (Q.obj (Z.ι.obj A)))) (zero_add d) :=
  h

end StepAlgebra

section Transport

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] {f : X ⟶ Y} {δ : ℕ}

/-- Universal families followed by an isomorphism are universal. -/
theorem bijOn_gradedPre_gradedPost {T : Type*}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : T → ((transferBimodule f).sheafTensorOnSheaves.obj M' ⟶
      (transferBimodule f).sheafTensorOnSheaves.obj M))
    {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} (i : N ≅ N')
    (h : Set.BijOn (fun t => gradedPre (g t) x) Set.univ (codimensionClasses f δ M' N : Set _)) :
    Set.BijOn (fun t => gradedPre (g t) (gradedPost x i.hom)) Set.univ
      (codimensionClasses f δ M' N' : Set _) := by
  refine (Set.BijOn.comp (g := fun y => gradedPost y i.hom) ?_ h).congr fun t _ => ?_
  · refine ⟨fun y hy => gradedPost_mem_codimensionClasses i.hom hy, fun y _ y' _ e => ?_,
      fun y hy => ⟨gradedPost y i.inv, gradedPost_mem_codimensionClasses i.inv hy, ?_⟩⟩
    · funext n
      have := congrArg (fun z => Ext.comp z (Ext.mk₀ i.inv) (add_zero n)) (congrFun e n)
      simpa [gradedPost, Ext.comp_assoc_of_third_deg_zero] using this
    · funext n
      simp [gradedPost]
  · funext n
    simp [gradedPre, gradedPost, Ext.comp_assoc_of_third_deg_zero]

end Transport

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  MatrixRealisation.isProper_latticeAmbient
  smooth_graphAmbient SheafOfModules.hasExt smooth_rationalPoint smooth_graphLattice
  smooth_graphComp comp_preservesFiniteLimits comp_preservesFiniteColimits
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (c : ℕ)

omit [IsAlgClosed k] in
/-- The fundamental class of a step, read on the graphs of level zero, is moved bijectively by the
endomorphisms of the functions. -/
theorem bijective_comp_map_stepPush
    [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
    [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
    (γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c))
    (hγ : IsFundamentalClass γ) :
    Function.Bijective fun f : structureModule (ρ.latticeAmbient c k) ⟶
        structureModule (ρ.latticeAmbient c k) =>
      ((Ext.mk₀ (transferPullbackEvalIso (graphLattice ρ 0 (c + 1))).inv).comp
        (γ.mapExactFunctor (modulePullback (graphLattice ρ 0 (c + 1)))) (zero_add _)).comp
        (Ext.mk₀ ((stepPush ρ c).map f)) (add_zero _) := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  have := isIso_graphLattice_zero ρ (c + 1)
  have : IsIso (graphLattice ρ 0 (c + 1)).left := isIso_over_left _
  have := isEquivalence_modulePullback_of_isIso (graphLattice ρ 0 (c + 1))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient (c + 1) k))
  have hc : ∀ q, dimensionLocus (ρ.latticeAmbient c k) q ≤ (ρ.ambientInclusion c k).left ⁻¹ᵁ
      dimensionLocus (ρ.latticeAmbient (c + 1) k) (q + stepCodimension ρ c) := fun q => by
    rw [stepCodimension_eq]
    exact ρ.dimensionLocus_le_preimage_ambientInclusion c q
  exact bijective_comp_map_of_equivalence (pushforwardDModule (ρ.ambientInclusion c k))
    (modulePullback (graphLattice ρ 0 (c + 1))) γ _
    (bijective_comp_map_of_isFundamentalClass (ρ.ambientInclusion c k) hc hγ)

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]

omit [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
include hG in
/-- Universal classes of a product live in one degree. -/
theorem eq_zero_of_step_universal
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (ψ : ∀ n : ℕ, Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A))) (deltaProductLeft ρ c A.obj) n)
    (huniv : ∀ Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (deltaProductLeft ρ c A.obj) : Set _))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c) {m : ℕ} (hm : m ≠ n) :
    ψ m = 0 := by
  have h := (mem_codimensionClasses_iff_of_isZeroOn n (isZeroOn_deltaProductLeft ρ c hG P A hn)).1
    ((huniv (T.obj A)).mapsTo (Set.mem_univ (𝟙 _))) m hm
  exact eq_zero_of_gradedPre_eq_zero
    ((modulePullback (graphComp ρ 0 c (c + 1))).map
      ((moduleWindowLift ρ P 0 (c + 1)).map (𝟙 (T.obj A)))) h

omit [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))] in
include hG in
/-- The classes of the step lift along those into the products with the point, read on the
windows. -/
theorem exists_stepLift
    (l₀ : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (κ : Ext (stepDeltaModule ρ c) (stepPointModule ρ c) (jetsDimension k H (2 * c)))
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (hκ : Function.Injective fun f : A.obj ⟶ A.obj =>
      (Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepDeltaModule ρ c)).map ((graphLift ρ 0 c).map f))).comp
        (κ.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj ((graphLift ρ 0 c).obj A.obj)))
        (zero_add (jetsDimension k H (2 * c))))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
    (χ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
      ((stepPointProduct ρ c).obj ((windowModules ρ P 0 c).ι.obj A)) (stepDimension ρ c)) :
    ∃ φ : Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((stepPush ρ c).obj ((windowModules ρ P 0 c).ι.obj A)))
      (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
        ((moduleWindowLift ρ P 0 c).obj A)) n,
      φ.comp ((κ.mapExactFunctor
          ((externalProduct _ _).flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
        (Ext.mk₀ (((externalProduct _ _).obj (stepPointModule ρ c)).map (l₀.hom.app A)))
          (add_zero _)) hn = χ :=
  exists_lift_fullSubcategory
    (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)) l₀
    (L := moduleWindowLift ρ P 0 c) (l' := l₀) rfl HEq.rfl A κ hn
    (exists_comp_eq_stepPoint_pullback P ρ c hG l₀ κ A hκ hn χ)

omit [ConnectedSpace (PrimeSpectrum H)]
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] in
/-- The classes of the windows of a step are those graded by codimension. -/
theorem coe_windowKinds_step (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (Y : (windowModules ρ P c (c + 1)).FullSubcategory)
    (A : (windowModules ρ P 0 c).FullSubcategory) :
    SetLike.coe (windowKinds ρ P Z Y A) =
      SetLike.coe (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z)
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj ((moduleWindowLift ρ P 0 c).obj A))) :=
  rfl

include hG in
/-- **The normalised step for universal classes of a window.** -/
theorem exists_windowStep_at
    (Y : (windowModules ρ P c (c + 1)).FullSubcategory)
    (e : (moduleWindowLift ρ P c (c + 1)).obj Y ≅ stepDeltaModule ρ c)
    (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
    (G : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1))) ⥤
      SheafOfModules.{u}
        (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)))
    (hGdef : G = modulePullback (graphComp ρ 0 c (c + 1)))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (B : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c)) ⥤
        SheafOfModules.{u}
          (differentialOperatorSheaf (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c)))
    (hB : B = externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
    [∀ M, (B.obj M).Additive] [∀ M, PreservesFiniteLimits (B.obj M)]
    [∀ M, PreservesFiniteColimits (B.obj M)]
    [∀ N, (B.flip.obj N).Additive] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
    [∀ N, PreservesFiniteColimits (B.flip.obj N)]
    (ψ : ∀ (A : (windowModules ρ P 0 c).FullSubcategory) (n : ℕ),
      Ext (G.obj ((moduleWindowLift ρ P 0 (c + 1)).obj (T.obj A)))
        ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n)
    (K : ∀ (Z : (windowModules ρ P 0 (c + 1)).FullSubcategory)
      (A : (windowModules ρ P 0 c).FullSubcategory),
      Set (∀ n, Ext (G.obj ((moduleWindowLift ρ P 0 (c + 1)).obj Z))
        ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) n))
    (hK : ∀ Z A, HEq (K Z A) (SetLike.coe (windowKinds ρ P Z Y A)))
    (huniv : ∀ A Z, Set.BijOn
      (fun f : Z ⟶ T.obj A =>
        gradedPre (G.map ((moduleWindowLift ρ P 0 (c + 1)).map f)) (ψ A))
      Set.univ (K Z A))
    (hnat : ∀ {A A' : (windowModules ρ P 0 c).FullSubcategory} (g : A ⟶ A'),
      gradedPre (G.map ((moduleWindowLift ρ P 0 (c + 1)).map (T.map g))) (ψ A') =
        gradedPost (ψ A) ((B.obj ((moduleWindowLift ρ P c (c + 1)).obj Y)).map
          ((moduleWindowLift ρ P 0 c).map g)))
    (l₀ : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (l₁ : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
      (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
    (γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c))
    (hγ : IsFundamentalClass γ)
    (u : G.obj ((modulePullback (graphLattice ρ 0 (c + 1))).obj
        (structureModule (ρ.latticeAmbient (c + 1) k))) ≅
      (B.obj (structureModule (graphAmbient ρ c (c + 1)))).obj
        ((modulePullback (graphLattice ρ 0 c)).obj (structureModule (ρ.latticeAmbient c k)))) :
    ∃ (n : ℕ) (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
      (ε : T ⋙ moduleWindowLift ρ P 0 (c + 1) ≅ (windowModules ρ P 0 c).ι ⋙ stepPush ρ c)
      (κ : Ext ((moduleWindowLift ρ P c (c + 1)).obj Y) (stepPointModule ρ c)
        (jetsDimension k H (2 * c)))
      (w : Ext (structureModule (graphAmbient ρ c (c + 1))) (stepPointModule ρ c)
        (stepDimension ρ c + stepCodimension ρ c)),
      w ≠ 0 ∧ (∀ A m, m ≠ n → ψ A m = 0) ∧
      ∀ (A : (windowModules ρ P 0 c).FullSubcategory) {l r q : ℕ}
        (z : Ext (structureModule (ρ.latticeAmbient c k)) A.obj l)
        (hr : stepCodimension ρ c + l = r) (hq : r + stepDimension ρ c = q),
        (((γ.comp (z.mapExactFunctor (pushforwardDModule (ρ.ambientInclusion c k)))
            hr).mapExactFunctor (modulePullback (graphLattice ρ 0 (c + 1)))).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app A))).comp ((ψ A n).comp
            ((κ.mapExactFunctor (B.flip.obj ((moduleWindowLift ρ P 0 c).obj A))).comp
              (Ext.mk₀ ((B.obj (stepPointModule ρ c)).map (l₀.hom.app A))) (add_zero _)) hn)
              (zero_add _)) hq =
          (Ext.mk₀ u.hom).comp
            ((w.mapExactFunctor (B.flip.obj ((modulePullback (graphLattice ρ 0 c)).obj
                (structureModule (ρ.latticeAmbient c k))))).comp
              ((z.mapExactFunctor (modulePullback (graphLattice ρ 0 c))).mapExactFunctor
                (B.obj (stepPointModule ρ c))) rfl)
            (show 0 + (stepDimension ρ c + stepCodimension ρ c + l) = q by omega) := by
  subst hGdef hB
  have := isClosedImmersion_stepPoint ρ c
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (stepPoint ρ c)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (stepPoint ρ c)
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient (c + 1) k))
  let n := stepDimension ρ c - jetsDimension k H (2 * c)
  have hn : n + jetsDimension k H (2 * c) = stepDimension ρ c :=
    Nat.sub_add_cancel (jetsDimension_le_stepDimension ρ c)
  let i := fun A : (windowModules ρ P 0 c).FullSubcategory =>
    ((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).mapIso e).app
      ((moduleWindowLift ρ P 0 c).obj A)
  have hu : ∀ A Z, Set.BijOn
      (fun f : Z ⟶ T.obj A => gradedPre ((modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) (gradedPost (ψ A) (i A).hom))
      Set.univ (codimensionClasses (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z) (((externalProduct _ _).obj (stepDeltaModule ρ c)).obj
          ((moduleWindowLift ρ P 0 c).obj A)) : Set _) :=
    fun A Z => bijOn_gradedPre_gradedPost
      (fun f : Z ⟶ T.obj A => (modulePullback (graphComp ρ 0 c (c + 1))).map
        ((moduleWindowLift ρ P 0 (c + 1)).map f)) (i A) (((eq_of_heq (hK Z A)).trans (coe_windowKinds_step ρ c P Z Y A)) ▸ huniv A Z)
  have hnat' : ∀ {A A' : (windowModules ρ P 0 c).FullSubcategory} (g : A ⟶ A'),
      (Ext.mk₀ ((modulePullback (graphComp ρ 0 c (c + 1))).map
          ((T ⋙ moduleWindowLift ρ P 0 (c + 1)).map g))).comp
            (gradedPost (ψ A') (i A').hom n) (zero_add n) =
        (gradedPost (ψ A) (i A).hom n).comp (Ext.mk₀ (((externalProduct _ _).obj
          (stepDeltaModule ρ c)).map ((moduleWindowLift ρ P 0 c).map g)))
          (add_zero n) := fun {A A'} g =>
    natural_gradedPost_bifunctor (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
      (L := moduleWindowLift ρ P 0 c) e g (hnat g) n
  have hzero : ∀ A m, m ≠ n → ψ A m = 0 := fun A m hm =>
    eq_zero_of_gradedPost_eq_zero (i A) (eq_zero_of_step_universal ρ c hG P T A _ (hu A) hn hm)
  refine (exists_stepPointClass ρ c).elim fun w hw => ?_
  refine (exists_stepKappa_injective ρ c hG P).elim fun κ hκ => ?_
  have hθ := fun A : (windowModules ρ P 0 c).FullSubcategory =>
    nonempty_pointProduct_pullback_iso P ρ c A.property l₀
  let v := transferPullbackEvalIso (graphLattice ρ 0 (c + 1))
  refine (exists_windowStep_level ρ c hG P T (fun A => gradedPost (ψ A) (i A).hom) hu hn hnat' κ
    l₀ l₁ (fun A => exists_stepLift ρ c hG P l₀ κ A (hκ A) hn)
    w (fun A => injective_fullSubcategory
      (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
      (modulePullback (graphLattice ρ 0 c)) A w (injective_comp_stepPointClass ρ c hG P hw A)) (fun A => (hθ A).some)
    ((Ext.mk₀ v.inv).comp (γ.mapExactFunctor (modulePullback (graphLattice ρ 0 (c + 1))))
      (zero_add _))
    (bijective_comp_map_stepPush ρ c γ hγ)
    (((modulePullback (graphComp ρ 0 c (c + 1))).mapIso v).symm ≪≫ u)).elim fun ε hε => ?_
  refine ⟨n, hn, ε, (Ext.mk₀ e.hom).comp κ (zero_add _), w, hw, hzero, ?_⟩
  intro A l r q z hr hq
  exact eq_of_step_transport (B := externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
    (L := moduleWindowLift ρ P 0 c) (P := pushforwardDModule (ρ.ambientInclusion c k))
    (Q' := modulePullback (graphLattice ρ 0 (c + 1)))
    (G := modulePullback (graphComp ρ 0 c (c + 1))) (Q := modulePullback (graphLattice ρ 0 c))
    (Φ := (windowModules ρ P 0 c).ι) e ε l₀ hn ψ κ w γ v u A z hr hq _ (hε A z hr hq)

end LanglandsSatake

end
