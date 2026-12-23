import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedPullback
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMap
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Thom classes of coordinates that agree on a closed substack

Let two smooth maps of quotient stacks agree on a closed substack. Then the inverse images of a
class on common zeros have the same restriction to the closed substack. So coordinates with the same
values on a closed substack have the same Thom class there.

## Main results

* `StatementNotions.EtaleCohomology.mapExactFunctor_extMap_eq`: two exact functors with maps to a
  third one.
* `FurtherNotions.WebsterWilliamson.map_locusMap_eq`: classes on common zeros.
* `FurtherNotions.WebsterWilliamson.map_thomMap_eq`,
  `FurtherNotions.WebsterWilliamson.closedPair_comp_map_thomMap`: Thom classes of coordinates.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w w' v v' u u'

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] [EnoughInjectives A] (R : Type*) [CommRing R] [Linear R A]
  [Linear R B] {V V' G : A ⥤ B} [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] [V'.Additive] [V'.Linear R] [PreservesFiniteLimits V']
  [PreservesFiniteColimits V'] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (K : B ⥤ B) [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  {X Y : A} {X₁ X₂ Y' : B} {n : ℕ}

theorem extMap_comp_mk₀_app (η : V ⟶ G) {e : V.obj X ≅ X₁} {f : V.obj Y ≅ Y'} {v : X₁ ⟶ G.obj X}
    {u : Y' ⟶ G.obj Y} (hX : e.hom ≫ v = η.app X) (hY : f.hom ≫ u = η.app Y) (x : Ext X Y n) :
    (extMap R V e f n x).comp (Ext.mk₀ u) (add_zero n) =
      (Ext.mk₀ v).comp (x.mapExactFunctor G) (zero_add n) := by
  obtain rfl : e.inv ≫ η.app X = v := (Iso.inv_comp_eq e).2 hX.symm
  rw [extMap_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hY,
    Ext.comp_assoc_of_third_deg_zero, mapExactFunctor_comp_mk₀_app, Ext.mk₀_comp_mk₀_assoc]

/-- Two exact functors with maps to a third one: their actions on extensions agree after an exact
functor that inverts the maps. -/
theorem mapExactFunctor_extMap_eq (η : V ⟶ G) (η' : V' ⟶ G) {e : V.obj X ≅ X₁} {f : V.obj Y ≅ Y'}
    {e' : V'.obj X ≅ X₂} {f' : V'.obj Y ≅ Y'} {v : X₁ ⟶ G.obj X} {v' : X₂ ⟶ G.obj X}
    {u : Y' ⟶ G.obj Y} [IsIso (K.map u)] (hX : e.hom ≫ v = η.app X) (hY : f.hom ≫ u = η.app Y)
    (hX' : e'.hom ≫ v' = η'.app X) (hY' : f'.hom ≫ u = η'.app Y) {j : K.obj X₁ ⟶ K.obj X₂}
    (hj : j ≫ K.map v' = K.map v) (x : Ext X Y n) :
    (extMap R V e f n x).mapExactFunctor K =
      (Ext.mk₀ j).comp ((extMap R V' e' f' n x).mapExactFunctor K) (zero_add n) := by
  have h := congrArg (Ext.mapExactFunctor K) (extMap_comp_mk₀_app R η hX hY x)
  have h' := congrArg (Ext.mapExactFunctor K) (extMap_comp_mk₀_app R η' hX' hY' x)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀] at h h'
  have h₁ := (congrArg (Ext.comp · (Ext.mk₀ (inv (K.map u))) (add_zero n)) h)
  rw [← hj, ← Ext.mk₀_comp_mk₀_assoc, ← h'] at h₁
  simpa [Ext.comp_assoc_of_third_deg_zero] using h₁

end StatementNotions.EtaleCohomology

namespace FurtherNotions.WebsterWilliamson

section Twists

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [HasExt.{w} A] {K : A ⥤ A}
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K] {κ : Plus A ⥤ Plus A}
  (β : κ ≅ K.mapDerivedPlus) {O O₁ O₂ P : ℤ → A} {b b' : ℤ} {d : ℕ} {r₁ : O b ⟶ O₁ b}
  {r₂ : O b ⟶ O₂ b} {y₁ : Ext (O₁ b) (P b') d} {y₂ : Ext (O₂ b) (P b') d}

include β in
/-- Extensions that agree after an exact functor, as maps of degree zero. -/
theorem map_twistExt_eq (hy : ∀ j : K.obj (O₁ b) ⟶ K.obj (O₂ b), K.map r₁ ≫ j = K.map r₂ →
      y₁.mapExactFunctor K = (Ext.mk₀ j).comp (y₂.mapExactFunctor K) (zero_add d))
    {X₁ X₂ : Plus A} {e₁ : X₁ ≅ twist O₁ b} {e₂ : X₂ ≅ twist O₂ b} {t₁ : twist O b ⟶ X₁}
    {t₂ : twist O b ⟶ X₂} (h₁ : t₁ ≫ e₁.hom = twistHom r₁) (h₂ : t₂ ≫ e₂.hom = twistHom r₂)
    {i : κ.obj X₁ ⟶ κ.obj X₂} (hi : κ.map t₁ ≫ i = κ.map t₂) (h : 2 * b + d = 2 * b') :
    κ.map (e₁.hom ≫ twistExt y₁ h) = i ≫ κ.map (e₂.hom ≫ twistExt y₂ h) := by
  have : (Plus.singleFunctor A 0).Full := .of_comp_faithful_iso (Plus.singleFunctorιIso A 0)
  have : (Plus.singleFunctor A 0).Faithful := .of_comp_iso (Plus.singleFunctorιIso A 0)
  let U := Plus.singleFunctor A 0 ⋙ shiftFunctor _ (2 * b)
  let K' (O : ℤ → A) (b : ℤ) : A := K.obj (O b)
  let e (O : ℤ → A) (b : ℤ) : κ.obj (twist O b) ≅ twist (K' O) b :=
    β.app _ ≪≫ twistIso (fun _ ↦ .refl _) b
  have he {O O' : ℤ → A} {b b' : ℤ} {d : ℕ} (x : Ext (O b) (O' b') d) (h : 2 * b + d = 2 * b') :
      κ.map (twistExt x h) ≫ (e O' b').hom =
        (e O b).hom ≫ twistExt (O := K' O) (O' := K' O') (x.mapExactFunctor K) h := by
    have h₁ := map_twistExt (U := K) (O' := K' O) (P' := K' O') (fun _ ↦ .refl _)
      (f := fun _ ↦ .refl _) (x := x) (y := x.mapExactFunctor K) (by simp) h
    simp [e, h₁]
  have he' {O O' : ℤ → A} (s : O b ⟶ O' b) : κ.map (twistHom s) ≫ (e O' b).hom =
      (e O b).hom ≫ twistHom (O := K' O) (O' := K' O') (K.map s) := by
    have h₁ := he (Ext.mk₀ s) (add_zero (2 * b))
    rw [Ext.mapExactFunctor_mk₀] at h₁
    exact ((congrArg (κ.map · ≫ _) (twistExt_mk₀ _ _)).symm.trans h₁).trans
      (congrArg (_ ≫ ·) (twistExt_mk₀ ..))
  let c₁ := κ.mapIso e₁ ≪≫ e O₁ b
  let c₂ := κ.mapIso e₂ ≪≫ e O₂ b
  obtain ⟨j, hj⟩ : ∃ j : K' O₁ b ⟶ K' O₂ b, c₁.hom ≫ twistHom j = i ≫ c₂.hom :=
    (U.map_surjective (c₁.inv ≫ i ≫ c₂.hom)).imp fun j hj ↦
      (congrArg (c₁.hom ≫ ·) hj).trans (c₁.hom_inv_id_assoc _)
  have hj' : K.map r₁ ≫ j = K.map r₂ := U.map_injective <| (cancel_epi (e O b).hom).1 <| by
    refine ((congrArg (_ ≫ ·) (U.map_comp _ _)).trans (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (· ≫ twistHom (O := K' O₁) (O' := K' O₂) j) (he' r₁).symm).trans
      (Eq.trans ?_ (he' r₂))
    rw [← h₁, ← h₂, κ.map_comp, κ.map_comp, ← hi]
    simpa [c₁, c₂] using congrArg (κ.map t₁ ≫ ·) hj
  have hc := twistExt_comp (O := K' O₁) (O' := K' O₂) (O'' := K' P) (Ext.mk₀ j)
    (y₂.mapExactFunctor K) (add_zero _) h (zero_add d)
  rw [twistExt_mk₀] at hc
  rw [← cancel_mono (e P b').hom, κ.map_comp, κ.map_comp, Category.assoc, he, hy j hj', ← hc]
  simpa [c₁, c₂, he] using congrArg (· ≫ _) hj

end Twists

/-- The restriction to a closed part comes from an exact functor of sheaves. -/
theorem exists_closedFunctor {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type)
    [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (V : OpenPart S) :
    ∃ (K : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤
        Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (_ : K.Additive) (_ : PreservesFiniteLimits K)
      (_ : PreservesFiniteColimits K),
      Nonempty (Charts.closedPart F R V false ≅ K.mapDerivedPlus) ∧
        ∀ {X Y : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} {s : X ⟶ Y},
          IsOpenQuotient (Charts.openSubstack_of_hom F V) s → IsIso (K.map s) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (Charts.extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)
  exact ⟨cokernel (Charts.extensionByZeroAdjunction F R V).counit, inferInstance, inferInstance,
    inferInstance, ⟨Functor.rightDerivedPlusIsoOfExact _⟩, isIso_cokernel_map⟩

section Union

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V V₁ V₂ V₀ : OpenPart S}
  {M : Plus (Charts.WeilSheaf S F R)}

/-- The restriction to an intersection of closed parts is the restriction to one after the
other. -/
theorem IsUnion.isIso_closedPair (h : IsUnion V₀ V V₁) : IsIso (h.closedPair F R M) := by
  have := isIso_map_toClosed_of_le (F := F) (R := R) h.left_le
    ((Charts.closedPart F R V₁ false).obj M)
  have := isIso_map_toClosed_of_le (F := F) (R := R) h.right_le M
  have := isIso_toClosed_app_of_isZero (h.isZero_closedPart_closedPart M)
  rw [IsUnion.closedPair, closedDesc, toClosedPair, Functor.map_comp]
  infer_instance

/-- Two closed parts with the same intersection with a third one. -/
theorem exists_closedPair_comp (h₁ : IsUnion V₀ V V₁) (h₂ : IsUnion V₀ V V₂) :
    ∃ i : (Charts.closedPart F R V false).obj ((Charts.closedPart F R V₁ false).obj M) ⟶
        (Charts.closedPart F R V false).obj ((Charts.closedPart F R V₂ false).obj M),
      h₁.closedPair F R M ≫ i = h₂.closedPair F R M ∧
        (Charts.closedPart F R V false).map ((toClosed F R V₁).app M) ≫ i =
          (Charts.closedPart F R V false).map ((toClosed F R V₂).app M) := by
  have := h₁.isIso_closedPair (F := F) (R := R) (M := M)
  refine ⟨inv (h₁.closedPair F R M) ≫ h₂.closedPair F R M, IsIso.hom_inv_id_assoc _ _, ?_⟩
  have key {V' : OpenPart S} (h : IsUnion V₀ V V') : (toClosed F R V).app M ≫
      (Charts.closedPart F R V false).map ((toClosed F R V').app M) =
        (toClosed F R V₀).app M ≫ h.closedPair F R M :=
    ((toClosed F R V).naturality _).symm.trans h.toClosed_comp_closedPair.symm
  refine hom_ext_toClosed (K := M) ((isLocalisation_toClosed F R V).2.1 _) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (key h₁)).trans (Eq.trans ?_
    (key h₂).symm))
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

end Union

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (E : Equations S) {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {φ φ' : Map S T} (hφ : φ.IsSmooth)
  (hφ' : φ'.IsSmooth) (hE : (φ.comp E.inclusion).IsSmooth) (hE' : (φ'.comp E.inclusion).IsSmooth)
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b b' : ℤ} {n : ℕ}
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

include hE hE' in
/-- The inverse images of a class for two maps that agree on a closed substack. -/
theorem mapExactFunctor_locusTwistMap_eq
    {K : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) ⥤
      Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} [K.Additive] [PreservesFiniteLimits K]
    [PreservesFiniteColimits K] (hK : ∀ {X Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
      {s : X ⟶ Y}, IsOpenQuotient (Charts.openSubstack_of_hom F E.openPart) s → IsIso (K.map s))
    (h : (φ.comp E.inclusion).Translation (φ'.comp E.inclusion)) {Z : Set (SemiInvariant T)}
    {Z₁ Z₂ : Set (SemiInvariant S)} (hZ : φ.IsPreimage Z Z₁) (hZ' : φ'.IsPreimage Z Z₂)
    {j : K.obj (Charts.constantSheaf F ℓ Z₁ b) ⟶ K.obj (Charts.constantSheaf F ℓ Z₂ b)}
    (hj : K.map (constantRestriction F ℓ (Set.empty_subset Z₁) b) ≫ j =
      K.map (constantRestriction F ℓ (Set.empty_subset Z₂) b))
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (Charts.constantSheaf F ℓ Z b)
      (Charts.constantSheaf F ℓ ∅ b') n) :
    (locusTwistMap hφ hZ (.empty φ) b b' n x).mapExactFunctor K =
      (Ext.mk₀ j).comp ((locusTwistMap hφ' hZ' (.empty φ') b b' n x).mapExactFunctor K)
        (zero_add n) := by
  let D := E.directImage F ℤ_[ℓ]
  let G := inverseImage (F := F) hE ℤ_[ℓ] ⋙ D
  have : PreservesFiniteLimits G := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits G := comp_preservesFiniteColimits _ _
  let η : inverseImage hφ ℤ_[ℓ] ⟶ G := E.restrictionMap hφ hE ℤ_[ℓ]
  let η' : inverseImage hφ' ℤ_[ℓ] ⟶ G := E.restrictionMap hφ' hE' ℤ_[ℓ] ≫
    Functor.whiskerRight (h.inverseImageIso F hE hE' ℤ_[ℓ]).hom D
  let r (b : ℤ) : Charts.constantSheaf F ℓ ∅ b ⟶ D.obj (Charts.constantSheaf F ℓ ∅ b) :=
    E.restriction F _ _
  let u (b : ℤ) : Charts.constantSheaf F ℓ ∅ b ⟶ G.obj (Charts.constantSheaf F ℓ ∅ b) :=
    r b ≫ D.map (constantIso F hE ℓ b).inv
  have hu (b : ℤ) : IsIso (K.map (u b)) := by
    have h₁ : IsIso (K.map (r b)) := hK (E.isOpenQuotient_restriction _ _)
    rw [K.map_comp]
    infer_instance
  have h₁ (b : ℤ) : (constantIso F hφ ℓ b).hom ≫ u b = η.app _ := by
    have h₁ : η.app _ ≫ D.map (constantIso F hE ℓ b).hom = (constantIso F hφ ℓ b).hom ≫ r b :=
      E.restrictionMap_comp_locallyConstantIso hφ hE _ _ _
    rw [← Category.assoc, ← h₁, Category.assoc, ← D.map_comp, Iso.hom_inv_id, D.map_id]
    exact Category.comp_id _
  have h₂ (b : ℤ) : (constantIso F hφ' ℓ b).hom ≫ u b = η'.app _ := by
    have h₁ : (E.restrictionMap hφ' hE' ℤ_[ℓ]).app _ ≫ D.map (constantIso F hE' ℓ b).hom =
        (constantIso F hφ' ℓ b).hom ≫ r b :=
      E.restrictionMap_comp_locallyConstantIso hφ' hE' _ _ _
    rw [← Category.assoc, ← h₁, ← h.inverseImageIso_comp_constantIso F hE hE']
    simp [η']
  refine mapExactFunctor_extMap_eq ℤ_[ℓ] K η η' (v := (locusIso F ℓ hφ hZ b).inv ≫ η.app _)
    (v' := (locusIso F ℓ hφ' hZ' b).inv ≫ η'.app _) (u := u b') ?_ (h₁ b') ?_ (h₂ b') ?_ x
  · exact Iso.hom_inv_id_assoc ..
  · exact Iso.hom_inv_id_assoc ..
  have h₃ {Y : Set (SemiInvariant S)} {V : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]) ⥤
      Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (ν : V ⟶ G)
      (e : V.obj (Charts.constantSheaf F ℓ Z b) ≅ Charts.constantSheaf F ℓ Y b)
      (c : V.obj (Charts.constantSheaf F ℓ ∅ b) ≅ Charts.constantSheaf F ℓ ∅ b)
      (hν : c.hom ≫ u b = ν.app _)
      (he : V.map (constantRestriction F ℓ (Set.empty_subset Z) b) ≫ e.hom =
        c.hom ≫ constantRestriction F ℓ (Set.empty_subset Y) b) :
      K.map (constantRestriction F ℓ (Set.empty_subset Y) b) ≫ K.map (e.inv ≫ ν.app _) =
        K.map (u b ≫ G.map (constantRestriction F ℓ (Set.empty_subset Z) b)) := by
    rw [← K.map_comp]
    refine congrArg K.map ((cancel_epi c.hom).1 ?_)
    rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id_assoc, ν.naturality, ← hν,
      Category.assoc]
  have : Epi (constantRestriction F ℓ (Set.empty_subset Z₁) b) :=
    epi_locallyConstantFunctor_map _ _ _
  refine (cancel_epi (K.map (constantRestriction F ℓ (Set.empty_subset Z₁) b))).1 ?_
  rw [h₃ η _ _ (h₁ b) (map_constantRestriction hφ hZ b), ← Category.assoc, hj]
  exact h₃ η' _ _ (h₂ b) (map_constantRestriction hφ' hZ' b)

include hE hE' in
/-- The maps of the inverse images of a class for two maps that agree on a closed substack. -/
theorem map_locusMap_eq (h : (φ.comp E.inclusion).Translation (φ'.comp E.inclusion))
    {Z : Set (SemiInvariant T)} {Z₁ Z₂ : Set (SemiInvariant S)} (hZ : φ.IsPreimage Z Z₁)
    (hZ' : φ'.IsPreimage Z Z₂) {V₁ V₂ : OpenPart S}
    (hV₁ : ∀ p : Chart S F, p.point ∈ V₁.1 p.ring ↔ p.locusIdeal Z₁ = ⊤)
    (hV₂ : ∀ p : Chart S F, p.point ∈ V₂.1 p.ring ↔ p.locusIdeal Z₂ = ⊤) {b b' : ℤ} {d : ℕ}
    (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
      (Charts.constantSheaf F ℓ Z b) (Charts.constantSheaf F ℓ ∅ b') d) (hb : 2 * b + d = 2 * b')
    {i : (Charts.closedPart F ℤ_[ℓ] E.openPart false).obj
        ((Charts.closedPart F ℤ_[ℓ] V₁ false).obj (constantTwist F ℓ S b)) ⟶
      (Charts.closedPart F ℤ_[ℓ] E.openPart false).obj
        ((Charts.closedPart F ℤ_[ℓ] V₂ false).obj (constantTwist F ℓ S b))}
    (hi : (Charts.closedPart F ℤ_[ℓ] E.openPart false).map ((toClosed F ℤ_[ℓ] V₁).app _) ≫ i =
      (Charts.closedPart F ℤ_[ℓ] E.openPart false).map ((toClosed F ℤ_[ℓ] V₂).app _)) :
    (Charts.closedPart F ℤ_[ℓ] E.openPart false).map
        (locusMap hV₁ (locusTwistMap hφ hZ (.empty φ) b b' d x) hb) =
      i ≫ (Charts.closedPart F ℤ_[ℓ] E.openPart false).map
        (locusMap hV₂ (locusTwistMap hφ' hZ' (.empty φ') b b' d x) hb) := by
  obtain ⟨K, _, _, _, ⟨β⟩, hK⟩ := exists_closedFunctor F ℤ_[ℓ] E.openPart
  exact map_twistExt_eq (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) β
    (fun j hj ↦ mapExactFunctor_locusTwistMap_eq E hφ hφ' hE hE' hK h hZ hZ' hj x)
    (toClosed_comp_closedTwistIso hV₁ b) (toClosed_comp_closedTwistIso hV₂ b) hi hb

section Thom

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {B : QuotientStack k} {m : ℕ}
  {χ : Fin m → Character B} {b b' : ℤ} (hb : b + m = b')

/-- The Thom class of coordinates is an inverse image for all maps of their base. -/
theorem zerosClass_eq {U : OpenPart S} (D : U.Coordinates m) {β : Map D.base B} (hβ : β.IsSmooth)
    (hw : ∀ i, (χ i).pullback β = D.weight i)
    (hφ : ((lineSum.map β hw).comp D.map).IsSmooth)
    (hZ : ((lineSum.map β hw).comp D.map).IsPreimage (Set.range (lineSum.coordinate χ)) D.zeros) :
    c.zerosClass D hb = locusTwistMap hφ hZ (.empty _) b b' (2 * m) (c.thom χ hb) := by
  rw [ChernClasses.zerosClass, ← c.locusTwistMap_thom D.weight hb hβ hw]
  exact locusTwistMap_locusTwistMap D.isSmooth_map (lineSum.isSmooth_map β hw hβ)
    (lineSum.isPreimage_map hw) (.empty _) D.isPreimage_map (.empty _) hφ rfl hZ (.empty _) _

variable {U₁ U₂ : OpenPart S} (D₁ : U₁.Coordinates m) (D₂ : U₂.Coordinates m) {β₁ : Map D₁.base B}
  {β₂ : Map D₂.base B} (hβ₁ : β₁.IsSmooth) (hβ₂ : β₂.IsSmooth)
  (hw₁ : ∀ i, (χ i).pullback β₁ = D₁.weight i) (hw₂ : ∀ i, (χ i).pullback β₂ = D₂.weight i)
  (hE₁ : (((lineSum.map β₁ hw₁).comp D₁.map).comp E.inclusion).IsSmooth)
  (hE₂ : (((lineSum.map β₂ hw₂).comp D₂.map).comp E.inclusion).IsSmooth)
  (h : (((lineSum.map β₁ hw₁).comp D₁.map).comp E.inclusion).Translation
    (((lineSum.map β₂ hw₂).comp D₂.map).comp E.inclusion))

include hβ₁ hβ₂ hE₁ hE₂ h in
/-- **The Thom classes of coordinates that agree on a closed substack.** -/
theorem map_thomMap_eq {V₁ V₂ : OpenPart S}
    (hV₁ : ∀ p : Chart S F, p.point ∈ V₁.1 p.ring ↔ p.locusIdeal D₁.zeros = ⊤)
    (hV₂ : ∀ p : Chart S F, p.point ∈ V₂.1 p.ring ↔ p.locusIdeal D₂.zeros = ⊤)
    {i : (Charts.closedPart F ℤ_[ℓ] E.openPart false).obj
        ((Charts.closedPart F ℤ_[ℓ] V₁ false).obj (constantTwist F ℓ S b)) ⟶
      (Charts.closedPart F ℤ_[ℓ] E.openPart false).obj
        ((Charts.closedPart F ℤ_[ℓ] V₂ false).obj (constantTwist F ℓ S b))}
    (hi : (Charts.closedPart F ℤ_[ℓ] E.openPart false).map ((toClosed F ℤ_[ℓ] V₁).app _) ≫ i =
      (Charts.closedPart F ℤ_[ℓ] E.openPart false).map ((toClosed F ℤ_[ℓ] V₂).app _)) :
    (Charts.closedPart F ℤ_[ℓ] E.openPart false).map (thomMap c D₁ hV₁ hb) =
      i ≫ (Charts.closedPart F ℤ_[ℓ] E.openPart false).map (thomMap c D₂ hV₂ hb) := by
  have hφ₁ : ((lineSum.map β₁ hw₁).comp D₁.map).IsSmooth :=
    (lineSum.isSmooth_map β₁ hw₁ hβ₁).comp D₁.isSmooth_map
  have hφ₂ : ((lineSum.map β₂ hw₂).comp D₂.map).IsSmooth :=
    (lineSum.isSmooth_map β₂ hw₂ hβ₂).comp D₂.isSmooth_map
  have hZ₁ := (lineSum.isPreimage_map hw₁).comp D₁.isPreimage_map
  have hZ₂ := (lineSum.isPreimage_map hw₂).comp D₂.isPreimage_map
  have h₁ := map_locusMap_eq E hφ₁ hφ₂ hE₁ hE₂ h hZ₁ hZ₂ hV₁ hV₂ (c.thom χ hb)
    (by push_cast; lia) hi
  rw [← zerosClass_eq c hb D₁ hβ₁ hw₁, ← zerosClass_eq c hb D₂ hβ₂ hw₂] at h₁
  exact h₁

include hβ₁ hβ₂ hE₁ hE₂ h in
/-- The Thom classes of coordinates that agree on a closed substack, if they have the same zeros
there. -/
theorem closedPair_comp_map_thomMap {V₀ V₁ V₂ : OpenPart S} (h₁ : IsUnion V₀ E.openPart V₁)
    (h₂ : IsUnion V₀ E.openPart V₂)
    (hV₁ : ∀ p : Chart S F, p.point ∈ V₁.1 p.ring ↔ p.locusIdeal D₁.zeros = ⊤)
    (hV₂ : ∀ p : Chart S F, p.point ∈ V₂.1 p.ring ↔ p.locusIdeal D₂.zeros = ⊤) :
    h₁.closedPair F ℤ_[ℓ] (constantTwist F ℓ S b) ≫
        (Charts.closedPart F ℤ_[ℓ] E.openPart false).map (thomMap c D₁ hV₁ hb) =
      h₂.closedPair F ℤ_[ℓ] (constantTwist F ℓ S b) ≫
        (Charts.closedPart F ℤ_[ℓ] E.openPart false).map (thomMap c D₂ hV₂ hb) := by
  obtain ⟨i, hi, hi'⟩ := exists_closedPair_comp h₁ h₂ (F := F) (R := ℤ_[ℓ])
    (M := constantTwist F ℓ S b)
  rw [map_thomMap_eq E c hb D₁ D₂ hβ₁ hβ₂ hw₁ hw₂ hE₁ hE₂ h hV₁ hV₂ hi', ← Category.assoc, hi]

end Thom

end FurtherNotions.WebsterWilliamson
