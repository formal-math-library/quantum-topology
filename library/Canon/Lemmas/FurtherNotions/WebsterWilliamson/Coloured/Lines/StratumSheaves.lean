import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.LargestQuotients
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.FlabbySheaves
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasis
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.QuotientFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChartExtensions

/-!
# Sheaves on a locally closed substack

The sheaves that vanish on an open substack and that are extensions by zero from another one are the
sheaves on a locally closed substack. They are quotients of sums of restrictions of the free sheaves
of charts. So classes are a basis for all of them, if they are for these restrictions.

## Main definitions

* `FurtherNotions.WebsterWilliamson.stratumSheaves F R U V`: the sheaves on the locally closed substack.

## Main results

* `StatementNotions.EtaleCohomology.isExtBasis_of_generators`: bases from generators.
* `FurtherNotions.WebsterWilliamson.isExtBasis_of_stratumSheaves`: bases from charts.
-/

universe w w' t v v' u u'

open CategoryTheory Limits Abelian Opposite

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An object is covered by a small family of objects, if the maps from them detect the maps from
the object. -/
theorem exists_epi_of_forall [IsGrothendieckAbelian.{t} A] {P : ObjectProperty A} {X : A}
    (hP : ∀ ⦃Z : A⦄ (g : X ⟶ Z), (∀ ⦃Y : A⦄ (f : Y ⟶ X), P Y → f ≫ g = 0) → g = 0) :
    ∃ (κ : Type t) (Y : κ → A) (p : ∐ Y ⟶ X), (∀ s, P (Y s)) ∧ Epi p := by
  let I (J : Subobject X) : Prop := ∃ (Y : A) (f : Y ⟶ X), P Y ∧ imageSubobject f = J
  choose Y f hY hf using fun s : Shrink.{t} {J // I J} ↦ ((equivShrink _).symm s).2
  refine ⟨_, Y, Sigma.desc f, hY, Preadditive.epi_of_cancel_zero _ fun g hg ↦
    hP g fun Z e hZ ↦ ?_⟩
  let s := equivShrink {J // I J} ⟨_, Z, e, hZ, rfl⟩
  have hs : (imageSubobject (f s)).arrow ≫ g = 0 :=
    imageSubobject_arrow_comp_eq_zero (by simpa using Sigma.ι Y s ≫= hg)
  rw [hf, Equiv.symm_apply_apply] at hs
  rw [← imageSubobject_arrow_comp e, Category.assoc, hs, comp_zero]

variable [HasExt.{w} A] {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] {U : A ⥤ B}
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {ι : Type*} [Fintype ι]
  {M : ι → A} {N : B} {d : ι → ℕ} {x : ∀ i, Ext (U.obj (M i)) N (d i)} {P Q : ObjectProperty A}

theorem ext_eq_of_isZero {X Y : A} (hX : IsZero X) {n : ℕ} (y z : Ext X Y n) : y = z := by
  rw [← Ext.mk₀_id_comp y, ← Ext.mk₀_id_comp z, (IsZero.iff_id_eq_zero X).1 hX, Ext.mk₀_zero,
    Ext.zero_comp, Ext.zero_comp]

/-- Classes are a basis for the zero object. -/
theorem isExtBasis_of_isZero {X : A} (hX : IsZero X) (n : ℕ) : IsExtBasis U x X n :=
  (isExtBasis_iff _ _).2 ⟨fun _ _ _ ↦ funext fun _ ↦ ext_eq_of_isZero hX _ _,
    fun _ ↦ ⟨0, ext_eq_of_isZero (U.map_isZero hX) _ _⟩⟩

/-- Classes are a basis for all objects with a property, if every such object is a quotient of one
for which they are a basis, by an object with the property. -/
theorem isExtBasis_of_forall_exists (h : ∀ X, Q X → ∃ S : ShortComplex A, S.ShortExact ∧ S.X₃ = X ∧
      Q S.X₁ ∧ ∀ n, IsExtBasis U x S.X₂ n) {X : A} (hX : Q X) (n : ℕ) : IsExtBasis U x X n := by
  simp only [isExtBasis_iff] at h ⊢
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  have h₁ (X : A) (hX : Q X) : Function.Injective (extSum U x X n) := by
    obtain ⟨S, hS, rfl, h₁, h₂⟩ := h X hX
    exact injective_extSum_of_shortExact U x hS (h₂ n).1 fun m hm ↦ ⟨(h₂ m).2, (ih m (by lia) h₁).1⟩
  obtain ⟨S, hS, rfl, h₃, h₂⟩ := h X hX
  exact ⟨h₁ _ hX, surjective_extSum_of_shortExact U x hS (h₂ n).2 (h₁ _ h₃) fun m hm ↦
    (ih m (by lia) h₃).2⟩

/-- **Bases from generators**, for the objects with a property that passes to subobjects and to
coproducts. -/
theorem isExtBasis_of_generators [IsGrothendieckAbelian.{t} A] [EnoughInjectives B]
    [PreservesColimitsOfSize.{t, t} U]
    (hP : ∀ ⦃X : A⦄, Q X → ∀ ⦃Z : A⦄ (g : X ⟶ Z), (∀ ⦃Y : A⦄ (f : Y ⟶ X), P Y → f ≫ g = 0) → g = 0)
    (hQ : ∀ ⦃X Y : A⦄ (f : X ⟶ Y) [Mono f], Q Y → Q X)
    (hQ' : ∀ {κ : Type t} {Y : κ → A} {c : Cofan Y}, IsColimit c → (∀ s, P (Y s)) → Q c.pt)
    (h : ∀ Y, P Y → ∀ n, IsExtBasis U x Y n) {X : A} (hX : Q X) (n : ℕ) : IsExtBasis U x X n := by
  refine isExtBasis_of_forall_exists (fun X hX ↦ ?_) hX n
  obtain ⟨κ, Y, p, hY, _⟩ := exists_epi_of_forall (hP hX)
  refine ⟨.mk (kernel.ι p) p (kernel.condition p), { exact := ShortComplex.exact_kernel p }, rfl,
    hQ (kernel.ι p) (hQ' (coproductIsCoproduct Y) hY), fun n ↦ (isExtBasis_iff _ _).2 ?_⟩
  exact bijective_extSum_of_isColimit U x (coproductIsCoproduct _)
    (isColimitCofanMkObjOfIsColimit U _ _ (coproductIsCoproduct _)) fun s ↦
      (isExtBasis_iff _ _).1 (h _ (hY s) n)

end StatementNotions.EtaleCohomology

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}
  {X Y : WeilSheaf S F R}

variable (F R U V) in
/-- The sheaves that vanish on the open substack `U` and that are extensions by zero from the open
substack `V`. -/
def stratumSheaves : ObjectProperty (WeilSheaf S F R) := fun X ↦
  IsZero ((Charts.restriction F R U).obj X) ∧ IsZero (closedPartObj (openSubstack_of_hom F V) X)

/-- The restriction to the complement of `V` is zero, if all maps to sheaves that vanish on `V`
are. -/
theorem isZero_closedPartObj (h : ∀ (N : WeilSheaf S F R) (f : X ⟶ N),
    IsZero ((Charts.restriction F R V).obj N) → f = 0) :
    IsZero (closedPartObj (openSubstack_of_hom F V) X) := by
  let s := toClosedPart (openSubstack_of_hom F V) X
  have hs : IsOpenQuotient (openSubstack_of_hom F V) s := isOpenQuotient_toClosedPart _ X
  exact .of_epi_eq_zero s (h _ s (isZero_restriction_of_isOpenQuotient hs))

/-- A map vanishes if it does on an open substack that contains the support of the source. -/
theorem stratumSheaves.eq_zero_of_map (h : stratumSheaves F R U V X) {f : X ⟶ Y}
    (hf : (Charts.restriction F R V).map f = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ := exists_comp_eq_of_isOpenQuotient
    (isOpenQuotient_toClosedPart (openSubstack_of_hom F V) X) hf
  rw [h.2.eq_of_src g 0, comp_zero]

/-- Subobjects. -/
theorem stratumSheaves.of_mono (h : stratumSheaves F R U V Y) (f : X ⟶ Y) [Mono f] :
    stratumSheaves F R U V X := by
  have := (Charts.extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
  let C := closedPart (J := etaleTopology S F) (R := R) (openSubstack_of_hom F V)
  have hY : IsZero (C.obj Y) := h.2
  have hX : IsZero (C.obj X) := .of_mono (C.map f) hY
  exact ⟨.of_mono ((Charts.restriction F R U).map f) h.1, hX⟩

/-- Quotients. -/
theorem stratumSheaves.of_epi (h : stratumSheaves F R U V X) (f : X ⟶ Y) [Epi f] :
    stratumSheaves F R U V Y := by
  let C := closedPart (J := etaleTopology S F) (R := R) (openSubstack_of_hom F V)
  have hX : IsZero (C.obj X) := h.2
  have hY : IsZero (C.obj Y) := .of_epi (C.map f) hX
  exact ⟨isZero_restriction_of_quotient f h.1, hY⟩

/-- Coproducts. -/
theorem stratumSheaves_of_isColimit {κ : Type} {Y : κ → WeilSheaf S F R} {c : Cofan Y}
    (hc : IsColimit c) (h : ∀ s, stratumSheaves F R U V (Y s)) : stratumSheaves F R U V c.pt := by
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  refine ⟨(IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves (Charts.restriction F R U) hc).hom_ext
    fun s ↦ (h s.as).1.eq_of_src _ _), isZero_closedPartObj fun N f hN ↦ hc.hom_ext fun s ↦ ?_⟩
  rw [comp_zero]
  exact (h s.as).eq_zero_of_map (hN.eq_of_tgt _ _)

/-- The restrictions of the free sheaves of charts. -/
theorem stratumSheaves_of_isOpenQuotient {p : Chart S F} (hp : p.point ∈ V.1 p.ring)
    {s : freeSheaf R p ⟶ X} (hs : IsOpenQuotient (openSubstack_of_hom F U) s) :
    stratumSheaves F R U V X := by
  have := hs.epi
  refine ⟨isZero_restriction_of_isOpenQuotient hs, isZero_closedPartObj fun N f hN ↦
    (cancel_epi s).1 (sectionEquiv.injective ?_)⟩
  exact ((isZero_restriction_iff_subsingleton N).1 hN p hp).elim _ _

/-- Bases on the stratum from those for good charts. -/
theorem isExtBasis_of_stratumSheaves {T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {M : ι → Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    {N : Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
    {x : ∀ i, Ext ((inverseImage hφ R).obj (M i)) N (d i)} {G : ObjectProperty (Chart S F)}
    (hG : ∀ q : Chart S F, q.point ∈ V.1 q.ring → ∀ P : PrimeSpectrum q.ring, ∃ (p : Chart S F)
      (f : p ⟶ q), IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ G p)
    (h : ∀ (p : Chart S F), G p → p.point ∈ V.1 p.ring → ∀ {X : WeilSheaf S F R}
      (s : freeSheaf R p ⟶ X), IsOpenQuotient (openSubstack_of_hom F U) s → ∀ n,
        IsExtBasis (inverseImage hφ R) x X n) (hX : stratumSheaves F R U V X) (n : ℕ) :
    IsExtBasis (inverseImage hφ R) x X n := by
  refine isExtBasis_of_generators (A := Sheaf (etaleTopology S F) (ModuleCat.{0} R))
    (P := fun X ↦ ∃ (p : Chart S F) (s : freeSheaf R p ⟶ X), G p ∧ p.point ∈ V.1 p.ring ∧
      IsOpenQuotient (openSubstack_of_hom F U) s) (fun X hX Z g hg ↦ ?_)
        (fun X Y f _ hY ↦ hY.of_mono f) (fun hc hY ↦ stratumSheaves_of_isColimit hc fun s ↦ ?_)
          (fun X ⟨p, s, hp, hp', hs⟩ ↦ h p hp hp' s hs) hX n
  · refine hX.eq_zero_of_map ?_
    ext ⟨q, hq⟩ x
    have h₁ {p : Chart S F} (j : p ⟶ q) (hp : G p) : Z.obj.map j.op (g.hom.app (op q) x) = 0 := by
      obtain ⟨Y, s, hs⟩ := exists_isOpenQuotient (hP := openSubstack_of_hom F U) (freeSheaf R p)
      obtain ⟨f, hf⟩ := exists_comp_eq_of_isOpenQuotient hs
        (f := sectionEquiv.symm (X.obj.map j.op x)) (hX.1.eq_of_tgt _ _)
      have h₂ : sectionEquiv (s ≫ f ≫ g) = 0 := by
        rw [hg f ⟨p, s, hp, openSubstack_of_hom F V j hq, hs⟩, comp_zero, map_zero]
      rw [reassoc_of% hf, sectionEquiv_comp, AddEquiv.apply_symm_apply] at h₂
      exact (NatTrans.naturality_apply g.hom j.op x).symm.trans h₂
    refine section_ext Z (T := Sieve.generate fun p f ↦ G p) (fun P ↦ ?_) ?_
    · obtain ⟨p, f, hf, hf', hp⟩ := hG q hq P
      exact ⟨p, f, Sieve.le_generate _ _ _ hp, hf, hf'⟩
    · rintro r _ ⟨p, i, j, hp, rfl⟩
      have h₂ := ConcreteCategory.congr_hom (Z.obj.map_comp j.op i.op) (g.hom.app (op q) x)
      refine (h₂.trans ((congrArg (Z.obj.map i.op) (h₁ j hp)).trans (map_zero _))).trans ?_
      exact (map_zero (Z.obj.map (i ≫ j).op).hom).symm
  · obtain ⟨p, t, -, hp, ht⟩ := hY s
    exact stratumSheaves_of_isOpenQuotient hp ht

end FurtherNotions.WebsterWilliamson
