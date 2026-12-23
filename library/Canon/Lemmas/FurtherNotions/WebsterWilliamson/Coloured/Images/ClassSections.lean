import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Branching
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps

/-!
# Classes of Tate twists as maps to direct images

Let a direct image of the constant sheaf on a quotient stack have no condition on the support of the
sections. A class of the Tate twists of this stack gives a map from the constant sheaf to the direct
image. The map of a correspondence takes it to a sum of such maps: the inverse image of the class is
a combination of inverse images of other classes with powers of a Chern class, and the classes with
the last power remain.

## Main definitions

* `FurtherNotions.WebsterWilliamson.twistProduct z h`: the product with a class.
* `FurtherNotions.WebsterWilliamson.ClosedOver.HasFullSupport`: no condition on the support.
* `FurtherNotions.WebsterWilliamson.ClosedOver.toSections`: the restriction to the closed part.
* `FurtherNotions.WebsterWilliamson.ClosedOver.classSection hP z h`: the map to the direct image.

## Main results

* `FurtherNotions.WebsterWilliamson.Correspondence.classSection_comp_arrow`: the effect of a
  correspondence.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Generic

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- An additive functor on a combination of composites. -/
theorem comp_map_sum_zsmul [Preadditive A] [Preadditive B] (G : A ⥤ B) [G.Additive] {α : Type*}
    [Fintype α] {X : B} {Y Z : A} {M : α → A} (v : X ⟶ G.obj Y) (u : α → ℤ) (x : ∀ a, Y ⟶ M a)
    (y : ∀ a, M a ⟶ Z) :
    v ≫ G.map (∑ a, u a • x a ≫ y a) = ∑ a, u a • (v ≫ G.map (x a)) ≫ G.map (y a) := by
  simp [G.map_sum, G.map_zsmul, Preadditive.comp_sum]

/-- Inverse images of adjuncts. -/
theorem homEquiv_comp_adjunctMap {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {L' : A ⥤ C} {R' : C ⥤ A}
    (adj' : L' ⊣ R') {f : B ⥤ C} {c : L ⋙ f ≅ L'} {X : A} {O N : B} {O' N' : C} {i : L.obj X ⟶ O}
    {i' : L'.obj X ⟶ O'} {j : f.obj O ⟶ O'} (h : c.hom.app X ≫ i' = f.map i ≫ j)
    {ν : f.obj N ⟶ N'} {s : O ⟶ N} {s' : O' ⟶ N'} (hs : f.map s ≫ ν = j ≫ s') :
    adj.homEquiv _ _ (i ≫ s) ≫ adjunctMap adj adj' c ν = adj'.homEquiv _ _ (i' ≫ s') := by
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [homEquiv_symm_comp_adjunctMap, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Functor.map_comp, Category.assoc, hs, ← reassoc_of% h, Iso.inv_hom_id_app_assoc]

/-- Combinations of extensions as maps of degree zero. -/
theorem twistExt_sum [Abelian A] [HasExt.{w} A] [HasDerivedCategory A] {O : ℤ → A} {b b' : ℤ}
    {d : ℕ} {α : Type*} (s : Finset α) (u : α → ℤ) (x : α → Ext (O b) (O b') d)
    (h : 2 * b + d = 2 * b') :
    twistExt (∑ a ∈ s, u a • x a) h = ∑ a ∈ s, u a • twistExt (x a) h := by
  let f : Ext (O b) (O b') d →+ (twist O b ⟶ twist O b') :=
    .mk' (twistExt · h) fun x y ↦ extShift_add x y h
  exact (map_sum f _ s).trans (Finset.sum_congr rfl fun a _ ↦ map_zsmul f _ _)

end Generic

namespace ClosedOver

/-- There is no condition on the support of the sections. -/
def HasFullSupport {k : Type} [Field k] {S : QuotientStack k} (P : ClosedOver S) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A), x ∈ P.support.1 A →
    Subsingleton A

theorem Hom.hasFullSupport {k : Type} [Field k] {S : QuotientStack k} {P Q : ClosedOver S}
    (f : Hom P Q) (hQ : Q.HasFullSupport) : P.HasFullSupport :=
  fun A _ _ x hx ↦ hQ A _ (f.mem_support A x hx)

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S : QuotientStack k} {P Q : ClosedOver S}
  (hP : P.HasFullSupport)

/-- The restriction of a complex to the closed part, as sections. -/
def toSections (X : Plus (WeilSheaf P.source F ℤ_[ℓ])) : X ⟶ (P.sections F ℓ).obj X :=
  (toClosed F ℤ_[ℓ] P.closed).app X ≫
    (@asIso _ _ _ _ _ (isIso_fromSupport hP ((closedPart F ℤ_[ℓ] P.closed false).obj X))).inv

theorem toSections_comp (X : Plus (WeilSheaf P.source F ℤ_[ℓ])) :
    toSections hP X ≫ (fromSupport F ℤ_[ℓ] P.support).app _ =
      (toClosed F ℤ_[ℓ] P.closed).app X :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

theorem toSections_naturality {X Y : Plus (WeilSheaf P.source F ℤ_[ℓ])} (f : X ⟶ Y) :
    toSections hP X ≫ (P.sections F ℓ).map f = f ≫ toSections hP Y := by
  have := isIso_fromSupport hP ((closedPart F ℤ_[ℓ] P.closed false).obj Y)
  refine (cancel_mono ((fromSupport F ℤ_[ℓ] P.support).app
    ((closedPart F ℤ_[ℓ] P.closed false).obj Y))).1 ?_
  have h₁ := (fromSupport F ℤ_[ℓ] P.support).naturality ((closedPart F ℤ_[ℓ] P.closed false).map f)
  have h₂ := (toClosed F ℤ_[ℓ] P.closed).naturality f
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toSections_comp hP X)).trans ?_)
  exact h₂.symm.trans ((congrArg (f ≫ ·) (toSections_comp hP Y)).symm.trans
    (Category.assoc _ _ _).symm)

/-- The inverse image of the restriction to the closed part. -/
theorem Hom.map_toSections (f : Hom P Q) (hQ : Q.HasFullSupport)
    {M : Plus (Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    {M' : Plus (Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ]))}
    (m : (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') :
    (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.map (toSections hQ M) ≫ f.sectionsMap m =
      m ≫ toSections hP M' := by
  have := isIso_fromSupport hP ((closedPart F ℤ_[ℓ] P.closed false).obj M')
  refine (cancel_mono ((fromSupport F ℤ_[ℓ] P.support).app
    ((closedPart F ℤ_[ℓ] P.closed false).obj M'))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapSupport_comp ..)).trans ?_)
  refine Eq.trans ?_ ((congrArg (m ≫ ·) (toSections_comp hP M')).symm.trans
    (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (comp_mapClosed f.isSmooth f.mem_closed m)
  rw [← toSections_comp hQ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp ..).symm)

/-- The sections of a member of a family of sheaves. -/
theorem exists_sections_iso {O O' : ℤ → WeilSheaf P.source F ℤ_[ℓ]} {b : ℤ} {s : O b ⟶ O' b}
    (hs : IsOpenQuotient (openSubstack_of_hom F P.closed) s) :
    ∃ e : (P.sections F ℓ).obj (twist O b) ≅ twist O' b,
      toSections hP (twist O b) ≫ e.hom = twistHom s := by
  obtain ⟨e, he⟩ := exists_twist_iso_closedPart hs
  refine ⟨@asIso _ _ _ _ _ (isIso_fromSupport hP ((closedPart F ℤ_[ℓ] P.closed false).obj
    (twist O b))) ≪≫ e.symm, ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) (toSections_comp hP _)).trans
    ((Iso.comp_inv_eq _).2 he.symm))

variable [NeZero (ℓ : k)]

/-- The inverse image of the twists of the constant sheaf. -/
def unit (b : ℤ) : constantTwist F ℓ S b ⟶ P.image F ℓ b :=
  (P.directAdjunction F ℓ).homEquiv _ _
    ((twistIso (constantIso F P.isSmooth ℓ) b).hom ≫ toSections hP _)

theorem unit_comp_pull (f : Hom P Q) (hQ : Q.HasFullSupport) (b : ℤ) :
    unit (F := F) (ℓ := ℓ) hQ b ≫ f.pull F ℓ b = unit hP b :=
  homEquiv_comp_adjunctMap (Q.directAdjunction F ℓ) (P.directAdjunction F ℓ)
    (derivedPlusCompIso_comp_twistIso (map_constantIso_comp F ℓ Q.isSmooth f.isSmooth P.isSmooth
      f.comp_toMap b)) (f.map_toSections hP hQ _)

end ClosedOver

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {d d' : ℕ} {b b' b'' : ℤ}

section Classes

variable (z : TwistClasses F ℓ S d) (z' : TwistClasses F ℓ S d')

/-- The product with a class of the Tate twists, as a map of degree zero. -/
def twistProduct (h : b + d = b') : constantTwist F ℓ S b ⟶ constantTwist F ℓ S b' :=
  twistExt (z b b' h) (by push_cast; lia)

/-- The product with two classes. -/
theorem twistProduct_comp (h : b + d = b') (h' : b' + d' = b'') (h'' : b + (d + d' : ℕ) = b'') :
    twistProduct z h ≫ twistProduct z' h' = twistProduct (z.mul z') h'' := by
  subst h
  exact twistExt_comp _ _ _ _ _

/-- The inverse image of the product with a class. -/
theorem map_twistProduct {φ : Map T S} (hφ : φ.IsSmooth) (h : b + d = b') :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (twistProduct z h) ≫
        (twistIso (constantIso F hφ ℓ) b').hom =
      (twistIso (constantIso F hφ ℓ) b).hom ≫ twistProduct (z.pull @hφ) h := by
  refine map_twistExt (constantIso F hφ ℓ) (y := z.pull @hφ b b' h) ?_ _
  have h₁ : z.pull @hφ b b' h = ((Ext.mk₀ (constantIso F hφ ℓ b).inv).comp
      ((z b b' h).mapExactFunctor (inverseImage hφ ℤ_[ℓ])) (zero_add _)).comp
        (Ext.mk₀ (constantIso F hφ ℓ b').hom) (add_zero _) := rfl
  rw [h₁, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- The product with the identity of a Tate twist. -/
theorem twistExt_product_unit (hd : d' = d) (h : b + d = b') :
    twistExt (Classes.product z' (Classes.unit F ℓ S b) b' (2 * d)) (by push_cast; lia) =
      twistProduct z' (hd ▸ h) := by
  subst hd
  rw [Classes.product_unit _ h]
  rfl

/-- The products determine the maps. -/
theorem twistProduct_congr {z : TwistClasses F ℓ S d} {z' : TwistClasses F ℓ S d'} (h : b + d = b')
    (h' : b + d' = b') (hz : z.Equal z') : twistProduct z h = twistProduct z' h' := by
  obtain rfl : d' = d := by omega
  rw [← twistExt_product_unit z rfl h, ← twistExt_product_unit z' rfl h']
  exact congrArg (fun x : Classes _ ↦ twistExt (x b' (2 * d')) _) (hz _ _)

/-- A combination of products of classes with powers of a Chern class. -/
theorem twistProduct_eq_sum (c : ChernClasses.{w} k F ℓ) {α : Type*} [Fintype α] {χ : Character S}
    {e p : α → ℕ} {y : ∀ a, TwistClasses F ℓ S (e a)} (hd : ∀ a, e a + p a = d)
    (hz : ∀ (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (x : Classes X),
      Classes.product z x = ∑ a, c.signedProduct χ (p a) (y a) x)
    (h : b + d = b') {t : α → ℤ} (ht : ∀ a, t a + p a = b') (ht' : ∀ a, b + e a = t a) :
    twistProduct z h =
      ∑ a, (-1 : ℤ) ^ p a • (twistProduct (y a) (ht' a) ≫ chernPow c χ (p a) (ht a)) := by
  have sum_smul_apply {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (u : α → ℤ_[ℓ])
      (x : α → Classes X) (n : ℕ) : (∑ a, u a • x a) b' n = ∑ a, u a • x a b' n := by
    rw [Finset.sum_apply, Finset.sum_apply]
    rfl
  have h₁ : Classes.product z (Classes.unit F ℓ S b) b' (2 * d) = ∑ a, (-1 : ℤ) ^ p a •
      Classes.product ((y a).mul fun _ _ h ↦ c.pow χ (p a) h) (Classes.unit F ℓ S b) b'
        (2 * d) := by
    rw [hz]
    refine (sum_smul_apply ..).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [c.mul_pow_eq_product, ← Classes.product_mul, Int.cast_smul_eq_zsmul]
  rw [← twistExt_product_unit z rfl h, h₁, twistExt_sum]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ • ·) ?_
  rw [twistExt_product_unit _ (hd a) h]
  exact (twistProduct_comp ..).symm

end Classes

namespace ClosedOver

variable {P Q : ClosedOver S}

/-- The product with a class of the Tate twists on a direct image. -/
def mulClass (z : TwistClasses F ℓ P.source d) (h : b + d = b') :
    P.image F ℓ b ⟶ P.image F ℓ b' :=
  (P.direct F ℓ).map ((P.sections F ℓ).map (twistProduct z h))

/-- The inverse image of a product with a class. -/
theorem Hom.mulClass_comp_pull (f : Hom P Q) (z : TwistClasses F ℓ Q.source d) (h : b + d = b') :
    mulClass z h ≫ f.pull F ℓ b' = f.pull F ℓ b ≫ mulClass (z.pull f.isSmooth) h := by
  refine (map_adjunctMap ..).trans (Eq.trans ?_ (adjunctMap_map ..).symm)
  refine congrArg (adjunctMap _ _ _) ?_
  exact map_comp_mapSupport _ (map_comp_mapClosed _ (map_twistProduct z f.isSmooth h) _) _

section Sections

variable (hP : P.HasFullSupport)

/-- The map to a direct image that a class of the Tate twists gives. -/
def classSection (z : TwistClasses F ℓ P.source d) (h : b + d = b') :
    constantTwist F ℓ S b ⟶ P.image F ℓ b' :=
  unit hP b ≫ mulClass z h

theorem classSection_congr {z : TwistClasses F ℓ P.source d} {z' : TwistClasses F ℓ P.source d'}
    (h : b + d = b') (h' : b + d' = b') (hz : z.Equal z') :
    classSection hP z h = classSection hP z' h' :=
  congrArg (fun f ↦ unit hP b ≫ (P.direct F ℓ).map ((P.sections F ℓ).map f))
    (twistProduct_congr h h' hz)

/-- The inverse image of a class. -/
theorem classSection_comp_pull (f : Hom P Q) (hQ : Q.HasFullSupport)
    (z : TwistClasses F ℓ Q.source d) (h : b + d = b') :
    classSection hQ z h ≫ f.pull F ℓ b' = classSection hP (z.pull f.isSmooth) h := by
  rw [classSection, Category.assoc, f.mulClass_comp_pull, ← Category.assoc, unit_comp_pull hP f hQ,
    classSection]

end Sections

end ClosedOver

namespace Correspondence

open ClosedOver

variable {c : ChernClasses.{w} k F ℓ} {Q Q' : ClosedOver S} {K : Correspondence Q Q'} {n : ℕ}
  (hK : K.right.IsSplit c K.character n) (hQ : Q.HasFullSupport) (hQ' : Q'.HasFullSupport)
  {α : Type*} [Fintype α] {q : α → ℕ} {e : α → ℕ}
  {z : TwistClasses F ℓ Q.source d} {y : ∀ a, TwistClasses F ℓ Q'.source (e a)}

/-- The map of a correspondence on a class: the classes with the last power remain. -/
theorem classSection_comp_arrow [DecidableEq α] (hq : ∀ a, q a ≤ n) (hd : ∀ a, e a + q a = d)
    (hz : c.IsPullSum K.character K.left.isSmooth K.right.isSmooth z q y)
    (h : b + d = b') (h' : b'' + n = b') (hy : ∀ a, q a = n → b + e a = b'') :
    classSection hQ z h ≫ arrow hK h' =
      (-1 : ℤ) ^ n • ∑ a : {a // q a = n}, classSection hQ' (y a) (hy a a.2) := by
  have hM := K.right.hasFullSupport hQ'
  let t (i : Fin (n + 1)) : ℤ := b' - (i : ℕ)
  have ht (i) : t i + (i : ℕ) = b' := sub_add_cancel _ _
  let q' (a : α) : Fin (n + 1) := ⟨q a, Nat.lt_succ_of_le (hq a)⟩
  have hy' (i) (a : {a // q' a = i}) : b + e a = t i := by
    obtain ⟨a, rfl⟩ := a
    have := hd a
    simp only [t, q']
    omega
  obtain rfl : b'' = t (Fin.last n) := eq_sub_of_add_eq h'
  refine (congrArg (_ ≫ ·) (arrow_eq hK ht)).trans (((hK b' t ht).coefficient_comp
    (classSection hQ z h) (K.left.pull F ℓ b') (Fin.last n)).symm.trans ?_)
  refine (congrFun (IsImageBasis.coefficient_eq (y := fun i ↦ ∑ a : {a // q' a = i},
    (-1 : ℤ) ^ (i : ℕ) • classSection hQ' (y a) (hy' i a)) ?_) (Fin.last n)).trans ?_
  · have key : classSection hM (z.pull K.left.isSmooth) h =
        ∑ a, (-1 : ℤ) ^ q a • (classSection hM ((y a).pull K.right.isSmooth)
          (hy' (q' a) ⟨a, rfl⟩) ≫ mulPow c K.character (ht (q' a))) := by
      have : (K.middle.direct F ℓ).Additive :=
        (K.middle.directAdjunction F ℓ).right_adjoint_additive
      let G := (closedPart F ℤ_[ℓ] K.middle.closed false ⋙
        closedPart F ℤ_[ℓ] K.middle.support true) ⋙ K.middle.direct F ℓ
      have h₁ := twistProduct_eq_sum _ c hd (hz · ·) h (fun a ↦ ht (q' a)) fun a ↦
        hy' (q' a) ⟨a, rfl⟩
      exact (congrArg (fun f ↦ unit hM b ≫ G.map f) h₁).trans (comp_map_sum_zsmul G ..)
    refine Eq.trans ?_ ((classSection_comp_pull hM K.left hQ z h).trans key).symm
    refine .trans ?_ ((Equiv.sigmaFiberEquiv q').sum_comp _)
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ (Preadditive.sum_comp ..).trans
      (Finset.sum_congr rfl fun a _ ↦ (Preadditive.zsmul_comp ..).trans ?_)
    obtain ⟨a, rfl⟩ := a
    exact congrArg (_ • ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (classSection_comp_pull ..)))
  · have hq' (a) : q' a = Fin.last n ↔ q a = n := Fin.ext_iff
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (.subtypeEquivRight hq') _ _ fun _ ↦ rfl

end Correspondence

end FurtherNotions.WebsterWilliamson
