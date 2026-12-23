import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedUnion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMap

/-!
# Thom classes and Chern classes

Let coordinates be given on a quotient stack, with characters of a base. The product with the Thom
class of the coordinates commutes with the products with the Chern classes of the characters of the
base.

## Main results

* `FurtherNotions.WebsterWilliamson.map_comp_locusMap`: classes on common zeros and products with
  classes of the whole stack.
* `FurtherNotions.WebsterWilliamson.map_chernPow_comp_thomMap`: products with powers of Chern classes.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A map between two quotients of a localisation is determined by its composite with the
projection. -/
theorem map_comp_eq_of_isLocalisation {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A C : D ⥤ D}
    {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η) [C.CommShift ℤ] [C.IsTriangulated]
    {K K' N N' : D} {c : C.obj K ≅ N} {c' : C.obj K' ≅ N'} {r : K ⟶ N} {r' : K' ⟶ N'}
    (hr : η.app K ≫ c.hom = r) (hr' : η.app K' ≫ c'.hom = r') {f : K ⟶ K'} {g : N ⟶ N'}
    (hg : r ≫ g = f ≫ r') : C.map f ≫ c'.hom = c.hom ≫ g := by
  have := h.isIso_map_right K
  subst hr hr'
  refine (Iso.eq_comp_inv _).1 (h.desc_unique (η.app K) ?_)
  have h₁ := η.naturality f
  simp only [Functor.id_obj, Functor.id_map] at h₁
  rw [← h₁, ← Category.assoc, ← Category.assoc, hg]
  simp

section Twists

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A] [HasDerivedCategory A]
  {O O' : ℤ → A} {a b : ℤ}

/-- A map between two families and an extension, as maps of degree zero. -/
theorem twistHom_comp_twistExt_eq {i : ℕ} {r : ∀ b, O b ⟶ O' b} {x : Ext (O b) (O a) i}
    {y : Ext (O' b) (O' a) i} (hi : 2 * b + i = 2 * a)
    (h : (Ext.mk₀ (r b)).comp y (zero_add i) = x.comp (Ext.mk₀ (r a)) (add_zero i)) :
    twistHom (r b) ≫ twistExt y hi = twistExt x hi ≫ twistHom (r a) := by
  rw [← twistExt_mk₀ (r b) (add_zero _), ← twistExt_mk₀ (r a) (add_zero _),
    twistExt_comp _ _ _ _ (zero_add i), h, twistExt_comp]

/-- Extensions with the same product, as maps of degree zero. -/
theorem twistExt_comp_twistExt_eq {a' b' : ℤ} {i j n : ℕ} {x : Ext (O b) (O a) i}
    {y : Ext (O a) (O' a') j} {x' : Ext (O b) (O' b') j} {y' : Ext (O' b') (O' a') i}
    {hn : i + j = n} {hn' : j + i = n} (h : x.comp y hn = x'.comp y' hn')
    {h₁ : 2 * b + i = 2 * a} {h₂ : 2 * a + j = 2 * a'} {h₃ : 2 * b + j = 2 * b'}
    {h₄ : 2 * b' + i = 2 * a'} :
    twistExt x h₁ ≫ twistExt y h₂ = twistExt x' h₃ ≫ twistExt y' h₄ := by
  rw [twistExt_comp _ _ _ _ hn, h, twistExt_comp]

end Twists

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {V : OpenPart S} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

section Classes

variable {Z : Set (SemiInvariant S)}
  (hV : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal Z = ⊤) {a a' b b' : ℤ}
  {m : constantTwist F ℓ S b ⟶ constantTwist F ℓ S a}
  {g : twist (Charts.constantSheaf F ℓ Z) b ⟶ twist (Charts.constantSheaf F ℓ Z) a}
  (hg : twistHom (constantRestriction F ℓ (Set.empty_subset Z) b) ≫ g =
    m ≫ twistHom (constantRestriction F ℓ (Set.empty_subset Z) a))

include hg in
/-- The restriction of a map to the common zeros of some functions. -/
theorem map_comp_closedTwistIso :
    (Charts.closedPart F ℤ_[ℓ] V false).map m ≫ (closedTwistIso hV a).hom =
      (closedTwistIso hV b).hom ≫ g := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] V false
  exact map_comp_eq_of_isLocalisation (isLocalisation_toClosed F ℤ_[ℓ] V)
    (toClosed_comp_closedTwistIso hV b) (toClosed_comp_closedTwistIso hV a) hg

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

include hg in
/-- Classes on the common zeros of some functions and maps of the whole stack. -/
theorem map_comp_locusMap {d : ℕ}
    {x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (Charts.constantSheaf F ℓ Z b)
      (Charts.constantSheaf F ℓ ∅ b') d}
    {y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (Charts.constantSheaf F ℓ Z a)
      (Charts.constantSheaf F ℓ ∅ a') d} {h : 2 * b + d = 2 * b'} {h' : 2 * a + d = 2 * a'}
    {m' : constantTwist F ℓ S b' ⟶ constantTwist F ℓ S a'}
    (hm : g ≫ twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) y h' =
      twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) x h ≫ m') :
    (Charts.closedPart F ℤ_[ℓ] V false).map m ≫ locusMap hV y h' = locusMap hV x h ≫ m' :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_comp_closedTwistIso hV hg)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans (Category.assoc _ _ _).symm)))

end Classes

section Thom

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)
  (hD : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal D.zeros = ⊤) (ψ : Character D.base)
  {a a' b b' : ℤ} (h : b + m = b') (h' : a + m = a')

/-- The Thom class of coordinates and the Chern classes of characters of the base. -/
theorem map_chernMap_comp_thomMap (ha : b + 1 = a) (ha' : b' + 1 = a') :
    (Charts.closedPart F ℤ_[ℓ] V false).map (chernMap c (D.inflate ψ) ha) ≫ thomMap c D hD h' =
      thomMap c D hD h ≫ chernMap c (D.inflate ψ) ha' := by
  obtain ⟨γ, hγ⟩ := (bijective_comp_constantRestriction (F := F) D.zeros b a 2).2
    ((c.chern (D.inflate ψ) ha).comp (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (constantRestriction F ℓ (Set.empty_subset _) a)) (add_zero 2))
  have h₁ := c.commutes_zerosClass D ψ h h' ha ha' _ rfl (add_comm _ _) γ hγ
  have h₂ : 2 * b + (2 : ℕ) = 2 * a := by push_cast; lia
  refine map_comp_locusMap hD (g := twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    γ h₂) ?_ ?_
  · exact twistHom_comp_twistExt_eq (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (r := constantRestriction F ℓ (Set.empty_subset _)) h₂ hγ
  · exact twistExt_comp_twistExt_eq (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) h₁

/-- The Thom class of coordinates and the powers of the Chern classes of characters of the base. -/
theorem map_chernPow_comp_thomMap {i : ℕ} (ha : b + i = a) (ha' : b' + i = a') :
    (Charts.closedPart F ℤ_[ℓ] V false).map (chernPow c (D.inflate ψ) i ha) ≫ thomMap c D hD h' =
      thomMap c D hD h ≫ chernPow c (D.inflate ψ) i ha' := by
  induction i generalizing b b' with
  | zero =>
    obtain rfl : b = a := by simpa using ha
    obtain rfl : b' = a' := by simpa using ha'
    rw [chernPow_zero, chernPow_zero, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  | succ i ih =>
    have h₁ : b + 1 + i = a := by push_cast at ha; lia
    have h₂ : b' + 1 + i = a' := by push_cast at ha'; lia
    have h₃ : b + 1 + m = b' + 1 := by lia
    rw [chernPow_succ c (D.inflate ψ) ha rfl h₁, chernPow_succ c (D.inflate ψ) ha' rfl h₂,
      Functor.map_comp, Category.assoc, ih h₃ h₁ h₂, ← Category.assoc,
      map_chernMap_comp_thomMap c D hD ψ h h₃ rfl rfl, Category.assoc]

end Thom

end FurtherNotions.WebsterWilliamson
