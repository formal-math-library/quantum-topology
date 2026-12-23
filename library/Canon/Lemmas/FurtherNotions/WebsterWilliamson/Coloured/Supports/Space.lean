import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Descent
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SmoothBaseChange

/-!
# The space of a quotient stack

The space of a quotient stack is the quotient stack of the trivial group. If the group is smooth and
connected, the space is a connected cover of the quotient stack.

## Main definitions

* `WebsterWilliamson.QuotientStack.spaceStack S`: the space, as a quotient stack.
* `WebsterWilliamson.QuotientStack.fromSpace S`: the map to the quotient stack.
* `WebsterWilliamson.QuotientStack.HasConnectedGroup S`: the group is connected.

## Main results

* `WebsterWilliamson.QuotientStack.isConnectedCover_fromSpace`: the space is a connected cover.
* `FurtherNotions.WebsterWilliamson.isZero_restriction_closedPart_of_isConnectedCover`: the degrees of
  the sections with support in a closed substack are those on a connected cover.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [CommRing k] (S : QuotientStack k)

/-- The space of a quotient stack, as the quotient stack of the trivial group. -/
def spaceStack : QuotientStack k :=
  QuotientStack.mk ((Functor.const _).obj (.of PUnit)) S.space
    (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }) fun _ _ _ ↦ rfl

instance (A : Type) [CommRing A] [Algebra k A] : Subsingleton (S.spaceStack.Group A) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The map from the space to the quotient stack. -/
def fromSpace : Map S.spaceStack S where
  onGroup _ _ _ := 1
  onPoints x := x
  onGroup_mapGroup _ _ := (map_one _).symm
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := (one_smul _ _).symm

/-- The group of a quotient stack is connected: every point over a field is joined to the unit
element by a family of points over an integral domain. -/
def HasConnectedGroup : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (t : S.Group L), ∃ (D : Type) (_ : CommRing D)
    (_ : IsDomain D) (_ : Algebra k D) (i : L →ₐ[k] D) (s : S.Group D) (a b : D →ₐ[k] L),
      a.comp i = .id k L ∧ b.comp i = .id k L ∧ mapGroup a s = 1 ∧ mapGroup b s = t

variable {S} {H : Type} [CommRing H] [Algebra k H] {g : S.Group H}
  (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B), ∃! f : H →ₐ[k] B, mapGroup f g = y)

include hg

/-- If the group has a universal point, then the fibre product of the space with a point of the
quotient stack is the product with the group. -/
theorem isUniversal_fromSpace {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) :
    S.fromSpace.IsUniversal (B := A ⊗[k] H) y
      (mapGroup (S := S) (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H) g •
        mapPoint (S := S) (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H) y)
      (mapGroup (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H) g)⁻¹ where
  smul_onPoints := inv_smul_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨u, hu, hu'⟩ := hg C h'⁻¹
    let v : A ⊗[k] H →ₐ[k] C := Algebra.TensorProduct.productMap f u
    have h₁ : v.comp Algebra.TensorProduct.includeLeft = f :=
      Algebra.TensorProduct.productMap_left f u
    have h₂ : v.comp Algebra.TensorProduct.includeRight = u :=
      Algebra.TensorProduct.productMap_right f u
    refine ⟨(v, 1), ⟨h₁, ?_, ?_⟩, fun σ ⟨h₃, _, h₅⟩ ↦ Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · refine Eq.trans ?_ (mapPoint_smul (S := S) v _ _).symm
      rw [← mapGroup_comp, ← mapPoint_comp, h₁, h₂, hu, ← hx', inv_smul_smul]
      rfl
    · change mapGroup v _ * 1 = h'
      rw [mul_one, map_inv, ← mapGroup_comp, h₂, hu, inv_inv]
    · refine Algebra.TensorProduct.ext (h₃.trans h₁.symm) ((hu' _ ?_).trans h₂.symm)
      change mapGroup σ.1 _ * 1 = h' at h₅
      rw [mul_one, map_inv, ← mapGroup_comp] at h₅
      exact inv_eq_iff_eq_inv.1 h₅

/-- If the group is smooth and connected, then the space is a connected cover. -/
theorem isConnectedCover_fromSpace [Algebra.Smooth k H] (h : S.HasConnectedGroup) (F : Type)
    [CommRing F] [Algebra k F] : S.fromSpace.IsConnectedCover F where
  exists_isUniversal A _ _ y :=
    ⟨A ⊗[k] H, _, _, _, inferInstance, _, _, inferInstance, isUniversal_fromSpace hg y⟩
  exists_path L _ _ x y t h' := by
    obtain ⟨D, _, _, _, i, s, a, b, ha, hb, has, hbs⟩ := h L t
    have key (c : D →ₐ[k] L) (hc : c.comp i = .id k L) (x : S.Points L) :
        mapPoint c (s⁻¹ • mapPoint i x) = (mapGroup c s)⁻¹ • x := by
      rw [mapPoint_smul, map_inv, ← mapPoint_comp, hc, mapPoint_id]
    refine ⟨D, _, ‹_›, _, i, (s⁻¹ • mapPoint (S := S) i x : S.Points D), s, a, b,
      smul_inv_smul s _, ha, hb, (key a ha x).trans ?_, has, (key b hb x).trans ?_, hbs⟩
    · rw [has, inv_one]
      exact one_smul (S.Group L) _
    · rw [hbs]
      exact inv_smul_eq_iff.2 h'.symm
  exists_section A _ _ _ _ y P :=
    ⟨1, fun h ↦ P.2.ne_top (P.1.eq_top_of_isUnit_mem h isUnit_one),
      mapPoint (S := S) (IsScalarTower.toAlgHom k A _) y, 1, one_smul _ _⟩

end

end WebsterWilliamson.QuotientStack

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Charts DerivedCategory Limits

variable {k : Type} [Field k] [Fintype k] {T S : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {φ : Map T S} {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (h : φ.IsConnectedCover F) {R : Type}
  [CommRing R] {U V : OpenPart S}

/-- A sheaf vanishes on an open substack, if its inverse image on a connected cover does. -/
theorem isZero_restriction_of_isConnectedCover {Y : Charts.WeilSheaf S F R} (hY : IsZero
    ((Charts.restriction F R (openPreimage φ V)).obj ((inverseImage h.isSmooth R).obj Y))) :
    IsZero ((Charts.restriction F R V).obj Y) := by
  obtain ⟨v, adj, hv⟩ := h.exists_adjunction
  rw [isZero_restriction_iff_subsingleton] at hY ⊢
  exact fun q hq ↦ ⟨fun x y ↦ h.section_ext hv Y
    ((hY (v.obj q) (openSubstack_of_hom F V (adj.counit.app q) hq)).elim _ _)⟩

/-- The sections of a complex with support in a closed substack vanish in the degrees where they do
on a connected cover. -/
theorem isZero_restriction_closedPart_of_isConnectedCover {Y : Plus (Charts.WeilSheaf S F R)}
    {j : ℤ} (hY : IsZero ((Charts.restriction F R (openPreimage φ V)).obj
      ((Plus.homologyFunctor _ j).obj ((closedPart F R (openPreimage φ U) true).obj
        ((inverseImage h.isSmooth R).mapDerivedPlus.obj Y))))) :
    IsZero ((Charts.restriction F R V).obj
      ((Plus.homologyFunctor _ j).obj ((closedPart F R U true).obj Y))) := by
  obtain ⟨e⟩ := nonempty_closedPart_inverseImage_iso (F := F) h.isSmooth (R := R) (U := U)
  exact isZero_restriction_of_isConnectedCover h (hY.of_iso ((Charts.restriction F R _).mapIso
    (((inverseImage h.isSmooth R).mapDerivedPlusHomologyIso j).symm.app _ ≪≫
      (Plus.homologyFunctor _ j).mapIso (e.app Y))))

end FurtherNotions.WebsterWilliamson
