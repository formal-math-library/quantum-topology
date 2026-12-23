import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMap
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedClasses

/-!
# Direct images as products with Thom classes

Let an open substack contain the common zeros of some coordinates. The direct image of a class of
the open substack is the product with the Thom class of a class on the common zeros: the one that
has the same restriction to them.

## Main results

* `StatementNotions.EtaleCohomology.mapExactFunctor_extLift_comp`: the image of an extension that is
  given by its image.
* `FurtherNotions.WebsterWilliamson.exists_comp_thomMap_eq_gysinSum`: the direct image.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

section Generic

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w'} B]

/-- The image of an extension that is given by its image. -/
theorem StatementNotions.EtaleCohomology.mapExactFunctor_extLift_comp (R : Type*) [CommRing R]
    [Linear R A] [Linear R B] (V : A ⥤ B) [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] {X L M : A} {X' L' M' : B} {e : V.obj X ≅ X'} {f : V.obj L ≅ L'}
    {r : L ⟶ M} {h : ∀ n, Function.Bijective (V.mapExtAddHom X M n)} {g : V.obj M ≅ M'}
    {r' : L' ⟶ M'} (hr : V.map r ≫ g.hom = f.hom ≫ r') {n : ℕ} {l : Ext X' L' n →ₗ[R] Ext X M n}
    (hl : l = extLift R V e f r h n) (y : Ext X' L' n) :
    ((l y).mapExactFunctor V).comp (Ext.mk₀ g.hom) (add_zero n) =
      (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ r') (add_zero n)) (zero_add n) := by
  subst hl
  have h₁ := congrArg (fun z ↦ (Ext.mk₀ e.hom).comp (z.comp (Ext.mk₀ g.hom) (add_zero n))
    (zero_add n)) (extMap_extLift R V (h := h) (e := e) (f := f) (r := r) y)
  simpa [extMap_apply, hr] using h₁

namespace FurtherNotions.WebsterWilliamson

variable [HasDerivedCategory A] [HasDerivedCategory B] {O P : ℤ → A} {X : A} {s b b' : ℤ} {n : ℕ}
  {K : Plus A} (c : K ≅ twist P b)

/-- The product of extensions by members of two families, as maps to shifted objects. -/
theorem toTwist_comp_inv_comp {d m : ℕ} (hs : s + n = 2 * b) (z : Ext X (P b) n)
    (τ : Ext (P b) (O b') d) (h : 2 * b + d = 2 * b') (hn : n + d = m) (hs' : s + m = 2 * b') :
    (toTwist hs z ≫ c.inv) ≫ c.hom ≫ twistExt τ h = toTwist hs' (z.comp τ hn) := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact extShift_comp z τ hn hs h

variable {V : A ⥤ B} [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  {O' P' : ℤ → B} {X' : B} {e : V.obj X ≅ X'} (f : ∀ b, V.obj (P b) ≅ P' b) {K' : Plus B}
  {c' : K' ≅ twist P' b}

/-- The image of an extension by a member of a family, if it is the product of an extension and a
map of another family. -/
theorem inv_comp_map_toTwist_comp (hs : s + n = 2 * b) {r : O' b ⟶ P' b} {y : Ext X' (O' b) n}
    {z : Ext X (P b) n} (hz : (z.mapExactFunctor V).comp (Ext.mk₀ (f b).hom) (add_zero n) =
      (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ r) (add_zero n)) (zero_add n))
    {ν : V.mapDerivedPlus.obj K ⟶ K'}
    (hν : V.mapDerivedPlus.map c.hom ≫ (twistIso f b).hom = ν ≫ c'.hom) {t : twist O' b ⟶ K'}
    (ht : t ≫ c'.hom = twistHom r) :
    (shiftIso V s e).inv ≫ V.mapDerivedPlus.map (toTwist hs z ≫ c.inv) ≫ ν =
      toTwist hs y ≫ t := by
  have h₁ := extShift_comp y (Ext.mk₀ r) (add_zero n) hs (add_zero (2 * b))
  rw [extShift_mk₀] at h₁
  have h₂ := map_comp_shiftIso V hz hs
  rw [← cancel_mono c'.hom, Category.assoc, Category.assoc, Category.assoc, ht, ← hν,
    Iso.inv_comp_eq, ← V.mapDerivedPlus.map_comp_assoc, Category.assoc, c.inv_hom_id,
    Category.comp_id]
  exact h₂.trans (congrArg (_ ≫ ·) h₁.symm)

end FurtherNotions.WebsterWilliamson

end Generic

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {U V : OpenPart S} {m : ℕ} (D : U.Coordinates m)
  (hD : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal D.zeros = ⊤)
  {s b a a' : ℤ} {ε : ℕ} (hε : ε ≤ 1) (hs : s + ε = 2 * b) (h : a + m = a')

include hε in
/-- The direct image of a class of the open substack is the product of its restriction to the common
zeros with the Thom class. -/
theorem exists_comp_thomMap_eq_gysinSum
    (y : _ ⟶ constantTwist F ℓ (Weil.openSubstack U) a) :
    ∃ x : _ ⟶ (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S a),
      (shiftIso (inverseImage U.isSmooth_inclusion ℤ_[ℓ]) s
          (regularIso F U.isSmooth_inclusion ℓ)).inv ≫
        (inverseImage U.isSmooth_inclusion ℤ_[ℓ]).mapDerivedPlus.map x ≫
          mapClosed (U := openPreimage U.inclusion V)
            U.isSmooth_inclusion (fun _ _ _ _ h ↦ h)
              (twistIso (constantIso F U.isSmooth_inclusion ℓ) a).hom =
        y ≫ (toClosed F ℤ_[ℓ] (openPreimage U.inclusion V)).app
          (constantTwist F ℓ (Weil.openSubstack U) a) ∧
      sumClass hs a' (x ≫ thomMap c D hD h) = c.gysinSum D b ε (sumClass hs a y) := by
  by_cases hb : ∃ n : ℕ, b + n = a
  · obtain ⟨n, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs n).surjective y
    obtain rfl : a' = b + (n + m : ℕ) := by push_cast; lia
    have h₁ : s + (2 * n + ε : ℕ) = 2 * (b + n) := by push_cast; lia
    let φ := U.inclusion
    have hφ : φ.IsSmooth := U.isSmooth_inclusion
    let e := closedTwistIso (ℓ := ℓ) hD (b + n)
    let z := zerosLift D.containsZeros (regularIso F hφ ℓ) (b + n) (2 * n + ε) y
    refine ⟨toTwist (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (O := Charts.constantSheaf F ℓ D.zeros) h₁ z ≫ e.inv, ?_, ?_⟩
    · let Z := (SemiInvariant.pullback · φ) '' D.zeros
      have hZ : φ.IsPreimage D.zeros Z := fun _ _ _ x I ↦ (Set.forall_mem_image
        (f := (SemiInvariant.pullback · φ)) (p := fun c ↦ SemiInvariant.value c x ∈ I)).symm
      have hD' (p : Chart (Weil.openSubstack U) F) :
          p.point ∈ (openPreimage φ V).1 p.ring ↔ p.locusIdeal Z = ⊤ :=
        (hD ((chartMap hφ).obj p)).trans (.of_eq (congrArg (Ideal.span · = ⊤) (Set.image_image
          (fun c ↦ SemiInvariant.value c p.point) (SemiInvariant.pullback · φ) D.zeros).symm))
      have h₂ := mapExactFunctor_extLift_comp (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (B := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ]
        (inverseImage hφ ℤ_[ℓ])
        (e := regularIso F hφ ℓ) (h := D.containsZeros.bijective_mapExtAddHom _ _)
        (map_constantRestriction (F := F) (ℓ := ℓ) hφ hZ (b + n))
        (l := zerosLift D.containsZeros (regularIso F hφ ℓ) (b + n) (2 * n + ε)) rfl y
      exact inv_comp_map_toTwist_comp
        (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (B := Sheaf (etaleTopology (Weil.openSubstack U) F) (ModuleCat.{0} ℤ_[ℓ])) e
        (O' := Charts.constantSheaf F ℓ ∅) (P' := Charts.constantSheaf F ℓ Z)
        (c' := closedTwistIso (ℓ := ℓ) hD' (b + n)) (locusIso F ℓ hφ hZ) h₁ h₂
        (map_closedTwistIso (ℓ := ℓ) hD hφ hD' hZ (fun _ _ _ _ h ↦ h) (b + n))
        (toClosed_comp_closedTwistIso hD' (b + n))
    · rw [sumClass_pieceClass, c.gysinSum_lof D b ε rfl, ← sumClass_pieceClass hs]
      exact congrArg (sumClass hs _) (toTwist_comp_inv_comp
        (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (O := Charts.constantSheaf F ℓ ∅) e
        h₁ z (c.zerosClass D h) _ (by lia) (by push_cast; lia))
  · obtain rfl := eq_zero_of_not_exists hs y hε hb
    exact ⟨0, by simp, (congrArg (sumClass hs a') zero_comp).trans
      ((map_zero _).trans ((congrArg (c.gysinSum D b ε) (map_zero _)).trans (map_zero _)).symm)⟩

end FurtherNotions.WebsterWilliamson
