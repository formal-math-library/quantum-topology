import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.VanishingClasses

/-!
# Maps from the regular sheaf as classes in all degrees

The direct sum of the cohomology in the degrees of one parity, with the twist that belongs to each
degree, contains the maps from a shift of the regular sheaf to the twists of the constant sheaf.
This is compatible with inverse images, with products with Chern classes, with the Frobenius map and
with the restriction to closed substacks.

## Main definitions

* `FurtherNotions.WebsterWilliamson.sumClass hs b`: a map as an element of the direct sum.

## Main results

* `FurtherNotions.WebsterWilliamson.injective_sumClass`,
  `FurtherNotions.WebsterWilliamson.exists_sumClass_eq`: the maps are the classes of one degree.
* `FurtherNotions.WebsterWilliamson.pullSum_sumClass`,
  `FurtherNotions.WebsterWilliamson.mulSum_pow_sumClass`: inverse images and products.
* `FurtherNotions.WebsterWilliamson.sumClass_mem_vanishing_iff`: classes that vanish on a closed
  substack.
-/

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson
open scoped DirectSum

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- A chosen isomorphism has the properties that follow from the one by which it was chosen. -/
private theorem comp_hom_of_eq_choose.{v, u} {C : Type u} [Category.{v} C] {X Y Z : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {e : Y ≅ Z} {p : (Y ≅ Z) → Prop} (h : ∃ x, p x)
    (he : e = h.choose) (hp : ∀ x, p x → f ≫ x.hom = g) : f ≫ e.hom = g := by
  subst he
  exact hp _ h.choose_spec

/-- Shifted classes are compatible with maps of the coefficients. -/
private theorem shift_comp_mk₀.{u₁, v₁, w₁, w₂} {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [HasExt.{w₁} C] {_ : HasDerivedCategory.{w₂} C} {X Y Z : C} {m : ℕ} (y : Ext X Y m)
    (f : Y ⟶ Z) {s t : ℤ} (h : (m : ℤ) + s = t) {W : Plus C}
    (g : (shiftFunctor (Plus C) t).obj ((Plus.singleFunctor C 0).obj Z) ⟶ W)
    (g' : (shiftFunctor (Plus C) t).obj ((Plus.singleFunctor C 0).obj Y) ⟶ W)
    (hg : (shiftFunctor (Plus C) t).map ((Plus.singleFunctor C 0).map f) ≫ g = g') :
    ((shiftFunctor (Plus C) s).map (Plus.ι.preimage ((y.comp (Ext.mk₀ f) (add_zero m)).hom ≫
        (Plus.ι.commShiftIso (m : ℤ)).inv.app ((Plus.singleFunctor C 0).obj Z)) :
          (Plus.singleFunctor C 0).obj X ⟶
            (shiftFunctor (Plus C) (m : ℤ)).obj ((Plus.singleFunctor C 0).obj Z)) ≫
      (shiftFunctorAdd' (Plus C) (m : ℤ) s t h).inv.app ((Plus.singleFunctor C 0).obj Z)) ≫ g =
    ((shiftFunctor (Plus C) s).map (Plus.ι.preimage (y.hom ≫
        (Plus.ι.commShiftIso (m : ℤ)).inv.app ((Plus.singleFunctor C 0).obj Y)) :
          (Plus.singleFunctor C 0).obj X ⟶
            (shiftFunctor (Plus C) (m : ℤ)).obj ((Plus.singleFunctor C 0).obj Y)) ≫
      (shiftFunctorAdd' (Plus C) (m : ℤ) s t h).inv.app ((Plus.singleFunctor C 0).obj Y)) ≫
        g' := by
  subst hg
  have hy : (y.comp (Ext.mk₀ f) (add_zero m)).hom =
      y.hom ≫ (shiftFunctor (DerivedCategory C) (m : ℤ)).map
        ((DerivedCategory.singleFunctor C 0).map f) := by
    first
      | rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
      | simp [ShiftedHom.comp_mk₀]
  have hι : (Plus.ι.preimage ((y.comp (Ext.mk₀ f) (add_zero m)).hom ≫
        (Plus.ι.commShiftIso (m : ℤ)).inv.app ((Plus.singleFunctor C 0).obj Z)) :
          (Plus.singleFunctor C 0).obj X ⟶
            (shiftFunctor (Plus C) (m : ℤ)).obj ((Plus.singleFunctor C 0).obj Z)) =
      (Plus.ι.preimage (y.hom ≫
        (Plus.ι.commShiftIso (m : ℤ)).inv.app ((Plus.singleFunctor C 0).obj Y)) :
          (Plus.singleFunctor C 0).obj X ⟶
            (shiftFunctor (Plus C) (m : ℤ)).obj ((Plus.singleFunctor C 0).obj Y)) ≫
        (shiftFunctor (Plus C) (m : ℤ)).map ((Plus.singleFunctor C 0).map f) := by
    apply Plus.ι.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, hy]
    exact (Category.assoc _ _ _).trans ((whisker_eq y.hom
      ((Plus.ι.commShiftIso (m : ℤ)).inv.naturality ((Plus.singleFunctor C 0).map f))).trans
        (Category.assoc _ _ _).symm)
  have hn := (shiftFunctorAdd' (Plus C) (m : ℤ) s t h).inv.naturality
    ((Plus.singleFunctor C 0).map f)
  rw [hι, Functor.map_comp]
  exact (eq_whisker ((Category.assoc _ _ _).trans ((whisker_eq _ hn).trans
    (Category.assoc _ _ _).symm)) g).trans (Category.assoc _ _ _)

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T : QuotientStack k}
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {s b b' c : ℤ} {ε : ℕ}

open scoped Classical in
/-- A map from a shift of the regular sheaf to a twist of the constant sheaf, as an element of the
cohomology in all degrees. -/
def sumClass (hs : s + ε = 2 * c) (b : ℤ) :
    (regularShift F ℓ S s ⟶ constantTwist F ℓ S b) →+ ⨁ n, Piece F ℓ S c ε n :=
  if h : ∃ n : ℕ, c + n = b then
    h.choose_spec ▸ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S c ε) h.choose).toAddMonoidHom.comp
      (pieceClass hs h.choose).symm.toAddMonoidHom
  else 0

variable (hs : s + ε = 2 * c)

/-- The element of a class of one degree. -/
theorem sumClass_pieceClass (n : ℕ) (y : Piece F ℓ S c ε n) :
    sumClass hs (c + n) (pieceClass hs n y) = DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S c ε) n y := by
  have key {m : ℕ} (hm : c + m = c + n) :
      (hm ▸ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S c ε) m).toAddMonoidHom.comp
        (pieceClass hs m).symm.toAddMonoidHom :
          (regularShift F ℓ S s ⟶ constantTwist F ℓ S (c + n)) →+ _) (pieceClass hs n y) =
        DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S c ε) n y := by
    obtain rfl : m = n := by omega
    exact congrArg (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S c ε) m)
      ((pieceClass hs m).symm_apply_apply y)
  have h : ∃ m : ℕ, c + m = c + n := ⟨n, rfl⟩
  exact (DFunLike.congr_fun (dif_pos h) _).trans (key h.choose_spec)

variable (x : regularShift F ℓ S s ⟶ constantTwist F ℓ S b)

/-- The element is zero if the degree does not appear. -/
theorem sumClass_eq_zero (h : ¬ ∃ n : ℕ, c + n = b) : sumClass hs b x = 0 :=
  DFunLike.congr_fun (dif_neg h) x

/-- The components in other degrees are zero. -/
theorem sumClass_apply_of_ne {n : ℕ} (h : c + n ≠ b) : sumClass hs b x n = 0 := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [sumClass_pieceClass]
    exact DirectSum.of_eq_of_ne _ _ _ fun hm ↦ h (by rw [hm])
  · rw [sumClass_eq_zero hs x hb, DirectSum.zero_apply]

/-- The classes of one degree are maps. -/
theorem exists_sumClass_eq {z : ⨁ n, Piece F ℓ S c ε n} (hz : ∀ n : ℕ, c + n ≠ b → z n = 0) :
    ∃ x, sumClass hs b x = z := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    refine ⟨pieceClass hs m (z m), (sumClass_pieceClass hs m _).trans (DFinsupp.ext fun n ↦ ?_)⟩
    obtain rfl | hn := eq_or_ne n m
    · exact DirectSum.lof_apply ..
    · exact (DirectSum.of_eq_of_ne _ _ _ hn).trans (hz n fun h ↦ hn (by omega)).symm
  · exact ⟨0, (map_zero _).trans (DFinsupp.ext fun n ↦ (hz n fun h ↦ hb ⟨n, h⟩).symm)⟩

/-- Inverse images. -/
theorem pullSum_sumClass {φ : Map S T} (hφ : φ.IsSmooth)
    (x : regularShift F ℓ T s ⟶ constantTwist F ℓ T b) : pullSum F ℓ hφ c ε (sumClass hs b x) =
      sumClass hs b (classPull hφ (twistIso (constantIso F hφ ℓ) b).hom x) := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [sumClass_pieceClass, pullSum_lof, ← pieceClass_pullPiece, sumClass_pieceClass]
  · rw [sumClass_eq_zero hs x hb, sumClass_eq_zero hs _ hb, map_zero]

/-- The Frobenius map. -/
theorem sumClass_regularShiftEnd : sumClass hs b (regularShiftEnd F ℓ S s ≫ x) =
    DirectSum.lmap (fun n ↦ frobeniusPiece (F := F) (S := S) (b := c) (ε := ε) (n := n))
      (sumClass hs b x) := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [sumClass_pieceClass, DirectSum.lmap_lof, ← pieceClass_frobeniusPiece, sumClass_pieceClass]
  · rw [sumClass_eq_zero hs x hb, sumClass_eq_zero hs _ hb, map_zero]

section Degree

variable (hε : ε ≤ 1)

include hs hε in
omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- There are no classes of negative degree. -/
theorem eq_zero_of_not_exists (h : ¬ ∃ n : ℕ, c + n = b) : x = 0 :=
  eq_zero_of_single_shift_lt (by
    by_contra! hb
    exact h ⟨(b - c).toNat, by omega⟩) x

include hε in
/-- A map is determined by its element of the direct sum. -/
theorem injective_sumClass : Function.Injective (sumClass (F := F) (ℓ := ℓ) (S := S) hs b) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [sumClass_pieceClass] at hx
    rw [DirectSum.of_injective m (hx.trans (map_zero _).symm), map_zero]
  · exact eq_zero_of_not_exists hs x hε hb

include hε in
/-- Products with powers of Chern classes. -/
theorem mulSum_pow_sumClass (C : ChernClasses.{w} k F ℓ) (χ : Character S) {i : ℕ}
    (h : b + i = b') :
    (C.mulSum χ ^ i) (sumClass hs b x) = sumClass hs b' (x ≫ chernPow C χ i h) := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    obtain rfl : b' = c + (m + i : ℕ) := by push_cast; lia
    rw [sumClass_pieceClass, C.mulSum_pow_lof χ i rfl, ← pieceClass_powPiece hs C χ rfl h,
      sumClass_pieceClass]
  · rw [eq_zero_of_not_exists hs x hε hb, Limits.zero_comp, map_zero, map_zero, map_zero]

/-- The restriction of a class of one degree to a closed substack. -/
theorem pieceClass_comp_eq_zero_iff {n : ℕ} (y : Piece F ℓ S c ε n) (U : OpenPart S) :
    pieceClass hs n y ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S (c + n)) = 0 ↔
      Ext.comp y (Ext.mk₀ (toClosedTwist F ℓ U (c + n))) (add_zero (2 * n + ε)) = 0 := by
  have h : s + (2 * n + ε : ℕ) = 2 * (c + n) := by push_cast; lia
  have key : closedClass h U
      (Ext.comp y (Ext.mk₀ (toClosedTwist F ℓ U (c + n))) (add_zero (2 * n + ε))) =
        pieceClass hs n y ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S (c + n)) := by
    change toTwist h
      (Ext.comp y (Ext.mk₀ (toClosedTwist F ℓ U (c + n))) (add_zero (2 * n + ε))) ≫ _ =
          extShift y h ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S (c + n))
    refine shift_comp_mk₀ y (toClosedTwist F ℓ U (c + n)) ((add_comm _ _).trans h) _ _ ?_
    first
      | exact (Iso.comp_inv_eq _).2 (app_comp_reflectionIso_hom ..).symm
      | exact app_comp_reflectionIso_hom ..
      | exact comp_hom_of_eq_choose _ rfl fun e he ↦ by
          first
            | exact he
            | exact he.symm
            | exact ((Iso.comp_inv_eq _).1 he).symm
            | exact ((Iso.comp_inv_eq _).1 he.symm).symm
            | simpa [toClosedTwist] using he
      | (simp [toClosedTwist]; done)
      | with_reducible rfl
  exact (congrArg (· = 0) key).symm.to_iff.trans
    (map_eq_zero_iff _ (closedClass h U).injective)

include hε in
/-- The classes that vanish on a closed substack. -/
theorem sumClass_mem_vanishing_iff (U : OpenPart S) : sumClass hs b x ∈ vanishing F ℓ c ε U ↔
    x ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b) = 0 := by
  by_cases hb : ∃ n : ℕ, c + n = b
  · obtain ⟨m, rfl⟩ := hb
    obtain ⟨y, rfl⟩ := (pieceClass hs m).surjective x
    rw [pieceClass_comp_eq_zero_iff, sumClass_pieceClass]
    have h₁ {n : ℕ} {z z' : Piece F ℓ S c ε n} (h : z = z') :
        Ext.comp z (Ext.mk₀ (toClosedTwist F ℓ U (c + n))) (add_zero (2 * n + ε)) = Ext.comp z'
          (Ext.mk₀ (toClosedTwist F ℓ U (c + n))) (add_zero (2 * n + ε)) := h ▸ rfl
    refine ⟨fun hy ↦ (h₁ (DirectSum.lof_apply ℤ_[ℓ] m y)).symm.trans (hy m), fun hy n ↦ ?_⟩
    obtain rfl | hn := eq_or_ne n m
    · exact (h₁ (DirectSum.lof_apply ℤ_[ℓ] n y)).trans hy
    · exact (h₁ (DirectSum.of_eq_of_ne _ _ _ hn)).trans (Ext.zero_comp ..)
  · rw [eq_zero_of_not_exists hs x hε hb, Limits.zero_comp, map_zero]
    exact iff_of_true (zero_mem _) rfl

end Degree

end FurtherNotions.WebsterWilliamson
