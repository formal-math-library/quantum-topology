import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Classes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs

/-!
# Inverse images of classes with values in sections

The sections on closed parts of a quotient stack have inverse images on every smooth quotient stack
over it. So do the classes with values in these sections. For a correspondence of two direct images,
the inverse image of a class is a sum of products with powers of a Chern class.

## Main definitions

* `FurtherNotions.WebsterWilliamson.pullClosed`: the inverse image of classes on closed parts.
* `FurtherNotions.WebsterWilliamson.sectionsOn F ℓ U V`: the sections on closed parts.
* `FurtherNotions.WebsterWilliamson.ClosedOver.IsOver.classMap`: the inverse image of classes.

## Main results

* `FurtherNotions.WebsterWilliamson.ClosedOver.IsOver.classMap_classMap`: composites.
* `FurtherNotions.WebsterWilliamson.ClosedOver.IsOver.classMap_comp_sectionsRestrict`: other closed
  parts.
* `FurtherNotions.WebsterWilliamson.Correspondence.exists_eq_sum`: the classes for a correspondence.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Restrict

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {φ : Map S T} (hφ : φ.IsSmooth)
  {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
  (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M') {U U' V V' : OpenPart S} {W W' : OpenPart T}

/-- Inverse images on a smaller closed part. -/
theorem mapClosed_comp_closedRestrict
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ W.1 A → x ∈ U.1 A)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ W.1 A → x ∈ V.1 A) (hU : U.1 ≤ V.1) :
    mapClosed hφ h m ≫ closedRestrict F R M' hU = mapClosed hφ h' m :=
  eq_mapClosed hφ h' ((comp_mapClosed_assoc hφ h m _).trans
    (congrArg (m ≫ ·) (toClosed_comp_closedRestrict hU)))

/-- Inverse images of sections for a smaller closed part and a larger support. -/
theorem mapSupport_mapClosed_comp_sectionsRestrict
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ W.1 A → x ∈ U.1 A)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ W.1 A → x ∈ V.1 A)
    (g : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U'.1 A → φ.onPoints x ∈ W'.1 A)
    (g' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ V'.1 A → φ.onPoints x ∈ W'.1 A) (hU' : V'.1 ≤ U'.1) (hU : U.1 ≤ V.1) :
    mapSupport hφ g (mapClosed hφ h m) ≫ sectionsRestrict F R M' hU' hU =
      mapSupport hφ g' (mapClosed hφ h' m) := by
  refine eq_mapSupport hφ g' ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (sectionsRestrict_comp hU' hU)).trans
      ((mapSupport_comp_assoc hφ g _ _).trans ?_)))
  exact congrArg (_ ≫ ·) (mapClosed_comp_closedRestrict hφ m h h' hU)

end Restrict

/-- A smooth map with two open parts of the source, so that sections have an inverse image. -/
structure ClosedOver.IsOver {k : Type} [CommRing k] {S X : QuotientStack k} (Q : ClosedOver S)
    (f : Map X Q.source) (U V : OpenPart X) : Prop where
  isSmooth : f.IsSmooth
  mem_support (A : Type) [CommRing A] [Algebra k A] (x : X.Points A) :
    x ∈ U.1 A → f.onPoints x ∈ Q.support.1 A
  mem_closed (A : Type) [CommRing A] [Algebra k A] (x : X.Points A) :
    f.onPoints x ∈ Q.closed.1 A → x ∈ V.1 A

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S X : QuotientStack k} {s b : ℤ}

section Closed

variable [NeZero (ℓ : k)] {T : QuotientStack k} {φ : Map X T} (hφ : φ.IsSmooth) {U U' : OpenPart X}
  {V : OpenPart T} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
    φ.onPoints x ∈ V.1 A → x ∈ U.1 A) (h' : ∀ (A : Type) [CommRing A] [Algebra k A]
    (x : X.Points A), φ.onPoints x ∈ V.1 A → x ∈ U'.1 A)

variable (F ℓ s b) in
/-- The inverse image of classes on closed parts. -/
def pullClosed :
    (regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)) →+
      (regularShift F ℓ X s ⟶ (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ X b)) :=
  classPull @hφ (mapClosed @hφ h (twistIso (constantIso F @hφ ℓ) b).hom)

/-- The inverse image of a class on a smaller closed part. -/
theorem pullClosed_comp_closedRestrict (hU : U.1 ≤ U'.1)
    (z : regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)) :
    pullClosed F ℓ s b @hφ h z ≫ closedRestrict F ℤ_[ℓ] (constantTwist F ℓ X b) hU =
      pullClosed F ℓ s b @hφ h' z :=
  (classPull_comp @hφ _ _).trans (congrArg (classPull @hφ · z)
    (mapClosed_comp_closedRestrict @hφ (twistIso (constantIso F @hφ ℓ) b).hom h h' hU))

variable {R : QuotientStack k} {θ : Map R X} (hθ : θ.IsSmooth) {π : Map R T} (hπ : π.IsSmooth)
  (hc : φ.comp θ = π) {V' : OpenPart R} (g : ∀ (A : Type) [CommRing A] [Algebra k A]
    (x : R.Points A), θ.onPoints x ∈ U.1 A → x ∈ V'.1 A) (g' : ∀ (A : Type) [CommRing A]
    [Algebra k A] (x : R.Points A), π.onPoints x ∈ V.1 A → x ∈ V'.1 A)

include hc in
/-- The inverse image of a class for a composite of two maps. -/
theorem pullClosed_pullClosed
    (z : regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)) :
    pullClosed F ℓ s b @hθ g (pullClosed F ℓ s b @hφ h z) = pullClosed F ℓ s b @hπ g' z :=
  classPull_classPull @hφ z @hθ @hπ hc (mapClosed_comp_mapClosed @hφ @hθ @hπ
    (derivedPlusCompIso (compositeIso F ℓ @hφ @hθ @hπ hc)) (derivedPlusCompIso_comp_twistIso
      (A := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
      (B := Sheaf (etaleTopology X F) (ModuleCat.{0} ℤ_[ℓ]))
      (C := Sheaf (etaleTopology R F) (ModuleCat.{0} ℤ_[ℓ]))
      (map_constantIso_comp F ℓ @hφ @hθ @hπ hc b)) h g g')

end Closed

variable (F ℓ) in
/-- The sections with support in a closed part, on another closed part. -/
def sectionsOn (U V : OpenPart X) : Plus (Sheaf (etaleTopology X F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology X F) (ModuleCat.{0} ℤ_[ℓ])) :=
  closedPart F ℤ_[ℓ] V false ⋙ closedPart F ℤ_[ℓ] U true

namespace ClosedOver

variable [NeZero (ℓ : k)] {P Q : ClosedOver S} {U U' V V' : OpenPart X} {g : Map X P.source}
  {f : Map X Q.source}

variable (F ℓ s b) in
/-- The inverse image of classes with values in sections. -/
def IsOver.classMap (h : Q.IsOver f U V) :
    (regularShift F ℓ Q.source s ⟶ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) →+
      (regularShift F ℓ X s ⟶ (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b)) :=
  classPull @h.isSmooth (mapSupport @h.isSmooth h.mem_support
    (mapClosed @h.isSmooth h.mem_closed (twistIso (constantIso F @h.isSmooth ℓ) b).hom))

/-- The inverse image of classes for a composite of two maps. -/
theorem IsOver.classMap_classMap (e : P.Hom Q) (hg : P.IsOver g U V) (hf : Q.IsOver f U V)
    (h : e.toMap.comp g = f)
    (x : regularShift F ℓ Q.source s ⟶ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) :
    hg.classMap F ℓ s b (classPull @e.isSmooth
      (e.sectionsMap (twistIso (constantIso F @e.isSmooth ℓ) b).hom) x) = hf.classMap F ℓ s b x :=
  let i := derivedPlusCompIso (compositeIso F ℓ @e.isSmooth @hg.isSmooth @hf.isSmooth h)
  classPull_classPull @e.isSmooth x @hg.isSmooth @hf.isSmooth h
    (mapSupport_comp_mapSupport @e.isSmooth @hg.isSmooth @hf.isSmooth i (mapClosed_comp_mapClosed
      @e.isSmooth @hg.isSmooth @hf.isSmooth i (derivedPlusCompIso_comp_twistIso
        (A := Sheaf (etaleTopology Q.source F) (ModuleCat.{0} ℤ_[ℓ]))
        (B := Sheaf (etaleTopology P.source F) (ModuleCat.{0} ℤ_[ℓ]))
        (C := Sheaf (etaleTopology X F) (ModuleCat.{0} ℤ_[ℓ]))
        (map_constantIso_comp F ℓ @e.isSmooth @hg.isSmooth @hf.isSmooth h b))
          e.mem_closed hg.mem_closed hf.mem_closed) e.mem_support hg.mem_support hf.mem_support)

/-- The inverse image of classes for a smaller closed part and a larger support. -/
theorem IsOver.classMap_comp_sectionsRestrict (h : Q.IsOver f U V) (h' : Q.IsOver f U' V')
    (hU : U'.1 ≤ U.1) (hV : V.1 ≤ V'.1)
    (x : regularShift F ℓ Q.source s ⟶ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) :
    h.classMap F ℓ s b x ≫ sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ X b) hU hV =
      h'.classMap F ℓ s b x :=
  (classPull_comp @h.isSmooth _ _).trans (congrArg (classPull @h.isSmooth · x)
    (mapSupport_mapClosed_comp_sectionsRestrict @h.isSmooth
      (twistIso (constantIso F @h.isSmooth ℓ) b).hom h.mem_closed h'.mem_closed h.mem_support
        h'.mem_support hU hV))

end ClosedOver

section Step

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} {Q Q' : ClosedOver S} {U V : OpenPart X}

/-- Inverse images of products with powers of Chern classes. -/
theorem ClosedOver.IsOver.classMap_comp_chernPow {f : Map X Q.source} (hf : Q.IsOver f U V)
    {χ : Character Q.source} {χ' : Character X} (hχ : χ.pullback f = χ') {i : ℕ} {b' : ℤ}
    (h : b + i = b')
    (x : regularShift F ℓ Q.source s ⟶ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) :
    hf.classMap F ℓ s b' (x ≫ (Q.sections F ℓ).map (chernPow c χ i h)) =
      hf.classMap F ℓ s b x ≫ (sectionsOn F ℓ U V).map (chernPow c χ' i h) :=
  classPull_naturality @hf.isSmooth x
    (map_comp_mapSupport _ (map_comp_mapClosed _ (map_chernPow c χ @hf.isSmooth hχ h) _) _)

variable {K : Correspondence Q Q'} {n : ℕ} (hK : K.right.IsSplit c K.character n)
  {g : Map X K.middle.source} {f : Map X Q.source} {f' : Map X Q'.source}
  (hg : K.middle.IsOver g U V) (hf : Q.IsOver f U V) (hf' : Q'.IsOver f' U V)
  (h : K.left.toMap.comp g = f) (h' : K.right.toMap.comp g = f')
  {χ : Character X} (hχ : K.character.pullback g = χ) {t : Fin (n + 1) → ℤ}
  (ht : ∀ i, t i + (i : ℕ) = b)

include hg h h' hχ

/-- The map that a correspondence gives takes a class to the last coefficient of its inverse
image. -/
theorem Correspondence.exists_eq_sum (x : regularShift F ℓ S s ⟶ Q.image F ℓ b) :
    ∃ y : ∀ i, regularShift F ℓ S s ⟶ Q'.image F ℓ (t i),
      y (Fin.last n) = x ≫ Correspondence.arrow hK (ht (Fin.last n)) ∧
        hf.classMap F ℓ s b (Q.toClass b x) =
          ∑ i, hf'.classMap F ℓ s (t i) (Q'.toClass (t i) (y i)) ≫
            (sectionsOn F ℓ U V).map (chernPow c χ i (ht i)) := by
  obtain ⟨y, hy, key⟩ := K.exists_classPull_eq hK ht x
  refine ⟨y, hy, ?_⟩
  rw [← hg.classMap_classMap K.left hf h]
  refine (congrArg (hg.classMap F ℓ s b) key).trans ((_root_.map_sum ..).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← hg.classMap_classMap K.right hf' h']
  exact hg.classMap_comp_chernPow hχ (ht i) _

end Step

end FurtherNotions.WebsterWilliamson
