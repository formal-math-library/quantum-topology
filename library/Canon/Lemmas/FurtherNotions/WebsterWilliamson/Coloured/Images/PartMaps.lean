import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassMaps

/-!
# Maps of sections on different closed parts

Let a quotient stack be smooth over `S`. The maps between the sections on its closed parts give maps
between the direct images. We compare these maps with inverse images.

## Main definitions

* `FurtherNotions.WebsterWilliamson.partMap`: the direct image of a map between such sections.
* `FurtherNotions.WebsterWilliamson.ClosedOver.IsOver.Lifts`: a map of sections has a given inverse
  image.

## Main results

* `FurtherNotions.WebsterWilliamson.partMap_comp_pull`: the direct images commute with inverse images.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Objects

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- A smooth quotient stack over `S` with two open parts. -/
abbrev partsOver {ψ : Map T S} (hψ : ψ.IsSmooth) (U V : OpenPart T) : ClosedOver S :=
  ⟨T, ψ, hψ, U, V⟩

/-- The map over `S` for which sections have inverse images. -/
def ClosedOver.IsOver.hom {Q : ClosedOver S} {f : Map T Q.source} {U V : OpenPart T}
    (h : Q.IsOver f U V) {π : Map T S} (hπ : π.IsSmooth) (e : Q.map.comp f = π) :
    (partsOver hπ U V).Hom Q where
  toMap := f
  isSmooth := h.isSmooth
  comp_toMap := e
  mem_support := h.mem_support
  mem_closed := h.mem_closed

section Pullback

variable {X : QuotientStack k} {Q : ClosedOver S} {φ : Map T Q.source} (hφ : φ.IsSmooth)
  {g : Map X T} {f : Map X Q.source} (hf : φ.comp g = f) {U : OpenPart X}

include hf

/-- The inverse image of the open part for the supports. -/
theorem ClosedOver.mem_of_mem_support_pullback (hU : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : X.Points A), f.onPoints x ∈ Q.support.1 A → x ∈ U.1 A) (A : Type) [CommRing A]
    [Algebra k A] (x : X.Points A) (hx : g.onPoints x ∈ (Q.pullback hφ).support.1 A) :
    x ∈ U.1 A := by
  subst hf
  exact hU A x hx

/-- The inverse image of the open part for the restriction. -/
theorem ClosedOver.mem_closed_pullback_of_mem (hU : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : X.Points A), x ∈ U.1 A → f.onPoints x ∈ Q.closed.1 A) (A : Type) [CommRing A]
    [Algebra k A] (x : X.Points A) (hx : x ∈ U.1 A) :
    g.onPoints x ∈ (Q.pullback hφ).closed.1 A := by
  subst hf
  exact hU A x hx

end Pullback

end Objects

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T X : QuotientStack k}
  {b b' b'' : ℤ}

section Maps

variable {ψ : Map T S} (hψ : ψ.IsSmooth) {U V U' V' U'' V'' : OpenPart T}

/-- The direct image of a map between the sections on closed parts. -/
def partMap (m : (sectionsOn F ℓ U V).obj (constantTwist F ℓ T b) ⟶
      (sectionsOn F ℓ U' V').obj (constantTwist F ℓ T b')) :
    (partsOver hψ U V).image F ℓ b ⟶ (partsOver hψ U' V').image F ℓ b' :=
  ((partsOver hψ U V).direct F ℓ).map m

/-- The direct image of a composite. -/
theorem partMap_comp_partMap (m : (sectionsOn F ℓ U V).obj (constantTwist F ℓ T b) ⟶
      (sectionsOn F ℓ U' V').obj (constantTwist F ℓ T b'))
    (m' : (sectionsOn F ℓ U' V').obj (constantTwist F ℓ T b') ⟶
      (sectionsOn F ℓ U'' V'').obj (constantTwist F ℓ T b'')) :
    partMap hψ m ≫ partMap hψ m' = partMap hψ (m ≫ m') :=
  (((partsOver hψ U V).direct F ℓ).map_comp m m').symm

/-- The direct image of an isomorphism between the sections on closed parts. -/
def partIso (i : (sectionsOn F ℓ U V).obj (constantTwist F ℓ T b) ≅
      (sectionsOn F ℓ U' V').obj (constantTwist F ℓ T b')) :
    (partsOver hψ U V).image F ℓ b ≅ (partsOver hψ U' V').image F ℓ b' :=
  ((partsOver hψ U V).direct F ℓ).mapIso i

end Maps

section Pull

variable {Q : ClosedOver S} {f : Map X Q.source} {U V U' V' : OpenPart X}

variable (F ℓ b) in
/-- The inverse image of sections, for a smooth map to the source of a quotient stack over `S`. -/
def ClosedOver.IsOver.sectionsMap (h : Q.IsOver f U V) :
    (inverseImage h.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj
        ((Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) ⟶
      (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b) :=
  mapSupport h.isSmooth h.mem_support
    (mapClosed h.isSmooth h.mem_closed (twistIso (constantIso F h.isSmooth ℓ) b).hom)

/-- A map from the constant sheaf on a closed part to sections has a given inverse image. -/
def ClosedOver.IsOver.Lifts (h : Q.IsOver f U V) {V₀ : OpenPart Q.source} {V₁ : OpenPart X}
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
      f.onPoints x ∈ V₀.1 A → x ∈ V₁.1 A)
    (i : (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ Q.source b) ⟶
      (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b'))
    (l : (closedPart F ℤ_[ℓ] V₁ false).obj (constantTwist F ℓ X b) ⟶
      (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b')) : Prop :=
  (inverseImage h.isSmooth ℤ_[ℓ]).mapDerivedPlus.map i ≫ h.sectionsMap F ℓ b' =
    mapClosed h.isSmooth h₁ (twistIso (constantIso F h.isSmooth ℓ) b).hom ≫ l

/-- The inverse image of a class for a map that has a given inverse image. -/
theorem ClosedOver.IsOver.Lifts.classMap_comp {h : Q.IsOver f U V} {V₀ : OpenPart Q.source}
    {V₁ : OpenPart X} {h₁ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
      f.onPoints x ∈ V₀.1 A → x ∈ V₁.1 A}
    {i : (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ Q.source b) ⟶
      (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b')}
    {l : (closedPart F ℤ_[ℓ] V₁ false).obj (constantTwist F ℓ X b) ⟶
      (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b')} (hl : h.Lifts h₁ i l) {s : ℤ}
    (z : regularShift F ℓ Q.source s ⟶
      (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ Q.source b)) :
    h.classMap F ℓ s b' (z ≫ i) = pullClosed F ℓ s b @h.isSmooth h₁ z ≫ l :=
  (classPull_map ..).trans
    ((congrArg (classPull @h.isSmooth · z) hl).trans (classPull_comp ..).symm)

variable {π : Map X S} (hπ : π.IsSmooth) (e : Q.map.comp f = π)

/-- The inverse images of sections on smaller closed parts with larger supports. -/
theorem ClosedOver.IsOver.pull_comp_partMap (h : Q.IsOver f U V) (h' : Q.IsOver f U' V')
    (hU : U'.1 ≤ U.1) (hV : V.1 ≤ V'.1) : (h.hom hπ e).pull F ℓ b ≫
      partMap hπ (sectionsRestrict F ℤ_[ℓ] (constantTwist F ℓ X b) hU hV) =
        (h'.hom hπ e).pull F ℓ b :=
  (adjunctMap_map ..).trans (congrArg (adjunctMap _ _ _)
    (mapSupport_mapClosed_comp_sectionsRestrict @h.isSmooth
      (twistIso (constantIso F @h.isSmooth ℓ) b).hom h.mem_closed h'.mem_closed h.mem_support
        h'.mem_support hU hV))

/-- The inverse image is a monomorphism, if the open parts are inverse images and this holds for the
quotient stack with these open parts. -/
theorem ClosedOver.IsOver.mono_pull (h : Q.IsOver f U V)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
      f.onPoints x ∈ Q.support.1 A → x ∈ U.1 A)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
      x ∈ V.1 A → f.onPoints x ∈ Q.closed.1 A)
    (hm : Mono ((Q.fromPullback h.isSmooth).pull F ℓ b)) : Mono ((h.hom hπ e).pull F ℓ b) := by
  obtain rfl : U = openPreimage f Q.support := Subtype.ext (funext fun A ↦ funext fun _ ↦
    funext fun _ ↦ SetLike.ext fun x ↦ ⟨h.mem_support A x, hU A x⟩)
  obtain rfl : V = openPreimage f Q.closed := Subtype.ext (funext fun A ↦ funext fun _ ↦
    funext fun _ ↦ SetLike.ext fun x ↦ ⟨hV A x, h.mem_closed A x⟩)
  subst e
  exact hm

end Pull

section Change

variable {ψ : Map T S} (hψ : ψ.IsSmooth) {f : Map X T} {π : Map X S} (hπ : π.IsSmooth)
  (e : ψ.comp f = π) {U₀ V₀ U₀' V₀' : OpenPart T} {U V U' V' : OpenPart X}
  (h : (partsOver hψ U₀ V₀).IsOver f U V) (h' : (partsOver hψ U₀' V₀').IsOver f U' V')

/-- The inverse images of maps of sections. -/
theorem partMap_comp_pull {θ : (sectionsOn F ℓ U₀ V₀).obj (constantTwist F ℓ T b) ⟶
      (sectionsOn F ℓ U₀' V₀').obj (constantTwist F ℓ T b')}
    {Λ : (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b) ⟶
      (sectionsOn F ℓ U' V').obj (constantTwist F ℓ X b')}
    (hΛ : (inverseImage h.isSmooth ℤ_[ℓ]).mapDerivedPlus.map θ ≫ h'.sectionsMap F ℓ b' =
      h.sectionsMap F ℓ b ≫ Λ) :
    partMap hψ θ ≫ (h'.hom hπ e).pull F ℓ b' = (h.hom hπ e).pull F ℓ b ≫ partMap hπ Λ :=
  (map_adjunctMap ..).trans ((congrArg (adjunctMap _ _ _) hΛ).trans (adjunctMap_map ..).symm)

variable {h h'}

/-- The inverse image of the quotient of two isomorphisms. -/
theorem map_inv_comp_sectionsMap {W₀ : OpenPart T} {W₁ : OpenPart X}
    {h₁ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
      f.onPoints x ∈ W₀.1 A → x ∈ W₁.1 A}
    {i : (closedPart F ℤ_[ℓ] W₀ false).obj (constantTwist F ℓ T b'') ≅
      (sectionsOn F ℓ U₀ V₀).obj (constantTwist F ℓ T b)}
    {i' : (closedPart F ℤ_[ℓ] W₀ false).obj (constantTwist F ℓ T b'') ⟶
      (sectionsOn F ℓ U₀' V₀').obj (constantTwist F ℓ T b')}
    {l : (closedPart F ℤ_[ℓ] W₁ false).obj (constantTwist F ℓ X b'') ≅
      (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b)}
    {l' : (closedPart F ℤ_[ℓ] W₁ false).obj (constantTwist F ℓ X b'') ⟶
      (sectionsOn F ℓ U' V').obj (constantTwist F ℓ X b')}
    (hl : h.Lifts h₁ i.hom l.hom) (hl' : h'.Lifts h₁ i' l') :
    (inverseImage h.isSmooth ℤ_[ℓ]).mapDerivedPlus.map (i.inv ≫ i') ≫ h'.sectionsMap F ℓ b' =
      h.sectionsMap F ℓ b ≫ l.inv ≫ l' := by
  let G := (inverseImage (F := F) h.isSmooth ℤ_[ℓ]).mapDerivedPlus
  have h₂ : G.map i.hom ≫ G.map (i.inv ≫ i') = G.map i' := by
    rw [← G.map_comp, i.hom_inv_id_assoc]
  refine (cancel_epi (G.mapIso i).hom).1 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h'.sectionsMap F ℓ b') h₂).trans (hl'.trans ?_)))
  refine Eq.trans ?_ ((congrArg (· ≫ l.inv ≫ l') hl).symm.trans (Category.assoc _ _ _))
  rw [Category.assoc, l.hom_inv_id_assoc]

end Change

end FurtherNotions.WebsterWilliamson
