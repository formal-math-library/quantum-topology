import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.CoordinatePurity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EntryCoordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMap

/-!
# Purity for the Thom class of coordinates

The Thom class of coordinates is a map from the restriction of a constant sheaf to their common
zeros to a constant sheaf. It is an isomorphism on the sections with support in the common zeros.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_closedPart_map_thomMap`
* `WebsterWilliamson.Web.IsEntryFamily.isIso_closedPart_map_thomMap`: entries of the matrices of a
  web.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack LaurentPolynomial
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

universe w w'

noncomputable section

section Generic

namespace FurtherNotions.WebsterWilliamson

/-- A functor inverts a composite with an isomorphism, if it inverts the map. -/
theorem isIso_map_hom_comp {A B : Type*} [Category* A] [Category* B] {Γ : A ⥤ B} {X Y Z : A}
    (e : X ≅ Y) {f : Y ⟶ Z} (h : IsIso (Γ.map f)) : IsIso (Γ.map (e.hom ≫ f)) := by
  rw [Γ.map_comp]
  infer_instance

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B] (R : Type*) [CommRing R]
  [Linear R A] [Linear R B] {V : A ⥤ B} [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] {O P : ℤ → A} {O' P' : ℤ → B} {b b' : ℤ} {d : ℕ}

/-- A functor that inverts the image of an extension inverts the extension of the images. -/
theorem isIso_map_twistExt_extMap (e : ∀ b, V.obj (O b) ≅ O' b) (f : ∀ b, V.obj (P b) ≅ P' b)
    {g : Ext (O b) (P b') d →ₗ[R] Ext (O' b) (P' b') d}
    (hg : g = StatementNotions.EtaleCohomology.extMap R V (e b) (f b') d)
    {x : Ext (O b) (P b') d} {y : Ext (O' b) (P' b') d} (hy : y = g x) (h : 2 * b + d = 2 * b')
    {Γ : Plus B ⥤ Plus B} (hx : IsIso (Γ.map (V.mapDerivedPlus.map (twistExt x h)))) :
    IsIso (Γ.map (twistExt y h)) := by
  subst hy hg
  have h₁ := congrArg Γ.map (map_twistExt_extMap R e f x h)
  rw [Γ.map_comp, Γ.map_comp] at h₁
  exact IsIso.of_isIso_fac_left h₁.symm

end FurtherNotions.WebsterWilliamson

end Generic

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace FurtherNotions.WebsterWilliamson

open lineSum

/-- Smooth inverse images of the maps that are isomorphisms on the sections with support in a closed
substack. -/
theorem isIso_closedPart_map_inverseImage {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)
    {V : OpenPart S} {R : Type} [CommRing R] {K N : Plus (Charts.WeilSheaf S F R)} {f : K ⟶ N}
    (hf : IsIso ((Charts.closedPart F R V true).map f)) :
    IsIso ((Charts.closedPart F R (openPreimage φ V) true).map
      ((inverseImage hφ R).mapDerivedPlus.map f)) := by
  obtain ⟨e⟩ := nonempty_closedPart_inverseImage_iso (F := F) hφ (R := R) (U := V)
  exact (NatIso.isIso_map_iff e f).1 (Functor.map_isIso (inverseImage hφ R).mapDerivedPlus _)

variable {S : QuotientStack k} [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses.{w} k F ℓ) {U V : OpenPart S} {m : ℕ} (D : U.Coordinates m)
  {H : Type} [CommRing H] [Algebra k H] [Algebra.Smooth k H] {g : D.base.Group H}
  (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : D.base.Group B),
    ∃! f : H →ₐ[k] B, mapGroup f g = y)
  (hD : D.base.HasConnectedGroup)
  (hS : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ →
    Function.Surjective (mapPoint (S := D.base) (Ideal.Quotient.mkₐ k I)))
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    Ideal.span ((fun c : SemiInvariant S ↦ c.value x) '' D.zeros) = ⊤ → x ∈ V.1 A)

include hg hD hS hV

/-- The Thom class of coordinates is an isomorphism on the sections with support in their common
zeros, if the group of the base is smooth and connected. -/
theorem isIso_closedPart_map_zerosClass {b b' : ℤ} (h : b + m = b')
    (h' : 2 * b + (2 * m : ℕ) = 2 * b') : IsIso ((Charts.closedPart F ℤ_[ℓ] V true).map
      (twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (O := Charts.constantSheaf F ℓ D.zeros) (O' := Charts.constantSheaf F ℓ ∅)
        (C.zerosClass D h) h')) := by
  have hE : (lineSum (gerbe.twist ∘ D.weight)).fromSpace.IsConnectedCover F :=
    have : Algebra.Smooth k H[T;T⁻¹] := gerbe.smooth_laurent
    isConnectedCover_fromSpace (S := lineSum (gerbe.twist ∘ D.weight))
      (gerbe.existsUnique_mapGroup hg) (gerbe.hasConnectedGroup hD) F
  obtain ⟨W, hW⟩ := exists_openPart (Set.range (coordinate (gerbe.twist ∘ D.weight)))
  have h₁ := isIso_closedPart_map_twistExt (gerbe.twist ∘ D.weight) hE hS hW C
    (fun i _ _ ha _ y ↦ C.eq_zero_of_comp_chern_twist (D.weight i) ha y) h
    (C.comp_twistedThom D.weight h) h'
  let σ := lineSum.map (χ' := gerbe.twist ∘ D.weight) (gerbe.splitting (1 : Character D.base))
    fun i ↦ gerbe.twist_pullback_splitting (D.weight i)
  have hσ : σ.IsSmooth := ChernClasses.isSmooth_splitting D.weight
  have hψ : (σ.comp D.map).IsSmooth := hσ.comp D.isSmooth_map
  have hZ : (σ.comp D.map).IsPreimage (Set.range (coordinate (gerbe.twist ∘ D.weight))) D.zeros :=
    (isPreimage_map _).comp D.isPreimage_map
  have h₂ : C.zerosClass D h = locusTwistMap hψ hZ (.empty _) b b' (2 * m)
      (C.twistedThom D.weight h) :=
    locusTwistMap_locusTwistMap D.isSmooth_map hσ (isPreimage_map _) (.empty _) D.isPreimage_map
      (.empty _) hψ rfl hZ (.empty _) _
  refine isIso_closedPart_map_of_le (V := openPreimage (σ.comp D.map) W) (fun A _ _ x hx ↦ ?_) ?_
  · refine hV A x (Eq.trans ?_ ((hW A _).1 hx))
    refine congrArg Ideal.span ?_
    rw [OpenPart.Coordinates.zeros, ← Set.range_comp, ← Set.range_comp]
    rfl
  · exact isIso_map_twistExt_extMap
      (A := Sheaf (etaleTopology (lineSum (gerbe.twist ∘ D.weight)) F) (ModuleCat.{0} ℤ_[ℓ]))
      (B := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ]
      (O := Charts.constantSheaf F ℓ (Set.range (coordinate (gerbe.twist ∘ D.weight))))
      (P := Charts.constantSheaf F ℓ ∅) (O' := Charts.constantSheaf F ℓ D.zeros)
      (P' := Charts.constantSheaf F ℓ ∅) (locusIso F ℓ hψ hZ) (locusIso F ℓ hψ (.empty _)) rfl h₂ h'
      (isIso_closedPart_map_inverseImage hψ h₁)

/-- The map of the Thom class of coordinates is an isomorphism on the sections with support in their
common zeros, if the group of the base is smooth and connected. -/
theorem isIso_closedPart_map_thomMap
    (hV' : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal D.zeros = ⊤) {b b' : ℤ}
    (h : b + m = b') : IsIso ((Charts.closedPart F ℤ_[ℓ] V true).map (thomMap C D hV' h)) :=
  isIso_map_hom_comp (closedTwistIso hV' b)
    (isIso_closedPart_map_zerosClass C D hg hD hS hV h (by push_cast; lia))

end FurtherNotions.WebsterWilliamson

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The map of the Thom class of entries of the matrices of a web is an isomorphism on the sections
with support in the common zeros of the entries. -/
theorem WebsterWilliamson.Web.IsEntryFamily.isIso_closedPart_map_thomMap
    (C : ChernClasses.{w} k F ℓ) {N m : ℕ} {W : Web N} [Finite W.Edge]
    {e : Fin m → W.Vertex × Fin N × Fin N} (he : IsEntryFamily e) {U V : OpenPart (W.stack k)}
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L),
      (∀ t, (W.points L x (e t).1).1.1 (e t).2.1 (e t).2.2 = 0) → x ∈ U.1 L)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (W.stack k).Points A), x ∈ V.1 A ↔
      Ideal.span ((fun c : SemiInvariant _ ↦ c.value x) '' (he.coordinates k hU).zeros) = ⊤)
    {b b' : ℤ} (h : b + m = b') : IsIso ((Charts.closedPart F ℤ_[ℓ] V true).map
      (thomMap C (he.coordinates k hU) (fun p ↦ hV p.ring p.point) h)) :=
  let := Fintype.ofFinite W.Edge
  FurtherNotions.WebsterWilliamson.isIso_closedPart_map_thomMap C (he.coordinates k hU)
    (W.edges.existsUnique_mapGroup k) (W.edges.hasConnectedGroup k)
    (fun A _ _ _ _ _ ↦ ⟨(W.edges.points A).symm nofun, (W.edges.points _).injective (funext nofun)⟩)
    (fun A _ _ x ↦ (hV A x).2) _ h
