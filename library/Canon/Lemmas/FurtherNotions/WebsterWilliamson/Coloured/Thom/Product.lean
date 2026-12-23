import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.PairMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EulerMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Parts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomMap

/-!
# Products of Thom classes

The Thom class of some coordinates is the product of the Thom classes of two complementary parts of
them. It does not depend on the order of the coordinates.

Both statements hold for Euler classes. Those determine the Thom classes on a sum of line bundles
that are twisted by the new character of a trivial gerbe. The other Thom classes are inverse images.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toTwisted D`: coordinates as a map to such a sum of line bundles.

## Main results

* `FurtherNotions.WebsterWilliamson.injective_toClosed_comp`: maps from the restriction to a closed part
  are determined by their composites with the projection, if this holds for classes.
* `FurtherNotions.WebsterWilliamson.closedPair_comp_thomMap`: products of Thom classes.
* `FurtherNotions.WebsterWilliamson.thomMap_eq_of_isPart`: the order of the coordinates.
-/

universe w

open CategoryTheory Functor Abelian WebsterWilliamson QuotientStack OpenPart.Coordinates Matrix
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- All maps between the members of two families with the right shifts are extensions. -/
theorem bijective_twistExt {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
    [HasDerivedCategory A] {O O' : ℤ → A} {b b' : ℤ} {d : ℕ} (h : 2 * b + d = 2 * b') :
    Function.Bijective fun x : Ext (O b) (O' b') d ↦ twistExt x h :=
  bijective_extShift h

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {b b' b'' : ℤ}

/-- A map from the restriction to a closed part is determined by its composite with the projection,
if this holds for classes. -/
theorem injective_toClosed_comp {V : OpenPart S} {Z : Set (SemiInvariant S)}
    (hV : ∀ p : Chart S F, p.point ∈ V.1 p.ring ↔ p.locusIdeal Z = ⊤) {d : ℕ}
    (h : 2 * b + d = 2 * b')
    (hinj : Function.Injective fun x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (Charts.constantSheaf F ℓ Z b) (Charts.constantSheaf F ℓ ∅ b') d ↦
        (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
          (constantRestriction F ℓ (Set.empty_subset Z) b)).comp x (zero_add d)) :
    Function.Injective fun y : (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ⟶
      constantTwist F ℓ S b' ↦ (toClosed F ℤ_[ℓ] V).app _ ≫ y := by
  have h₁ := bijective_twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (O := Charts.constantSheaf F ℓ Z) (O' := Charts.constantSheaf F ℓ ∅) h
  have h₂ := bijective_twistExt (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (O := Charts.constantSheaf F ℓ ∅) (O' := Charts.constantSheaf F ℓ ∅) h
  have key (y : (Charts.closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ S b) ⟶
      constantTwist F ℓ S b') : ∃ x, locusMap hV x h = y := by
    obtain ⟨x, hx⟩ := h₁.2 ((closedTwistIso hV b).inv ≫ y)
    exact ⟨x, (congrArg (_ ≫ ·) hx).trans (Iso.hom_inv_id_assoc _ y)⟩
  intro y y' hy
  obtain ⟨x, rfl⟩ := key y
  obtain ⟨x', rfl⟩ := key y'
  rw [hinj (h₂.1 ((toClosed_comp_locusMap hV x h).symm.trans
    (hy.trans (toClosed_comp_locusMap hV x' h))))]

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {m n N : ℕ} {σ : Fin m → Fin N}
  {τ : Fin n → Fin N}

section Twisted

variable {U U₁ : OpenPart S} (D : U.Coordinates N) {D₁ : U₁.Coordinates m}

/-- Coordinates as a map to the sum of the line bundles that are twisted by the new character of a
trivial gerbe. -/
def toTwisted : Map S (lineSum (gerbe.twist ∘ D.weight)) :=
  (lineSum.map (gerbe.splitting (1 : Character D.base)) fun i ↦
    gerbe.twist_pullback_splitting (D.weight i)).comp D.map

omit [Fintype k] in
theorem isSmooth_toTwisted : (toTwisted D).IsSmooth :=
  (ChernClasses.isSmooth_splitting D.weight).comp D.isSmooth_map

variable {D} (hσ : Function.Injective σ) (h₁ : D₁.IsPart D σ) {V₁ : OpenPart S}
  {W₁ : OpenPart (lineSum (gerbe.twist ∘ D.weight))} (hV₁ : D₁.IsOff V₁)
  (hW₁ : (lineSum.coordinates (gerbe.twist ∘ D.weight) hσ).IsOff W₁)

include h₁ hV₁ hW₁

omit [Fintype k] in
theorem mem_iff_toTwisted_mem {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) :
    x ∈ V₁.1 A ↔ (toTwisted D).onPoints x ∈ W₁.1 A := by
  refine (isOff_iff.1 hV₁ A x).trans (.trans ?_ (isOff_iff.1 hW₁ A _).symm)
  exact iff_of_eq (congrArg (fun v : Fin m → A ↦ ∃ w : Fin m → A, w ⬝ᵥ v = 1)
    (funext fun i ↦ h₁.value_eq x i))

/-- The Thom classes are inverse images. -/
theorem map_thomMap_toTwisted (hφ : (toTwisted D).IsSmooth) (h : b + m = b') :
    (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus.map
        (thomMap c (lineSum.coordinates (gerbe.twist ∘ D.weight) hσ) hW₁.mem_iff h) ≫
        (twistIso (constantIso F @hφ ℓ) b').hom =
      mapClosed hφ (fun _ _ _ x ↦ (mem_iff_toTwisted_mem hσ h₁ hV₁ hW₁ x).2)
        (twistIso (constantIso F @hφ ℓ) b).hom ≫ thomMap c D₁ hV₁.mem_iff h := by
  obtain ⟨β, hw, hβ, hD⟩ := h₁
  refine map_thomMap c _ hW₁.mem_iff h D₁ hφ
    (β := (gerbe.splitting (1 : Character D.base)).comp β)
    ((gerbe.isPuncture_splitting 1).isSmooth.comp hβ) (fun i ↦ ?_) ?_ _ _
  · exact (congrArg (Character.pullback · β) (gerbe.twist_pullback_splitting _)).trans (hw i)
  · exact congrArg (Map.comp (lineSum.map (gerbe.splitting (1 : Character D.base)) fun i ↦
      gerbe.twist_pullback_splitting (D.weight (σ i)))) hD

end Twisted

section Universal

variable (χ : Fin N → Character S)

include c in
/-- On the sum of line bundles that are twisted by the new character of a trivial gerbe, a map from
the restriction to the zero section is determined by its composite with the projection. -/
theorem injective_toClosed_comp_twist {V : OpenPart (lineSum (gerbe.twist ∘ χ))}
    (hV : ∀ p : Chart (lineSum (gerbe.twist ∘ χ)) F, p.point ∈ V.1 p.ring ↔
      p.locusIdeal (Set.range (lineSum.coordinate (gerbe.twist ∘ χ))) = ⊤) (h : b + N = b') :
    Function.Injective fun y : (Charts.closedPart F ℤ_[ℓ] V false).obj
      (constantTwist F ℓ (lineSum (gerbe.twist ∘ χ)) b) ⟶ constantTwist F ℓ _ b' ↦
        (toClosed F ℤ_[ℓ] V).app _ ≫ y :=
  injective_toClosed_comp hV (d := 2 * N) (by push_cast; lia)
    (c.injective_comp_twist χ b b' (2 * N))

/-- The product of two Thom classes on a sum of line bundles. -/
theorem closedPair_comp_thomMap_coordinates (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hστ : Function.Bijective (Sum.elim σ τ)) {V V₁ V₂ : OpenPart (lineSum (gerbe.twist ∘ χ))}
    (hV : (lineSum.coordinates (gerbe.twist ∘ χ) Function.injective_id).IsOff V)
    (hV₁ : (lineSum.coordinates (gerbe.twist ∘ χ) hσ).IsOff V₁)
    (hV₂ : (lineSum.coordinates (gerbe.twist ∘ χ) hτ).IsOff V₂) (h : IsUnion V V₂ V₁)
    (h₀ : b + N = b'') (h₁ : b + m = b') (h₂ : b' + n = b'') :
    h.closedPair F ℤ_[ℓ] _ ≫ (Charts.closedPart F ℤ_[ℓ] V₂ false).map
        (thomMap c (lineSum.coordinates (gerbe.twist ∘ χ) hσ) hV₁.mem_iff h₁) ≫
      thomMap c (lineSum.coordinates (gerbe.twist ∘ χ) hτ) hV₂.mem_iff h₂ =
        thomMap c (lineSum.coordinates (gerbe.twist ∘ χ) Function.injective_id) hV.mem_iff h₀ := by
  refine injective_toClosed_comp_twist c χ hV.mem_iff h₀ ((h.toClosed_comp_map_comp _ _).trans ?_)
  refine (congrArg₂ (· ≫ ·) (toClosed_comp_thomMap ..) (toClosed_comp_thomMap ..)).trans
    (Eq.trans ?_ (toClosed_comp_thomMap ..).symm)
  exact eulerMap_comp_eulerMap c (fun i ↦ (gerbe.twist (χ i)).pullback (lineSum.projection _)) hστ
    h₀ h₁ h₂

/-- The order of the coordinates on a sum of line bundles. -/
theorem thomMap_coordinates_eq {σ : Fin N → Fin N} (hσ : Function.Bijective σ)
    {V : OpenPart (lineSum (gerbe.twist ∘ χ))}
    (hV₁ : (lineSum.coordinates (gerbe.twist ∘ χ) hσ.1).IsOff V)
    (hV : (lineSum.coordinates (gerbe.twist ∘ χ) Function.injective_id).IsOff V) (h : b + N = b') :
    thomMap c (lineSum.coordinates (gerbe.twist ∘ χ) hσ.1) hV₁.mem_iff h =
      thomMap c (lineSum.coordinates (gerbe.twist ∘ χ) Function.injective_id) hV.mem_iff h := by
  refine injective_toClosed_comp_twist c χ hV.mem_iff h
    ((toClosed_comp_thomMap ..).trans (.trans ?_ (toClosed_comp_thomMap ..).symm))
  exact eulerMap_comp_of_bijective c (fun i ↦ (gerbe.twist (χ i)).pullback (lineSum.projection _))
    hσ h

end Universal

variable {U U₁ U₂ V V₁ V₂ : OpenPart S}

/-- **Products of Thom classes.** The Thom class of some coordinates is the product of the Thom
classes of two complementary parts of them. -/
theorem closedPair_comp_thomMap {D : U.Coordinates N} {D₁ : U₁.Coordinates m}
    {D₂ : U₂.Coordinates n} (hσ : D₁.IsPart D σ) (hτ : D₂.IsPart D τ)
    (hστ : Function.Bijective (Sum.elim σ τ)) (hV : D.IsOff V) (hV₁ : D₁.IsOff V₁)
    (hV₂ : D₂.IsOff V₂) (h : IsUnion V V₂ V₁) (h₀ : b + N = b'') (h₁ : b + m = b')
    (h₂ : b' + n = b'') : h.closedPair F ℤ_[ℓ] _ ≫ (Charts.closedPart F ℤ_[ℓ] V₂ false).map
        (thomMap c D₁ hV₁.mem_iff h₁) ≫ thomMap c D₂ hV₂.mem_iff h₂ =
      thomMap c D hV.mem_iff h₀ := by
  have hσ' : Function.Injective σ := (Sum.elim_injective.1 hστ.1).1
  have hτ' : Function.Injective τ := (Sum.elim_injective.1 hστ.1).2.1
  have hφ : (toTwisted D).IsSmooth := isSmooth_toTwisted D
  let χ := gerbe.twist ∘ D.weight
  obtain ⟨W, hW⟩ := exists_isOff (lineSum.coordinates χ Function.injective_id)
  obtain ⟨W₁, hW₁⟩ := exists_isOff (lineSum.coordinates χ hσ')
  obtain ⟨W₂, hW₂⟩ := exists_isOff (lineSum.coordinates χ hτ')
  have hW' := isUnion_of_isPart (isPart_coordinates χ hσ') (isPart_coordinates χ hτ') hστ.2 hW hW₁
    hW₂
  exact IsUnion.closedPair_comp_eq_of_inverseImage hφ hW' h
    (fun _ _ _ x ↦ (mem_iff_toTwisted_mem hτ' hτ hV₂ hW₂ x).2)
    (fun _ _ _ x ↦ (mem_iff_toTwisted_mem hσ' hσ hV₁ hW₁ x).2)
    (fun _ _ _ x ↦ mem_iff_toTwisted_mem Function.injective_id (isPart_id D) hV hW x)
    (twistIso (constantIso F @hφ ℓ) b).hom (map_thomMap_toTwisted c hσ' hσ hV₁ hW₁ hφ h₁)
    (map_thomMap_toTwisted c hτ' hτ hV₂ hW₂ hφ h₂)
    (map_thomMap_toTwisted c Function.injective_id (isPart_id D) hV hW hφ h₀)
    (closedPair_comp_thomMap_coordinates c D.weight hσ' hτ' hστ hW hW₁ hW₂ hW' h₀ h₁ h₂)

/-- The Thom class of coordinates does not depend on their order. -/
theorem thomMap_eq_of_isPart {D : U.Coordinates m} {D₁ : U₁.Coordinates m} {σ : Fin m → Fin m}
    (hσ : D₁.IsPart D σ) (hσ' : Function.Bijective σ) (hV₁ : D₁.IsOff V) (hV : D.IsOff V)
    (h : b + m = b') : thomMap c D₁ hV₁.mem_iff h = thomMap c D hV.mem_iff h := by
  have hφ : (toTwisted D).IsSmooth := isSmooth_toTwisted D
  let χ := gerbe.twist ∘ D.weight
  obtain ⟨W, hW⟩ := exists_isOff (lineSum.coordinates χ Function.injective_id)
  have hW₁ := (isPart_coordinates χ hσ'.1).isOff hσ'.2 hW
  have := isIso_mapClosed hφ
    (fun _ _ _ x ↦ mem_iff_toTwisted_mem Function.injective_id (isPart_id D) hV hW x)
    (twistIso (constantIso F @hφ ℓ) b).hom
  refine (cancel_epi (mapClosed hφ
    (fun _ _ _ x ↦ (mem_iff_toTwisted_mem Function.injective_id (isPart_id D) hV hW x).2)
    (twistIso (constantIso F @hφ ℓ) b).hom)).1 ?_
  refine (map_thomMap_toTwisted c hσ'.1 hσ hV₁ hW₁ hφ h).symm.trans (Eq.trans ?_
    (map_thomMap_toTwisted c Function.injective_id (isPart_id D) hV hW hφ h))
  exact congrArg (fun x ↦ (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus.map x ≫ _)
    (thomMap_coordinates_eq c D.weight hσ' hW₁ hW h)

end FurtherNotions.WebsterWilliamson
