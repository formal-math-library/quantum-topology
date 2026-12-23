import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.EmbeddingComposition
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.MixedCovers
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Weights

/-!
# The weights of a Weil sheaf on an affine cover

Let finitely many elements of an algebra `B` generate the unit ideal. If the inverse images of a
Weil sheaf on the spectra of the localizations are mixed, then so is the sheaf on the spectrum of
`B`.

## Main definitions and results

* `RefinedNotions.restrictionComp`: the restriction to an open substack in two steps.
* `RefinedNotions.localizationMap b`: the open subscheme where `b` is invertible, as the spectrum of
  the localization.
* `RefinedNotions.hasPointwiseWeights_of_localizations`: the weights of a sheaf on an affine cover.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section Restriction

variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {S T : QuotientStack k}
  {U : OpenPart S} {φ : Map T S} (hφ : φ.IsSmooth) {θ : Map (openSubstack U) T} (hθ : θ.IsSmooth)
  (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : (openSubstack U).Points A),
    φ.onPoints (θ.onPoints x) = x.1)
  (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (openSubstack U).Group A),
    φ.onGroup A (θ.onGroup A g) = g) (R : Type) [CommRing R]

section

variable [Algebra.IsSeparable k F]

/-- A smooth scheme over an open substack, as one over the stack. -/
def openInclusionHom (p : LisseEtale (openSubstack U) F) :
    (lisseMap F hφ).obj ((lisseMap F hθ).obj p) ⟶ (openInclusion F U).obj p :=
  .mk (p := (lisseMap F hφ).obj ((lisseMap F hθ).obj p)) (q := (openInclusion F U).obj p)
    (.id k _) (AlgHom.id_comp _) 1
    ((one_smul _ _).trans ((h p.point).trans (mapPoint_id _).symm))

instance (p : LisseEtale (openSubstack U) F) : IsIso (openInclusionHom hφ hθ h p) :=
  isIso_of_bijective (openInclusionHom hφ hθ h p) Function.bijective_id

/-- The inclusion of an open substack in two steps. -/
def openInclusionIso : lisseMap F hθ ⋙ lisseMap F hφ ≅ openInclusion F U :=
  NatIso.ofComponents (fun p ↦ asIso (openInclusionHom hφ hθ h p)) fun {p q} f ↦ Hom.ext rfl <| by
    let t : S.Group p.ring := f.translation
    have key : mapGroup f.algHom 1 * φ.onGroup _ (θ.onGroup _ t) =
        mapGroup (.id k p.ring) t * 1 := by
      rw [map_one, one_mul, mul_one, mapGroup_id, h']
    exact key

/-- The restriction of sheaves to an open substack in two steps. -/
def sheafRestrictionComp :
    sheafRestriction F U R ≅ sheafInverseImage F hφ R ⋙ sheafInverseImage F hθ R :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
    (isoWhiskerRight (NatIso.op (openInclusionIso hφ hθ h h')) K.obj)) fun f ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ (f.hom.naturality _).symm))

end

/-- The restriction of Weil systems to an open substack in two steps. -/
def restrictionComp [Fintype k] [Algebra.IsAlgebraic k F] :
    Weil.restriction F U R ≅ Weil.inverseImage F hφ R ⋙ Weil.inverseImage F hθ R :=
  mapSystemComp (sheafRestrictionComp hφ hθ h h' R) fun _ ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _, _⟩⟩ ↦ ModuleCat.hom_ext
      (LinearMap.ext fun _ ↦ rfl)))

end Restriction

section Affine

variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B] (b : B)

/-- An element of an algebra, as a function on its spectrum. -/
def affineFunction : SemiInvariant (affineStack k B) :=
  ⟨fun _ _ _ (f : B →ₐ[k] _) ↦ f b, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ .refl _⟩

variable {b} in
/-- The extension to the localization of a map that takes an element to a unit. -/
def extendAway {A : Type} [CommRing A] [Algebra k A] {f : B →ₐ[k] A} (h : IsUnit (f b)) :
    Localization.Away b →ₐ[k] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers b) (f := f) fun ⟨_, n, hn⟩ ↦
    hn ▸ (map_pow f b n).symm ▸ h.pow n

variable {b} in
theorem extendAway_comp {A : Type} [CommRing A] [Algebra k A] {f : B →ₐ[k] A} (h : IsUnit (f b)) :
    (extendAway h).comp (Algebra.algHom k B _) = f :=
  AlgHom.ext fun c ↦ IsLocalization.lift_eq _ c

variable {b} in
theorem extendAway_unique {A : Type} [CommRing A] [Algebra k A] {f : B →ₐ[k] A} (h : IsUnit (f b))
    {g : Localization.Away b →ₐ[k] A} (hg : g.comp (Algebra.algHom k B _) = f) :
    extendAway h = g :=
  IsLocalization.algHom_ext (Submonoid.powers b) ((extendAway_comp h).trans hg.symm)

/-- The open subscheme where an element is invertible, as the spectrum of the localization. -/
def localizationMap : Map (openSubstack (affineFunction (k := k) b).openPart)
    (affineStack k (Localization.Away b)) where
  onGroup _ _ _ := .id _
  onPoints x := extendAway x.2
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint g x :=
    extendAway_unique (OpenPart.map g x.2) (congrArg g.comp (extendAway_comp x.2))
  onPoints_smul _ _ := rfl

theorem isIsomorphism_localizationMap : IsIsomorphism (localizationMap (k := k) b) := by
  refine fun A _ _ ↦ ⟨Function.bijective_id, fun x y h ↦ Subtype.ext ?_,
    fun (g : Localization.Away b →ₐ[k] A) ↦ ?_⟩
  · exact (extendAway_comp x.2).symm.trans ((congrArg (AlgHom.comp · _) h).trans
      (extendAway_comp y.2))
  · have hg : IsUnit (g.comp (Algebra.algHom k B _) b) :=
      (IsLocalization.Away.algebraMap_isUnit b).map g
    exact ⟨⟨g.comp (Algebra.algHom k B _), hg⟩, extendAway_unique hg rfl⟩

theorem formallySmooth_algHom :
    (Algebra.algHom k B (Localization.Away b)).toRingHom.FormallySmooth :=
  RingHom.formallySmooth_algebraMap.2 (.of_isLocalization (Submonoid.powers b))

variable {b} [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {O : Type}
  [CommRing O] [IsDomain O] [CharZero O] {V : WeilSystem (affineStack k B) F O} {A : Set ℤ}

/-- The restriction to the open subscheme where an element is invertible has the weights of the
inverse image on the spectrum of the localization. -/
theorem hasPointwiseWeights_restriction_affineFunction (h : HasPointwiseWeights
    ((Weil.inverseImage F (isSmooth_affineMap (formallySmooth_algHom (k := k) b)) O).obj V) A) :
    HasPointwiseWeights ((Weil.restriction F (affineFunction (k := k) b).openPart O).obj V) A :=
  (hasPointwiseWeights_inverseImage (isIsomorphism_localizationMap b).isEquivalence.isSmooth
    h).of_iso ((restrictionComp (isSmooth_affineMap (formallySmooth_algHom (k := k) b))
      (isIsomorphism_localizationMap b).isEquivalence.isSmooth (fun x ↦ extendAway_comp x.2)
        (fun _ _ _ _ ↦ rfl) O).app V)

/-- **The weights of a Weil sheaf on an affine cover.** Let finitely many elements generate the unit
ideal. If the inverse images of a Weil sheaf on the spectra of the localizations are mixed with
weights in `A`, then so is the sheaf. -/
theorem hasPointwiseWeights_of_localizations (hA : A.Nonempty) {s : Finset B}
    (hs : Ideal.span (s : Set B) = ⊤) (h : ∀ b ∈ s, HasPointwiseWeights
      ((Weil.inverseImage F (isSmooth_affineMap (formallySmooth_algHom (k := k) b)) O).obj V) A) :
    HasPointwiseWeights V A := by
  refine hasPointwiseWeights_of_openCover hA
    (s.toList.map fun b ↦ (affineFunction (k := k) b).openPart) (fun U hU ↦ ?_) fun P hP ↦ ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hU
    exact hasPointwiseWeights_restriction_affineFunction (h b (Finset.mem_toList.1 hb))
  · let f : B →ₐ[k] F := P.point
    have hf : Ideal.span (s : Set B) ≤ RingHom.ker f := Ideal.span_le.2 fun b hb ↦ by
      by_contra h
      exact hP _ (List.mem_map_of_mem (Finset.mem_toList.2 hb)) (IsUnit.mk0 (f b) h)
    exact absurd (hs ▸ hf) (top_le_iff.not.2 (RingHom.ker_ne_top f))

end Affine

end RefinedNotions
