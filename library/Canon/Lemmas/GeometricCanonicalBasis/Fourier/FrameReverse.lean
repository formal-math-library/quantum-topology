import Canon.Lemmas.GeometricCanonicalBasis.Fourier.FlagTransform
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.ZeroIntegral

/-!
# Frames for another orientation of a graph

The Fourier transform in the matrices of the arrows in `S` turns a frame for a graph into a frame
for the graph in which the arrows in `S` are turned round. It respects stout perverse sheaves.

## Main results

* `exists_isFrame_piecewise`: the frame for the other orientation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open ConstructibleComplex

variable {I Ω : Type u} [Finite I] [Finite Ω] {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ}
  [Fact ℓ.Prime] {C : QuantumGroup.CartanDatum I}

/-- **A frame for a graph gives a frame for the graph in which the arrows in `S` are turned round**,
and corresponding members of the two frames are both stout or both not. -/
theorem exists_isFrame_piecewise (hℓ : (ℓ : k) ≠ 0) {out inn : Ω → I} (hloop : ∀ h, out h ≠ inn h)
    (S : Set Ω) [∀ h, Decidable (h ∈ S)] {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M) :
    ∃ M' : CanonicalMember C d → AdicComplex ℓ
        (repSpace (S.piecewise inn out) (S.piecewise out inn) k d),
      IsFrame C M' ∧ ∀ b, (M b).IsStout ↔ (M' b).IsStout := by
  classical
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  have := Fintype.ofFinite S
  have : NoetherianSpace (repSpace out inn k d) := IsOfFiniteType.noetherianSpace k _
  have : NoetherianSpace (AffineLine (repSpace out inn k d)) := IsOfFiniteType.noetherianSpace k _
  have : NoetherianSpace (AffineLine (AffineLine (repSpace out inn k d))) :=
    IsOfFiniteType.noetherianSpace k _
  have : NoetherianSpace (repSpace (S.piecewise inn out) (S.piecewise out inn) k d) :=
    IsOfFiniteType.noetherianSpace k _
  obtain ⟨R, adj, _, _, _, T, _, _, _, hR, ⟨e⟩⟩ := exists_coreflection ℓ k (repSpace out inn k d)
  have : IsOfFiniteType k (Spec (.of k)) := ⟨𝟙 _, inferInstance, inferInstance⟩
  obtain ⟨G, hG, h⟩ := exists_isTransform (ℓ := ℓ) (k := k) (S := Spec (.of k))
    (ArrowEntry out inn d S) injective_arrowEntry
  obtain ⟨_, _⟩ := hG.exists_commShift
  have := hG.linear
  let Ψ : (zeroIntegral ℓ k (repSpace out inn k d)).FullSubcategory ⥤
      (zeroIntegral ℓ k (repSpace out inn k d)).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ G) fun K ↦ hG.zeroIntegral_obj K.property
  have : HasFiniteBiproducts (zeroIntegral ℓ k (repSpace out inn k d)).FullSubcategory :=
    .of_hasFiniteProducts
  have : Ψ.Full := ⟨fun {K K'} f ↦ by
    obtain ⟨g, hg⟩ := (hG.bijective_map K.property K'.property).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
  have : Ψ.Faithful := ⟨fun {K K'} f g h ↦ ObjectProperty.hom_ext _
    ((hG.bijective_map K.property K'.property).1 (congrArg (·.hom) h))⟩
  have : Ψ.Linear (PadicAlgCl ℓ) := linear_lift ..
  let H := restrictConstructible (AdicComplex.pushforward ℓ (repReverse out inn k d S).hom)
  let H' := restrictConstructible (AdicComplex.pullback ℓ (repReverse out inn k d S).hom)
  let i := restrictConstructible (AdicComplex.pushforward ℓ (lineZero (repSpace out inn k d)))
  have e' : (H ⋙ i ⋙ R) ⋙ T ⋙ H' ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft H (Functor.isoWhiskerRight e H') ≪≫
      restrictConstructibleIso (G := 𝟭 _) (AdicComplex.pullbackPushforwardAdjunction ℓ
        (repReverse out inn k d S).hom).counit fun _ _ ↦ inferInstance
  obtain ⟨M', hM', h'⟩ := hM.exists_of_functor
    (fun _ ↦ isConstructible_flagComplex hℓ) (fun _ ↦ isConstructible_flagComplex hℓ)
    (t := Fintype.card (ArrowEntry out inn d S))
    (F := (i ⋙ R) ⋙ Ψ) (hR.comp_full Ψ) (fun K hK ↦ (T.map_isZero
      (.of_full_of_faithful_of_isZero Ψ _ hK)).of_iso (e.app K).symm)
    (J := H ⋙ i ⋙ R) (hR.full_comp H) e' fun ν hν ↦ by
      obtain ⟨c⟩ := nonempty_iso_coreflection_flagComplex adj hG h hloop ν hν
      exact ⟨ObjectProperty.isoMk _ (((ObjectProperty.ι _).commShiftIso _).app _ ≪≫ c)⟩
  refine ⟨M', hM', fun b ↦ ?_⟩
  obtain ⟨hb, hb', ⟨c⟩⟩ := h' b
  obtain ⟨δ, hδ⟩ := exists_distTriang_counit (lineAdj ℓ k (repSpace out inn k d)) adj
    (i.obj ⟨M b, hb⟩)
  obtain ⟨δ', hδ'⟩ := exists_distTriang_counit (lineAdj ℓ k (repSpace out inn k d)) adj
    (i.obj (H.obj ⟨M' b, hb'⟩))
  have h₁ := isStoutIn_zeroIntegral_iff k hδ
  have h₂ := isStoutIn_zeroIntegral_iff k hδ'
  let c₀ := ((ObjectProperty.ι _).commShiftIso _).symm.app _ ≪≫ (ObjectProperty.ι _).mapIso c
  refine h₁.symm.trans ((hG.isStoutIn_iff (R.obj (i.obj ⟨M b, hb⟩)).property).symm.trans
    (Iff.trans ⟨fun h ↦ h.of_iso c₀, fun h ↦ h.of_iso c₀.symm⟩ (h₂.trans ⟨fun h ↦ ?_, fun h ↦
      h.pushforward (repSpace out inn k d ↘ Spec (.of k)) (repReverse out inn k d S).hom⟩)))
  exact isStout_of_iso ((asIso (AdicComplex.pullbackPushforwardAdjunction ℓ
    (repReverse out inn k d S).hom).counit).app (M' b))
      (AdicComplex.IsStout.pullback_of_isIso (repSpace out inn k d ↘ Spec (.of k)) _ h)

end ComparisonTheorems.GeometricCanonicalBasis
