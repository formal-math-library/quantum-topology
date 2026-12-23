/-
A criterion for a monoidal homomorphism to be an equivalence of bicategories.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitFactor

/-!
# A monoidal homomorphism that absorbs a tensor factor

Let `H` be a monoidal homomorphism, `Ξ` a pseudofunctor back, and `y` an object of which the unit
is a summand.  If `H (Ξ T)` is `T ⊗ H y` and `Ξ (H c)` is `c ⊗ y`, naturally and compatibly, then
`H` is an equivalence of bicategories.

## Main results

* `FurtherProofs.EmergentFermions.isEquivalence_of_tensorAbsorption`
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Legs

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Dropping an identity in front of a square with a changed leg. -/
theorem core_dropClean {a b c d : B} {r s : a ⟶ b} {g : a ⟶ c} {g' : b ⟶ d} {v : c ⟶ d} (t : r ≅ s)
    (N : s ≫ g' ≅ g ≫ v) : SquareComm (pasteNat (ρ_ r ≪≫ t ≪≫ (λ_ s).symm) N)
      (whiskerRightIso t g' ≪≫ N) (λ_ g).hom (λ_ g').hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

variable {S : TensorAssociator B} (U : TensorUnit S) {p : B} (l : p ⟶ U.unit)

/-- The naturality next to a trivialised 1-morphism. -/
theorem toObjectNat_eq {j : p ⟶ p} (e : j ≅ 𝟙 p) {a b : B} (f : a ⟶ b) : toObjectNat U l e f =
    whiskerRightIso (S.tensorHomIso (Iso.refl f) e) _ ≪≫ toObjectNat U l (Iso.refl (𝟙 p)) f := by
  have h : LegsComm (toObjectNat U l e f) (toObjectNat U l (Iso.refl (𝟙 p)) f)
      (S.tensor.map₂ (𝟙 f ×ₘ e.hom)) (𝟙 f) :=
    LegsComm.pasteNat (S.tensorNat_legs (LegsComm.idNat (𝟙 f)) (ν := e.hom) (ν' := 𝟙 _)
      (by simp))
      (U.rightUnitor.hom.naturality_naturality (𝟙 f))
  unfold LegsComm at h
  rw [whiskerLeft_id, Category.comp_id] at h
  exact Iso.ext h.symm

end Legs

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}

/-- **A monoidal homomorphism that absorbs a tensor factor is an equivalence.** -/
theorem isEquivalence_of_tensorAbsorption (H : MonoidalHomomorphism MB MB') (Ξ : B' ⥤ᵖ B) {y : B}
    {l : y ⟶ MB.tensorUnit.unit} (hl : HasSplitCounit l)
    (a : ∀ T, H.obj (Ξ.obj T) ⟶ MB'.tensorObj T (H.obj y))
    (ha : ∀ T, Bicategory.IsEquivalence (a T))
    (n : ∀ {S T : B'} (t : S ⟶ T), H.map (Ξ.map t) ≫ a T ≅ a S ≫ MB'.tensorHom t (𝟙 (H.obj y)))
    (hn : ∀ {S T : B'} {t t' : S ⟶ T} (γ : t ⟶ t'), LegsComm (n t) (n t') (H.map₂ (Ξ.map₂ γ))
      (MB'.tensor.map₂ (γ ×ₘ 𝟙 (𝟙 (H.obj y)))))
    (x : ∀ c, MB.tensorObj c y ⟶ Ξ.obj (H.obj c)) (hx : ∀ c, Bicategory.IsEquivalence (x c))
    (m : ∀ {c d : B} (f : c ⟶ d), MB.tensorHom f (𝟙 y) ≫ x d ≅ x c ≫ Ξ.map (H.map f))
    (hm : ∀ {c d : B} {f g : c ⟶ d} (η : f ⟶ g), LegsComm (m f) (m g)
      (MB.tensor.map₂ (η ×ₘ 𝟙 (𝟙 y))) (Ξ.map₂ (H.map₂ η)))
    (A : ∀ c, (H.χApp c y ≫ H.map (x c)) ≫ a (H.obj c) ≅ 𝟙 _)
    (hA : ∀ {c d : B} (f : c ⟶ d), SquareComm
      (pasteNat (pasteNat (χNat H.χ.hom f (𝟙 y)) (H.mapSquare (m f))) (n (H.map f)))
      (ρ_ _ ≪≫ MB'.tensorHomIso (Iso.refl (H.map f)) (H.mapId y) ≪≫ (λ_ _).symm)
      (A c).hom (A d).hom)
    (hB : ∀ c d : B, IsIdempotentComplete (c ⟶ d))
    (hB' : ∀ S T : B', IsIdempotentComplete (S ⟶ T)) (hsplit : SeparableMonadsSplit B) :
    H.toPseudofunctor.IsEquivalence := by
  have hxe := hx
  choose x' hx' using hx
  let η (c : B) : 𝟙 _ ≅ x c ≫ x' c := (hx' c).1.some
  let m' {c d : B} (f : c ⟶ d) : Ξ.map (H.map f) ≫ x' d ≅ x' c ≫ MB.tensorHom f (𝟙 y) :=
    inverseSquare (hxe c) (η c) (η d) (m f)
  let u := imageToUnit H l
  let lam (T : B') : H.obj (Ξ.obj T) ⟶ T := a T ≫ toObject MB'.tensorUnit u T
  let n' {S T : B'} (t : S ⟶ T) : H.map (Ξ.map t) ≫ lam T ≅ lam S ≫ t :=
    pasteNat (n t) (toObjectNat MB'.tensorUnit u (Iso.refl (𝟙 _)) t)
  let κ (c : B) : Ξ.obj (H.obj c) ⟶ c := x' c ≫ toObject MB.tensorUnit l c
  let ν {c d : B} (f : c ⟶ d) : Ξ.map (H.map f) ≫ κ d ≅ κ c ≫ f :=
    pasteNat (m' f) (toObjectNat MB.tensorUnit l (Iso.refl (𝟙 y)) f)
  let P (c : B) := H.χApp c y ≫ H.map (x c)
  let p {c d : B} (f : c ⟶ d) := pasteNat (χNat H.χ.hom f (𝟙 y)) (H.mapSquare (m f))
  let t (c : B) := toObject MB.tensorUnit l c
  let E (c : B) : P c ≫ lam (H.obj c) ≅ P c ≫ H.map (κ c) :=
    (α_ (P c) (a _) _).symm ≪≫ whiskerRightIso (A c) _ ≪≫ λ_ _ ≪≫ (imageToObjectIso H l c).symm ≪≫
      whiskerLeftIso _ (H.map₂Iso ((λ_ (t c)).symm ≪≫ whiskerRightIso (η c) (t c) ≪≫ α_ _ _ _) ≪≫
        H.mapComp (x c) (κ c)) ≪≫ (α_ _ _ _).symm
  have hE {c d : B} (f : c ⟶ d) : SquareComm (pasteNat (p f) (n' (H.map f)))
      (pasteNat (p f) (H.mapSquare (ν f))) (E c).hom (E d).hom := by
    have h₁ := hA f
    have h₂ := core_dropClean (MB'.tensorHomIso (Iso.refl (H.map f)) (H.mapId y))
      (toObjectNat MB'.tensorUnit u (Iso.refl (𝟙 _)) (H.map f))
    rw [← toObjectNat_eq] at h₂
    have h₃ := SquareComm.inv _ _ (imageToObjectIso_squareComm H l (Iso.refl (𝟙 y)) f)
    have e₀ : H.map₂Iso (Iso.refl (𝟙 y)) ≪≫ H.mapId y = H.mapId y :=
      Iso.ext ((congrArg (· ≫ (H.mapId y).hom) (H.map₂_id (𝟙 y))).trans (Category.id_comp _))
    rw [e₀] at h₃
    have h₄ : SquareComm (idNat (MB.tensorHom f (𝟙 y))) (pasteNat (m f) (m' f)) (η c).hom
        (η d).hom :=
      isInverseSquare_inverseSquare (hxe c) (η c) (η d) (m f)
    have h₅ := (SquareComm.leftUnitor_inv (toObjectNat MB.tensorUnit l (Iso.refl (𝟙 y)) f)).comp
      ((h₄.whiskerRight _).comp (SquareComm.associator_hom _ _ _))
    have h₆ := ((h₅.map H.toPseudofunctor).comp (SquareComm.mapComp_hom H.toPseudofunctor (m f)
      (ν f))).whiskerLeft (χNat H.χ.hom f (𝟙 y))
    exact (SquareComm.associator_inv _ _ _).comp ((h₁.whiskerRight _).comp (h₂.comp (h₃.comp
      (h₆.comp (SquareComm.associator_inv _ _ _)))))
  have hP (c : B) : Bicategory.IsEquivalence (P c) :=
    IsEquivalence.comp ⟨H.χ.inv.app (c, y), ⟨Reduction.modAppIso H.χ.unit (c, y)⟩,
      ⟨Reduction.modAppIso H.χ.counit (c, y)⟩⟩
      (Bicategory.isEquivalence_map H.toPseudofunctor (hxe c))
  choose e he using fun c => SymBicatGeneral.exists_whiskerLeftIso_eq (hP c) (E c)
  have he' {c d : B} (f : c ⟶ d) : SquareComm (n' (H.map f)) (H.mapSquare (ν f)) (e c).hom
      (e d).hom :=
    SquareComm.of_isEquivalence_whiskerLeft (hP c) (p f) (by rw [he, he]; exact hE f)
  refine isEquivalence_of_absorption H.toPseudofunctor Ξ lam n' (fun γ => ?_) κ ν
    (fun {c d f g} γ => ?_) e (fun {c d} f => ?_) (fun c => ?_) (fun T => ?_) hB hB' hsplit
  · exact (hn γ).pasteNat (toObjectNat_legs MB'.tensorUnit u (Iso.refl _) γ)
  · exact (IsInverseSquare.legs (hxe c) (isInverseSquare_inverseSquare (hxe c) (η c) (η d) (m f))
      (isInverseSquare_inverseSquare (hxe c) (η c) (η d) (m g)) (hm γ)).pasteNat
        (toObjectNat_legs MB.tensorUnit l (Iso.refl _) γ)
  · have h := he' f
    unfold SquareComm at h
    rw [← cancel_mono (H.mapComp (κ c) f).hom]
    simpa [Pseudofunctor.mapSquare] using h.symm
  · obtain ⟨κ', b, i, h⟩ := HasSplitCounit.comp (hasSplitCounit_of_isEquivalence
      ⟨x c, ⟨(hx' c).2.some.symm⟩, ⟨(η c).symm⟩⟩) (hasSplitCounit_toObject MB.tensorUnit l hl c)
    exact ⟨κ', i, b.counit, h⟩
  · exact (hasSplitCounit_of_isEquivalence (ha T)).comp (hasSplitCounit_toObject MB'.tensorUnit u
      ((hl.map H.toPseudofunctor).comp (hasSplitCounit_of_isEquivalence
        ⟨H.ι.hom, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩)) T)

end FurtherProofs.EmergentFermions

end
