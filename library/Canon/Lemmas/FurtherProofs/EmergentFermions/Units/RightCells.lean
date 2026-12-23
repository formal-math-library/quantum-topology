import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.TensorTriangles

/-!
# The right cells of a unit

Let `I` be a unit object for an associative tensor product, with natural cells between the left
unitor beside an object `A` and the right unitor at `A`. The unit equation for `A, B, I, I` has
exactly one solution for the cell between the right unitor at `B`, beside `A`, and that at `A ⊗ B`.
These solutions are natural.

## Main results

* `FurtherProofs.EmergentFermions.exists_rightCells`: the right cells.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c s t a' b' c' s' t' : B} {f : a ⟶ b}
  {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p} {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'}
  {φ' : f' ≫ q' ≅ p'} {x : a ⟶ a'} {y : b ⟶ b'} {k : t ⟶ t'} {nf : x ≫ f' ≅ f ≫ y}
  {nq : y ≫ q' ≅ q ≫ k} {np : x ≫ p' ≅ p ≫ k}

/-- The first of two triangles is natural if the second one and their composite are. -/
theorem TriNatural.of_comp_left {g : b ⟶ c} {r : c ⟶ t} {ψ : g ≫ r ≅ q} {g' : b' ⟶ c'}
    {r' : c' ⟶ t'} {ψ' : g' ≫ r' ≅ q'} {z : c ⟶ c'} {ng : y ≫ g' ≅ g ≫ z} {nr : z ≫ r' ≅ r ≫ k}
    (h : TriNatural ng nr nq ψ ψ')
    (H : TriNatural (pasteNat nf ng) nr np (triComp φ ψ) (triComp φ' ψ')) :
    TriNatural nf nq np φ φ' :=
  SquareComm.of_comp_left (σ := whiskerLeftIso f ψ) (σ' := whiskerLeftIso f' ψ')
    (SquareComm.whiskerLeft nf h) (SquareComm.of_comp_left (SquareComm.associator_hom _ _ _) H)

variable {e : t ⟶ s}

/-- A triangle is natural if it is so after an equivalence. -/
theorem TriNatural.of_post {e' : t' ⟶ s'} (he : Bicategory.IsEquivalence e') {l : s ⟶ s'}
    (ne : k ≫ e' ≅ e ≫ l)
    (H : TriNatural nf (pasteNat nq ne) (pasteNat np ne) (triPost φ e) (triPost φ' e')) :
    TriNatural nf nq np φ φ' := by
  obtain ⟨_, ⟨η⟩, -⟩ := he
  exact SquareComm.of_whiskerRight ne η.symm (SquareComm.of_comp_left
    (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm) (SquareComm.associator_inv _ _ _) H)

/-- A triangle after an equivalence comes from a triangle. -/
theorem exists_triPost_eq (he : Bicategory.IsEquivalence e) (χ : f ≫ q ≫ e ≅ p ≫ e) :
    ∃ φ : f ≫ q ≅ p, triPost φ e = χ := by
  obtain ⟨e', ⟨u⟩, ⟨c⟩⟩ := he
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit u c).postcompEquivalence a
  have h : (E.fullyFaithfulFunctor.preimageIso (α_ f q e ≪≫ χ)).hom ▷ e = (α_ f q e ≪≫ χ).hom :=
    E.fullyFaithfulFunctor.map_preimage _
  refine ⟨E.fullyFaithfulFunctor.preimageIso (α_ f q e ≪≫ χ), Iso.ext ?_⟩
  rw [triPost, Iso.trans_hom, whiskerRightIso_hom, h]
  simp

end Plain

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {m : ∀ A B, MiddleCell U (U.rApp A) B}
  (hm : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (m A' B').hom ≫
        (S.tensorNat (U.rNat f) (idNat g)).hom =
      (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
        (m A B).hom ▷ S.tensorHom f g)

include hm in
/-- **Right cells exist**, natural in both objects, with the unit equation at `A, B, I, I` for given
middle cells. -/
theorem exists_rightCells (π : Pentagonator S) :
    ∃ ρ : ∀ A B, RightCell U A B,
      (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
        S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (ρ A' B').hom ≫
            (U.rNat (S.tensorHom f g)).hom =
          (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom ≫
            (ρ A B).hom ▷ S.tensorHom f g) ∧
      ∀ A B, RightPrism π (ρ A B) (m B U.unit) (m (S.tensorObj A B) U.unit) := by
  have ha (X Y Z : M) : Bicategory.IsEquivalence (S.assocApp X Y Z) :=
    Bicategory.isEquivalence_app S.associator ((X, Y), Z)
  have key (A B : M) : ∃ ρ : RightCell U A B,
      RightPrism π ρ (m B U.unit) (m (S.tensorObj A B) U.unit) := by
    let φ := triComp (S.assocNat (𝟙 A) (U.rApp B) (𝟙 U.unit)).symm
      (tensorTri S (λ_ (𝟙 A)) (m B U.unit))
    let χ := whiskerRightIso (π.app A B U.unit U.unit) _ ≪≫
      triComp (triPost (m (S.tensorObj A B) U.unit) (S.assocApp A B U.unit))
        (lastNat S A B (U.lApp U.unit)).symm
    obtain ⟨ω, hω⟩ := exists_triPost_eq (ha A B U.unit)
      (whiskerLeftIso _ φ.symm ≪≫ (α_ _ _ _).symm ≪≫ χ)
    obtain ⟨ρ, hρ⟩ := exists_tensorTri_right U ω
    refine ⟨ρ, ?_⟩
    rw [RightPrism, Respects, hρ]
    change χ.hom = (triComp (triPost ω _) φ).hom
    rw [hω]
    simp [triComp]
  choose ρ hρ using key
  refine ⟨ρ, fun {A B A' B'} f g => ?_, hρ⟩
  have h₁ : TriNatural _ _ _ (S.assocNat (𝟙 A) (U.rApp B) (𝟙 U.unit)).symm
      (S.assocNat (𝟙 A') (U.rApp B') (𝟙 U.unit)).symm :=
    S.assocNat_inv_squareComm (idNat f) (U.rNat g) (idNat (𝟙 U.unit))
  have h₂ : TriNatural _ _ _ (m B U.unit) (m B' U.unit) := hm g (𝟙 U.unit)
  have h₃ : TriNatural _ _ _ (m (S.tensorObj A B) U.unit) (m (S.tensorObj A' B') U.unit) :=
    hm (S.tensorHom f g) (𝟙 U.unit)
  have H := ((π.app_squareComm f g (𝟙 U.unit) (𝟙 U.unit)).whiskerRight _).comp
    ((h₃.post (S.assocNat f g (𝟙 U.unit))).comp (triNatural_lastNat S f g (U.lNat (𝟙 U.unit))))
  rw [show _ = _ from hρ A B, show _ = _ from hρ A' B'] at H
  exact TriNatural.of_tensor_right (TriNatural.of_post (ha A' B' U.unit)
    (S.assocNat f g (𝟙 U.unit)) (TriNatural.of_comp_left
      (h₁.comp ((triNatural_unit f).tensor S h₂)) H))

end FurtherProofs.EmergentFermions
