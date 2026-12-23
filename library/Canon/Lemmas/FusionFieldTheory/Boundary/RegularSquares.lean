/-
The two squares of the regular boundary in a reading of the 3-category.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularLabels
import Canon.Lemmas.TensorCat.Dual.Evaluation

/-!
# The squares of the regular boundary

Let `u` and `v` be boundaries whose pair is labelled by the regular boundary of `C ⊠ Cᵐᵒᵖ`, their
translations by `a` and `b` by the translation by `(a, b)`. Let `ev` be a bimodule category from
`C ⊠ Cᵐᵒᵖ` to vector spaces, such as the evaluation of the duality. Then every 2-morphism from a
left adjoint of `ev` to the pair is one reference square moved by a translation of `u`, and
a translation of `v` moves the reference square as the translation of `u` by the same object
does. A functional on `C` with the same two properties gives such a square out of the closed
pair.

* `FusionFieldTheory.Boundary.exists_coevaluationSquare`: the square into the pair, with its
  composite with the unit of the adjunction.
* `FusionFieldTheory.Boundary.exists_evaluationSquare`: the square out of the closed pair.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped Bicategory

universe w w₁ v₁ u₁ v₂ v₃ u₂ u₃

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : Dualizable.TCReading k B) {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E) {U : Type u₂} [Category.{v₂} U] {V : Type u₃} [Category.{v₃} V] {u : U} {v : V}
  {ev : FinBimodCat k E (FinTensorCat.vect k)}

/-- The square into the pair: every 2-morphism from a left adjoint of `ev` is its
translate in the boundary, and the two translations by one object agree on it. -/
theorem exists_coevaluationSquare {c : FinBimodCat k (FinTensorCat.vect k) E}
    (adj : R.one c ⊣ R.one ev)
    {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    (cQ : Composite (vectRegular E) ev Q) (ψ : C.carrier ≌ Q.carrier)
    (hψ : ∀ {f : vectRegular E ⟶ vectRegular E} {H : Q ⟶ Q},
      cQ.IsInduced cQ f (𝟙 ev) H → ∀ a b : C.carrier,
      Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
        P.functor.obj (a, MonoidalOpposite.mop b)) →
      ∀ x, Nonempty (H.toFunctor.obj (ψ.functor.obj x) ≅ ψ.functor.obj ((a ⊗ x) ⊗ b)))
    (pairing : V × U ⥤ (R.pt (FinTensorCat.vect k) ⟶ R.pt E))
    (i : pairing.obj (v, u) ≅ R.one (vectRegular E))
    (Φu : C.carrier → (u ⟶ u)) (Φv : C.carrier → (v ⟶ v))
    (hu : Φu (𝟙_ C.carrier) = 𝟙 u) (hv : Φv (𝟙_ C.carrier) = 𝟙 v)
    (hpair : ∀ a b, ∃ h : vectRegular E ⟶ vectRegular E,
      pairing.map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b))) :
    ∃ β₁ : R.one c ⟶ pairing.obj (v, u),
      (∀ β, ∃ A, β = β₁ ≫ pairing.map (Prod.mkHom (𝟙 v) (Φu A))) ∧
      (∀ g, β₁ ≫ pairing.map (Prod.mkHom (Φv g) (𝟙 u)) =
        β₁ ≫ pairing.map (Prod.mkHom (𝟙 v) (Φu g))) ∧
      ∃ t : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q,
        Nonempty (t.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅
          ψ.functor.obj (𝟙_ C.carrier)) ∧
        adj.unit ≫ (β₁ ≫ i.hom) ▷ R.one ev =
          (R.unit _).inv ≫ R.two t ≫ (R.comp cQ).inv := by
  obtain ⟨m, hm, hsurj, hnat, hunit⟩ := exists_mateClasses R adj cQ
  have key : ∀ a b : C.carrier,
      (m (ψ.functor.obj (𝟙_ C.carrier)) ≫ i.inv) ≫ pairing.map (Prod.mkHom (Φv b) (Φu a)) =
        m (ψ.functor.obj ((a ⊗ 𝟙_ C.carrier) ⊗ b : C.carrier)) ≫ i.inv := fun a b => by
    obtain ⟨h, hh, hf⟩ := hpair a b
    obtain ⟨H, hH⟩ := Dualizable.exists_isInduced cQ cQ h (𝟙 ev)
    rw [Category.assoc, ← cancel_mono i.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hh, Iso.inv_hom_id_assoc, hnat hH, hm]
    exact hψ hH a b hf _
  refine ⟨m (ψ.functor.obj (𝟙_ C.carrier)) ≫ i.inv, fun β => ?_, fun g => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hsurj (β ≫ i.hom)
    let x : C.carrier := ψ.inverse.obj q
    refine ⟨x, ?_⟩
    rw [← hv, key, ← cancel_mono i.hom, ← hq, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hm]
    let e : x ≅ (x ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier :=
      (MonoidalCategory.rightUnitor x).symm ≪≫ (MonoidalCategory.rightUnitor _).symm
    exact ⟨(ψ.counitIso.app q).symm ≪≫ ψ.functor.mapIso e⟩
  · rw [← hu, ← hv, key, key]
    congr 1
    rw [hm]
    let e : (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ g ≅ (g ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier :=
      whiskerRightIso (MonoidalCategory.leftUnitor _) g ≪≫ MonoidalCategory.leftUnitor g ≪≫
        (MonoidalCategory.rightUnitor g).symm ≪≫ (MonoidalCategory.rightUnitor _).symm
    exact ⟨ψ.functor.mapIso e⟩
  · obtain ⟨t, ht, ht'⟩ := hunit (ψ.functor.obj (𝟙_ C.carrier))
    exact ⟨t, ht, by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ht']⟩

/-- The square out of the closed pair, from a functional of which every functional is a left
translate: the two translations by an object agree on it when they agree on the functional. -/
theorem exists_evaluationSquare
    {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
    (cQ : Composite (vectRegular E) ev Q)
    (closing : U × V ⥤ (R.pt (FinTensorCat.vect k) ⟶ R.pt (FinTensorCat.vect k)))
    (i : closing.obj (u, v) ≅ R.one (vectRegular E) ≫ R.one ev)
    (Φu : C.carrier → (u ⟶ u)) (Φv : C.carrier → (v ⟶ v))
    (hu : Φu (𝟙_ C.carrier) = 𝟙 u) (hv : Φv (𝟙_ C.carrier) = 𝟙 v)
    (hclose : ∀ a b, ∃ h : vectRegular E ⟶ vectRegular E,
      closing.map (Prod.mkHom (Φu a) (Φv b)) ≫ i.hom =
          i.hom ≫ R.two h ▷ R.one ev ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b)))
    (L₀ : Q ⟶ FinBimodCat.regular (FinTensorCat.vect k))
    (hL : ∀ L : Q ⟶ FinBimodCat.regular (FinTensorCat.vect k), ∃ Y : C.carrier, ∀ f H,
      cQ.IsInduced cQ f (𝟙 ev) H →
        Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (Y, MonoidalOpposite.mop (𝟙_ C.carrier))) →
        Nonempty (L ≅ H ≫ L₀)) :
    ∃ ε₁ : closing.obj (u, v) ⟶ 𝟙 (R.pt (FinTensorCat.vect k)),
      ε₁ = i.hom ≫ (R.comp cQ).hom ≫ R.two L₀ ≫ (R.unit _).hom ∧
      (∀ ε, ∃ Y, ε = closing.map (Prod.mkHom (Φu Y) (𝟙 v)) ≫ ε₁) ∧
      ∀ g, (∀ f f' H H', cQ.IsInduced cQ f (𝟙 ev) H →
          cQ.IsInduced cQ f' (𝟙 ev) H' →
          Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
            P.functor.obj (g, MonoidalOpposite.mop (𝟙_ C.carrier))) →
          Nonempty (f'.toFunctor.obj (𝟙_ E.carrier) ≅
            P.functor.obj (𝟙_ C.carrier, MonoidalOpposite.mop g)) →
          Nonempty (H' ≫ L₀ ≅ H ≫ L₀)) →
        closing.map (Prod.mkHom (𝟙 u) (Φv g)) ≫ ε₁ =
          closing.map (Prod.mkHom (Φu g) (𝟙 v)) ≫ ε₁ := by
  obtain ⟨n, hn, hsurj, hnat, hdef⟩ := exists_functionalClasses R cQ
  have key : ∀ a b, ∃ f H, cQ.IsInduced cQ f (𝟙 ev) H ∧
      Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
        P.functor.obj (a, MonoidalOpposite.mop b)) ∧
      closing.map (Prod.mkHom (Φu a) (Φv b)) ≫ i.hom ≫ n L₀ = i.hom ≫ n (H ≫ L₀) := fun a b => by
    obtain ⟨h, hh, hf⟩ := hclose a b
    obtain ⟨H, hH⟩ := Dualizable.exists_isInduced cQ cQ h (𝟙 ev)
    exact ⟨h, H, hH, hf, by rw [reassoc_of% hh, hnat hH]⟩
  refine ⟨i.hom ≫ n L₀, by rw [hdef], fun ε => ?_, fun g hg => ?_⟩
  · obtain ⟨L, hL'⟩ := hsurj (i.inv ≫ ε)
    obtain ⟨Y, hY⟩ := hL L
    obtain ⟨f, H, hH, hf, hc⟩ := key Y (𝟙_ C.carrier)
    refine ⟨Y, ?_⟩
    rw [← hv, hc, ← (hn L (H ≫ L₀)).2 (hY f H hH hf), hL', Iso.hom_inv_id_assoc]
  · obtain ⟨f, H, hH, hf, hc⟩ := key g (𝟙_ C.carrier)
    obtain ⟨f', H', hH', hf', hc'⟩ := key (𝟙_ C.carrier) g
    rw [← hu, ← hv, hc, hc', (hn _ _).2 (hg f f' H H' hH hH' hf hf')]

end FusionFieldTheory.Boundary
