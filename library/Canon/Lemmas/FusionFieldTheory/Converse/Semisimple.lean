import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple

/-!
# Semisimplicity from a factorization of the regular module category through a pairing

Let `C` and `D` be finite tensor categories over a perfect field with a product `E = C ⊠ D`,
let `ev`, from `E` to `Vect`, be a semisimple bimodule category that is a retract of `E` as a
left module category, and let `g`, from `Vect` to `D`, be semisimple. If `C`, as a left module
category over itself, is the composite of `I = C ⊠ g` and `ev`, then `C` is semisimple.

In a duality of `C` with `D` every module category over `C` factors through the evaluation in
this way. Only products of two factors occur, so no associativity constraint is used.

## Main results

* `FusionFieldTheory.projective_pairing_obj`: the objects `(a ⊠ u) ⊠ p` of the composite are
  projective.
* `FusionFieldTheory.isSemisimple_of_pairing_composite`: `C` is semisimple.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.FinTensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k} {P : Product C D E}
  {ev : FinBimodCat k E (vect k)} [IsSemisimple ev.carrier] {g : FinBimodCat k (vect k) D}
  {U : Product C (vect k) C}

/-- In a composite of `C ⊠ g` with a semisimple `ev` that is `C` as a left module category, the
objects `(a ⊠ u) ⊠ p` are projective. -/
theorem projective_pairing_obj (hU : U.IsRightUnit) {I : FinBimodCat k C E}
    (eI : ExternalProduct (regular C) g U P I) {Z : FinBimodCat k C (vect k)}
    (cZ : Composite I ev Z) (F : Z.carrier ⥤ C.carrier) [F.IsEquivalence]
    [F.LeftLinear C.carrier] (a : C.carrier) (u : g.carrier) (p : ev.carrier) :
    Projective ((cZ.functor.functor.obj ((eI.functor.obj a).obj u)).obj p) := by
  obtain ⟨ψ, -, -, -⟩ := hU
  obtain ⟨hC⟩ := C.rigid
  have := C.isFiniteAbelian.enoughProjectives
  -- an epimorphism onto the unit object of `C` from a projective object, and its image in `E`
  let P₁ : C.carrier := Projective.over (𝟙_ C.carrier)
  let π : P₁ ⟶ 𝟙_ C.carrier := Projective.π _
  let x : E.carrier := P.functor.obj (P₁, 𝟙_ D.carrier)
  let f₀ : x ⟶ 𝟙_ E.carrier :=
    P.functor.map (Prod.mkHom π (𝟙 (𝟙_ D.carrier))) ≫ Functor.OplaxMonoidal.η P.functor
  have hf₀ : Epi f₀ := by
    have hP : PreservesFiniteColimits ((Functor.curry.obj P.functor).flip.obj (𝟙_ D.carrier)) :=
      (P.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.carrier)).2.2
    have h1 : Epi (((Functor.curry.obj P.functor).flip.obj (𝟙_ D.carrier)).map π) :=
      inferInstance
    have h2 : Epi (P.functor.map (Prod.mkHom π (𝟙 (𝟙_ D.carrier)))) := h1
    exact epi_comp _ _
  -- `p` is a retract of `x ⊙ₗ p`
  let q : x ⊙ₗ p ⟶ p := f₀ ⊵ₗ p ≫ (λₗ p).hom
  have hq : Epi q := by
    have hA : PreservesFiniteColimits
        ((MonoidalLeftAction.curriedAction E.carrier ev.carrier).flip.obj p) :=
      (ev.leftAction_bilinear.2 p).2.2
    have h1 : Epi
        (((MonoidalLeftAction.curriedAction E.carrier ev.carrier).flip.obj p).map f₀) :=
      inferInstance
    have h2 : Epi (f₀ ⊵ₗ p) := h1
    exact epi_comp _ _
  have hsplit : IsSplitEpi q := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k q
  let i₀ : I.carrier := (eI.functor.obj a).obj u
  let Ψ : ev.carrier ⥤ Z.carrier := cZ.functor.functor.obj i₀
  suffices h : Projective (Ψ.obj (x ⊙ₗ p)) from
    Retract.projective (Y := Ψ.obj (x ⊙ₗ p))
      { i := Ψ.map (section_ q)
        r := Ψ.map q
        retract := by
          rw [← Ψ.map_comp, IsSplitEpi.id, Ψ.map_id] }
  let u' : g.carrier := u ⊙ᵣ 𝟙_ D.carrier
  let a' : C.carrier := a ⊗ P₁
  let i₁ : I.carrier := (eI.functor.obj (𝟙_ C.carrier)).obj u'
  let z₁ : Z.carrier := (cZ.functor.functor.obj i₁).obj p
  -- `(a ⊠ u) ⊙ᵣ (P₁ ⊠ 𝟙) ≅ (a ⊗ P₁) ⊠ u'`
  let k₂ : i₀ ⊙ᵣ x ≅ (eI.functor.obj a').obj u' := (eI.rightIso a u P₁ (𝟙_ D.carrier)).symm
  -- `(a ⊗ P₁) ⊠ u' ≅ (a ⊗ P₁) ⊙ₗ (𝟙 ⊠ u')`
  let a'' : C.carrier := a' ⊗ 𝟙_ C.carrier
  let r : a' ≅ a'' := (ρ_ a').symm
  let k₃ : (eI.functor.obj a').obj u' ≅ a' ⊙ₗ i₁ :=
    (eI.functor.mapIso r).app u' ≪≫
      (eI.functor.obj a'').mapIso (λₗ u').symm ≪≫
        eI.leftIso a' (𝟙_ (vect k).carrier) (𝟙_ C.carrier) u' ≪≫
          ((MonoidalLeftAction.curriedAction C.carrier I.carrier).mapIso (ψ a')).app i₁
  let k₄ : Ψ.obj (x ⊙ₗ p) ≅ a' ⊙ₗ z₁ :=
    (cZ.functor.balancing i₀ x p).symm ≪≫ (cZ.functor.functor.mapIso (k₂ ≪≫ k₃)).app p ≪≫
      (Functor.LeftLinear.μₗIso (cZ.functor.functor.flip.obj p) a' i₁).symm
  have ha' : Projective a' := Ostrik.projective_actionObj (B := C.carrier) (q := P₁) a
  let t : C.carrier := a' ⊗ F.obj z₁
  have ht : Projective t := projective_rightActionObj (D := C.carrier) (q := a') (F.obj z₁)
  have h₆ : Projective (F.obj (a' ⊙ₗ z₁)) :=
    Projective.of_iso (Functor.LeftLinear.μₗIso F a' z₁) ht
  exact Projective.of_iso k₄.symm (F.projective_of_map_projective h₆)

/-- **Semisimplicity from a factorization through a pairing.** Let `ev`, from `E = C ⊠ D` to
`Vect`, be semisimple and a retract of `E` as a left module category, and `g`, from `Vect` to
`D`, semisimple. If the composite of `C ⊠ g` and `ev` is `C` as a left module category, then
`C` is semisimple. -/
theorem isSemisimple_of_pairing_composite [PerfectField k] [IsSemisimple g.carrier]
    (R : LeftModuleRetract E.carrier ev.carrier) (hR : IsRightExactLinear k R.functor)
    (hU : U.IsRightUnit) {I : FinBimodCat k C E} (eI : ExternalProduct (regular C) g U P I)
    {Z : FinBimodCat k C (vect k)} (cZ : Composite I ev Z) (F : Z.carrier ⥤ C.carrier)
    [F.IsEquivalence] [F.LeftLinear C.carrier] : IsSemisimple C.carrier := by
  have hproj : ∀ ζ : Z.carrier, Projective ζ := by
    intro ζ
    obtain ⟨i, s, r, hsr⟩ := cZ.exists_retract_of_leftModuleRetract R hR ζ
    obtain ⟨a, u, s', r', hsr'⟩ :=
      eI.isDeligneTensorProduct.exists_retract_of_isSemisimple (k := k) i
    let F₁ := cZ.functor.functor.flip.obj R.point
    have hP : Projective (F₁.obj ((eI.functor.obj a).obj u)) :=
      projective_pairing_obj hU eI cZ F a u R.point
    exact Retract.projective
      { i := s ≫ F₁.map s'
        r := F₁.map r' ≫ r
        retract := by
          rw [Category.assoc, ← F₁.map_comp_assoc, hsr', F₁.map_id, Category.id_comp, hsr] }
  have hZ : IsSemisimple Z.carrier :=
    IsFiniteAbelian.isSemisimple_of_forall_projective k _ hproj
  exact IsSemisimple.of_isEquivalence F

end FusionFieldTheory
