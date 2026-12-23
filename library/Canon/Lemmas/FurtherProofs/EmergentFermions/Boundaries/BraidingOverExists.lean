/-
Half-braidings of images lie over one another along a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Restriction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.IsoSquares

/-!
# The half-braidings of images lie over one another

Let `H : Z ⟶ C` and `K : Z ⟶ D` be central homomorphisms and `Φ : C ⟶ D` a monoidal equivalence
under `Z`. By the laws of a central homomorphism, the half-braiding of `K a` lies over that of `H a`
at the images of `K`, with the braiding of `Z` on both sides. If the images cover all objects, it
does so at all objects.

* `FurtherProofs.EmergentFermions.overCell_squares_image`,
  `FurtherProofs.EmergentFermions.overCell_monoidality_image`: the laws at images.
* `FurtherProofs.EmergentFermions.nonempty_braidingOver`
-/

universe w₀ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor}
  (T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ)

section Squares

variable {a : Z}
  {s : ∀ b, (K.halfBraiding a).app (K.obj b) ≫ Φ.tensorEnd (τ.app b) (τ.app a) ≅
    Φ.tensorEnd (τ.app a) (τ.app b) ≫ Φ.map ((H.halfBraiding a).app (H.obj b))}
  (hs : ∀ b, Φ.toPseudofunctor.OverCell (Φ.toPseudofunctor.compOver (s b) (T.square b a))
    (Φ.toPseudofunctor.compOver (T.square a b) (τ.naturality (Br.braiding.bApp a b)))
    (K.u a b).hom (H.u a b).hom)

include hs

/-- The squares of the half-braidings lie over one another at an image. -/
theorem overCell_squares_image {b b' : Z} (g : b ⟶ b') :
    Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver
        (Φ.tensorSquare (Φ.toPseudofunctor.idOver (τ.app a)) (τ.naturality g)) (s b'))
      (Φ.toPseudofunctor.compOver (s b)
        (Φ.tensorSquare (τ.naturality g) (Φ.toPseudofunctor.idOver (τ.app a))))
      ((K.halfBraiding a).squares (K.map g)).hom ((H.halfBraiding a).squares (H.map g)).hom :=
  Pseudofunctor.overCell_of_overCell (isEquivalence_χApp (G := Descent.hom H) b' a)
    (Pseudofunctor.overCell_compOver (T.overCell_passSquare a g) (hs b'))
    (Pseudofunctor.overCell_compOver (hs b) (T.overCell_passSquare' a g))
    (Descent.overCell_bNat_right K a g) (Descent.overCell_bNat_right H a g)

/-- The monoidality cells of the half-braidings lie over one another at images. -/
theorem overCell_monoidality_image (b c : Z)
    {σ : (K.halfBraiding a).app (MD.tensorObj (K.obj b) (K.obj c)) ≫
        Φ.tensorEnd (Φ.tensorEnd (τ.app b) (τ.app c)) (τ.app a) ≅
      Φ.tensorEnd (τ.app a) (Φ.tensorEnd (τ.app b) (τ.app c)) ≫
        Φ.map ((H.halfBraiding a).app (C.tensorObj (H.obj b) (H.obj c)))}
    (hσ : Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver
        (Φ.tensorSquare (Φ.toPseudofunctor.idOver (τ.app a)) (T.square b c))
        (s (MZ.tensorObj b c)))
      (Φ.toPseudofunctor.compOver σ
        (Φ.tensorSquare (T.square b c) (Φ.toPseudofunctor.idOver (τ.app a))))
      ((K.halfBraiding a).squares ((Descent.hom K).χApp b c)).hom
      ((H.halfBraiding a).squares ((Descent.hom H).χApp b c)).hom) :
    Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver (Φ.ωSquareAt (τ.app a) (τ.app b) (τ.app c))
        (Φ.toPseudofunctor.compOver σ (Φ.ωSquareAt (τ.app b) (τ.app c) (τ.app a))))
      (Φ.toPseudofunctor.compOver
        (Φ.tensorSquare (s b) (Φ.toPseudofunctor.idOver (τ.app c)))
        (Φ.toPseudofunctor.compOver (Φ.ωSquareAt (τ.app b) (τ.app a) (τ.app c))
          (Φ.tensorSquare (Φ.toPseudofunctor.idOver (τ.app b)) (s c))))
      ((K.halfBraiding a).monoidality (K.obj b) (K.obj c)).hom
      ((H.halfBraiding a).monoidality (H.obj b) (H.obj c)).hom := by
  have hi (c : Z) : Φ.toPseudofunctor.OverCell
      (Φ.toPseudofunctor.compOver (Φ.toPseudofunctor.idOver (τ.app c))
        (Φ.toPseudofunctor.idOver (τ.app c)))
      (Φ.toPseudofunctor.compOver (Φ.toPseudofunctor.idOver (τ.app c)) (τ.naturality (𝟙 c)))
      ((Descent.hom K).toPseudofunctor.idOver (𝟙 (K.obj c))).hom
      ((Descent.hom H).toPseudofunctor.idOver (𝟙 (H.obj c))).hom := by
    rw [Descent.idOver_eq_idSquare, Descent.idOver_eq_idSquare]
    exact TensorOver.overCell_idSquare (H := Descent.hom H) (K := Descent.hom K) τ c
  have ho := Pseudofunctor.OverCell.pasteNat
    (n := ((K.halfBraiding a).squares ((Descent.hom K).χApp b c)).symm)
    (N := ((H.halfBraiding a).squares ((Descent.hom H).χApp b c)).symm) hσ.inv
    (hs (MZ.tensorObj b c))
  exact Pseudofunctor.overCell_of_overCell (isEquivalence_tensorEnd (.id (H.obj b))
      (isEquivalence_χApp (G := Descent.hom H) c a))
    (Pseudofunctor.overCell_compOver (T.overCell_ωSquare a b c)
      (Pseudofunctor.overCell_compOver ho (T.overCell_ωSquare b c a)))
    (Pseudofunctor.overCell_compOver (T.overCell_tensorSquare (hs b) (hi c))
      (Pseudofunctor.overCell_compOver (T.overCell_ωSquare b a c)
        (T.overCell_tensorSquare (hi b) (hs c))))
    (Descent.overCell_hexR K a b c) (Descent.overCell_hexR H a b c)

end Squares

/-- **Half-braidings of images lie over one another** along a monoidal equivalence whose composite
with one of the homomorphisms is the other, if the images cover all objects. -/
theorem nonempty_braidingOver [∀ a b : M, (Φ.toPseudofunctor.mapFunctor a b).IsEquivalence]
    {k : Type w₀} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    (hH : Φ.HTA1 C MD) (hΦ : Φ.toPseudofunctor.IsBiequivalence) (hD : MD.IsLinear k)
    (hcov : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hmor : ∀ {a b : Z} (x : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (K.map f)))
    (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) (a : Z) : Nonempty (BraidingOver T a) := by
  choose o i using hΦ.1
  let E : Pseudofunctor.Ends Φ.toPseudofunctor (Pseudofunctor.id D) :=
    ⟨o, fun c => (i c).some.inv, fun c => ⟨_, ⟨(i c).some.counit.symm⟩, ⟨(i c).some.unit.symm⟩⟩⟩
  let h' := pushHalfBraiding E (hτ a) (H.halfBraiding a) hH
  let sq : BraidSquares Φ (τ.app a) (H.halfBraiding a).app h'.app :=
    pushSquare E (hτ a) (H.halfBraiding a)
  have hn : SquaresNatural sq (H.halfBraiding a).squares h'.squares :=
    squaresNatural_push E (hτ a) (H.halfBraiding a)
  have hm : SquaresMonoidal sq (H.halfBraiding a).monoidality h'.monoidality :=
    squaresMonoidal_push E (hτ a) (H.halfBraiding a)
  have hr (b : Z) : ∃ r : (K.halfBraiding a).app (K.obj b) ≅ h'.app (K.obj b),
      Φ.toPseudofunctor.OverCell
        (Φ.toPseudofunctor.compOver (whiskerRightIso r _ ≪≫ sq (τ.app b)) (T.square b a))
        (Φ.toPseudofunctor.compOver (T.square a b) (τ.naturality (Br.braiding.bApp a b)))
        (K.u a b).hom (H.u a b).hom := by
    let n := Φ.toPseudofunctor.compOver (sq (τ.app b)) (T.square b a)
    let m := Φ.toPseudofunctor.compOver (T.square a b) (τ.naturality (Br.braiding.bApp a b))
    let u := Pseudofunctor.under₂Iso (F := Φ.toPseudofunctor) (hτ (MZ.tensorObj b a)) n m (H.u a b)
    have hu : Φ.toPseudofunctor.OverCell n m u.hom (H.u a b).hom :=
      Pseudofunctor.overCell_under₂ (F := Φ.toPseudofunctor) (hτ (MZ.tensorObj b a)) n m _
    obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_χApp (G := Descent.hom K) b a
    obtain ⟨r, hr⟩ := (whiskerRightIsoEquiv η ε _ _).surjective (K.u a b ≪≫ u.symm)
    refine ⟨r, (((Pseudofunctor.OverCell.of_iso r (sq (τ.app b))).whiskerRight
      (T.square b a)).comp hu).of_eq ?_ (congrArg Φ.map₂
        ((congrArg (· ≫ (H.u a b).hom) (id_whiskerRight _ _)).trans (Category.id_comp _)))⟩
    exact (Iso.eq_comp_inv u).1 (congrArg Iso.hom hr)
  choose r hr using hr
  have hN {b b' : Z} (g : K.obj b ⟶ K.obj b') :
      SquareComm ((K.halfBraiding a).squares g) (h'.squares g) (r b).hom (r b').hom := by
    obtain ⟨f, ⟨R⟩⟩ := hmor g
    exact natural_of_retract (φ := (K.halfBraiding a).braid) (ψ := h'.braid) R _ _ <|
      Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd (hτ b') (hτ a))
        (((Pseudofunctor.OverCell.of_iso (r b') (sq (τ.app b'))).whiskerLeft _).comp
          (hn (τ.app b) (τ.app b') (hτ b) (τ.naturality f)))
        ((overCell_squares_image T hr f).comp
          ((Pseudofunctor.OverCell.of_iso (r b) (sq (τ.app b))).whiskerRight _)) (by simp)
  obtain ⟨ρ, hρ⟩ := exists_braidingIso_of_cover k hD hcov r hN fun b c t ht =>
    Pseudofunctor.OverCell.unique_under (isEquivalence_monoidalityTargetEnd (hτ a) (hτ b) (hτ c))
      ((((Pseudofunctor.OverCell.of_iso t (sq _)).whiskerRight _).whiskerLeft _).comp
        (hm (τ.app b) (τ.app c) (hτ b) (hτ c)))
      ((overCell_monoidality_image T hr b c ((hn _ _ (isEquivalence_tensorEnd (hτ b) (hτ c))
        (T.square b c)).of_squareComm (ht _ _))).comp (overCell_factors (r b) (r c) _ _)) (by simp)
  exact ⟨⟨ρ.braidSquares sq, ρ.squaresNatural hn, ρ.squaresMonoidal hm, fun b => by
    change Φ.toPseudofunctor.OverCell (Φ.toPseudofunctor.compOver
      (whiskerRightIso (ρ.app (K.obj b)) _ ≪≫ sq (τ.app b)) _) _ _ _
    rw [hρ]
    exact hr b⟩⟩

end FurtherProofs.EmergentFermions
