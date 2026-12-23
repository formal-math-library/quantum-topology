import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.Bicategory.HomotopyCategoryFunctor
import Canon.Lemmas.CategoryTheory.Monoidal.ZigzagInsertion
import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# Retracts of images

Let `K` be a monoidal homomorphism to a fusion 2-category.  Suppose that every simple object has a
nonzero 1-morphism to an image and that every 1-morphism from the image of the unit to an image is a
retract of an image.  Then every 1-morphism `u : K a ⟶ K b` is one
(`FurtherProofs.EmergentFermions.exists_retract_map`).

For let `L` be dual to `K a`.  Inserted in the zigzag of `K a`, the 1-morphism `u` and the identity
of `L` give `u`.  The identity of `L` is a sum of 1-morphisms that factor through simple objects, so
of retracts of 1-morphisms that factor through images.  A zigzag with one of these is a composite of
images and of tensor products of images with 1-morphisms from or to the image of the unit.

## Main definitions

* `FurtherProofs.EmergentFermions.IsRetractOfMap`: retracts of images.
* `FurtherProofs.EmergentFermions.zigzagFunctor`: zigzags with two 1-morphisms inserted.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {P : Type u₂} [Bicategory.{w₂, v₂} P]

/-- A 1-morphism between images is a *retract of an image* if it is one of `K f` for some `f`. -/
def IsRetractOfMap (K : Z ⥤ᵖ P) {a b : Z} (u : K.obj a ⟶ K.obj b) : Prop :=
  ∃ f : a ⟶ b, Nonempty (Retract u (K.map f))

namespace IsRetractOfMap

section Pseudofunctor

variable {K : Z ⥤ᵖ P} {a b c : Z} {u : K.obj a ⟶ K.obj b}

/-- An image is a retract of itself. -/
theorem map (f : a ⟶ b) : IsRetractOfMap K (K.map f) := ⟨f, ⟨.refl _⟩⟩

/-- A retract of a retract of an image is one of that image. -/
theorem of_retract {v : K.obj a ⟶ K.obj b} (h : IsRetractOfMap K v) (r : Retract u v) :
    IsRetractOfMap K u :=
  ⟨h.choose, ⟨r.trans h.choose_spec.some⟩⟩

/-- Composites of retracts of images. -/
theorem comp {v : K.obj b ⟶ K.obj c} (hu : IsRetractOfMap K u) (hv : IsRetractOfMap K v) :
    IsRetractOfMap K (u ≫ v) := by
  obtain ⟨f, ⟨r⟩⟩ := hu
  obtain ⟨g, ⟨s⟩⟩ := hv
  exact ⟨f ≫ g, ⟨((r.map (postcomp _ v)).trans (s.map (precomp _ (K.map f)))).trans
    (.ofIso (K.mapComp f g).symm)⟩⟩

/-- Right adjoints of retracts of images. -/
theorem of_adjunction {g : K.obj b ⟶ K.obj a} (hg : IsRetractOfMap K g) (adj : g ⊣ u)
    (h : ∀ f : b ⟶ a, ∃ f' : a ⟶ b, Nonempty (f ⊣ f')) : IsRetractOfMap K u := by
  obtain ⟨f, ⟨r⟩⟩ := hg
  obtain ⟨f', ⟨adj'⟩⟩ := h f
  exact ⟨f', ⟨⟨conjugateEquiv adj (K.mapAdjunction adj') r.r,
    conjugateEquiv (K.mapAdjunction adj') adj r.i, conjugateEquiv_comm _ _ r.retract⟩⟩⟩

/-- Finite sums of retracts of images. -/
theorem of_isBilimit [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : P, Preadditive (a ⟶ b)]
    [(K.mapFunctor a b).Additive] [HasFiniteBiproducts (a ⟶ b)]
    [HasFiniteBiproducts (K.obj a ⟶ K.obj b)] {ι : Type} [Finite ι] {v : ι → (K.obj a ⟶ K.obj b)}
    (hv : ∀ i, IsRetractOfMap K (v i)) {s : Bicone v} (hs : s.IsBilimit) :
    IsRetractOfMap K s.pt := by
  choose f hf using hv
  exact ⟨⨁ f, ⟨(Retract.ofIso (biproduct.uniqueUpToIso v hs)).trans <| Retract.trans
    ⟨biproduct.map fun i => (hf i).some.i, biproduct.map fun i => (hf i).some.r, by ext; simp⟩
      (.ofIso ((K.mapFunctor a b).mapBiproduct f).symm)⟩⟩

end Pseudofunctor

open Ho

variable {MZ : MonoidalBicategory Z} {MP : MonoidalBicategory P} {K : MonoidalHomomorphism MZ MP}
  {a b : Z} {u : K.obj a ⟶ K.obj b}

/-- Tensor products with an object on the right. -/
theorem tensorRight (hu : IsRetractOfMap K.toPseudofunctor u) (c : Z) :
    IsRetractOfMap K.toPseudofunctor
      (K.χ.inv.app (a, c) ≫ MP.tensorHom u (𝟙 (K.obj c)) ≫ K.χ.hom.app (b, c)) := by
  obtain ⟨f, ⟨r⟩⟩ := hu
  let := monoidalCategory MZ
  let := monoidalCategory MP
  let := (coreMonoidal K).toMonoidal
  obtain ⟨e⟩ := nonempty_iso_of_homMk_eq (Functor.Monoidal.map_whiskerRight
    (functor K.toPseudofunctor) (homMk f) ⟨c⟩).symm
  exact (map (MZ.tensorHom f (𝟙 c))).of_retract <| (((r.map (Prod.sectL _ (𝟙 (K.obj c)) ⋙
    MP.tensor.mapFunctor (K.obj a, K.obj c) (K.obj b, K.obj c))).map
      (postcomp _ (K.χ.hom.app (b, c)))).map (precomp _ (K.χ.inv.app (a, c)))).trans (.ofIso e)

/-- Tensor products with an object on the left. -/
theorem tensorLeft (hu : IsRetractOfMap K.toPseudofunctor u) (c : Z) :
    IsRetractOfMap K.toPseudofunctor
      (K.χ.inv.app (c, a) ≫ MP.tensorHom (𝟙 (K.obj c)) u ≫ K.χ.hom.app (c, b)) := by
  obtain ⟨f, ⟨r⟩⟩ := hu
  let := monoidalCategory MZ
  let := monoidalCategory MP
  let := (coreMonoidal K).toMonoidal
  obtain ⟨e⟩ := nonempty_iso_of_homMk_eq (Functor.Monoidal.map_whiskerLeft
    (functor K.toPseudofunctor) ⟨c⟩ (homMk f)).symm
  exact (map (MZ.tensorHom (𝟙 c) f)).of_retract <| (((r.map (Prod.sectR (𝟙 (K.obj c)) _ ⋙
    MP.tensor.mapFunctor (K.obj c, K.obj a) (K.obj c, K.obj b))).map
      (postcomp _ (K.χ.hom.app (c, b)))).map (precomp _ (K.χ.inv.app (c, a)))).trans (.ofIso e)

end IsRetractOfMap

section Zigzag

variable {MP : MonoidalBicategory P} {X L B : P} (c : MP.tensorUnit.unit ⟶ MP.tensorObj X L)
  (e : MP.tensorObj L X ⟶ MP.tensorUnit.unit) (u : X ⟶ B)

/-- The 1-morphisms from `X` that the zigzag of `c` and `e` makes of `u` and of endomorphisms
of `L`. -/
def zigzagFunctor : (L ⟶ L) ⥤ (X ⟶ B) :=
  (Prod.sectR u (L ⟶ L) ⋙ MP.tensor.mapFunctor (X, L) (B, L)) ⋙ precomp _ c ⋙
    (Prod.sectL _ (𝟙 X) ⋙ MP.tensor.mapFunctor (MP.tensorUnit.unit, X) (MP.tensorObj B L, X)) ⋙
      postcomp _ (MP.assocApp B L X ≫ MP.tensorHom (𝟙 B) e ≫ MP.tensorUnit.rApp B) ⋙
        precomp _ (@id (X ⟶ MP.tensorObj MP.tensorUnit.unit X) (MP.tensorUnit.leftUnitor.inv.app X))

/-- Zigzags are additive in the endomorphism of `L`. -/
theorem zigzagFunctor_additive {k : Type w} [Field k] [∀ a b : P, Preadditive (a ⟶ b)]
    [∀ a b : P, Linear k (a ⟶ b)] (h : MP.IsLinear k) : (zigzagFunctor c e u).Additive := by
  have := h.toLocallyLinear
  have h₁ : (Prod.sectR u (L ⟶ L) ⋙ MP.tensor.mapFunctor (X, L) (B, L)).Additive :=
    ⟨fun {_ _ η θ} => by
      have := h.map₂_add_smul_right (𝟙 u) η θ 1
      rwa [one_smul, one_smul] at this⟩
  have h₂ : (Prod.sectL (MP.tensorUnit.unit ⟶ MP.tensorObj B L) (𝟙 X) ⋙
      MP.tensor.mapFunctor (MP.tensorUnit.unit, X) (MP.tensorObj B L, X)).Additive :=
    ⟨fun {_ _ η θ} => by
      have := h.map₂_add_smul_left η θ (𝟙 (𝟙 X)) 1
      rwa [one_smul, one_smul] at this⟩
  have := fun {a b c : P} (f : a ⟶ b) => precomp_additive k c f
  have := fun {a b c : P} (f : b ⟶ c) => postcomp_additive k a f
  unfold zigzagFunctor
  infer_instance

end Zigzag

open Ho

variable {MZ : MonoidalBicategory Z} {MP : MonoidalBicategory P} {a b : Z}

/-- Zigzags with 1-morphisms that factor through images. -/
theorem isRetractOfMap_zigzagFunctor (hZ : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f)
    (hP : ∀ {a b : P} (f : a ⟶ b), HasAdjoints f) {K : MonoidalHomomorphism MZ MP}
    (hK : ∀ {b : Z} (u : K.obj MZ.tensorUnit.unit ⟶ K.obj b), IsRetractOfMap K.toPseudofunctor u)
    {d : Z} {L : P} (c : MP.tensorUnit.unit ⟶ MP.tensorObj (K.obj a) L)
    (e : MP.tensorObj L (K.obj a) ⟶ MP.tensorUnit.unit) (u : K.obj a ⟶ K.obj b)
    (p : L ⟶ K.obj d) (q : K.obj d ⟶ L) :
    IsRetractOfMap K.toPseudofunctor ((zigzagFunctor c e u).obj (p ≫ q)) := by
  let := monoidalCategory MZ
  let := monoidalCategory MP
  let := (coreMonoidal K).toMonoidal
  let T := K.ι.inv ≫ (c ≫ MP.tensorHom u p) ≫ K.χ.hom.app (b, d)
  let E := K.χ.inv.app (d, a) ≫ (MP.tensorHom q (𝟙 (K.obj a)) ≫ e) ≫ K.ι.hom
  obtain ⟨g, ⟨adj⟩⟩ := (hP E).2
  have hE : IsRetractOfMap K.toPseudofunctor E := (hK g).of_adjunction adj fun f => (hZ f).1
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq ((MonoidalCategory.zigzag_comp (homMk c) (homMk e)
    (homMk u) (homMk p) (homMk q)).trans (Functor.Monoidal.map_zigzag (functor K.toPseudofunctor)
      (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨d⟩) (homMk (c ≫ MP.tensorHom u p))
        (homMk (MP.tensorHom q (𝟙 (K.obj a)) ≫ e))).symm)
  exact ((IsRetractOfMap.map (MZ.tensorUnit.leftUnitor.inv.app a)).comp
    (((hK T).tensorRight a).comp ((IsRetractOfMap.map (MZ.assocApp b d a)).comp
      ((hE.tensorLeft b).comp (.map (MZ.tensorUnit.rApp b)))))).of_retract (.ofIso i)

/-- **Every 1-morphism between images is a retract of an image** if this holds at the image of the
unit and every simple object has a nonzero 1-morphism to an image. -/
theorem exists_retract_map {k : Type w} [Field k] [IsAlgClosed k] [∀ a b : Z, Preadditive (a ⟶ b)]
    [∀ a b : Z, Linear k (a ⟶ b)] [∀ a b : P, Preadditive (a ⟶ b)] [∀ a b : P, Linear k (a ⟶ b)]
    (hZ : ∀ a b : Z, Linear.IsFiniteSemisimple k (a ⟶ b))
    (hadj : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f) (hP : IsFusionTwoCategory k MP)
    (K : MonoidalHomomorphism MZ MP) (hK : K.toPseudofunctor.IsLinear k)
    (hmeet : ∀ X : P, Simple (𝟙 X) → ∃ (a : Z) (x : X ⟶ K.obj a), ¬ IsZero x)
    (hunit : ∀ {b : Z} (u : K.obj MZ.tensorUnit.unit ⟶ K.obj b),
      ∃ f : MZ.tensorUnit.unit ⟶ b, Nonempty (Retract u (K.map f)))
    (u : K.obj a ⟶ K.obj b) : ∃ f : a ⟶ b, Nonempty (Retract u (K.map f)) := by
  have := hP.isLinear.toLocallyLinear
  have hD := hP.isFiniteSemisimpleTwoCategory
  obtain ⟨L, e, c, ⟨i⟩⟩ : ∃ (L : P) (e : MP.tensorObj L (K.obj a) ⟶ MP.tensorUnit.unit)
      (c : MP.tensorUnit.unit ⟶ MP.tensorObj (K.obj a) L),
      Nonempty (MP.rightCuspPath e c ≅ 𝟙 (K.obj a)) := by
    obtain ⟨Q, hQ⟩ := hP.exists_leftDual (K.obj a)
    rw [← hQ]
    exact ⟨Q.left, Q.ev, Q.coev, ⟨Q.cuspRight⟩⟩
  obtain ⟨S⟩ := exists_simpleSummands hD L
  have := zigzagFunctor_additive c e u hP.isLinear
  have := (hZ a b).1
  have := (hD.isFiniteSemisimple (K.obj a) (K.obj b)).1
  have := hK.1
  have h (j : Fin S.n) :
      IsRetractOfMap K.toPseudofunctor ((zigzagFunctor c e u).obj (S.ρ j ≫ S.ι j)) := by
    have := S.simple j
    have := (hD.isFiniteSemisimple (S.obj j) (S.obj j)).1
    obtain ⟨d, x, hx⟩ := hmeet _ (S.simple j)
    obtain ⟨⟨y, ⟨adj⟩⟩, -⟩ := hD.hasAdjoints x
    obtain ⟨s, hs⟩ := exists_retraction_of_simple (unit_ne_zero (k := k) adj hx)
    have r : Retract (𝟙 (S.obj j)) (x ≫ y) := ⟨adj.unit, s, hs⟩
    exact (isRetractOfMap_zigzagFunctor hadj hD.hasAdjoints hunit c e u (S.ρ j ≫ x)
      (y ≫ S.ι j)).of_retract (((Retract.ofIso (whiskerLeftIso _ (λ_ _).symm)).trans
        ((r.map (postcomp _ (S.ι j) ⋙ precomp _ (S.ρ j))).trans
          (.ofIso (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)))).map _)
  let := monoidalCategory MP
  obtain ⟨t⟩ := nonempty_iso_of_homMk_eq (MonoidalCategory.zigzag_id (homMk c) (homMk e) (homMk u)
    (homMk_congr i)).symm
  exact (IsRetractOfMap.of_isBilimit h (isBilimitOfPreserves (zigzagFunctor c e u)
    S.isBilimit)).of_retract (.ofIso (t ≪≫ (zigzagFunctor c e u).mapIso S.ptIso.symm))

end FurtherProofs.EmergentFermions
