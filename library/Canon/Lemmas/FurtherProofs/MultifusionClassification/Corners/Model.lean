/-
The multifusion 2-category of a Morita context.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Reflection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfCorners
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Decomposed
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Entries
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialFrame
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialPremultifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SplitMultifusion

/-!
# The multifusion 2-category of a context

The monomial matrices over a Morita context are completed to a multifusion 2-category with centre
`sVect`, whose unit is the sum of the units of the context.

## Main definitions

* `FurtherProofs.MultifusionClassification.IsCompletion`: functors that complete linear Gray
  monoids to multifusion 2-categories.
* `FurtherProofs.MultifusionClassification.SplitMultifusion.ofContext`: the multifusion 2-category
  of a context.

## Main results

* `FurtherProofs.MultifusionClassification.SplitMultifusion.zigzag_ofContext_context`: its corners
  are the context, up to a zigzag of weak equivalences.
-/

universe v₁ u₁ u

open CategoryTheory HigherFusion TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

open LinearGrayCat.Functor (IsWeakEquivalence)

/-! ### Completions -/

section

variable {k : Type u} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]
  {K : CentralCat.{u, u} k (Fin 1) E ⥤ CentralCat.{u, u} k (Fin 1) E}

/-- A functor under the identity completes premultifusion linear Gray monoids. -/
def IsCompletion (η : 𝟭 _ ⟶ K) : Prop :=
  ∀ X, IsPremultifusion X.toGrayCat →
    IsWeakEquivalence (η.app X).functor ∧ (K.obj X).toGrayCat.IsMultifusion

/-- Completions preserve weak equivalences. -/
theorem IsCompletion.isWeakEquivalence_map {η : 𝟭 _ ⟶ K} (hη : IsCompletion η)
    {X Y : CentralCat.{u, u} k (Fin 1) E} {Φ : X ⟶ Y} (hX : IsPremultifusion X.toGrayCat)
    (hY : IsPremultifusion Y.toGrayCat) (hΦ : IsWeakEquivalence Φ.functor) :
    IsWeakEquivalence (K.map Φ).functor := by
  refine isWeakEquivalence_of_comp (fun i j x y => ?_) (hη X hX).1 ?_
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have h := ((hη X hX).2.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
    exact ⟨h.toHasFiniteBiproducts, h.toIsIdempotentComplete⟩
  · have h : (η.app X).functor ≫ (K.map Φ).functor = Φ.functor ≫ (η.app Y).functor :=
      congrArg (fun Ψ : X ⟶ K.obj Y => Ψ.functor) (η.naturality Φ).symm
    exact h ▸ hΦ.comp (hη Y hY).1

end

/-! ### Contexts -/

section

variable {k : Type u} [Field k] {n : ℕ}

/-- Functors to the contexts. -/
def BimoduleContext.lift {A : Type u₁} [Category.{v₁} A]
    (F : A ⥤ CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1)
    (h : ∀ a, InvertibleContext k (F.obj a))
    (h' : ∀ {a b} (f : a ⟶ b), IsWeakEquivalence (F.map f).functor) :
    A ⥤ BimoduleContext k n where
  obj a := ⟨F.obj a, h a⟩
  map f := ⟨F.map f, h' f⟩
  map_id a := Subtype.ext (F.map_id a)
  map_comp f g := Subtype.ext (F.map_comp f g)

/-- The contexts as linear Gray categories with central functors. -/
def BimoduleContext.forget :
    BimoduleContext k n ⥤ CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 where
  obj X := X.toCentralCat
  map Φ := Φ.1

end

/-! ### Completed monomial matrices -/

section

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (Function.End (Fin (n + 1)))}
  (hS : IsRegular S) {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1} {o : Fin (n + 1)}
  (hX : Cells.IsConnectedAt X.toGrayCat o)

include hS hX

/-- The monomial matrices over a connected linear Gray category are premultifusion. -/
theorem isPremultifusion_monomial :
    IsPremultifusion ((monomial S).obj X).toCentralCat.toGrayCat :=
  isPremultifusion_monomialMatrices hS hX.isFiniteSemisimple hX.hasAdjoints hX.hasDuals
    fun i j => (hX.exists_generates i j).imp fun x hx y => by
      obtain ⟨m, _, h⟩ := hx y
      exact ⟨m, fun _ => 0, h⟩

variable [CharZero k]
  {K : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  {η : 𝟭 _ ⟶ K} (hη : IsCompletion η)

include hη

/-- The units of the objects split the unit of the completed monomial matrices. -/
theorem isDecomposed_extend : ((Framed.extend K η).obj ((monomial S).obj X)).IsDecomposed :=
  (Framed.isDecomposed_iff ((Framed.toExtend K η).app _)
    (hη _ (isPremultifusion_monomial hS hX)).1).1 (isDecomposed_monomial hX.isFusion)

omit hX in
/-- A connected linear Gray category is weakly equivalent to the corners of its completed monomial
matrices, by a natural zigzag. -/
theorem exists_corners_extend :
    ∃ (Z : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 ⥤ CentralCat k _ _) (p : Z ⟶ 𝟭 _)
      (q : Z ⟶ monomial S ⋙ Framed.extend K η ⋙ Framed.corners), ∀ X o,
        Cells.IsConnectedAt X.toGrayCat o → IsWeakEquivalence (p.app X).functor ∧
          IsWeakEquivalence (q.app X).functor ∧ (Z.obj X).toGrayCat.HasDuals := by
  obtain ⟨Z, p, q, h⟩ := exists_entries.{u, u} (k := k) (E := (SuperVec k).1) hS
  refine ⟨Z, p, q ≫ Functor.whiskerRight (Functor.whiskerLeft (monomial S) (Framed.toExtend K η))
    Framed.corners, fun X o hX => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h X hX.isFiniteSemisimple fun i j => ⟨(hX.exists_not_isZero i j).choose⟩
  have hd := isDecomposed_extend hS hX hη
  exact ⟨h₁, h₂.comp (Framed.isWeakEquivalence_corners_map _
    (hη _ (isPremultifusion_monomial hS hX)).1 hd.idempotent (fun _ _ => hd.orthogonal)
      (exists_obj_part_monomial hS)), h₃ hX.hasDuals⟩

/-- The completed monomial matrices are multifusion with centre `sVect`. -/
theorem isSplit_extend (h : X.central.lift.IsEquivalence) :
    ((Framed.extend K η).obj ((monomial S).obj X)).IsSplit := by
  have hd := isDecomposed_extend hS hX hη
  have hK := (hη _ (isPremultifusion_monomial hS hX)).2
  obtain ⟨Z, p, q, hZ⟩ := exists_corners_extend hS hη
  obtain ⟨hp, hq, -⟩ := hZ X o hX
  exact ⟨hd, hK, Framed.isEquivalence_lift_of_corners hK hd.idempotent (fun _ _ => hd.orthogonal)
    hd.sum_eq (isEquivalence_lift_of_isWeakEquivalence (q.app X) hq
      (isEquivalence_lift_of_target (p.app X) hp h))⟩

end

namespace SplitMultifusion

variable {k : Type u} [Field k] {n : ℕ}

/-- Functors to the multifusion 2-categories with projections. -/
def lift {A : Type u₁} [Category.{v₁} A] (F : A ⥤ Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1)
    (h : ∀ a, (F.obj a).IsSplit)
    (h' : ∀ {a b} (f : a ⟶ b), IsWeakEquivalence (F.map f).1.functor) :
    A ⥤ SplitMultifusion k n where
  obj a := ⟨F.obj a, h a⟩
  map f := ⟨F.map f, h' f⟩
  map_id a := Subtype.ext (F.map_id a)
  map_comp f g := Subtype.ext (F.map_comp f g)

variable [CharZero k] {S : Submonoid (Function.End (Fin (n + 1)))} (hS : IsRegular S)
  {K : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  {η : 𝟭 _ ⟶ K} (hη : IsCompletion η)

include hS hη

/-- The multifusion 2-category of a context. -/
def ofContext : BimoduleContext k n ⥤ SplitMultifusion k n :=
  lift (BimoduleContext.forget ⋙ monomial S ⋙ Framed.extend K η)
    (fun D => isSplit_extend hS (D.isInvertible.isConnectedAt 0) hη
      ((D.isInvertible.isConnectedAt 0).isDeterminedAt.isEquivalence_lift
        (D.isInvertible.mugerCenter_eq 0)))
    fun {D D'} Φ => hη.isWeakEquivalence_map
      (isPremultifusion_monomial hS (D.isInvertible.isConnectedAt 0))
      (isPremultifusion_monomial hS (D'.isInvertible.isConnectedAt 0))
      (monomial_map_functor S Φ.1 ▸ GrayCategories.isWeakEquivalence_monomialMap Φ.2
        (fun i j => ⟨(D.isInvertible.exists_not_isZero i j).choose⟩) fun i j x y =>
          have := (D'.isInvertible.isFiniteSemisimple i j x y).1.toHasFiniteBiproducts
          inferInstance)

variable [IsAlgClosed k]

/-- **The corners of the multifusion 2-category of a context** are the context, up to a zigzag of
weak equivalences. -/
theorem zigzag_ofContext_context : Zigzag (ofContext hS hη ⋙ context) (𝟭 _) := by
  obtain ⟨Z, p, q, h⟩ := exists_corners_extend hS hη
  have h' (D : BimoduleContext k n) := h D.toCentralCat 0 (D.isInvertible.isConnectedAt 0)
  let Z' : BimoduleContext k n ⥤ BimoduleContext k n :=
    BimoduleContext.lift (BimoduleContext.forget ⋙ Z)
      (fun D => InvertibleContext.of_isWeakEquivalence D.isInvertible (p.app _) (h' D).1
        (h' D).2.2) fun {D D'} Φ => isWeakEquivalence_of_comp_right (h' D').1 (by
          have h₁ : (Z.map Φ.1).functor ≫ (p.app D'.toCentralCat).functor =
              (p.app D.toCentralCat).functor ≫ Φ.1.functor :=
            congrArg (fun Ψ : Z.obj D.toCentralCat ⟶ D'.toCentralCat => Ψ.functor)
              (p.naturality Φ.1)
          exact h₁ ▸ (h' D).1.comp Φ.2)
  refine (Zigzag.of_inv (j₂ := Z') ?_).trans (Zigzag.of_hom ?_)
  · exact
      { app := fun D => ⟨q.app D.toCentralCat, (h' D).2.1⟩
        naturality := fun _ _ Φ => Subtype.ext (q.naturality Φ.1) }
  · exact
      { app := fun D => ⟨p.app D.toCentralCat, (h' D).1⟩
        naturality := fun _ _ Φ => Subtype.ext (p.naturality Φ.1) }

end SplitMultifusion

end FurtherProofs.MultifusionClassification
