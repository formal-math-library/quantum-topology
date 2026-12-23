/-
Factors and mates of squares over squares along a transformation.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.Bicategory.OverTriangle

/-!
# Squares over squares

Let `η` be a transformation from `K` to the composite of `H` and `F`. Squares at the values of `K`
can lie over squares at the values of `H` along `F`. We show that mates of such squares lie over one
another, and that factors of composites cancel.

* `FurtherProofs.EmergentFermions.overCell_square_of_legsComm`: the first of two squares with
  commuting legs.
* `FurtherProofs.EmergentFermions.overCell_fst_of_sqVPaste`,
  `FurtherProofs.EmergentFermions.overCell_snd_of_sqVPaste`: the factors of a pasting.
* `FurtherProofs.EmergentFermions.overCell_sqVPaste_of_compOver`: composites as pastings.
* `FurtherProofs.EmergentFermions.overCell_mateOver`: mates.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : M ⥤ᵖ D}
  {p q p' q' : D} {P Q P' Q' : M} {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {e' : p' ⟶ F.obj P'}
  {f' : q' ⟶ F.obj Q'} {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X} {x' : p' ⟶ q'}
  {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'} {u u₂ : p ⟶ p'} {U U₂ : P ⟶ P'}
  {nu : u ≫ e' ≅ e ≫ F.map U} {nu₂ : u₂ ≫ e' ≅ e ≫ F.map U₂} {v v₂ : q ⟶ q'} {V V₂ : Q ⟶ Q'}
  {nv : v ≫ f' ≅ f ≫ F.map V} {nv₂ : v₂ ≫ f' ≅ f ≫ F.map V₂} {n : u ≫ x' ≅ x ≫ v}
  {N : U ≫ X' ≅ X ≫ V}

/-- If one of two squares lies over another and so do the 2-morphisms between the legs, then so does
the other square. -/
theorem overCell_square_of_legsComm {m : u₂ ≫ x' ≅ x ≫ v₂} {N₂ : U₂ ≫ X' ≅ X ≫ V₂} {s : u ⟶ u₂}
    {S : U ⟶ U₂} {t : v ≅ v₂} {T : V ≅ V₂}
    (h : F.OverCell (F.compOver nu₂ nx') (F.compOver nx nv₂) m.hom N₂.hom)
    (hs : F.OverCell nu nu₂ s S) (ht : F.OverCell nv nv₂ t.hom T.hom) (hl : LegsComm n m s t.hom)
    (hL : LegsComm N N₂ S T.hom) :
    F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom :=
  LegsComm.of_eq (((hs.whiskerRight nx').comp h).comp (ht.inv.whiskerLeft nx))
    ((congrArg (· ≫ x ◁ t.inv) hl).trans (by simp))
    (congrArg F.map₂ ((congrArg (· ≫ X ◁ T.inv) hL).trans (by simp)))

variable {s a : D} {S A₀ : M} {k : s ⟶ F.obj S} {i : a ⟶ F.obj A₀} {z : s ⟶ a} {Z : S ⟶ A₀}
  {nz : z ≫ i ≅ k ≫ F.map Z} {c : p' ⟶ s} {C : P' ⟶ S} {nc : c ≫ k ≅ e' ≫ F.map C}
  {d : q' ⟶ a} {E : Q' ⟶ A₀} {nd : d ≫ i ≅ f' ≫ F.map E} {m : c ≫ z ≅ x' ≫ d}
  {N' : C ≫ Z ≅ X' ≫ E}

/-- The second factor of a pasting of squares one above the other. -/
theorem overCell_snd_of_sqVPaste (hu : Bicategory.IsEquivalence u)
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom)
    (h' : F.OverCell (F.compOver (F.compOver nu nc) nz) (F.compOver nx (F.compOver nv nd))
      (Bicategory.sqVPaste n m).hom (Bicategory.sqVPaste N N').hom) :
    F.OverCell (F.compOver nc nz) (F.compOver nx' nd) m.hom N'.hom :=
  Pseudofunctor.OverCell.of_whiskerLeft (nx := nu) hu <| LegsComm.of_eq
    ((Pseudofunctor.OverCell.associator_inv nu nc nz).comp <| h'.comp <|
      (Pseudofunctor.OverCell.associator_inv nx nv nd).comp <| (h.inv.whiskerRight nd).comp
        (Pseudofunctor.OverCell.associator_hom nu nx' nd))
    (by simp [Bicategory.sqVPaste]) (congrArg F.map₂ (by simp [Bicategory.sqVPaste]))

/-- The first factor of a pasting of squares one above the other. -/
theorem overCell_fst_of_sqVPaste (hE : Bicategory.IsEquivalence E)
    (h : F.OverCell (F.compOver nc nz) (F.compOver nx' nd) m.hom N'.hom)
    (h' : F.OverCell (F.compOver (F.compOver nu nc) nz) (F.compOver nx (F.compOver nv nd))
      (Bicategory.sqVPaste n m).hom (Bicategory.sqVPaste N N').hom) :
    F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom :=
  Pseudofunctor.OverCell.of_whiskerRight (nx' := nd) hE <| LegsComm.of_eq
    ((Pseudofunctor.OverCell.associator_hom nu nx' nd).comp <| (h.inv.whiskerLeft nu).comp <|
      (Pseudofunctor.OverCell.associator_inv nu nc nz).comp <| h'.comp
        (Pseudofunctor.OverCell.associator_inv nx nv nd))
    (by simp [Bicategory.sqVPaste]) (congrArg F.map₂ (by simp [Bicategory.sqVPaste]))

section Transformation

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {K : A ⥤ᵖ D} {H : A ⥤ᵖ M} {η : K ⟶ H.comp F}
  {a b c : A} {f : a ⟶ b} {g : b ⟶ c} {p q r : D} {P Q R : M} {i : p ⟶ F.obj P} {j : q ⟶ F.obj Q}
  {k : r ⟶ F.obj R} {x : p ⟶ K.obj a} {X : P ⟶ H.obj a} {nx : x ≫ η.app a ≅ i ≫ F.map X}
  {y : q ⟶ K.obj b} {Y : Q ⟶ H.obj b} {ny : y ≫ η.app b ≅ j ≫ F.map Y} {z : r ⟶ K.obj c}
  {Z : R ⟶ H.obj c} {nz : z ≫ η.app c ≅ k ≫ F.map Z} {u : p ⟶ q} {U : P ⟶ Q}
  {nu : u ≫ j ≅ i ≫ F.map U} {v : q ⟶ r} {V : Q ⟶ R} {nv : v ≫ k ≅ j ≫ F.map V}
  {n : u ≫ y ≅ x ≫ K.map f} {N : U ≫ Y ≅ X ≫ H.map f} {m : v ≫ z ≅ y ≫ K.map g}
  {N' : V ≫ Z ≅ Y ≫ H.map g}

/-- If a composite square lies over one, so does the pasting. -/
theorem overCell_sqVPaste_of_compOver
    (h : F.OverCell (F.compOver (F.compOver nu nv) nz) (F.compOver nx (η.naturality (f ≫ g)))
      (K.compOver n m).hom (H.compOver N N').hom) :
    F.OverCell (F.compOver (F.compOver nu nv) nz)
      (F.compOver nx (F.compOver (η.naturality f) (η.naturality g)))
      (Bicategory.sqVPaste n m).hom (Bicategory.sqVPaste N N').hom := by
  have h₂ := Pseudofunctor.OverCell.whiskerLeft nx (Pseudofunctor.overCell_naturality_comp η f g)
  refine LegsComm.of_eq (Pseudofunctor.OverCell.comp h h₂) ?_ (congrArg F.map₂ ?_)
  · simp [Pseudofunctor.compOver]
  · simp [Pseudofunctor.compOver]

/-- The mate of a square lies over the mate of a square. -/
theorem overCell_mateOver {g : b ⟶ a} {σ : 𝟙 a ≅ f ≫ g} {v : q ⟶ p} {V : Q ⟶ P}
    {nv : v ≫ i ≅ j ≫ F.map V} {ε : v ≫ u ≅ 𝟙 q} {E : V ≫ U ≅ 𝟙 Q}
    (hε : F.OverCell (F.compOver nv nu) (F.idOver j) ε.hom E.hom)
    (h : F.OverCell (F.compOver nu ny) (F.compOver nx (η.naturality f)) n.hom N.hom) :
    F.OverCell (F.compOver nv nx) (F.compOver ny (η.naturality g)) (K.mateOver σ ε n).hom
      (H.mateOver σ E N).hom := by
  have h₁ := Pseudofunctor.OverCell.inv (t := K.mapId a) (s := H.mapId a)
    (Pseudofunctor.overCell_naturality_id η a)
  have h₂ := h₁.comp (Pseudofunctor.overCell_naturality_map₂ η σ.hom)
  have h₃ := h₂.comp (Pseudofunctor.overCell_naturality_comp η f g)
  refine Pseudofunctor.OverCell.mateSquare ?_ hε h
  refine LegsComm.of_eq h₃ ?_ (congrArg F.map₂ ?_)
  · simp [Pseudofunctor.mapUnitIso]
  · simp [Pseudofunctor.mapUnitIso]

end Transformation

end FurtherProofs.EmergentFermions
