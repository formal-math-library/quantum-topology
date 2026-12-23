import Canon.Lemmas.KLR.StackCategory
import Canon.Lemmas.KLR.StendhalPicture.Class
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The category of drawn Stendhal diagrams

The objects are the Stendhal triples, and a morphism is an isotopy class of pictures with the given
triples at the bottom and at the top. Reading the pictures is an isomorphism to the category of
Stendhal diagrams.

## Main definitions

* `KLR.PictureCat lam ν`: the category of drawn Stendhal diagrams.
* `KLR.PictureCat.toStack`: the functor that reads the pictures, which is full and faithful.
-/

universe u

open CategoryTheory

namespace KLR

open StendhalDiagram (Piece IsStack)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalPicture

variable {P P' Q : StendhalPicture lam ν} {s t u : StendhalTriple lam ν}

/-- A picture shows only one diagram. -/
theorem Shows.unique {D D' : StendhalDiagram lam s t} (h : P.Shows D) (h' : P.Shows D') : D = D' :=
  (h.isotopic_iff h').1 (Isotopic.refl P)

/-- Isotopic pictures show the same diagram. -/
theorem Shows.of_isotopic {D : StendhalDiagram lam s t} (h : P.Shows D) (hP : P.Isotopic P') :
    P'.Shows D := by
  obtain ⟨D', h'⟩ := P'.exists_shows ((hP.triple_eq (Or.inl rfl)).trans h.1)
    ((hP.triple_eq (Or.inr rfl)).trans h.2.1)
  rwa [(h.isotopic_iff h').1 hP]

/-- The diagram shown by a stack of pictures is the stack of their diagrams. -/
theorem Shows.stack {D : StendhalDiagram lam t u} {E : StendhalDiagram lam s t} (hP : P.Shows D)
    (hQ : Q.Shows E) : (P.stack Q (hQ.2.1.trans hP.1.symm)).Shows (D.comp E) := by
  obtain ⟨rfl, rfl, L, w, hw, hL, hr, rfl⟩ := hP
  obtain ⟨rfl, h, L', w', hw', hL', hr', rfl⟩ := hQ
  refine ⟨triple_zero_stack h, triple_one_stack h, _, w ++ w', _, weaklyReads_stack h hL hL', ?_,
    rfl⟩
  have e : Q.row 1 = (P.row 0).rename (Q.row 1).order :=
    StrandRow.ext (by rw [StrandRow.rename, order_row_zero]; rfl) (congrArg StendhalTriple.kappa h)
  rw [row_zero_stack h, row_one_stack h, List.map_append, List.map_map, List.map_map]
  have h1 := hr.rename (label_eq_of_triple_eq h)
  rw [← e, List.map_map] at h1
  exact hr'.append h1

/-- The picture without crossings and dots shows the diagram without pieces. -/
theorem shows_straight (s : StendhalTriple lam ν) :
    (straight s).Shows (StendhalDiagram.mk [] rfl : StendhalDiagram lam s s) := by
  refine ⟨triple_straight s 0, triple_straight s 1, [], [], rfl, (reads_straight s).weaklyReads, ?_,
    rfl⟩
  rw [row_straight, row_straight]
  exact StrandRow.Run.nil _

variable (s t) in
/-- The pictures with the triple `s` at the bottom and the triple `t` at the top. -/
abbrev Between : Type u :=
  {P : StendhalPicture lam ν // P.triple 0 = s ∧ P.triple 1 = t}

variable (s t) in
/-- The pictures with the triple `s` at the bottom and the triple `t` at the top, up to isotopy. -/
def Class : Type u :=
  Quot fun P P' : Between s t => P.1.Isotopic P'.1

/-- The diagram shown by the pictures of an isotopy class. -/
noncomputable def Class.diagram : Class s t → StendhalDiagram lam s t :=
  Quot.lift (fun P => (P.1.exists_shows P.2.1 P.2.2).choose) fun P P' h =>
    ((P.1.exists_shows P.2.1 P.2.2).choose_spec.isotopic_iff
      (P'.1.exists_shows P'.2.1 P'.2.2).choose_spec).1 h

theorem Shows.diagram_eq {D : StendhalDiagram lam s t} (h : P.Shows D) :
    Class.diagram (Quot.mk _ ⟨P, h.1, h.2.1⟩) = D :=
  (P.exists_shows h.1 h.2.1).choose_spec.unique h

theorem Class.diagram_bijective :
    Function.Bijective (Class.diagram : Class s t → StendhalDiagram lam s t) := by
  constructor
  · rintro ⟨P⟩ ⟨P'⟩ h
    exact Quot.sound (((P.1.exists_shows P.2.1 P.2.2).choose_spec.isotopic_iff
      (P'.1.exists_shows P'.2.1 P'.2.2).choose_spec).2 h)
  · intro D
    obtain ⟨P, h⟩ := exists_picture D
    exact ⟨_, h.diagram_eq⟩

/-- Stacks of isotopic pictures are isotopic. -/
theorem Isotopic.stack {Q' : StendhalPicture lam ν} (hP : P.Isotopic P') (hQ : Q.Isotopic Q')
    (h : Q.triple 1 = P.triple 0) (h' : Q'.triple 1 = P'.triple 0) :
    (P.stack Q h).Isotopic (P'.stack Q' h') := by
  obtain ⟨D, hD⟩ := P.exists_shows rfl rfl
  obtain ⟨E, hE⟩ := Q.exists_shows rfl h
  exact ((hD.stack hE).isotopic_iff ((hD.of_isotopic hP).stack (hE.of_isotopic hQ))).2 rfl

/-- The picture `P` on top of the picture `Q`. -/
noncomputable def Between.stack (P : Between t u) (Q : Between s t) : Between s u :=
  have h : Q.1.triple 1 = P.1.triple 0 := Q.2.2.trans P.2.1.symm
  ⟨P.1.stack Q.1 h, (triple_zero_stack h).trans Q.2.1, (triple_one_stack h).trans P.2.2⟩

/-- The isotopy class of the pictures of `D` on top of the pictures of `E`. -/
noncomputable def Class.stack (D : Class t u) (E : Class s t) : Class s u :=
  Quot.map₂ Between.stack
    (fun P Q Q' h => (Isotopic.refl P.1).stack h (Q.2.2.trans P.2.1.symm) (Q'.2.2.trans P.2.1.symm))
    (fun P P' Q h => h.stack (Isotopic.refl Q.1) (Q.2.2.trans P.2.1.symm) (Q.2.2.trans P'.2.1.symm))
    D E

theorem Class.diagram_stack (D : Class t u) (E : Class s t) :
    (D.stack E).diagram = D.diagram.comp E.diagram := by
  rcases D with ⟨P⟩
  rcases E with ⟨Q⟩
  exact ((P.1.exists_shows P.2.1 P.2.2).choose_spec.stack
    (Q.1.exists_shows Q.2.1 Q.2.2).choose_spec).diagram_eq

end StendhalPicture

open StendhalPicture

variable (lam ν) in
/-- The **category of drawn Stendhal diagrams**: an object is a Stendhal triple, and a morphism is
an isotopy class of pictures, read from the bottom to the top. -/
@[ext]
structure PictureCat where
  /-- The Stendhal triple. -/
  triple : StendhalTriple lam ν

namespace PictureCat

noncomputable instance : CategoryStruct (PictureCat lam ν) where
  Hom s t := Class s.triple t.triple
  id s := Quot.mk _ ⟨straight s.triple, triple_straight _ 0, triple_straight _ 1⟩
  comp E D := D.stack E

/-- The diagram of a composite. -/
theorem diagram_comp {s t u : PictureCat lam ν} (E : s ⟶ t) (D : t ⟶ u) :
    Class.diagram (E ≫ D) = (Class.diagram D).comp (Class.diagram E) :=
  Class.diagram_stack D E

/-- The diagram of an identity. -/
theorem diagram_id (s : PictureCat lam ν) :
    Class.diagram (𝟙 s) = StendhalDiagram.mk [] rfl :=
  (shows_straight s.triple).diagram_eq

noncomputable instance : Category (PictureCat lam ν) where
  id_comp {s t} D := Class.diagram_bijective.1 (by
    rw [diagram_comp, diagram_id]
    exact Category.id_comp (X := (⟨s.triple⟩ : StackCat lam ν)) (Y := ⟨t.triple⟩) (Class.diagram D))
  comp_id {s t} D := Class.diagram_bijective.1 (by
    rw [diagram_comp, diagram_id]
    exact Category.comp_id (X := (⟨s.triple⟩ : StackCat lam ν)) (Y := ⟨t.triple⟩) (Class.diagram D))
  assoc {r s t u} D E F := Class.diagram_bijective.1 (by
    simp only [diagram_comp]
    exact Category.assoc (W := (⟨r.triple⟩ : StackCat lam ν)) (X := ⟨s.triple⟩) (Y := ⟨t.triple⟩)
      (Z := ⟨u.triple⟩) (Class.diagram D) (Class.diagram E) (Class.diagram F))

/-- The functor that reads the pictures. -/
noncomputable def toStack : PictureCat lam ν ⥤ StackCat lam ν where
  obj s := ⟨s.triple⟩
  map D := Class.diagram D
  map_id s := diagram_id s
  map_comp D E := diagram_comp D E

instance : (toStack (lam := lam) (ν := ν)).Full where
  map_surjective D := Class.diagram_bijective.2 D

instance : (toStack (lam := lam) (ν := ν)).Faithful where
  map_injective h := Class.diagram_bijective.1 h

theorem toStack_obj_bijective : Function.Bijective (toStack (lam := lam) (ν := ν)).obj :=
  ⟨fun _ _ h => PictureCat.ext (congrArg StackCat.triple h), fun s => ⟨⟨s.triple⟩, rfl⟩⟩

instance : Finite (PictureCat lam ν) :=
  Finite.of_injective _ toStack_obj_bijective.1

end PictureCat

end KLR
