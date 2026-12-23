import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoherentThreeSimplex
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# Classes of edges of a coherent nerve

When the coherent nerve of a simplicial category is a quasicategory, two morphisms give one
morphism of its homotopy category exactly when an edge of their mapping object joins them.  So a
simplicial functor whose map of coherent nerves is full and faithful on homotopy categories is
bijective on the components of the mapping objects.

## Main results

* `CoherentNerve.homMk_nerveEdge_eq_iff`: classes of edges.
* `CoherentNerve.exists_edge_of_full`, `CoherentNerve.exists_edge_of_faithful`: components of
  mapping objects.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite SSet

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of an object. -/
abbrev objVertex (X : C) : (SimplicialNerve C) _⦋0⦌ :=
  (ofNerve C).app _ (nerveEquiv.symm X)

/-- The edge of a morphism. -/
def nerveEdge {X Y : C} (f : X ⟶ Y) :
    SSet.Edge (X := SimplicialNerve C) (objVertex X) (objVertex Y) :=
  SSet.Edge.mk ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((SSet.δ_naturality_apply (ofNerve C) (1 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (ofNerve C) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The arrow of the edge of a morphism is the morphism. -/
theorem nerveEdge_injective {X Y : C} {f g : X ⟶ Y}
    (h : (nerveEdge f).edge = (nerveEdge g).edge) : f = g :=
  (Functor.congr_hom (ofNerve_app_injective C _ h)
    (homOfLE (Fin.zero_le 1 : (0 : Fin 2) ≤ 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The edge of an identity is degenerate. -/
theorem nerveEdge_id (X : C) :
    (nerveEdge (𝟙 X)).edge = (SSet.Edge.id (objVertex X)).edge :=
  ((SSet.σ_naturality_apply (ofNerve C) (0 : Fin 1) (nerveEquiv.symm X)).symm.trans
    (congrArg _ (nerve.σ_zero_nerveEquiv_symm X))).symm

/-- Every edge between the vertices of objects is the edge of a morphism. -/
theorem exists_nerveEdge_eq {X Y : C}
    (e : SSet.Edge (X := SimplicialNerve C) (objVertex X) (objVertex Y)) :
    ∃ f : X ⟶ Y, (nerveEdge f).edge = e.edge := by
  obtain ⟨s, hs, hs'⟩ := e
  have h := eq_ofOrderFunctor_mk₁ s
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C := s
  have hX : S.obj ⟨⟨0⟩⟩ = X := congrArg (fun T : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C => T.obj ⟨⟨0⟩⟩) hs
  have hY : S.obj ⟨⟨1⟩⟩ = Y := congrArg (fun T : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C => T.obj ⟨⟨0⟩⟩) hs'
  subst hX hY
  exact ⟨_, h.symm⟩

/-- Equality of classes does not depend on the names of the ends of the edges. -/
theorem homMk_congr_of_edge_eq {N : SSet.{u}} {x y x' y' : N _⦋0⦌} {a b : SSet.Edge x y}
    {a' b' : SSet.Edge x' y'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hx : x = x')
    (hy : y = y')
    (h : Truncated.HomotopyCategory.homMk a.toTruncated =
      Truncated.HomotopyCategory.homMk b.toTruncated) :
    Truncated.HomotopyCategory.homMk a'.toTruncated =
      Truncated.HomotopyCategory.homMk b'.toTruncated := by
  subst hx hy
  obtain rfl : a = a' := SSet.Edge.ext ha
  obtain rfl : b = b' := SSet.Edge.ext hb
  exact h

variable [Quasicategory (SimplicialNerve C)]

/-- **Two morphisms give one class exactly when an edge of the mapping object joins them.** -/
theorem homMk_nerveEdge_eq_iff {X Y : C} (f g : X ⟶ Y) :
    Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated =
        Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated ↔
      ∃ e : (sHom X Y) _⦋1⦌,
        (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  have hiff := InfinityCat.TwoCells.nonempty_compStruct_iff (E := SimplicialNerve C)
    (nerveEdge g) (SSet.Edge.id _) (nerveEdge f)
  have hid : Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated ≫
      Truncated.HomotopyCategory.homMk (SSet.Edge.id (objVertex Y)).toTruncated =
        Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated :=
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  rw [hid] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨s⟩
    obtain ⟨e, he, he', -⟩ := exists_triangle_of_faces s.simplex g (𝟙 Y) f s.d₂
      (s.d₀.trans (nerveEdge_id Y).symm) s.d₁
    exact ⟨e, he', he.trans (by rw [Category.comp_id])⟩
  · rintro ⟨e, he₁, he₀⟩
    have he : (sHom X Y).δ 0 e = homEquiv' X Y (g ≫ 𝟙 Y) := by rw [Category.comp_id, he₀]
    refine ⟨SSet.Edge.CompStruct.mk (triangle g (𝟙 Y) e he) (δ_two_triangle g (𝟙 Y) e he)
      ((δ_zero_triangle g (𝟙 Y) e he).trans (nerveEdge_id Y)) ((δ_one_triangle g (𝟙 Y) e he).trans ?_)⟩
    rw [he₁, Equiv.symm_apply_apply]
    rfl

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] [Quasicategory (SimplicialNerve D)]
  (P : EnrichedFunctor SSet.{v} C D)

omit [Quasicategory (SimplicialNerve C)] [Quasicategory (SimplicialNerve D)] in
/-- The map of coherent nerves takes the edge of a morphism to that of its image. -/
theorem nerveEdge_map {X Y : C} (f : X ⟶ Y) :
    (mapOfEnriched P).app _ (nerveEdge f).edge = (nerveEdge ((underlying P).map f)).edge := by
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G := P)) (op ⦋1⦌))
    (ComposableArrows.mk₁ f)).trans (congrArg ((ofNerve D).app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Quasicategory (SimplicialNerve C)] [Quasicategory (SimplicialNerve D)] in
/-- The map of coherent nerves takes the vertex of an object to that of its image. -/
theorem map_app_objVertex (Z : C) :
    (mapOfEnriched P).app _ (objVertex Z) = objVertex (P.obj Z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G := P)) (op ⦋0⦌))
    (nerveEquiv.symm Z)).trans
      (congrArg ((ofNerve D).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl : (nerveMap (underlying P)).app (op ⦋0⦌) (nerveEquiv.symm Z) =
          nerveEquiv.symm (P.obj Z)))

omit [Quasicategory (SimplicialNerve C)] [Quasicategory (SimplicialNerve D)] in
/-- The image of a vertex of a mapping object is the vertex of the image. -/
theorem map_app_homEquiv' {X Y : C} (f : X ⟶ Y) :
    (P.map X Y).app _ (homEquiv' X Y f) = homEquiv' (P.obj X) (P.obj Y) ((underlying P).map f) := by
  rw [underlying_map]
  exact (Equiv.apply_symm_apply _ _).symm

/-- A simplicial functor whose map of coherent nerves is full on homotopy categories reaches
every component of the mapping objects. -/
theorem exists_edge_of_full (hP : (hoFunctor.map (mapOfEnriched P)).toFunctor.Full) {X Y : C}
    (b : (sHom (P.obj X) (P.obj Y)) _⦋0⦌) :
    ∃ (a : (sHom X Y) _⦋0⦌) (e : (sHom (P.obj X) (P.obj Y)) _⦋1⦌),
      (sHom (P.obj X) (P.obj Y)).δ 1 e = (P.map X Y).app _ a ∧
        (sHom (P.obj X) (P.obj Y)).δ 0 e = b := by
  obtain ⟨m, rfl⟩ := (homEquiv' (P.obj X) (P.obj Y)).surjective b
  have hv := map_app_objVertex P
  let E : SSet.Edge ((mapOfEnriched P).app _ (objVertex X))
      ((mapOfEnriched P).app _ (objVertex Y)) :=
    SSet.Edge.mk (nerveEdge m).edge ((nerveEdge m).src_eq.trans (hv X).symm)
      ((nerveEdge m).tgt_eq.trans (hv Y).symm)
  obtain ⟨k, hk⟩ := hP.map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialNerve C)) (objVertex X))
    (Y := Truncated.HomotopyCategory.mk (objVertex Y))
    (Truncated.HomotopyCategory.homMk E.toTruncated)
  obtain ⟨a, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := SimplicialNerve C) k
  obtain ⟨f, hf⟩ := exists_nerveEdge_eq a
  refine ⟨homEquiv' X Y f, ?_⟩
  simp only [map_app_homEquiv']
  refine (homMk_nerveEdge_eq_iff ((underlying P).map f) m).1 ?_
  exact homMk_congr_of_edge_eq (a := E) (b := a.map (mapOfEnriched P)) rfl ((congrArg ((mapOfEnriched P).app _) hf.symm).trans
    (nerveEdge_map P f)) (hv X) (hv Y) hk.symm

/-- A simplicial functor whose map of coherent nerves is faithful on homotopy categories
separates the components of the mapping objects. -/
theorem exists_edge_of_faithful
    (hP : (hoFunctor.map (mapOfEnriched P)).toFunctor.Faithful) {X Y : C}
    (a a' : (sHom X Y) _⦋0⦌) (e : (sHom (P.obj X) (P.obj Y)) _⦋1⦌)
    (he₁ : (sHom (P.obj X) (P.obj Y)).δ 1 e = (P.map X Y).app _ a)
    (he₀ : (sHom (P.obj X) (P.obj Y)).δ 0 e = (P.map X Y).app _ a') :
    ∃ e' : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e' = a ∧ (sHom X Y).δ 0 e' = a' := by
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective a
  obtain ⟨g, rfl⟩ := (homEquiv' X Y).surjective a'
  rw [map_app_homEquiv'] at he₁ he₀
  have h := (homMk_nerveEdge_eq_iff _ _).2 ⟨e, he₁, he₀⟩
  refine (homMk_nerveEdge_eq_iff f g).1
    (hP.map_injective ?_)
  have hv := fun Z => (map_app_objVertex P Z).symm
  exact homMk_congr_of_edge_eq (nerveEdge_map P g).symm (nerveEdge_map P f).symm (hv X) (hv Y) h

end CoherentNerve

end
