import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.StrictArrowHomotopy

/-!
# Tetrahedra on a loop of maps

A loop in a mapping space gives a triangle of the homotopy coherent nerve.  If this triangle is a
face of a tetrahedron whose other faces are strict, the loop is null.

* `CoherentNerve.mapOfEnriched_triangle`, `CoherentNerve.mapOfEnriched_ofNerve_mk₂`: simplicial
  functors keep triangles of homotopies and strict triangles.
* `CoherentNerve.homMk_loop_eq_id`: the loop is null.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D) {X Y Z : C}

/-- The underlying functor of a simplicial functor, on vertices of mapping objects. -/
theorem homEquiv'_underlying (f : X ⟶ Y) :
    homEquiv' (G.obj X) (G.obj Y) ((underlying G).map f) =
      (G.map X Y).app (op ⦋0⦌) (homEquiv' X Y f) := by
  rw [underlying_map]
  exact Equiv.apply_symm_apply _ _

/-- A simplicial functor takes the triangle of a homotopy to that of its image. -/
theorem mapOfEnriched_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (mapOfEnriched G).app (op ⦋2⦌) (triangle f g e he) =
      triangle ((underlying G).map f) ((underlying G).map g) ((G.map X Z).app (op ⦋1⦌) e) (by
        refine (SSet.δ_naturality_apply (G.map X Z) 0 e).symm.trans ?_
        exact (congrArg _ he).trans ((homEquiv'_underlying G (f ≫ g)).symm.trans
          (congrArg _ ((underlying G).map_comp f g)))) := by
  have hδ : ∀ (i : Fin 3) {A B : C} (p : A ⟶ B), (SimplicialNerve C).δ i (triangle f g e he) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ p) →
      (SimplicialNerve D).δ i ((mapOfEnriched G).app (op ⦋2⦌) (triangle f g e he)) =
        (ofNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ ((underlying G).map p)) := by
    intro i A B p h
    refine (SSet.δ_naturality_apply (mapOfEnriched G) i _).symm.trans ?_
    rw [h]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G := G))
      (op ⦋1⦌)) (ComposableArrows.mk₁ p)).trans (congrArg ((ofNerve D).app (op ⦋1⦌)) ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨e', he', -, h⟩ := exists_triangle_of_faces _ _ _ _ (hδ 2 f (δ_two_triangle f g e he))
    (hδ 0 g (δ_zero_triangle f g e he)) (hδ 1 _ (δ_one_triangle f g e he))
  obtain ⟨-, -, h'⟩ := triangle_eq_imp (he := δ_zero_twoCell _) (he' := he')
    ((eq_triangle ((triangle f g e he).comp SSet G)).symm.trans h)
  obtain rfl : e' = (G.map X Z).app (op ⦋1⦌) e := h'.symm.trans
    (congrArg ((G.map X Z).app (op ⦋1⦌)) (twoCell_triangle f g e he))
  exact h

/-- A simplicial functor takes a strict chain of two maps to that of its images. -/
theorem mapOfEnriched_ofNerve_mk₂ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (mapOfEnriched G).app (op ⦋2⦌) ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
      (ofNerve D).app (op ⦋2⦌)
        (ComposableArrows.mk₂ ((underlying G).map f) ((underlying G).map g)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched (G := G))
    (op ⦋2⦌)) (ComposableArrows.mk₂ f g)).trans (congrArg ((ofNerve D).app (op ⦋2⦌)) ?_)
  exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The constant edge at a map is an identity. -/
theorem homMk_constSimplex (f : X ⟶ Y)
    (E : SSet.Edge (X := sHom X Y) (homEquiv' X Y f) (homEquiv' X Y f))
    (hE : E.edge = constSimplex f (op ⦋1⦌)) :
    SSet.Truncated.HomotopyCategory.homMk E.toTruncated = 𝟙 _ := by
  obtain rfl : E = SSet.Edge.id _ := SSet.Edge.ext (hE.trans
    (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (sHom X Y).map θ.op (homEquiv' X Y f))
      (Subsingleton.elim _ _)))
  exact SSet.Truncated.HomotopyCategory.homMk_id _

/-- **A loop of maps is null when its triangle bounds a tetrahedron with strict other faces.** -/
theorem homMk_loop_eq_id (f : X ⟶ Y) {g : Y ⟶ Y} (hg : g = 𝟙 Y)
    (E : SSet.Edge (X := sHom X Y) (homEquiv' X Y f) (homEquiv' X Y f))
    {he : (sHom X Y).δ 0 E.edge = homEquiv' X Y (f ≫ g)} (T : (SimplicialNerve C) _⦋3⦌)
    (h₃ : (SimplicialNerve C).δ 3 T = triangle f g E.edge he)
    (h₂ : (SimplicialNerve C).δ 2 T = (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
    (h₁ : (SimplicialNerve C).δ 1 T = (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
    (h₀ : (SimplicialNerve C).δ 0 T = (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ g g)) :
    SSet.Truncated.HomotopyCategory.homMk E.toTruncated = 𝟙 _ := by
  subst hg
  let I : SSet.Edge (X := sHom X Y) (homEquiv' X Y f) (homEquiv' X Y f) :=
    SSet.Edge.mk (constSimplex f (op ⦋1⦌)) (δ_constSimplex f 1) (δ_constSimplex f 0)
  have h := homMk_tetrahedron T f (𝟙 Y) (𝟙 Y) f (𝟙 Y) h₃ (h₂.trans (ofNerve_mk₂ f (𝟙 Y)))
    (h₁.trans (ofNerve_mk₂ f (𝟙 Y))) (h₀.trans (ofNerve_mk₂ (𝟙 Y) (𝟙 Y))) I I I E
    (congrArg (fun p => constSimplex p (op ⦋1⦌)) (Category.comp_id f).symm)
    ((congrArg (fun p => constSimplex p (op ⦋1⦌))
      ((congrArg (f ≫ ·) (Category.comp_id (𝟙 Y))).trans (Category.comp_id f)).symm).trans
        (sComp_constSimplex _ _ _).symm)
    (congrArg (fun p => constSimplex p (op ⦋1⦌)) (Category.comp_id f).symm)
    (sHomComp_constSimplex_id_right _ _).symm
  rw [homMk_constSimplex f I rfl] at h
  exact ((Category.id_comp _).symm.trans h.symm).trans (Category.id_comp _)

end CoherentNerve

end
