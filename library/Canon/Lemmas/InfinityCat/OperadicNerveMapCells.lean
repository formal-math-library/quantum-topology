/-
The cells of the operadic nerve under a map of operadic nerves.
-/
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Cells under a map of operadic nerves

* `CoherentNerve.triangle_congr`: triangles with equal data are equal.
* `InfinityCat.OperadicNerve.nerveMap_triangle`, `nerveMap_homotopy`: a map of operadic nerves
  sends the triangle of a path to the triangle of the image path.
-/

universe v u

open CategoryTheory Simplicial Opposite SimplicialCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- The map of a triangle from the vertex `0` to the vertex `1`. -/
theorem edge₀₁_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) : edge₀₁ (triangle f g e he) = f :=
  underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
    (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v}
    up_le_zero_or_eq_one_or_two_le.{v} he (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) _

/-- The map of a triangle from the vertex `1` to the vertex `2`. -/
theorem edge₁₂_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) : edge₁₂ (triangle f g e he) = g :=
  underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
    (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v}
    up_le_zero_or_eq_one_or_two_le.{v} he (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _

/-- Triangles with the same maps and homotopy are equal. -/
theorem triangle_congr {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {e e' : (sHom X Z) _⦋1⦌}
    (hf : f = f') (hg : g = g') (he : e = e') (h h') :
    triangle f g e h = triangle f' g' e' h' := by
  subst hf hg he
  rfl

/-- A simplex of a coherent nerve is determined by its objects and its image under a simplicial
functor whose maps of mapping objects are monomorphisms. -/
theorem eq_of_comp_eq {E : Type*} [Category.{v} E] [SimplicialCategory E] {D : Type u}
    [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    [∀ A B : C, Mono (F.map A B)] {x x' : EnrichedFunctor SSet.{v} E C}
    (hobj : x.obj = x'.obj) (h : x.comp SSet F = x'.comp SSet F) : x = x' := by
  obtain ⟨o, m, _, _⟩ := x
  obtain ⟨o', m', _, _⟩ := x'
  change o = o' at hobj
  subst hobj
  obtain rfl : m = m' := by
    funext i j
    have h' : (fun i j => m i j ≫ F.map (o i) (o j)) = fun i j => m' i j ≫ F.map (o i) (o j) := by
      injection h
    exact (cancel_mono (F.map (o i) (o j))).1 (congrFun (congrFun h' i) j)
  rfl

end CoherentNerve

noncomputable section

namespace InfinityCat.OperadicNerve

section

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Triangles with the same morphisms and the same path are equal. -/
theorem triangle_congr {X Y Z : Fam U hC} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {γ : Path h (f ≫ g)} {γ' : Path h' (f' ≫ g')} (hf : f = f') (hg : g = g')
    (hγ : ∀ t, γ t = γ' t) : triangle f g γ = triangle f' g' γ' := by
  subst hf hg
  obtain rfl : h = h' := γ.source.symm.trans ((hγ 0).trans γ'.source)
  rw [Path.ext (funext hγ)]

/-- Homotopies of the same path are equal. -/
theorem homotopy_congr {X Y : Fam U hC} {e e' h h' : X ⟶ Y} {γ : Path e h} {γ' : Path e' h'}
    (hγ : ∀ t, γ t = γ' t) : homotopy γ = homotopy γ' := by
  obtain rfl : h = h' := γ.target.symm.trans ((hγ 1).trans γ'.target)
  exact triangle_congr rfl rfl hγ

end

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)

/-- The image of a path of morphisms of families. -/
abbrev mapPath {X Y Z : Fam (G ⋙ U') hC} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) :
    Path ((famFunctor (hC' := hC') G).map h)
      ((famFunctor G).map f ≫ (famFunctor G).map g) :=
  (γ.map (continuous_famFunctor_map G hcont X Z)).cast rfl ((famFunctor G).map_comp f g).symm

/-- A map of operadic nerves sends the triangle of a path to that of the image path. -/
theorem nerveMap_triangle {X Y Z : Fam (G ⋙ U') hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) :
    (nerveMap (hC' := hC') G hcont).app _ (triangle f g γ) =
      triangle ((famFunctor G).map f) ((famFunctor G).map g) (mapPath hcont γ) := by
  refine (CoherentNerve.eq_triangle _).trans (CoherentNerve.triangle_congr ?_ ?_ ?_ _ _)
  · refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (famFunctor (hC' := hC') G).map
      (CoherentNerve.edge₀₁_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)))
    rfl
  · refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (famFunctor (hC' := hC') G).map
      (CoherentNerve.edge₁₂_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)))
    rfl
  · refine Eq.trans ?_ (Eq.trans (congrArg
      (fun e => (TopCat.toSSet.map (TopCat.ofHom
        ⟨_, continuous_famFunctor_map (hC' := hC') G hcont X Z⟩)).app (op ⦋1⦌) e)
      (CoherentNerve.twoCell_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ))) ?_)
    · rfl
    · rfl

/-- A map of operadic nerves sends the homotopy of a path to that of the image path. -/
theorem nerveMap_homotopy {X Y : Fam (G ⋙ U') hC} {e h : X ⟶ Y} (γ : Path e h) :
    (nerveMap (hC' := hC') G hcont).app _ (homotopy γ) =
      homotopy (γ.map (continuous_famFunctor_map (hC' := hC') G hcont X Y)) :=
  (nerveMap_triangle hcont _ _ _).trans
    (triangle_congr rfl ((famFunctor G).map_id Y) fun _ => rfl)

/-- A map of operadic nerves sends the edge of a morphism to that of its image. -/
theorem nerveMap_edge {X Y : Fam (G ⋙ U') hC} (f : X ⟶ Y) :
    (nerveMap (hC' := hC') G hcont).app _ (edge f) = edge ((famFunctor G).map f) := by
  have h := SSet.δ_naturality_apply (nerveMap (hC' := hC') G hcont) (n := 1) 2
    (triangle f (𝟙 Y) (Path.refl _))
  rw [δ_two_triangle] at h
  rw [h, nerveMap_triangle, δ_two_triangle]

end InfinityCat.OperadicNerve

end
