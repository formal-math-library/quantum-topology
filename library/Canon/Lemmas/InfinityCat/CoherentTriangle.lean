import Canon.InfinityCat.CoherentTriangle

/-!
# General 2-simplices of a coherent nerve

The 2-simplices `CoherentNerve.triangle f g e he` of the homotopy coherent nerve of a simplicial
category are all its 2-simplices.

* `δ_two_triangle`, `δ_zero_triangle`, `δ_one_triangle`: the three faces of a triangle are the
  edges of `f`, of `g` and of the origin of `e`.
* `CoherentNerve.twoCell S`: the homotopy of a 2-simplex `S`; `twoCell_triangle` and
  `triangle_injective`: a triangle determines its homotopy.
* `CoherentNerve.eq_triangle`: every 2-simplex of the coherent nerve is the triangle of its
  two maps `edge₀₁ S`, `edge₁₂ S` and its homotopy `twoCell S`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section TwoSimplex

variable {X Y Z : C}

/-- The face opposite to the vertex `2` of the triangle of `f`, `g` and `e` is the edge of `f`. -/
theorem δ_two_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (SimplicialNerve C).δ 2 (triangle f g e he) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 2 (triangle f g e he))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = f := by
    rw [underlying_face_map]
    exact underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) _
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

/-- The face opposite to the vertex `0` of the triangle of `f`, `g` and `e` is the edge of `g`. -/
theorem δ_zero_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (SimplicialNerve C).δ 0 (triangle f g e he) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 0 (triangle f g e he))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = g := by
    rw [underlying_face_map]
    exact underlying_triangleFunctor_map_of_not (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0)) _
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

/-- The face opposite to the vertex `1` of the triangle of `f`, `g` and `e` is the edge of the
origin of the homotopy `e`. -/
theorem δ_one_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    (SimplicialNerve C).δ 1 (triangle f g e he) =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((homEquiv' X Z).symm ((sHom X Z).δ 1 e))) := by
  refine (eq_ofOrderFunctor_mk₁ _).trans ?_
  have key : (underlying ((SimplicialNerve C).δ 1 (triangle f g e he))).map
      (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (homEquiv' X Z).symm ((sHom X Z).δ 1 e) := by
    rw [underlying_face_map]
    refine (underlying_triangleFunctor_map_of_not_mem (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩)
      (b := ⟨2⟩) e up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he
      ⟨le_rfl, le_rfl⟩ _ ?_).trans ?_
    · rintro (h | h)
      · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 0)
      · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 2)
    · exact (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun h => ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ h)) key

end TwoSimplex

/-- The constant simplex at an identity map is the simplex of the unit of the enrichment. -/
theorem constSimplex_id_eq_eId (P : C) (d : SimplexCategoryᵒᵖ) :
    constSimplex (𝟙 P) d = (eId SSet P).app d PUnit.unit := by
  unfold constSimplex
  rw [homEquiv'_id]
  exact (NatTrans.naturality_apply (eId SSet P) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm

/-- Composing on the left with the constant simplex at an identity changes nothing. -/
theorem sHomComp_constSimplex_id_left {P Q : C} (d : SimplexCategoryᵒᵖ) (s : (sHom P Q).obj d) :
    (sHomComp P P Q).app d (constSimplex (𝟙 P) d, s) = s := by
  rw [constSimplex_id_eq_eId]
  have h := ConcreteCategory.congr_hom (congr_app (EnrichedCategory.id_comp (V := SSet) P Q) d) s
  exact h

/-- Composing on the right with the constant simplex at an identity changes nothing. -/
theorem sHomComp_constSimplex_id_right {P Q : C} (d : SimplexCategoryᵒᵖ) (s : (sHom P Q).obj d) :
    (sHomComp P Q Q).app d (s, constSimplex (𝟙 Q) d) = s := by
  rw [constSimplex_id_eq_eId]
  have h := ConcreteCategory.congr_hom (congr_app (EnrichedCategory.comp_id (V := SSet) P Q) d) s
  exact h

section

variable {J : Type v} [LinearOrder J] (x : J ⥤ C) {a b c : J}
  (e : (sHom (x.obj a) (x.obj b)) _⦋1⦌)
  (hac : a < c) (hcb : c < b) (gap : ∀ j : J, j ≤ a ∨ j = c ∨ b ≤ j)
  (he : (sHom (x.obj a) (x.obj b)).δ 0 e =
    homEquiv' _ _ (x.map (homOfLE (hac.le.trans hcb.le))))

open Classical in
/-- For a map from a path that avoids `c` to a path that contains `c`, the map to `⦋1⦌` that
records which path contains `c` is the identity. -/
theorem pathIndicator_mk₁ (c : J) {i j : SimplicialThickening J} {p q : i ⟶ j} (h : p ⟶ q)
    (hp : c ∉ p.I) (hq : c ∈ q.I) : pathIndicator c (ComposableArrows.mk₁ h) = 𝟙 ⦋1⦌ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  match l with
  | ⟨0, _⟩ =>
    change (if c ∈ p.I then (1 : Fin 2) else 0) = 0
    rw [if_neg hp]
  | ⟨1, _⟩ =>
    change (if c ∈ q.I then (1 : Fin 2) else 0) = 1
    rw [if_pos hq]

/-- The value of `triangleFunctor` at a map from a path from `a` to `b` that avoids `c` to a
path that contains `c` is the edge `e`. -/
theorem triangleFunctor_map_app_mk₁ {p q : (SimplicialThickening.mk a) ⟶ ⟨b⟩} (h : p ⟶ q)
    (hp : c ∉ p.I) (hq : c ∈ q.I) :
    ((triangleFunctor x e hac hcb gap he).map ⟨a⟩ ⟨b⟩).app (op ⦋1⦌) (ComposableArrows.mk₁ h) =
      e := by
  refine (triangleMap_app_of x c e (i := ⟨a⟩) (j := ⟨b⟩) ⟨le_rfl, le_rfl⟩ (op ⦋1⦌)
    (ComposableArrows.mk₁ h)).trans ?_
  unfold triangleApp
  have hi : (indicatorMap c e ⟨a⟩ ⟨b⟩).app (op ⦋1⦌) (ComposableArrows.mk₁ h) = e := by
    change (sHom _ _).map (pathIndicator c (ComposableArrows.mk₁ h)).op e = e
    rw [pathIndicator_mk₁ c h hp hq, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hi]
  exact (congrArg₂ (fun p q => (sHomComp _ _ _).app (op ⦋1⦌) (constSimplex p (op ⦋1⦌),
    (sHomComp _ _ _).app (op ⦋1⦌) (e, constSimplex q (op ⦋1⦌)))) (x.map_id a) (x.map_id b)).trans
    ((sHomComp_constSimplex_id_left _ _).trans (sHomComp_constSimplex_id_right _ _))

end

/-- The path from `0` to `2` through `1` in the simplicial thickening of `Fin 3`. -/
def longPath : (SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
  edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1) ≫
    edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2)

/-- The path from `0` to `2` without intermediate vertex. -/
def shortPath : (SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
  edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (0 : Fin 3) ≤ 2)

/-- The map from the short path to the long path. -/
def shortToLong : shortPath.{v} ⟶ longPath.{v} := by
  refine ⟨⟨⟨?_⟩⟩⟩
  intro t ht
  rcases ht with rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The long path from `0` to `2` contains `1`. -/
theorem one_mem_longPath : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ longPath.{v}.I :=
  Or.inl (Or.inr rfl)

/-- The short path from `0` to `2` avoids `1`. -/
theorem one_not_mem_shortPath : (⟨1⟩ : ULift.{v} (Fin 3)) ∉ shortPath.{v}.I := by
  rintro (h | h)
  · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 0)
  · exact absurd (congrArg ULift.down h) (by decide : ¬ (1 : Fin 3) = 2)

/-- The edge of the mapping object from the vertex `0` to the vertex `2` of a 2-simplex `S` of
the coherent nerve that is the value of `S` at the map from the short path to the long
path. -/
noncomputable def twoCell
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C) :
    (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)) _⦋1⦌ :=
  (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (op ⦋1⦌) (ComposableArrows.mk₁ shortToLong.{v})

variable {X Y Z : C}

/-- The homotopy of the triangle of `f`, `g` and `e` is `e`. -/
theorem twoCell_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) : twoCell (triangle f g e he) = e :=
  triangleFunctor_map_app_mk₁ (triangleChain f g) (a := ⟨0⟩) (c := ⟨1⟩) (b := ⟨2⟩) e
    up_zero_lt_one.{v} up_one_lt_two.{v} up_le_zero_or_eq_one_or_two_le.{v} he shortToLong.{v}
    one_not_mem_shortPath one_mem_longPath

/-- The 2-simplex with edges `f` and `g` determines its homotopy. -/
theorem triangle_injective (f : X ⟶ Y) (g : Y ⟶ Z) {e e' : (sHom X Z) _⦋1⦌}
    (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g))
    (he' : (sHom X Z).δ 0 e' = homEquiv' X Z (f ≫ g))
    (h : triangle f g e he = triangle f g e' he') : e = e' := by
  have key := congrArg (fun S : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 3))) C =>
      (⟨S.obj ⟨⟨0⟩⟩, S.obj ⟨⟨2⟩⟩, twoCell S⟩ : Σ (P Q : C), (sHom P Q) _⦋1⦌)) h
  have key' : (⟨X, Z, e⟩ : Σ (P Q : C), (sHom P Q) _⦋1⦌) = ⟨X, Z, e'⟩ := by
    have h1 := twoCell_triangle f g e he
    have h2 := twoCell_triangle f g e' he'
    exact ((congrArg (fun t => (⟨X, Z, t⟩ : Σ (P Q : C), (sHom P Q) _⦋1⦌)) h1).symm.trans
      key).trans (congrArg (fun t => (⟨X, Z, t⟩ : Σ (P Q : C), (sHom P Q) _⦋1⦌)) h2)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj key').2)).2


/-! ### Every 2-simplex is a triangle -/

section Reader

variable {J : Type v} [LinearOrder J]

/-- A path between two elements with no element strictly between them is the path without
intermediate vertex. -/
theorem path_eq_edgePath_of_forall {i j : SimplicialThickening J} (p : i ⟶ j)
    (h : ∀ t, i.as ≤ t → t ≤ j.as → t = i.as ∨ t = j.as) :
    p = edgePath i.as j.as (SimplicialThickening.Path.le p) := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · exact h t (SimplicialThickening.Path.left_le p t ht)
      (SimplicialThickening.Path.le_right p t ht)
  · rcases ht with rfl | rfl
    · exact SimplicialThickening.Path.left p
    · exact SimplicialThickening.Path.right p

/-- The copy of `Fin 3` in the universe `v` has the three elements `0`, `1`, `2`. -/
theorem up_fin_three_cases (t : ULift.{v} (Fin 3)) : t = ⟨0⟩ ∨ t = ⟨1⟩ ∨ t = ⟨2⟩ := by
  obtain ⟨t⟩ := t
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl (congrArg ULift.up h)
  · exact Or.inr (Or.inl (congrArg ULift.up h))
  · exact Or.inr (Or.inr (congrArg ULift.up h))

/-- A path from `0` to `2` in the simplicial thickening of `Fin 3` that contains `1` is the long
path. -/
theorem eq_longPath (p : (SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
    (h : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ p.I) : p = longPath.{v} := by
  ext t
  refine ⟨fun _ => ?_, fun ht => ?_⟩
  · rcases up_fin_three_cases t with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
  · rcases up_fin_three_cases t with rfl | rfl | rfl
    · exact SimplicialThickening.Path.left p
    · exact h
    · exact SimplicialThickening.Path.right p

/-- A path from `0` to `2` in the simplicial thickening of `Fin 3` that avoids `1` is the short
path. -/
theorem eq_shortPath (p : (SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
    (h : (⟨1⟩ : ULift.{v} (Fin 3)) ∉ p.I) : p = shortPath.{v} := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rcases up_fin_three_cases t with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd ht h
    · exact Or.inr rfl
  · rcases ht with rfl | rfl
    · exact SimplicialThickening.Path.left p
    · exact SimplicialThickening.Path.right p

open Classical in
/-- Every chain of paths from `0` to `2` in the simplicial thickening of `Fin 3` is obtained
from the chain of the short path and the long path by the map to `⦋1⦌` that records which paths
contain `1`. -/
theorem chain_eq_map_mk₁_shortToLong (d : SimplexCategoryᵒᵖ)
    (σ : ((SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶[SSet] ⟨⟨2⟩⟩).obj d) :
    σ = ((SimplicialThickening.mk (⟨0⟩ : ULift.{v} (Fin 3))) ⟶[SSet] ⟨⟨2⟩⟩).map
      (pathIndicator (⟨1⟩ : ULift.{v} (Fin 3)) (m := d.unop.len) σ).op
      (ComposableArrows.mk₁ shortToLong.{v}) := by
  refine CategoryTheory.Functor.ext (fun l => ?_) fun l l' f => ?_
  · change (σ : ComposableArrows _ d.unop.len).obj l =
      (ComposableArrows.mk₁ shortToLong.{v}).obj
        (if (⟨1⟩ : ULift.{v} (Fin 3)) ∈ ((σ : ComposableArrows _ d.unop.len).obj l).I
          then (1 : Fin 2) else 0)
    by_cases h : (⟨1⟩ : ULift.{v} (Fin 3)) ∈ ((σ : ComposableArrows _ d.unop.len).obj l).I
    · rw [if_pos h]
      exact eq_longPath _ h
    · rw [if_neg h]
      exact eq_shortPath _ h
  · apply InducedCategory.Hom.ext
    exact Subsingleton.elim _ _

end Reader

section

variable (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C)

/-- The map of `C` from the vertex `0` to the vertex `1` of a 2-simplex of the coherent
nerve. -/
noncomputable def edge₀₁ : S.obj ⟨⟨0⟩⟩ ⟶ S.obj ⟨⟨1⟩⟩ :=
  (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide : (0 : Fin 3) ≤ 1))

/-- The map of `C` from the vertex `1` to the vertex `2` of a 2-simplex of the coherent
nerve. -/
noncomputable def edge₁₂ : S.obj ⟨⟨1⟩⟩ ⟶ S.obj ⟨⟨2⟩⟩ :=
  (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2))

/-- The homotopy of a 2-simplex of the coherent nerve ends at the composite of its maps from
`0` to `1` and from `1` to `2`. -/
theorem δ_zero_twoCell :
    (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 0 (twoCell S) =
      homEquiv' _ _ (edge₀₁ S ≫ edge₁₂ S) := by
  have h0 : (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 0 (twoCell S) =
      (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app _ (homEquiv' _ _ longPath.{v}) :=
    (SSet.δ_naturality_apply (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) (n := 0) 0
      (ComposableArrows.mk₁ shortToLong.{v})).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h1 : (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app _ (homEquiv' _ _ longPath.{v}) =
      homEquiv' (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩) ((underlying S).map longPath.{v}) := by
    rw [underlying_map]
    exact (Equiv.apply_symm_apply _ _).symm
  exact (h0.trans h1).trans (congrArg (homEquiv' (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩))
    ((underlying S).map_comp _ _))

/-- Every 2-simplex of the coherent nerve is the triangle of its two maps and its
homotopy. -/
theorem eq_triangle : S = triangle (edge₀₁ S) (edge₁₂ S) (twoCell S) (δ_zero_twoCell S) := by
  refine EnrichedFunctor.ext _ (fun i => ?_) (fun i j => ?_)
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    have hunique : ∀ (i j : ULift.{v} (Fin 3)), (∀ t, i ≤ t → t ≤ j → t = i ∨ t = j) →
        ∀ (d : SimplexCategoryᵒᵖ) (σ : ((SimplicialThickening.mk i) ⟶[SSet] ⟨j⟩).obj d)
          (hij : i ≤ j), (S.map ⟨i⟩ ⟨j⟩).app d σ =
            constSimplex ((underlying S).map (edgePath i j hij)) d := fun i j h d σ hij =>
      map_app_eq_constSimplex S _ (fun p => path_eq_edgePath_of_forall p h) d σ
    fin_cases i <;> fin_cases j
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have h1 : (underlying S).map (edgePath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨0⟩ le_rfl) = 𝟙 _ := by
        rw [edgePath_self]
        exact (underlying S).map_id _
      refine ((hunique ⟨0⟩ ⟨0⟩ (fun t h1 h2 => Or.inl (le_antisymm h2 h1)) d σ le_rfl).trans
        (congrArg (fun f => constSimplex f d) h1)).trans ?_
      exact (triangleMap_app_of_not (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩) (b := ⟨2⟩)
        ⟨1⟩ (twoCell S) (i := ⟨⟨0⟩⟩) (j := ⟨⟨0⟩⟩)
        (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 0)) le_rfl d σ).symm
    · refine (Category.comp_id _).trans ?_
      ext d σ
      refine (hunique ⟨0⟩ ⟨1⟩ (fun t h1 h2 => ?_) d σ (by decide : (0 : Fin 3) ≤ 1)).trans ?_
      · rcases up_fin_three_cases t with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h2 (by decide : ¬ (2 : Fin 3) ≤ 1)
      · exact (triangleMap_app_of_not (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩)
          (b := ⟨2⟩) ⟨1⟩ (twoCell S) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩)
          (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1))
          (by decide : (0 : Fin 3) ≤ 1) d σ).symm
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have hσ := chain_eq_map_mk₁_shortToLong d σ
      have h1 : (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app d σ =
          (sHom (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).map
            (pathIndicator (⟨1⟩ : ULift.{v} (Fin 3)) (m := d.unop.len) σ).op (twoCell S) := by
        conv_lhs => rw [hσ]
        exact NatTrans.naturality_apply (S.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)
          (pathIndicator (⟨1⟩ : ULift.{v} (Fin 3)) (m := d.unop.len) σ).op
          (ComposableArrows.mk₁ shortToLong.{v})
      refine h1.trans ?_
      refine Eq.trans ?_ (triangleMap_app_of (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩)
        (b := ⟨2⟩) ⟨1⟩ (twoCell S) (i := ⟨⟨0⟩⟩) (j := ⟨⟨2⟩⟩) ⟨le_rfl, le_rfl⟩ d σ).symm
      unfold triangleApp
      exact ((sHomComp_constSimplex_id_left _ _).trans
        (sHomComp_constSimplex_id_right _ _)).symm.trans
        (congrArg₂ (fun p q => (sHomComp _ _ _).app d (constSimplex p d,
          (sHomComp _ _ _).app d ((indicatorMap (⟨1⟩ : ULift.{v} (Fin 3)) (twoCell S)
            ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app d σ, constSimplex q d)))
          ((triangleChain (edge₀₁ S) (edge₁₂ S)).map_id ⟨0⟩).symm
          ((triangleChain (edge₀₁ S) (edge₁₂ S)).map_id ⟨2⟩).symm)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
        (by decide : ¬ (1 : Fin 3) ≤ 0)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have h1 : (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨1⟩ le_rfl) = 𝟙 _ := by
        rw [edgePath_self]
        exact (underlying S).map_id _
      refine ((hunique ⟨1⟩ ⟨1⟩ (fun t h1 h2 => Or.inl (le_antisymm h2 h1)) d σ le_rfl).trans
        (congrArg (fun f => constSimplex f d) h1)).trans ?_
      exact (triangleMap_app_of_not (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩) (b := ⟨2⟩)
        ⟨1⟩ (twoCell S) (i := ⟨⟨1⟩⟩) (j := ⟨⟨1⟩⟩)
        (fun h => absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 1)) le_rfl d σ).symm
    · refine (Category.comp_id _).trans ?_
      ext d σ
      refine (hunique ⟨1⟩ ⟨2⟩ (fun t h1 h2 => ?_) d σ (by decide : (1 : Fin 3) ≤ 2)).trans ?_
      · rcases up_fin_three_cases t with rfl | rfl | rfl
        · exact absurd h1 (by decide : ¬ (1 : Fin 3) ≤ 0)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact (triangleMap_app_of_not (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩)
          (b := ⟨2⟩) ⟨1⟩ (twoCell S) (i := ⟨⟨1⟩⟩) (j := ⟨⟨2⟩⟩)
          (fun h => absurd h.1 (by decide : ¬ (1 : Fin 3) ≤ 0))
          (by decide : (1 : Fin 3) ≤ 2) d σ).symm
    · refine (Category.comp_id _).trans ?_
      ext d σ
      exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
        (by decide : ¬ (2 : Fin 3) ≤ 0)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
        (by decide : ¬ (2 : Fin 3) ≤ 1)
    · refine (Category.comp_id _).trans ?_
      ext d σ
      have h1 : (underlying S).map (edgePath (⟨2⟩ : ULift.{v} (Fin 3)) ⟨2⟩ le_rfl) = 𝟙 _ := by
        rw [edgePath_self]
        exact (underlying S).map_id _
      refine ((hunique ⟨2⟩ ⟨2⟩ (fun t h1 h2 => Or.inl (le_antisymm h2 h1)) d σ le_rfl).trans
        (congrArg (fun f => constSimplex f d) h1)).trans ?_
      exact (triangleMap_app_of_not (triangleChain (edge₀₁ S) (edge₁₂ S)) (a := ⟨0⟩) (b := ⟨2⟩)
        ⟨1⟩ (twoCell S) (i := ⟨⟨2⟩⟩) (j := ⟨⟨2⟩⟩)
        (fun h => absurd h.1 (by decide : ¬ (2 : Fin 3) ≤ 0)) le_rfl d σ).symm

end

end CoherentNerve
