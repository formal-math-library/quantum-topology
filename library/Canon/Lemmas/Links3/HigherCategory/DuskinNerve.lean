import Canon.Published2.DuskinNerve

/-!
# Maps to the Duskin nerve

A map from a simplicial set `K` to the Duskin nerve of a bicategory `B` is a diagram of shape `K`:
the map that a diagram is sends a simplex to the restriction of the diagram to it. For the inverse,
the objects, 1-cells and 2-cells of the diagram are read off from the values of the map on vertices,
edges and triangles.

## Main definitions

* `Published2.DuskinNerve.Diagram.homEquiv`: the correspondence of diagrams and maps.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory stdSimplex

namespace Published2.DuskinNerve

/-! ### Edges and triangles of standard simplices -/

/-- The edge from the vertex `i` to the vertex `j` of a standard simplex. -/
def stdEdge {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    Edge (X := (Δ[n] : SSet.{u})) (obj₀Equiv.symm i) (obj₀Equiv.symm j) :=
  .mk (stdSimplex.edge n i j h) (by ext k; fin_cases k; rfl) (by ext k; fin_cases k; rfl)

/-- The triangle with the vertices `i`, `j` and `k` of a standard simplex. -/
def stdTriangle {n : ℕ} {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) :
    Edge.CompStruct (stdEdge.{u} h) (stdEdge h') (stdEdge (h.trans h')) :=
  .mk (stdSimplex.triangle i j k h h') (by ext k; fin_cases k <;> rfl)
    (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)

/-- The edge of the standard 1-simplex. -/
abbrev edge₁ : Edge (X := (Δ[1] : SSet.{u})) (obj₀Equiv.symm 0) (obj₀Equiv.symm 1) :=
  stdEdge zero_le_one

/-- The triangle of the standard 2-simplex. -/
abbrev triangle₂ :=
  stdTriangle.{u} (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)

/-- The edge from a vertex to itself is degenerate. -/
theorem stdEdge_refl {n : ℕ} (i : Fin (n + 1)) :
    stdEdge (le_refl i) = .id (obj₀Equiv.symm i : (Δ[n] : SSet.{u}) _⦋0⦌) := by
  ext j
  fin_cases j <;> rfl

/-- The number of the vertex does not fall along an edge of a standard simplex. -/
theorem le_of_edge {n : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge x y) : x 0 ≤ y 0 :=
  (congrArg (fun x : Δ[n] _⦋0⦌ => x 0) e.src_eq).symm.le.trans
    ((monotone_apply e.edge (zero_le_one (α := Fin 2))).trans
      (congrArg (fun x : Δ[n] _⦋0⦌ => x 0) e.tgt_eq).le)

/-- The edges of a standard simplex are those from a vertex to a later one or to itself. -/
theorem stdEdge_edge {n : ℕ} {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    (stdEdge (le_of_edge e)).edge = e.edge := by
  refine stdSimplex.ext _ _ fun j => ?_
  fin_cases j
  · exact (congrArg (fun x : Δ[n] _⦋0⦌ => x 0) e.src_eq).symm
  · exact (congrArg (fun x : Δ[n] _⦋0⦌ => x 0) e.tgt_eq).symm

/-- The triangles of a standard simplex are those with ordered vertices. -/
theorem stdTriangle_simplex {n : ℕ} {x y z : (Δ[n] : SSet.{u}) _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (t : Edge.CompStruct e f g) :
    (stdTriangle (le_of_edge e) (le_of_edge f)).simplex = t.simplex := by
  have h₂ := (stdEdge_edge e).trans t.d₂.symm
  have h₀ := (stdEdge_edge f).trans t.d₀.symm
  refine stdSimplex.ext _ _ fun j => ?_
  fin_cases j
  · exact congrArg (fun s : Δ[n] _⦋1⦌ => s 0) h₂
  · exact congrArg (fun s : Δ[n] _⦋1⦌ => s 1) h₂
  · exact congrArg (fun s : Δ[n] _⦋1⦌ => s 1) h₀

section Simplex

variable {K : SSet.{u}} {x y z x' y' z' : K _⦋0⦌}

/-- Edges with the same simplex start at the same vertex. -/
theorem src_eq_of_edge_eq {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge) : x = x' := by
  rw [← e.src_eq, h, e'.src_eq]

/-- Edges with the same simplex end at the same vertex. -/
theorem tgt_eq_of_edge_eq {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge) : y = y' := by
  rw [← e.tgt_eq, h, e'.tgt_eq]

section

variable {e : Edge x y} {f : Edge y z} {g : Edge x z} {e' : Edge x' y'} {f' : Edge y' z'}
  {g' : Edge x' z'} {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'}

/-- Triangles with the same simplex have the same edge from the first to the second vertex. -/
theorem edge₀₁_eq_of_simplex_eq (h : t.simplex = t'.simplex) : e.edge = e'.edge := by
  rw [← t.d₂, h, t'.d₂]

/-- Triangles with the same simplex have the same edge from the second to the third vertex. -/
theorem edge₁₂_eq_of_simplex_eq (h : t.simplex = t'.simplex) : f.edge = f'.edge := by
  rw [← t.d₀, h, t'.d₀]

/-- Triangles with the same simplex have the same edge from the first to the third vertex. -/
theorem edge₀₂_eq_of_simplex_eq (h : t.simplex = t'.simplex) : g.edge = g'.edge := by
  rw [← t.d₁, h, t'.d₁]

end

/-- A vertex is the image of the vertex of the standard 0-simplex. -/
theorem yonedaEquiv_symm_vertex (x : K _⦋0⦌) :
    (SSet.yonedaEquiv.symm x).app _ (obj₀Equiv.symm 0) = x := by
  have : (obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) = SSet.yonedaEquiv (𝟙 _) := by
    ext i
    fin_cases i
    rfl
  rw [this, yonedaEquiv_symm_app_id]

/-- An edge is the image of the edge of the standard 1-simplex. -/
theorem map_edge₁ (e : Edge x y) : (edge₁.map (SSet.yonedaEquiv.symm e.edge)).edge = e.edge := by
  have : edge₁.{u}.edge = SSet.yonedaEquiv (𝟙 _) := by
    ext i
    fin_cases i <;> rfl
  rw [Edge.map_edge, this, yonedaEquiv_symm_app_id]

/-- A triangle is the image of the triangle of the standard 2-simplex. -/
theorem map_triangle₂ {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g) :
    (triangle₂.map (SSet.yonedaEquiv.symm t.simplex)).simplex = t.simplex := by
  have : triangle₂.{u}.simplex = SSet.yonedaEquiv (𝟙 _) := by
    ext i
    fin_cases i <;> rfl
  rw [Edge.CompStruct.map_simplex, this, yonedaEquiv_symm_app_id]

/-- A face of a simplex is the image of the face of the standard simplex. -/
theorem yonedaEquiv_symm_face {n : ℕ} (s : K _⦋n + 1⦌) (i : Fin (n + 2)) {t : Δ[n + 1] _⦋n⦌}
    (h : t = Δ[n + 1].δ i (SSet.yonedaEquiv (𝟙 _))) :
    (SSet.yonedaEquiv.symm s).app _ t = K.δ i s := by
  rw [h]
  exact (NatTrans.naturality_apply (SSet.yonedaEquiv.symm s) _ _).trans
    (congrArg (K.δ i) (yonedaEquiv_symm_app_id s))

end Simplex

/-! ### Equality of cells and of diagrams -/

section Bicategory

variable {B : Type v} [Bicategory.{w, w'} B] {a b c d a' b' c' d' : B}

/-- The types of 2-cells from a composite to a 1-cell agree for equal 1-cells. -/
theorem iso_congr (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : a' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') :
    (f ≫ g ≅ h) = (f' ≫ g' ≅ h') := by
  subst ha hb hc hf hg hh
  rfl

/-- The condition on a triangle that is degenerate at its first edge, for equal 2-cells. -/
theorem hom_eq_leftUnitor_of_heq (ha : a = a') (hb : b = b') {i : a ⟶ a} {i' : a' ⟶ a'} {f : a ⟶ b}
    {f' : a' ⟶ b'} (hi : i ≍ i') (hf : f ≍ f') {α : i ≫ f ≅ f} {α' : i' ≫ f' ≅ f'} (hα : α ≍ α')
    {h : i ≫ f = 𝟙 _ ≫ f} {h' : i' ≫ f' = 𝟙 _ ≫ f'} (H : α'.hom = eqToHom h' ≫ (λ_ f').hom) :
    α.hom = eqToHom h ≫ (λ_ f).hom := by
  subst ha hb hi hf hα
  exact H

/-- The condition on a triangle that is degenerate at its second edge, for equal 2-cells. -/
theorem hom_eq_rightUnitor_of_heq (ha : a = a') (hb : b = b') {i : b ⟶ b} {i' : b' ⟶ b'}
    {f : a ⟶ b} {f' : a' ⟶ b'} (hi : i ≍ i') (hf : f ≍ f') {α : f ≫ i ≅ f} {α' : f' ≫ i' ≅ f'}
    (hα : α ≍ α') {h : f ≫ i = f ≫ 𝟙 _} {h' : f' ≫ i' = f' ≫ 𝟙 _}
    (H : α'.hom = eqToHom h' ≫ (ρ_ f').hom) : α.hom = eqToHom h ≫ (ρ_ f).hom := by
  subst ha hb hi hf hα
  exact H

/-- The condition on a tetrahedron, for equal 2-cells. -/
theorem comp_assoc_of_heq (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') {ab : a ⟶ b}
    {bc : b ⟶ c} {cd : c ⟶ d} {ac : a ⟶ c} {bd : b ⟶ d} {ad : a ⟶ d} {ab' : a' ⟶ b'}
    {bc' : b' ⟶ c'} {cd' : c' ⟶ d'} {ac' : a' ⟶ c'} {bd' : b' ⟶ d'} {ad' : a' ⟶ d'}
    (hab : ab ≍ ab') (hbc : bc ≍ bc') (hcd : cd ≍ cd') (hac : ac ≍ ac') (hbd : bd ≍ bd')
    (had : ad ≍ ad') {t₀ : bc ≫ cd ≅ bd} {t₁ : ac ≫ cd ≅ ad} {t₂ : ab ≫ bd ≅ ad} {t₃ : ab ≫ bc ≅ ac}
    {t₀' : bc' ≫ cd' ≅ bd'} {t₁' : ac' ≫ cd' ≅ ad'} {t₂' : ab' ≫ bd' ≅ ad'} {t₃' : ab' ≫ bc' ≅ ac'}
    (h₀ : t₀ ≍ t₀') (h₁ : t₁ ≍ t₁') (h₂ : t₂ ≍ t₂') (h₃ : t₃ ≍ t₃')
    (H : t₃'.hom ▷ cd' ≫ t₁'.hom = (α_ ab' bc' cd').hom ≫ ab' ◁ t₀'.hom ≫ t₂'.hom) :
    t₃.hom ▷ cd ≫ t₁.hom = (α_ ab bc cd).hom ≫ ab ◁ t₀.hom ≫ t₂.hom := by
  subst ha hb hc hd hab hbc hcd hac hbd had h₀ h₁ h₂ h₃
  exact H

end Bicategory

namespace Diagram

section

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{u}} {x y z x' y' z' : K _⦋0⦌}
  (X : Diagram K B)

/-- The 1-cell on an edge depends only on the simplex. -/
theorem map_heq {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge) : X.map e ≍ X.map e' := by
  obtain rfl := src_eq_of_edge_eq h
  obtain rfl := tgt_eq_of_edge_eq h
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- The 2-cell on a triangle depends only on the simplex. -/
theorem comp_heq {e : Edge x y} {f : Edge y z} {g : Edge x z} {e' : Edge x' y'} {f' : Edge y' z'}
    {g' : Edge x' z'} {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'}
    (h : t.simplex = t'.simplex) : X.comp t ≍ X.comp t' := by
  obtain rfl := src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h)
  obtain rfl := tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h)
  obtain rfl := tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq h)
  obtain rfl : e = e' := Edge.ext (edge₀₁_eq_of_simplex_eq h)
  obtain rfl : f = f' := Edge.ext (edge₁₂_eq_of_simplex_eq h)
  obtain rfl : g = g' := Edge.ext (edge₀₂_eq_of_simplex_eq h)
  obtain rfl : t = t' := Edge.CompStruct.ext h
  rfl

variable {X} in
/-- Diagrams with the same objects, 1-cells and 2-cells are equal. -/
theorem ext_heq {Y : Diagram K B} (h : ∀ x, X.obj x = Y.obj x)
    (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.map e ≍ Y.map e)
    (h'' : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
      (t : Edge.CompStruct e f g), X.comp t ≍ Y.comp t) : X = Y := by
  obtain ⟨obj, map, comp, _, _, _, _⟩ := X
  obtain ⟨obj', map', comp', _, _, _, _⟩ := Y
  obtain rfl : obj = obj' := funext h
  obtain rfl : @map = @map' := funext fun _ => funext fun _ => funext fun e => eq_of_heq (h' e)
  obtain rfl : @comp = @comp' := by
    funext _ _ _ _ _ _ t
    exact eq_of_heq (h'' t)
  rfl

end

/-! ### Maps to the nerve -/

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{max v w w'}}

/-- The map to the Duskin nerve that a diagram is: the value on a simplex is the restriction of the
diagram to it. -/
def toHom (X : Diagram K B) : K ⟶ duskinNerve B where
  app _ := ↾fun s => X.comap (SSet.yonedaEquiv.symm s)
  naturality _ _ f := by
    ext s
    exact congrArg (X.comap ·) (yonedaEquiv_symm_naturality_left f.unop s).symm

variable (φ : K ⟶ duskinNerve B)

/-- The value of a map to the Duskin nerve on a simplex, as a diagram. -/
def ofSimplex {n : ℕ} (s : K _⦋n⦌) : Diagram (Δ[n] : SSet.{max v w w'}) B :=
  φ.app _ s

/-- The diagram on a face of a simplex is a restriction. -/
theorem ofSimplex_map {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌) :
    ofSimplex φ (K.map f.op s) = (ofSimplex φ s).comap (stdSimplex.map f) :=
  NatTrans.naturality_apply φ f.op s

/-- The object at a vertex, read off from any simplex that contains it. -/
theorem ofSimplex_obj {n : ℕ} (s : K _⦋n⦌) {x : K _⦋0⦌} (y : Δ[n] _⦋0⦌)
    (h : (SSet.yonedaEquiv.symm s).app _ y = x) :
    (ofSimplex φ x).obj (obj₀Equiv.symm 0) = (ofSimplex φ s).obj y := by
  subst h
  refine (congrArg (fun X => Diagram.obj X _) (ofSimplex_map φ (objEquiv y) s)).trans
    (congrArg (ofSimplex φ s).obj ?_)
  ext i
  fin_cases i
  rfl

/-- The 1-cell on an edge, between the objects at its vertices. -/
def mapOfHom {x y : K _⦋0⦌} (e : Edge x y) :
    (ofSimplex φ x).obj (obj₀Equiv.symm 0) ⟶ (ofSimplex φ y).obj (obj₀Equiv.symm 0) :=
  cast (congrArg₂ (· ⟶ ·) (ofSimplex_obj φ e.edge _ (src_eq_of_edge_eq (map_edge₁ e))).symm
    (ofSimplex_obj φ e.edge _ (tgt_eq_of_edge_eq (map_edge₁ e))).symm)
    ((ofSimplex φ e.edge).map edge₁)

/-- The 1-cell on an edge, read off from any simplex that contains it. -/
theorem mapOfHom_heq {n : ℕ} (s : K _⦋n⦌) {x y : K _⦋0⦌} {e : Edge x y} {x' y' : Δ[n] _⦋0⦌}
    (e' : Edge x' y') (h : (e'.map (SSet.yonedaEquiv.symm s)).edge = e.edge) :
    mapOfHom φ e ≍ (ofSimplex φ s).map e' := by
  refine (cast_heq _ _).trans ?_
  rw [← h]
  change (ofSimplex φ (K.map (objEquiv e'.edge).op s)).map _ ≍ _
  rw [ofSimplex_map]
  refine (ofSimplex φ s).map_heq ?_
  ext i
  fin_cases i <;> rfl

section Triangle

variable {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g)

variable {t} in
/-- The type of the 2-cell on a triangle, read off from any simplex that contains it. -/
theorem comp_type_eq {n : ℕ} (s : K _⦋n⦌) {x' y' z' : Δ[n] _⦋0⦌} {e' : Edge x' y'} {f' : Edge y' z'}
    {g' : Edge x' z'} (t' : Edge.CompStruct e' f' g')
    (h : (t'.map (SSet.yonedaEquiv.symm s)).simplex = t.simplex) :
    ((ofSimplex φ s).map e' ≫ (ofSimplex φ s).map f' ≅ (ofSimplex φ s).map g') =
      (mapOfHom φ e ≫ mapOfHom φ f ≅ mapOfHom φ g) :=
  iso_congr (ofSimplex_obj φ s _ (src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h))).symm
    (ofSimplex_obj φ s _ (tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h))).symm
    (ofSimplex_obj φ s _ (tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq h))).symm
    (mapOfHom_heq φ s _ (edge₀₁_eq_of_simplex_eq h)).symm
    (mapOfHom_heq φ s _ (edge₁₂_eq_of_simplex_eq h)).symm
    (mapOfHom_heq φ s _ (edge₀₂_eq_of_simplex_eq h)).symm

/-- The 2-cell on a triangle. -/
def compOfHom : mapOfHom φ e ≫ mapOfHom φ f ≅ mapOfHom φ g :=
  cast (comp_type_eq φ t.simplex triangle₂ (map_triangle₂ t))
    ((ofSimplex φ t.simplex).comp triangle₂)

variable {t} in
/-- The 2-cell on a triangle, read off from any simplex that contains it. -/
theorem compOfHom_heq {n : ℕ} (s : K _⦋n⦌) {x' y' z' : Δ[n] _⦋0⦌} {e' : Edge x' y'}
    {f' : Edge y' z'} {g' : Edge x' z'} (t' : Edge.CompStruct e' f' g')
    (h : (t'.map (SSet.yonedaEquiv.symm s)).simplex = t.simplex) :
    compOfHom φ t ≍ (ofSimplex φ s).comp t' := by
  refine (cast_heq _ _).trans ?_
  rw [← h]
  change (ofSimplex φ (K.map (objEquiv t'.simplex).op s)).comp _ ≍ _
  rw [ofSimplex_map]
  refine (ofSimplex φ s).comp_heq ?_
  ext i
  fin_cases i <;> rfl

end Triangle

/-- The diagram that a map to the Duskin nerve is. -/
def ofHom : Diagram K B where
  obj x := (ofSimplex φ x).obj (obj₀Equiv.symm 0)
  map := mapOfHom φ
  comp := compOfHom φ
  map_id x := eq_of_heq ((mapOfHom_heq φ x (.id (obj₀Equiv.symm 0)) (by
    rw [Edge.map_id, yonedaEquiv_symm_vertex])).trans (heq_of_eq ((ofSimplex φ x).map_id _)))
  comp_idComp e := by
    have h : ((Edge.CompStruct.idComp edge₁).map (SSet.yonedaEquiv.symm e.edge)).simplex =
        (Edge.CompStruct.idComp e).simplex :=
      (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e.edge) _ _).trans
        (congrArg (K.σ 0) (map_edge₁ e))
    exact hom_eq_leftUnitor_of_heq (ofSimplex_obj φ e.edge _ (src_eq_of_edge_eq (map_edge₁ e)))
      (ofSimplex_obj φ e.edge _ (tgt_eq_of_edge_eq (map_edge₁ e)))
      (mapOfHom_heq φ e.edge _ (edge₀₁_eq_of_simplex_eq h)) (mapOfHom_heq φ e.edge _ (map_edge₁ e))
      (compOfHom_heq φ e.edge _ h) ((ofSimplex φ e.edge).comp_idComp edge₁)
  comp_compId e := by
    have h : ((Edge.CompStruct.compId edge₁).map (SSet.yonedaEquiv.symm e.edge)).simplex =
        (Edge.CompStruct.compId e).simplex :=
      (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e.edge) _ _).trans
        (congrArg (K.σ 1) (map_edge₁ e))
    exact hom_eq_rightUnitor_of_heq (ofSimplex_obj φ e.edge _ (src_eq_of_edge_eq (map_edge₁ e)))
      (ofSimplex_obj φ e.edge _ (tgt_eq_of_edge_eq (map_edge₁ e)))
      (mapOfHom_heq φ e.edge _ (edge₁₂_eq_of_simplex_eq h)) (mapOfHom_heq φ e.edge _ (map_edge₁ e))
      (compOfHom_heq φ e.edge _ h) ((ofSimplex φ e.edge).comp_compId edge₁)
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := by
    have h01 : (0 : Fin 4) ≤ 1 := by decide
    have h12 : (1 : Fin 4) ≤ 2 := by decide
    have h23 : (2 : Fin 4) ≤ 3 := by decide
    have h₀' : ((stdTriangle h12 h23).map (SSet.yonedaEquiv.symm s)).simplex = t₀.simplex :=
      (yonedaEquiv_symm_face s 0 (by ext i; fin_cases i <;> rfl)).trans h₀
    have h₁' : ((stdTriangle (h01.trans h12) h23).map (SSet.yonedaEquiv.symm s)).simplex =
        t₁.simplex :=
      (yonedaEquiv_symm_face s 1 (by ext i; fin_cases i <;> rfl)).trans h₁
    have h₂' : ((stdTriangle h01 (h12.trans h23)).map (SSet.yonedaEquiv.symm s)).simplex =
        t₂.simplex :=
      (yonedaEquiv_symm_face s 2 (by ext i; fin_cases i <;> rfl)).trans h₂
    have h₃' : ((stdTriangle h01 h12).map (SSet.yonedaEquiv.symm s)).simplex = t₃.simplex :=
      (yonedaEquiv_symm_face s 3 (by ext i; fin_cases i <;> rfl)).trans h₃
    exact comp_assoc_of_heq
      (ofSimplex_obj φ s _ (src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h₃')))
      (ofSimplex_obj φ s _ (tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h₃')))
      (ofSimplex_obj φ s _ (tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq h₃')))
      (ofSimplex_obj φ s _ (tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq h₀')))
      (mapOfHom_heq φ s _ (edge₀₁_eq_of_simplex_eq h₃'))
      (mapOfHom_heq φ s _ (edge₁₂_eq_of_simplex_eq h₃'))
      (mapOfHom_heq φ s _ (edge₁₂_eq_of_simplex_eq h₀'))
      (mapOfHom_heq φ s _ (edge₀₂_eq_of_simplex_eq h₃'))
      (mapOfHom_heq φ s _ (edge₀₂_eq_of_simplex_eq h₀'))
      (mapOfHom_heq φ s _ (edge₀₂_eq_of_simplex_eq h₁')) (compOfHom_heq φ s _ h₀')
      (compOfHom_heq φ s _ h₁') (compOfHom_heq φ s _ h₂') (compOfHom_heq φ s _ h₃')
      ((ofSimplex φ s).comp_assoc (stdTriangle h12 h23) (stdTriangle (h01.trans h12) h23)
        (stdTriangle h01 (h12.trans h23)) (stdTriangle h01 h12) (SSet.yonedaEquiv (𝟙 _))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl))

/-- The diagrams of shape `K` in a bicategory are the maps from `K` to its Duskin nerve. -/
def homEquiv : Diagram K B ≃ (K ⟶ duskinNerve B) where
  toFun := toHom
  invFun := ofHom
  left_inv X := ext_heq (fun x => congrArg X.obj (yonedaEquiv_symm_vertex x))
    (fun e => (mapOfHom_heq (toHom X) e.edge _ (map_edge₁ e)).trans (X.map_heq (map_edge₁ e)))
    fun t => (compOfHom_heq (toHom X) t.simplex _ (map_triangle₂ t)).trans
      (X.comp_heq (map_triangle₂ t))
  right_inv φ := by
    ext ⟨n⟩ s
    exact ext_heq (fun x => ofSimplex_obj φ (n := n.len) s x rfl)
      (fun e => mapOfHom_heq φ (n := n.len) s e rfl) fun t => compOfHom_heq φ (n := n.len) s t rfl

end Diagram

end Published2.DuskinNerve
