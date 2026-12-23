/-
The monoidal category of the parts of coloured graphs on the sphere.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation

/-!
# The parts of coloured graphs on the sphere

Two parts of a drawing with the same ends below and above are the same part of a graph when each
may replace the other in every drawing without changing its graph on the sphere. The rows of ends
with the parts of graphs between them form a monoidal category, with rows side by side as tensor
products. The two ends of a strand are dual to each other, on either side, by its turning points.
So the identities of monoidal categories with duals give isotopies of graphs.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

/-- A layer between equal rows. -/
theorem drawingLayer_eq {p p' : List (L × Bool)} {x : DrawingPiece obj X}
    {q q' a a' b b' : List (L × Bool)} (hp : p = p') (hq : q = q') (ha' : a = a') (hb' : b = b')
    (ha : p ++ (pieceDom K x ++ q) = a) (hb : p ++ (pieceCod K x ++ q) = b) :
    drawingLayer K p x q a b ha hb = eqToHom (congrArg (drawingRow K) ha') ≫
      drawingLayer K p' x q' a' b' (by rw [← hp, ← hq, ← ha', ha]) (by rw [← hp, ← hq, ← hb', hb]) ≫
      eqToHom (congrArg (drawingRow K) hb'.symm) := by
  subst hp hq ha' hb'
  simp

/-- Strands on the right twice. -/
theorem rightStrands_comp_rightStrands (b c : List (L × Bool)) :
    rightStrands b ⋙ rightStrands c =
      (rightStrands (b ++ c) : Drawings K ⥤ Drawings K) :=
  Paths.ext_functor (funext fun a => List.append_assoc a b c) fun _ _ l =>
    drawingLayer_eq K rfl (List.append_assoc _ b c) (List.append_assoc _ b c)
      (List.append_assoc _ b c) (rightStrandsHom c (rightStrandsHom b l)).2.1
      (rightStrandsHom c (rightStrandsHom b l)).2.2

/-- Strands on the left twice. -/
theorem leftStrands_comp_leftStrands (a b : List (L × Bool)) :
    leftStrands b ⋙ leftStrands a =
      (leftStrands (a ++ b) : Drawings K ⥤ Drawings K) :=
  Paths.ext_functor (funext fun c => (List.append_assoc a b c).symm) fun _ _ l =>
    drawingLayer_eq K (List.append_assoc a b _).symm rfl (List.append_assoc a b _).symm
      (List.append_assoc a b _).symm (leftStrandsHom a (leftStrandsHom b l)).2.1
      (leftStrandsHom a (leftStrandsHom b l)).2.2

/-- Strands on the left and on the right. -/
theorem leftStrands_comp_rightStrands (a c : List (L × Bool)) :
    leftStrands a ⋙ rightStrands c =
      (rightStrands c ⋙ leftStrands a : Drawings K ⥤ Drawings K) :=
  Paths.ext_functor (funext fun b => List.append_assoc a b c) fun _ _ l =>
    drawingLayer_eq K rfl rfl (List.append_assoc a _ c) (List.append_assoc a _ c)
      (rightStrandsHom c (leftStrandsHom a l)).2.1 (rightStrandsHom c (leftStrandsHom a l)).2.2

/-- No strands on the right. -/
theorem rightStrands_nil : rightStrands [] = 𝟭 (Drawings K) :=
  Paths.ext_functor (funext fun a => List.append_nil a) fun _ _ l =>
    drawingLayer_eq K rfl (List.append_nil _) (List.append_nil _) (List.append_nil _)
      (rightStrandsHom [] l).2.1 (rightStrandsHom [] l).2.2

/-- No strands on the left. -/
theorem leftStrands_nil : leftStrands [] = 𝟭 (Drawings K) :=
  Paths.ext_functor (funext fun _ => rfl) fun _ _ l =>
    drawingLayer_eq K rfl rfl rfl rfl l.2.1 l.2.2

variable [PivotalCategoryB C]

/-- Two parts of drawings are the same part of a graph when each may replace the other in every
drawing. -/
def partSetoid (a b : List (L × Bool)) : Setoid (drawingRow K a ⟶ drawingRow K b) where
  r d d' := ∀ D D', DifferBy K D D' d d' → Quot.mk (SphereMove K) D = Quot.mk (SphereMove K) D'
  iseqv :=
    { refl := by
        rintro d D D' ⟨p, q, pre, post, rfl, rfl⟩
        rfl
      symm := by
        rintro d d' h D D' ⟨p, q, pre, post, hD, hD'⟩
        exact (h D' D ⟨p, q, pre, post, hD', hD⟩).symm
      trans := by
        rintro d d' d'' h h' D D' ⟨p, q, pre, post, hD, hD'⟩
        exact (h D _ ⟨p, q, pre, post, hD, rfl⟩).trans (h' _ D' ⟨p, q, pre, post, rfl, hD'⟩) }

variable {K}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] in
private theorem comp_left_aux {P Q R S T : C} {pre : P ⟶ Q} {f : Q ⟶ R} {g : R ⟶ S} {post : S ⟶ T}
    {h : Q ⟶ S} (e : h = f ≫ g) : pre ≫ h ≫ post = pre ≫ f ≫ g ≫ post := by
  simp [e]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] in
private theorem comp_right_aux {P Q R S T : C} {pre : P ⟶ Q} {f : Q ⟶ R} {g : R ⟶ S} {post : S ⟶ T}
    {h : Q ⟶ S} (e : h = f ≫ g) : pre ≫ h ≫ post = (pre ≫ f) ≫ g ≫ post := by
  simp [e]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] in
private theorem comp_conj_aux {P Q R S Q' R' : C} {pre : P ⟶ Q} {post : R ⟶ S} {a : Q ⟶ Q'}
    {f : Q' ⟶ R'} {b : R' ⟶ R} {h : Q ⟶ R} (e : h = a ≫ f ≫ b) :
    pre ≫ h ≫ post = (pre ≫ a) ≫ f ≫ b ≫ post := by
  simp [e]

/-- Composites of the same parts are the same part. -/
theorem partSetoid_comp {a b c : List (L × Bool)} {d d' : drawingRow K a ⟶ drawingRow K b}
    {e e' : drawingRow K b ⟶ drawingRow K c} (hd : partSetoid K a b d d')
    (he : partSetoid K b c e e') : partSetoid K a c (d ≫ e) (d' ≫ e') := by
  rintro D D' ⟨p, q, pre, post, hD, hD'⟩
  have h := fun {d : drawingRow K a ⟶ drawingRow K b} {e : drawingRow K b ⟶ drawingRow K c} =>
    (rightStrands q ⋙ leftStrands p).map_comp d e
  exact (hd D (pre ≫ (leftStrands p).map ((rightStrands q).map (d' ≫ e)) ≫ post)
    ⟨p, q, pre, (leftStrands p).map ((rightStrands q).map e) ≫ post, hD.trans (comp_left_aux h),
      comp_left_aux h⟩).trans
    (he _ D' ⟨p, q, pre ≫ (leftStrands p).map ((rightStrands q).map d'), post, comp_right_aux h,
      hD'.trans (comp_right_aux h)⟩)

/-- The same parts beside strands on the left are the same part. -/
theorem partSetoid_leftStrands (r : List (L × Bool)) {a b : List (L × Bool)}
    {d d' : drawingRow K a ⟶ drawingRow K b} (hd : partSetoid K a b d d') :
    partSetoid K (r ++ a) (r ++ b) ((leftStrands r).map d) ((leftStrands r).map d') := by
  rintro D D' ⟨p, q, pre, post, hD, hD'⟩
  have h : leftStrands r ⋙ rightStrands q ⋙ leftStrands p =
      (rightStrands q ⋙ leftStrands (p ++ r) : Drawings K ⥤ Drawings K) := by
    rw [← Functor.assoc, leftStrands_comp_rightStrands, Functor.assoc,
      leftStrands_comp_leftStrands]
  exact hd D D' ⟨p ++ r, q, pre ≫ eqToHom (Functor.congr_obj h a),
    eqToHom (Functor.congr_obj h b).symm ≫ post,
    hD.trans (comp_conj_aux (Functor.congr_hom h d)),
    hD'.trans (comp_conj_aux (Functor.congr_hom h d'))⟩

/-- The same parts beside strands on the right are the same part. -/
theorem partSetoid_rightStrands (r : List (L × Bool)) {a b : List (L × Bool)}
    {d d' : drawingRow K a ⟶ drawingRow K b} (hd : partSetoid K a b d d') :
    partSetoid K (a ++ r) (b ++ r) ((rightStrands r).map d) ((rightStrands r).map d') := by
  rintro D D' ⟨p, q, pre, post, hD, hD'⟩
  have h : rightStrands r ⋙ rightStrands q ⋙ leftStrands p =
      (rightStrands (r ++ q) ⋙ leftStrands p : Drawings K ⥤ Drawings K) := by
    rw [← Functor.assoc, rightStrands_comp_rightStrands]
  exact hd D D' ⟨p, r ++ q, pre ≫ eqToHom (Functor.congr_obj h a),
    eqToHom (Functor.congr_obj h b).symm ≫ post,
    hD.trans (comp_conj_aux (Functor.congr_hom h d)),
    hD'.trans (comp_conj_aux (Functor.congr_hom h d'))⟩

variable (K)

/-- The rows of ends, as the objects of the category of the parts of graphs. -/
def GraphParts (_ : X → SignedCoupon obj) : Type t :=
  List (L × Bool)

namespace GraphParts

/-- The rows with the parts of graphs between them form a category. -/
instance category : Category (GraphParts K) where
  Hom a b := _root_.Quotient (partSetoid K a b)
  id a := _root_.Quotient.mk (partSetoid K a a) (𝟙 (drawingRow K a))
  comp {a b c} := _root_.Quotient.map₂ (sa := partSetoid K a b) (sb := partSetoid K b c)
    (sc := partSetoid K a c) (fun d e => d ≫ e) fun _ _ hd _ _ he => partSetoid_comp hd he
  id_comp := by
    rintro a b ⟨d⟩
    exact congrArg (_root_.Quotient.mk (partSetoid K a b)) (Category.id_comp d)
  comp_id := by
    rintro a b ⟨d⟩
    exact congrArg (_root_.Quotient.mk (partSetoid K a b)) (Category.comp_id d)
  assoc := by
    rintro a b c e ⟨d₁⟩ ⟨d₂⟩ ⟨d₃⟩
    exact congrArg (_root_.Quotient.mk (partSetoid K a e)) (Category.assoc d₁ d₂ d₃)

/-- The part of a graph given by a part of a drawing. -/
def part : Drawings K ⥤ GraphParts K where
  obj a := a
  map {a b} d := _root_.Quotient.mk (partSetoid K a b) d
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Rows side by side, with the parts of graphs beside strands. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (GraphParts K) where
  tensorObj a b := List.append a b
  whiskerLeft r {a b} := _root_.Quotient.map (sa := partSetoid K a b)
    (sb := partSetoid K (List.append r a) (List.append r b)) (leftStrands r).map
    fun _ _ h => partSetoid_leftStrands r h
  whiskerRight {a b} f r := _root_.Quotient.map (sa := partSetoid K a b)
    (sb := partSetoid K (List.append a r) (List.append b r)) (rightStrands r).map
    (fun _ _ h => partSetoid_rightStrands r h) f
  tensorUnit := ([] : List (L × Bool))
  associator a b c := eqToIso (List.append_assoc a b c)
  leftUnitor a := Iso.refl a
  rightUnitor a := eqToIso (List.append_nil a)

variable {K}

private theorem comp_whiskerRight' {a b c : GraphParts K} (f : a ⟶ b) (g : b ⟶ c)
    (r : GraphParts K) : (f ≫ g) ▷ r = f ▷ r ≫ g ▷ r := by
  obtain ⟨d⟩ := f
  obtain ⟨e⟩ := g
  exact congrArg (part K).map ((rightStrands r).map_comp d e)

private theorem whiskerLeft_comp' {a b c : GraphParts K} (f : a ⟶ b) (g : b ⟶ c)
    (r : GraphParts K) : r ◁ (f ≫ g) = r ◁ f ≫ r ◁ g := by
  obtain ⟨d⟩ := f
  obtain ⟨e⟩ := g
  exact congrArg (part K).map ((leftStrands r).map_comp d e)

private theorem exchange {a a' b b' : GraphParts K} (f : a ⟶ a') (g : b ⟶ b') :
    f ▷ b ≫ a' ◁ g = a ◁ g ≫ f ▷ b' := by
  obtain ⟨d⟩ := f
  obtain ⟨e⟩ := g
  exact _root_.Quotient.sound (s := partSetoid K (List.append a b) (List.append a' b'))
    fun D D' h => Quot.sound (.inl ⟨a, a', b, b', d, e, h⟩)

private theorem eqToHom_whiskerRight' {a b : GraphParts K} (h : a = b) (r : GraphParts K) :
    eqToHom h ▷ r = eqToHom (congrArg (· ⊗ r) h) := by
  subst h
  exact congrArg (part K).map ((rightStrands r).map_id a)

private theorem whiskerLeft_eqToHom' {a b : GraphParts K} (h : a = b) (r : GraphParts K) :
    r ◁ eqToHom h = eqToHom (congrArg (r ⊗ ·) h) := by
  subst h
  exact congrArg (part K).map ((leftStrands r).map_id a)

private theorem tensor_assoc (a b c : GraphParts K) : (a ⊗ b) ⊗ c = a ⊗ (b ⊗ c) :=
  List.append_assoc a b c

private theorem tensor_unit (a : GraphParts K) : a ⊗ 𝟙_ (GraphParts K) = a :=
  List.append_nil a

private theorem unit_tensor (a : GraphParts K) : 𝟙_ (GraphParts K) ⊗ a = a :=
  rfl

private theorem associator_hom (a b c : GraphParts K) :
    (α_ a b c).hom = eqToHom (tensor_assoc a b c) :=
  rfl

private theorem leftUnitor_hom (a : GraphParts K) : (λ_ a).hom = eqToHom (unit_tensor a) :=
  rfl

private theorem rightUnitor_hom (a : GraphParts K) : (ρ_ a).hom = eqToHom (tensor_unit a) :=
  rfl

private theorem part_map_congr {F G : Drawings K ⥤ Drawings K} (h : F = G) {a b : Drawings K}
    (d : a ⟶ b) : (part K).map (F.map d) ≫
        eqToHom (congrArg (part K).obj (Functor.congr_obj h b)) =
      eqToHom (congrArg (part K).obj (Functor.congr_obj h a)) ≫ (part K).map (G.map d) := by
  subst h
  simp

private theorem whiskerRight_whiskerRight {a b : GraphParts K} (f : a ⟶ b) (r s : GraphParts K) :
    f ▷ r ▷ s ≫ (α_ b r s).hom = (α_ a r s).hom ≫ f ▷ (r ⊗ s) := by
  obtain ⟨d⟩ := f
  exact part_map_congr (rightStrands_comp_rightStrands K r s) d

private theorem whiskerLeft_whiskerRight {a b : GraphParts K} (f : a ⟶ b) (r s : GraphParts K) :
    (r ◁ f) ▷ s ≫ (α_ r b s).hom = (α_ r a s).hom ≫ r ◁ f ▷ s := by
  obtain ⟨d⟩ := f
  exact part_map_congr (leftStrands_comp_rightStrands K r s) d

private theorem tensor_whiskerLeft' {a b : GraphParts K} (f : a ⟶ b) (r s : GraphParts K) :
    (r ⊗ s) ◁ f ≫ (α_ r s b).hom = (α_ r s a).hom ≫ r ◁ s ◁ f := by
  obtain ⟨d⟩ := f
  exact part_map_congr (leftStrands_comp_leftStrands K r s).symm d

private theorem whiskerRight_unit {a b : GraphParts K} (f : a ⟶ b) :
    f ▷ 𝟙_ (GraphParts K) ≫ (ρ_ b).hom = (ρ_ a).hom ≫ f := by
  obtain ⟨d⟩ := f
  exact part_map_congr (rightStrands_nil K) d

private theorem unit_whiskerLeft {a b : GraphParts K} (f : a ⟶ b) :
    𝟙_ (GraphParts K) ◁ f ≫ (λ_ b).hom = (λ_ a).hom ≫ f := by
  obtain ⟨d⟩ := f
  exact part_map_congr (leftStrands_nil K) d

/-- The parts of graphs form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (GraphParts K) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id a b := by
    change 𝟙 a ▷ b ≫ a ◁ 𝟙 b = _
    rw [← eqToHom_refl a rfl, eqToHom_whiskerRight', ← eqToHom_refl b rfl, whiskerLeft_eqToHom']
    simp
  tensorHom_comp_tensorHom {a₁ b₁ c₁ a₂ b₂ c₂} f₁ f₂ g₁ g₂ := by
    change (f₁ ▷ a₂ ≫ b₁ ◁ f₂) ≫ g₁ ▷ b₂ ≫ c₁ ◁ g₂ = (f₁ ≫ g₁) ▷ a₂ ≫ c₁ ◁ (f₂ ≫ g₂)
    rw [comp_whiskerRight', whiskerLeft_comp', Category.assoc, Category.assoc, ← reassoc_of%
      exchange]
  whiskerLeft_id a b := whiskerLeft_eqToHom' rfl a
  id_whiskerRight a b := eqToHom_whiskerRight' rfl b
  associator_naturality {a₁ a₂ a₃ b₁ b₂ b₃} f₁ f₂ f₃ := by
    change ((f₁ ▷ a₂ ≫ b₁ ◁ f₂) ▷ a₃ ≫ (b₁ ⊗ b₂) ◁ f₃) ≫ (α_ b₁ b₂ b₃).hom =
      (α_ a₁ a₂ a₃).hom ≫ f₁ ▷ (a₂ ⊗ a₃) ≫ b₁ ◁ (f₂ ▷ a₃ ≫ b₂ ◁ f₃)
    rw [comp_whiskerRight', whiskerLeft_comp', Category.assoc, Category.assoc,
      tensor_whiskerLeft', reassoc_of% whiskerLeft_whiskerRight f₂ b₁ a₃,
      reassoc_of% whiskerRight_whiskerRight f₁ a₂ a₃]
  leftUnitor_naturality f := unit_whiskerLeft f
  rightUnitor_naturality f := whiskerRight_unit f
  pentagon a b c d := by
    simp only [associator_hom, eqToHom_whiskerRight', whiskerLeft_eqToHom', eqToHom_trans]
  triangle a b := by
    simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, eqToHom_whiskerRight',
      whiskerLeft_eqToHom', eqToHom_trans]

end GraphParts

end CategoryTheory.PivotalCategoryB
