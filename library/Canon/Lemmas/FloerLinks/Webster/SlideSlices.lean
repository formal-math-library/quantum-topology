/-
A strand slides over a cup and a cap in the diagrams of coloured ribbon tangles.
-/
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing

/-!
# Slides of diagrams

Slices at neighbouring places are graphs of three ends between the same strands, up to
rebracketings, so the naturality of the braiding of ribbon graphs gives the slides: a cup
followed by the crossings of a strand with both of its legs is the cup on the other side of the
strand, and the same for a cap.

## Main definitions

* `FloerLinks.Webster.IsBeside`: a graph is another one between strands, up to rebracketings.

## Main results

* `FloerLinks.Webster.tangleClass_slide_cap`: the slide over a cap.
* `FloerLinks.Webster.tangleClass_slide_cup`: the slide over a cup.
-/

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A graph is another one between strands, up to rebracketings. -/
def IsBeside (A B : GraphCat V) {X Y Z W : GraphCat V} (g : X ⟶ Y) (h : Z ⟶ W) : Prop :=
  ∃ (a : asWord Z ⟶ asWord (A ⊗ (X ⊗ B))) (b : asWord (A ⊗ (Y ⊗ B)) ⟶ asWord W),
    h = structHom a ≫ A ◁ g ▷ B ≫ structHom b

/-- A rebracketing with strands on its left is a rebracketing. -/
theorem whiskerLeft_structHom (A : GraphCat V) {X Y : GraphCat V} (t : asWord X ⟶ asWord Y) :
    A ◁ structHom t = structHom (X := A ⊗ X) (Y := A ⊗ Y) (asWord A ◁ t) :=
  (GraphCat.rebracket_whiskerLeft A t).symm

/-- A rebracketing with strands on its right is a rebracketing. -/
theorem whiskerRight_structHom (B : GraphCat V) {X Y : GraphCat V} (t : asWord X ⟶ asWord Y) :
    structHom t ▷ B = structHom (X := X ⊗ B) (Y := Y ⊗ B) (t ▷ asWord B) :=
  (GraphCat.rebracket_whiskerRight t B).symm

/-- Graphs between the same strands compose. -/
theorem IsBeside.comp {A B X Y X' Y' Z W W' : GraphCat V} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    {h : Z ⟶ W} {h' : W ⟶ W'} (hg : IsBeside A B g h) (hg' : IsBeside A B g' h')
    (t : asWord Y ⟶ asWord X') : IsBeside A B (g ≫ structHom t ≫ g') (h ≫ h') := by
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨a', b', rfl⟩ := hg'
  refine ⟨a, b', ?_⟩
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whiskerRight_structHom, whiskerLeft_structHom, Category.assoc]
  rw [← Category.assoc (structHom b), ← structHom_comp,
    Subsingleton.elim (b ≫ a') (asWord A ◁ (t ▷ asWord B))]

/-- Equal graphs between the same strands are equal. -/
theorem IsBeside.eq {A B X Y X' Y' Z W : GraphCat V} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    {h h' : Z ⟶ W} (hg : IsBeside A B g h) (hg' : IsBeside A B g' h')
    (s : asWord X' ⟶ asWord X) (e : asWord Y ⟶ asWord Y')
    (heq : g' = structHom s ≫ g ≫ structHom e) : h = h' := by
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨a', b', rfl⟩ := hg'
  subst heq
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whiskerRight_structHom, whiskerLeft_structHom, Category.assoc]
  rw [← Category.assoc (structHom a'), ← structHom_comp, ← structHom_comp,
    Subsingleton.elim (_ ≫ b') b, Subsingleton.elim (a' ≫ _) a]

/-- A slice is its graph between the rows beside it, in any bracketing of these rows. -/
theorem isBeside_slice {K K' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) {A B : GraphCat V}
    (l : asWord (graphRow L) ⟶ asWord A) (r : asWord (graphRow R) ⟶ asWord B) :
    IsBeside A B f (slice f hK hK') := by
  subst hK hK'
  let l₀ : listRow L ⟶ asWord A := l
  let r₀ : listRow R ⟶ asWord B := r
  let il : asWord A ⟶ asWord (graphRow L) := inv l₀
  let ir : asWord B ⟶ asWord (graphRow R) := inv r₀
  refine ⟨(splitRow L (M ++ R) ≫ listRow L ◁ splitRow M R) ≫ (l ⊗ₘ (𝟙 (listRow M) ⊗ₘ r)),
    (il ⊗ₘ (𝟙 (listRow M') ⊗ₘ ir)) ≫ (listRow L ◁ joinRow M' R) ≫ joinRow L (M' ++ R), ?_⟩
  have move : graphRow L ◁ f ▷ graphRow R =
      (structHom l ⊗ₘ (𝟙 (graphRow M) ⊗ₘ structHom r)) ≫ A ◁ f ▷ B ≫
        (structHom il ⊗ₘ (𝟙 (graphRow M') ⊗ₘ structHom ir)) := by
    simp only [← id_tensorHom, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, structHom_loop]
  rw [slice_self, place_eq_structHom]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_structHom, Category.assoc, move]
  simp only [← structHom_id, ← structHom_tensor]
  simp only [← structHom_comp, ← Category.assoc]

/-- A slice as a graph with one end on its left, between the other strands. -/
theorem isBeside_slice_left {K K' L R M M' : List (V × Bool)} (e : V × Bool)
    (f : graphRow M ⟶ graphRow M') (hK : K = (L ++ [e]) ++ (M ++ R))
    (hK' : K' = (L ++ [e]) ++ (M' ++ R)) :
    IsBeside (graphRow L) (graphRow R) (graphRow [e] ◁ f) (slice f hK hK') := by
  obtain ⟨a, b, h⟩ := isBeside_slice f hK hK' (A := graphRow L ⊗ graphRow [e]) (B := graphRow R)
    (splitRow L [e]) (𝟙 _)
  have hα : (graphRow L ⊗ graphRow [e]) ◁ f ▷ graphRow R =
      ((α_ _ _ _).hom ≫ graphRow L ◁ (α_ _ _ _).inv) ≫
        graphRow L ◁ (graphRow [e] ◁ f) ▷ graphRow R ≫
        (graphRow L ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) := by simp
  refine ⟨a ≫ (α_ (listRow L) (listRow [e]) (asWord (graphRow M ⊗ graphRow R))).hom ≫
      listRow L ◁ (α_ (listRow [e]) (listRow M) (listRow R)).inv,
    (listRow L ◁ (α_ (listRow [e]) (listRow M') (listRow R)).hom ≫
      (α_ (listRow L) (listRow [e]) (asWord (graphRow M' ⊗ graphRow R))).inv) ≫ b, ?_⟩
  rw [h, hα]
  repeat erw [structHom_comp]
  erw [← whiskerLeft_structHom, ← whiskerLeft_structHom]
  repeat erw [Category.assoc]
  rfl

/-- A slice as a graph with one end on its right, between the other strands. -/
theorem isBeside_slice_right {K K' L R M M' : List (V × Bool)} (e : V × Bool)
    (f : graphRow M ⟶ graphRow M') (hK : K = L ++ (M ++ ([e] ++ R)))
    (hK' : K' = L ++ (M' ++ ([e] ++ R))) :
    IsBeside (graphRow L) (graphRow R) (f ▷ graphRow [e]) (slice f hK hK') := by
  obtain ⟨a, b, h⟩ := isBeside_slice f hK hK' (A := graphRow L) (B := graphRow [e] ⊗ graphRow R)
    (𝟙 _) (splitRow [e] R)
  have hα : graphRow L ◁ f ▷ (graphRow [e] ⊗ graphRow R) =
      graphRow L ◁ (α_ _ _ _).inv ≫ graphRow L ◁ (f ▷ graphRow [e]) ▷ graphRow R ≫
        graphRow L ◁ (α_ _ _ _).hom := by simp
  refine ⟨a ≫ listRow L ◁ (α_ (listRow M) (listRow [e]) (listRow R)).inv,
    (listRow L ◁ (α_ (listRow M') (listRow [e]) (listRow R)).hom) ≫ b, ?_⟩
  rw [h, hα]
  repeat erw [structHom_comp]
  erw [← whiskerLeft_structHom, ← whiskerLeft_structHom]
  repeat erw [Category.assoc]
  rfl

/-- A slice followed by an identification of rows is the slice. -/
theorem slice_eqToHom {K K' K'' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) (h : K' = K'') :
    slice f hK hK' ≫ eqToHom (congrArg graphRow h) = slice f hK (h.symm.trans hK') := by
  subst h
  simp

/-- A morphism is its conjugate conjugated back. -/
theorem eq_cancel {C : Type*} [Category C] {A A' B B' : C} (a : A ≅ A') (b : B ≅ B')
    (f : A ⟶ B) : f = a.hom ≫ (a.inv ≫ f ≫ b.hom) ≫ b.inv := by
  simp

/-- The last of five steps and what follows it. -/
theorem regroup {C : Type*} [Category C] {A B B₁ B₂ B₃ B₄ B₅ B₆ D : C} (p : A ⟶ B)
    (a : B ⟶ B₁) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃) (d : B₃ ⟶ B₄) (e : B₄ ⟶ B₅) (q : B₅ ⟶ B₆)
    (q' : B₆ ⟶ D) :
    p ≫ (a ≫ b ≫ c ≫ d ≫ e ≫ q) ≫ q' = p ≫ (a ≫ b ≫ c ≫ d ≫ e) ≫ q ≫ q' := by
  simp

/-- The first of five steps and what precedes it. -/
theorem regroup' {C : Type*} [Category C] {A B B₁ B₂ B₃ B₄ B₅ B₆ D : C} (p : A ⟶ B)
    (q : B ⟶ B₁) (a : B₁ ⟶ B₂) (b : B₂ ⟶ B₃) (c : B₃ ⟶ B₄) (d : B₄ ⟶ B₅) (e : B₅ ⟶ B₆)
    (q' : B₆ ⟶ D) :
    p ≫ (q ≫ a ≫ b ≫ c ≫ d ≫ e) ≫ q' = (p ≫ q) ≫ (a ≫ b ≫ c ≫ d ≫ e) ≫ q' := by
  simp

/-- A strand crossing both legs of a cup is free of it. -/
theorem cup_fork {a b : V × Bool} (x : V × Bool) (f : graphRow [] ⟶ graphRow [a, b]) :
    (ρ_ (graphRow [x])).inv ≫ graphRow [x] ◁ f ≫
        (α_ (graphRow [x]) (graphRow [a]) (graphRow [b])).inv ≫
          GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of a)) ▷ graphRow [b] ≫
            (α_ (graphRow [a]) (graphRow [x]) (graphRow [b])).hom ≫
              graphRow [a] ◁ GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of b)) =
      (λ_ (graphRow [x])).inv ≫ f ▷ graphRow [x] ≫
        (α_ (graphRow [a]) (graphRow [b]) (graphRow [x])).hom := by
  have key : ∀ f : 𝟙_ (Row V) ⟶ endRow a ⊗ endRow b,
      (ρ_ (endRow x)).inv ≫ endRow x ◁ f ≫ (α_ _ _ _).inv ≫
          (β_ (endRow x) (endRow a)).hom ▷ endRow b ≫ (α_ _ _ _).hom ≫
            endRow a ◁ (β_ (endRow x) (endRow b)).hom =
        (λ_ (endRow x)).inv ≫ f ▷ endRow x ≫ (α_ _ _ _).hom := fun f => by
    have h := BraidedCategory.braiding_naturality_right (endRow x) f
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    have h' := congrArg (fun z => (ρ_ (endRow x)).inv ≫ z ≫
      (α_ (endRow a) (endRow b) (endRow x)).hom) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'
  exact key f

/-- Crossing both legs of a cap and closing it is closing it, in any place. -/
theorem slice_cap_fork {K K₁ K₂ K' L R : List (V × Bool)} {a b x : V × Bool}
    (f : graphRow [a, b] ⟶ graphRow [])
    (h₀ : K = (L ++ [a]) ++ ([b, x] ++ R)) (h₁ : K₁ = (L ++ [a]) ++ ([x, b] ++ R))
    (h₁' : K₁ = L ++ ([a, x] ++ ([b] ++ R))) (h₂ : K₂ = L ++ ([x, a] ++ ([b] ++ R)))
    (h₂' : K₂ = (L ++ [x]) ++ ([a, b] ++ R)) (h₃ : K' = (L ++ [x]) ++ ([] ++ R))
    (h₀' : K = L ++ ([a, b] ++ ([x] ++ R))) (h₃' : K' = L ++ ([] ++ ([x] ++ R))) :
    slice (M := [b, x]) (M' := [x, b])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of b) (.of x))) h₀ h₁ ≫
      slice (M := [a, x]) (M' := [x, a])
          (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of x))) h₁' h₂ ≫
        slice f h₂' h₃ = slice f h₀' h₃' := by
  refine ((isBeside_slice_left a _ h₀ h₁).comp ((isBeside_slice_right b _ h₁' h₂).comp
    (isBeside_slice_left x f h₂' h₃) ?t₂) ?t₁).eq (isBeside_slice_right x f h₀' h₃') ?s ?e ?_
  case t₁ => exact (α_ (listRow [a]) (listRow [x]) (listRow [b])).inv
  case t₂ => exact (α_ (listRow [x]) (listRow [a]) (listRow [b])).hom
  case s => exact (α_ (listRow [a]) (listRow [b]) (listRow [x])).hom
  case e => exact (ρ_ (listRow [x])).hom ≫ (λ_ (listRow [x])).inv
  refine (eq_cancel (α_ (graphRow [a]) (graphRow [b]) (graphRow [x]))
    (λ_ (graphRow [x])) _).trans ?_
  erw [← cap_fork x f]
  refine (regroup _ _ _ _ _ _ _ _).trans ?_
  erw [structHom_comp]
  rfl

/-- Opening a cup and crossing both its legs is opening it, in any place. -/
theorem slice_cup_fork {K K₁ K₂ K' L R : List (V × Bool)} {a b x : V × Bool}
    (f : graphRow [] ⟶ graphRow [a, b])
    (h₀ : K = (L ++ [x]) ++ ([] ++ R)) (h₁ : K₁ = (L ++ [x]) ++ ([a, b] ++ R))
    (h₁' : K₁ = L ++ ([x, a] ++ ([b] ++ R))) (h₂ : K₂ = L ++ ([a, x] ++ ([b] ++ R)))
    (h₂' : K₂ = (L ++ [a]) ++ ([x, b] ++ R)) (h₃ : K' = (L ++ [a]) ++ ([b, x] ++ R))
    (h₀' : K = L ++ ([] ++ ([x] ++ R))) (h₃' : K' = L ++ ([a, b] ++ ([x] ++ R))) :
    slice f h₀ h₁ ≫
      slice (M := [x, a]) (M' := [a, x])
          (GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of a))) h₁' h₂ ≫
        slice (M := [x, b]) (M' := [b, x])
          (GraphCat.homMk (RibbonDiagramB.crossing (.of x) (.of b))) h₂' h₃ =
      slice f h₀' h₃' := by
  refine ((isBeside_slice_left x f h₀ h₁).comp ((isBeside_slice_right b _ h₁' h₂).comp
    (isBeside_slice_left a _ h₂' h₃) ?t₂) ?t₁).eq (isBeside_slice_right x f h₀' h₃') ?s ?e ?_
  case t₁ => exact (α_ (listRow [x]) (listRow [a]) (listRow [b])).inv
  case t₂ => exact (α_ (listRow [a]) (listRow [x]) (listRow [b])).hom
  case s => exact (λ_ (listRow [x])).hom ≫ (ρ_ (listRow [x])).inv
  case e => exact (α_ (listRow [a]) (listRow [b]) (listRow [x])).inv
  refine (eq_cancel (λ_ (graphRow [x]))
    (α_ (graphRow [a]) (graphRow [b]) (graphRow [x])) _).trans ?_
  erw [← cup_fork x f]
  refine (regroup' _ _ _ _ _ _ _ _).trans ?_
  erw [structHom_comp]
  rfl

section Diagrams

variable {P : Type w} {obj : P → V} {n : ℕ}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Two decompositions of a row around two neighbours in one place agree. -/
theorem split_two_eq {K L R : List (V × Bool)} {a b a' b' : V × Bool} {p : ℕ}
    (h : K = L ++ ([a, b] ++ R)) (hp : p = L.length)
    (h' : K = K.take p ++ ([a', b'] ++ K.drop (p + 2))) :
    K.take p = L ∧ K.drop (p + 2) = R ∧ a' = a ∧ b' = b := by
  subst hp h
  have e₁ : (L ++ ([a, b] ++ R)).take L.length = L := List.take_left
  have e₂ : (L ++ ([a, b] ++ R)).drop (L.length + 2) = R := by simp
  rw [e₁, e₂] at h'
  simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq, List.cons.injEq,
    and_true] at h'
  exact ⟨e₁, e₂, h'.1.symm, h'.2.symm⟩

/-- Crossings of equal ends in equal places are equal. -/
theorem slice_crossing_congr {K K' L R L₁ R₁ : List (V × Bool)} {a b a₁ b₁ : V × Bool}
    (hL : L = L₁) (hR : R = R₁) (ha : a = a₁) (hb : b = b₁)
    (hK : K = L ++ ([a, b] ++ R)) (hK' : K' = L ++ ([b, a] ++ R))
    (hK₁ : K = L₁ ++ ([a₁, b₁] ++ R₁)) (hK₁' : K' = L₁ ++ ([b₁, a₁] ++ R₁)) :
    slice (M := [a, b]) (M' := [b, a])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of b))) hK hK' =
      slice (M := [a₁, b₁]) (M' := [b₁, a₁])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of a₁) (.of b₁))) hK₁ hK₁' := by
  subst hL hR ha hb
  rfl

/-- The class of a positive crossing followed by a diagram, read in any decomposition of the
row around the crossing. -/
theorem exists_tangleClass_positive {m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool}
    (i : Fin (n - 1)) (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s) {L R : List (V × Bool)}
    {a b : V × Bool} (hK : rowList obj r = L ++ ([a, b] ++ R)) (hR : R.length = i) :
    ∃ hK' : rowList obj (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([b, a] ++ R),
      (Diagram.positive r i T).tangleClass obj =
        slice (M := [a, b]) (M' := [b, a])
          (GraphCat.homMk (RibbonDiagramB.crossing (.of a) (.of b))) hK hK' ≫
            T.tangleClass obj := by
  have hi := i.isLt
  have hlen := congrArg List.length hK
  simp [rowList] at hlen
  obtain ⟨e₁, e₂, ea, eb⟩ := split_two_eq hK (p := n - 2 - i) (by omega)
    (rowList_eq_append obj r (n - 2 - i) (KLRAlgebra.hi i) (KLRAlgebra.lo i)
      (by show (i : ℕ) + 1 + _ + 1 = n; omega) (by show (i : ℕ) + _ + 2 = n; omega))
  have hK' : rowList obj (r ∘ ⇑(crossingPerm i)⁻¹) = L ++ ([b, a] ++ R) := by
    rw [rowList_crossingPerm, e₁, e₂, ea, eb]
  exact ⟨hK', congrArg (· ≫ _) (slice_crossing_congr e₁ e₂ ea eb _ _ hK hK')⟩

/-- Caps and cups of equal colours in equal places are equal. -/
theorem slice_arc_congr {K K' L R L₁ R₁ : List (V × Bool)} {c c₁ : V} {b b₁ : Bool}
    (hL : L = L₁) (hR : R = R₁) (hc : c = c₁) (hb : b = b₁)
    (hK : K = L ++ ([(c, !b), (c, b)] ++ R)) (hK' : K' = L ++ ([] ++ R))
    (hK₁ : K = L₁ ++ ([(c₁, !b₁), (c₁, b₁)] ++ R₁)) (hK₁' : K' = L₁ ++ ([] ++ R₁)) :
    slice (capClass c b) hK hK' = slice (capClass c₁ b₁) hK₁ hK₁' ∧
      slice (cupClass c b) hK' hK = slice (cupClass c₁ b₁) hK₁' hK₁ := by
  subst hL hR hc hb
  exact ⟨rfl, rfl⟩

/-- The classes of a cap and of a cup followed by a diagram, read in any decomposition of the
row around the arc. -/
theorem exists_tangleClass_arc {m : ℕ} (r : Fin (n + 2) → P × Bool) {s : Fin m → P × Bool}
    (j : Fin (n + 1)) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    {L R : List (V × Bool)} {c : V} {b : Bool}
    (hK : rowList obj r = L ++ ([(c, !b), (c, b)] ++ R)) (hR : R.length = j) :
    ∃ hK' : rowList obj (r ∘ gapSkip j) = L ++ ([] ++ R),
      (∀ T : Diagram (r ∘ gapSkip j) s, (Diagram.cap r j h T).tangleClass obj =
        slice (capClass c b) hK hK' ≫ T.tangleClass obj) ∧
      ∀ T : Diagram r s, (Diagram.cup r j h T).tangleClass obj =
        slice (cupClass c b) hK' hK ≫ T.tangleClass obj := by
  have hj := j.isLt
  have hlen := congrArg List.length hK
  simp [rowList] at hlen
  obtain ⟨e₁, e₂, -, eb⟩ := split_two_eq hK (p := n - j) (by omega)
    (rowList_eq_append obj r (n - j) j.succ j.castSucc (by simp; omega) (by simp; omega))
  have hK' : rowList obj (r ∘ gapSkip j) = L ++ ([] ++ R) := by
    rw [rowList_gapSkip, e₁, e₂, List.nil_append]
  have ec : obj (r j.castSucc).1 = c := congrArg Prod.fst eb
  have eb' : (r j.castSucc).2 = b := congrArg Prod.snd eb
  exact ⟨hK', fun T => congrArg (· ≫ _) (slice_arc_congr e₁ e₂ ec eb' _ _ hK hK').1,
    fun T => congrArg (· ≫ _) (slice_arc_congr e₁ e₂ ec eb' _ _ hK hK').2⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A row around three neighbours. -/
theorem exists_rowList_three (r : Fin (n + 2) → P × Bool) (p : ℕ) (a b x : Fin (n + 2))
    (ha : (a : ℕ) + p + 1 = n + 2) (hb : (b : ℕ) + p + 2 = n + 2)
    (hx : (x : ℕ) + p + 3 = n + 2) :
    ∃ L R, L.length = p ∧ R.length = (x : ℕ) ∧
      rowList obj r = L ++ ([signed obj (r a), signed obj (r b), signed obj (r x)] ++ R) := by
  have hlen : (rowList obj r).length = n + 2 := List.length_ofFn
  have h₂ : p + 2 < (rowList obj r).length := by omega
  refine ⟨(rowList obj r).take p, (rowList obj r).drop (p + 3), by simp; omega, by simp; omega, ?_⟩
  conv_lhs => rw [rowList_eq_append obj r p a b ha hb, List.drop_eq_getElem_cons h₂]
  simp only [rowList, List.getElem_ofFn, List.cons_append, List.nil_append]
  congr 5
  all_goals (congr 1; ext; simp only [Fin.val_rev]; omega)

/-- Three steps and what follows them. -/
theorem assoc₃ {C : Type*} [Category C] {A B B₁ B₂ D : C} (f : A ⟶ B) (g : B ⟶ B₁)
    (h : B₁ ⟶ B₂) (k : B₂ ⟶ D) : (f ≫ g ≫ h ≫ 𝟙 B₂) ≫ k = f ≫ g ≫ h ≫ k := by
  simp

/-- **A strand slides over a cap**: the cap after the crossings of a strand with both of its
legs is the cap on the other side of the strand. -/
theorem tangleClass_slide_cap (r : Fin (n + 2) → P × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) + 1 = j) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) + 1 = j) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h') (e : ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) ∘ gapSkip j' = r ∘ gapSkip j) :
    (Diagram.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))).tangleClass
          obj ≫ eqToHom (congrArg (rowObj obj) e) =
      (Diagram.cap r j h (.nil _)).tangleClass obj := by
  have hj' := j.isLt
  obtain ⟨L, R, hL, hR, hK⟩ := exists_rowList_three (obj := obj) r (n - j) j.succ j.castSucc
    j'.castSucc (by simp; omega) (by simp; omega) (by simp; omega)
  simp only [Fin.val_castSucc] at hR
  set c := obj (r j.castSucc).1
  set b := (r j.castSucc).2
  set x : V × Bool := signed obj (r j'.castSucc)
  have ha : signed obj (r j.succ) = (c, !b) := by rw [h]
  rw [ha] at hK
  obtain ⟨hK₁, e₁⟩ := exists_tangleClass_positive (obj := obj) r i₁
    (.positive _ i₂ (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))
    (L := L ++ [(c, !b)]) (a := (c, b)) (b := x) (R := R) (by rw [hK]; simp [c, b])
    (by omega)
  obtain ⟨hK₂, e₂⟩ := exists_tangleClass_positive (obj := obj) (r ∘ ⇑(crossingPerm i₁)⁻¹) i₂
    (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))
    (L := L) (a := (c, !b)) (b := x) (R := [(c, b)] ++ R) (by rw [hK₁]; simp)
    (by simp; omega)
  obtain ⟨hK₃, e₃, -⟩ := exists_tangleClass_arc (obj := obj)
    ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h'
    (L := L ++ [x]) (c := c) (b := b) (R := R) (by rw [hK₂]; simp) (by omega)
  obtain ⟨hK₀, e₀, -⟩ := exists_tangleClass_arc (obj := obj) r j h
    (L := L) (c := c) (b := b) (R := [x] ++ R) (by rw [hK]; simp [c, b]) (by simp; omega)
  rw [e₁, e₂, e₃, e₀]
  show (_ ≫ _ ≫ _ ≫ 𝟙 _) ≫ _ = slice _ _ _ ≫ 𝟙 _
  refine (assoc₃ _ _ _ _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  refine (congrArg (fun z => _ ≫ _ ≫ z)
    (slice_eqToHom _ _ _ (congrArg (rowList obj) e))).trans ?_
  exact slice_cap_fork _ _ _ _ _ _ _ _ _

/-- An identification of rows followed by a slice is the slice. -/
theorem eqToHom_slice {K K' K'' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) (h : K'' = K) :
    eqToHom (congrArg graphRow h) ≫ slice f hK hK' = slice f (h.trans hK) hK' := by
  subst h
  simp

/-- Three steps without the last identity. -/
theorem assoc₃' {C : Type*} [Category C] {A B B₁ B₂ : C} (f : A ⟶ B) (g : B ⟶ B₁)
    (h : B₁ ⟶ B₂) : f ≫ g ≫ h ≫ 𝟙 B₂ = f ≫ g ≫ h := by
  simp

/-- **A strand slides over a cup**: a cup followed by the crossings of a strand with both of
its legs is the cup on the other side of the strand. -/
theorem tangleClass_slide_cup (r : Fin (n + 2) → P × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h') (e : r ∘ gapSkip j = ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) ∘ gapSkip j') :
    (Diagram.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _)))).tangleClass obj =
      eqToHom (congrArg (rowObj obj) e) ≫
        (Diagram.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h'
          (.nil _)).tangleClass obj := by
  have hj' := j'.isLt
  obtain ⟨L, R, hL, hR, hK⟩ := exists_rowList_three (obj := obj) r (n - j') j'.succ j.succ
    j.castSucc (by simp; omega) (by simp; omega) (by simp; omega)
  simp only [Fin.val_castSucc] at hR
  set c := obj (r j.castSucc).1
  set b := (r j.castSucc).2
  set x : V × Bool := signed obj (r j'.succ)
  have ha : signed obj (r j.succ) = (c, !b) := by rw [h]
  rw [ha] at hK
  obtain ⟨hK₀, -, e₀⟩ := exists_tangleClass_arc (obj := obj) (s :=
      (r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) r j h
    (L := L ++ [x]) (c := c) (b := b) (R := R) (by rw [hK]; simp [c, b]) (by omega)
  obtain ⟨hK₁, e₁⟩ := exists_tangleClass_positive (obj := obj) r i₁
    (.positive _ i₂ (.nil _))
    (L := L) (a := x) (b := (c, !b)) (R := [(c, b)] ++ R) (by rw [hK]; simp [c, b])
    (by simp; omega)
  obtain ⟨hK₂, e₂⟩ := exists_tangleClass_positive (obj := obj) (r ∘ ⇑(crossingPerm i₁)⁻¹) i₂
    (.nil _) (L := L ++ [(c, !b)]) (a := x) (b := (c, b)) (R := R) (by rw [hK₁]; simp)
    (by omega)
  obtain ⟨hK₃, -, e₃⟩ := exists_tangleClass_arc (obj := obj)
    (s := (r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹)
    ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h'
    (L := L) (c := c) (b := b) (R := [x] ++ R) (by rw [hK₂]; simp) (by simp; omega)
  rw [e₀, e₁, e₂, e₃]
  show _ ≫ _ ≫ _ ≫ 𝟙 _ = _ ≫ slice _ _ _ ≫ 𝟙 _
  refine (assoc₃' _ _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
  refine Eq.trans ?_ (eqToHom_slice _ _ _ (congrArg (rowList obj) e)).symm
  exact slice_cup_fork _ _ _ _ _ _ _ _ _

end Diagrams

end FloerLinks.Webster

end
