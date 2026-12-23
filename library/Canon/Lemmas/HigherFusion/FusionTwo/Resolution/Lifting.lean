import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Squares
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.FunctorCells

/-!
# The standard resolution is cofibrant

A strict functor of linear Gray categories that is surjective on objects and on 1-morphisms and
fully faithful on 2-morphisms is a trivial fibration.  Strict functors from a standard resolution
lift along it: a lift is chosen on the letters and on the generating 1-morphisms, and the words and
composites of the chosen ones follow.

## Main results

* `HigherFusion.LinearGrayCat.exists_lift`: the lifting property of the standard resolution.
-/

universe w u

open CategoryTheory Bicategory Quiver

namespace HigherFusion.LinearGrayCat

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {P D D' : LinearGrayCat.{w, u} k ι} {i j l m : ι}

/-- Functors to 1-morphisms that agree with the ends are equal. -/
theorem heq_of_cells {B : LinearTwoCat.{w, u} k} {A : Type*} [Category* A] {x y x' y' : B}
    {Φ : A ⥤ (x ⟶ y)} {Ψ : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : ∀ a, arr (Φ.obj a) = arr (Ψ.obj a))
    (h' : ∀ {a b : A} (α : a ⟶ b), cell (Φ.map α) = cell (Ψ.map α)) : HEq Φ Ψ := by
  subst hx hy
  refine heq_of_eq (CategoryTheory.Functor.ext (fun a => eq_of_arr (h a)) fun a b α =>
    eq_of_cell ((h' α).trans ?_))
  rw [cell_eqToHom_comp, cell_comp_eqToHom]

/-- A functor that agrees with a linear functor is linear. -/
theorem linear_of_cells {B : LinearTwoCat.{w, u} k} {A : Type*} [Category* A] [Preadditive A]
    [Linear k A] {x y x' y' : B} {Φ : A ⥤ (x ⟶ y)} {Ψ : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : ∀ a, arr (Φ.obj a) = arr (Ψ.obj a))
    (h' : ∀ {a b : A} (α : a ⟶ b), cell (Φ.map α) = cell (Ψ.map α))
    (hΨ : Ψ.Additive ∧ Ψ.Linear k) : Φ.Additive ∧ Φ.Linear k := by
  subst hx hy
  rwa [eq_of_heq (heq_of_cells rfl rfl h h')]

/-- 2-morphisms that agree with their ends are equal. -/
theorem heq_of_cell {B : LinearTwoCat.{w, u} k} {x y x' y' : B} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : cell θ = cell θ') : HEq θ θ' := by
  cases h; rfl

/-- Strict functors that agree on objects, 1-morphisms and 2-morphisms are equal. -/
theorem functor_ext_cells {F G : D ⟶ D'} (hx : ∀ i j x, Functor.obj F i j x = Functor.obj G i j x)
    (hf : ∀ i j {x y : D.hom i j} (f : x ⟶ y), arr (((Functor.fn F i j).map x y).obj f) =
      arr (((Functor.fn G i j).map x y).obj f))
    (h : ∀ i j {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g),
      cell (((Functor.fn F i j).map x y).map θ) = cell (((Functor.fn G i j).map x y).map θ)) :
    F = G := by
  obtain ⟨F, Φ, _⟩ := F
  obtain ⟨G, Ψ, _⟩ := G
  obtain rfl : F = G := funext fun i => funext fun j => funext (hx i j)
  obtain rfl : Φ = Ψ := funext fun i => funext fun j => LinearTwoFun.ext_map <|
    funext fun x => funext fun y => eq_of_heq (heq_of_cells rfl rfl (hf i j) (h i j))
  rfl

section Lift

variable (p : P ⟶ D') (F : D ⟶ D')

/-- 2-morphisms between equal 1-morphisms are equal when their images are. -/
theorem cell_ext [hp : ∀ i j x y, ((Functor.fn p i j).map x y).Faithful] {x y x' y' : P.hom i j}
    {f f' : x ⟶ y} {g g' : x' ⟶ y'} {θ : f ⟶ f'} {η : g ⟶ g'} (h : arr f = arr g)
    (h' : arr f' = arr g')
    (e : mapCell (Functor.fn p i j) (cell θ) = mapCell (Functor.fn p i j) (cell η)) :
    cell θ = cell η := by
  cases h; cases h'
  exact congrArg cell (((Functor.fn p i j).map _ _).map_injective (eq_of_cell e))

/-- Values on objects and on 1-morphisms over those of a strict functor. -/
structure ValuesOver where
  /-- The values on objects. -/
  obj i j : D.hom i j → P.hom i j
  /-- The values on 1-morphisms. -/
  map {i j : ι} {x y : D.hom i j} : (x ⟶ y) → (obj i j x ⟶ obj i j y)
  /-- The values on objects lie over those of the functor. -/
  over_obj {i j : ι} (x : D.hom i j) : Functor.obj p i j (obj i j x) = Functor.obj F i j x
  /-- The values on 1-morphisms lie over those of the functor. -/
  over_map {i j : ι} {x y : D.hom i j} (f : x ⟶ y) :
    mapArr (Functor.fn p i j) (arr (map f)) = mapArr (Functor.fn F i j) (arr f)
  /-- Units are preserved. -/
  obj_unit (i : ι) : obj i i (D.unit i) = P.unit i
  /-- Tensor products are preserved. -/
  obj_tensor {i j l : ι} (x : D.hom i j) (y : D.hom j l) :
    obj i l (D.tensor x y) = P.tensor (obj i j x) (obj j l y)
  /-- Identities are preserved. -/
  map_id {i j : ι} (x : D.hom i j) : map (𝟙 x) = 𝟙 (obj i j x)
  /-- Composites are preserved. -/
  map_comp {i j : ι} {x y z : D.hom i j} (f : x ⟶ y) (g : y ⟶ z) : map (f ≫ g) = map f ≫ map g
  /-- Left tensoring is preserved. -/
  map_left {i j l : ι} (c : D.hom i j) {x y : D.hom j l} (f : x ⟶ y) :
    arr (map (((D.left c).map x y).obj f)) = leftArr P (obj i j c) (arr (map f))
  /-- Right tensoring is preserved. -/
  map_right {i j l : ι} (c : D.hom j l) {x y : D.hom i j} (f : x ⟶ y) :
    arr (map (((D.right c).map x y).obj f)) = rightArr P (obj j l c) (arr (map f))

namespace ValuesOver

variable {p F} (A : ValuesOver p F) [hp : ∀ i j x y, ((Functor.fn p i j).map x y).Full]
  [hp' : ∀ i j x y, ((Functor.fn p i j).map x y).Faithful]

/-- The 2-morphism over a value of the functor. -/
noncomputable def map₂ {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) : A.map f ⟶ A.map g :=
  ((Functor.fn p i j).map _ _).preimage
    (castCell (((Functor.fn F i j).map x y).map θ) (A.over_map f).symm (A.over_map g).symm)

omit hp' in
theorem mapCell_map₂ {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) :
    mapCell (Functor.fn p i j) (cell (A.map₂ θ)) = mapCell (Functor.fn F i j) (cell θ) :=
  (mapCell_preimage _ _).trans (cell_castCell _ _ _)

/-- The functor over one on 1-morphisms. -/
noncomputable def functor (x y : D.hom i j) : (x ⟶ y) ⥤ (A.obj i j x ⟶ A.obj i j y) where
  obj := A.map
  map := A.map₂
  map_id f := by
    refine eq_of_cell (cell_ext p rfl rfl ((A.mapCell_map₂ _).trans ?_))
    refine (congrArg cell (((Functor.fn F i j).map x y).map_id f)).trans ?_
    refine Eq.trans ?_ (congrArg cell (((Functor.fn p i j).map _ _).map_id (A.map f))).symm
    exact congrArg idCell (A.over_map f).symm
  map_comp θ η := by
    refine eq_of_cell (cell_ext p rfl rfl ((A.mapCell_map₂ _).trans ?_))
    refine (congrArg cell (((Functor.fn F i j).map x y).map_comp θ η)).trans ?_
    refine Eq.trans ?_ (congrArg cell (((Functor.fn p i j).map _ _).map_comp _ _)).symm
    exact cell_comp (A.mapCell_map₂ θ).symm (A.mapCell_map₂ η).symm

theorem linear (x y : D.hom i j) : (A.functor x y).Additive ∧ (A.functor x y).Linear k := by
  obtain ⟨_, _⟩ := (Functor.fn p i j).linear (A.obj i j x) (A.obj i j y)
  obtain ⟨_, _⟩ := linear_of_cells (Φ := A.functor x y ⋙ (Functor.fn p i j).map _ _) (A.over_obj x)
    (A.over_obj y) A.over_map A.mapCell_map₂ ((Functor.fn F i j).linear x y)
  exact ⟨CategoryTheory.Functor.additive_of_comp_faithful (A.functor x y)
    ((Functor.fn p i j).map _ _), ⟨fun θ r => ((Functor.fn p i j).map _ _).map_injective
      (((A.functor x y ⋙ (Functor.fn p i j).map _ _).map_smul r θ).trans
        (((Functor.fn p i j).map _ _).map_smul r _).symm)⟩⟩

open FurtherNotions.PathGray (cell_map_whiskerLeft cell_map_whiskerRight)

/-- The strict functor over one. -/
noncomputable def lift : D ⟶ P where
  obj := A.obj
  fn i j :=
    { map := A.functor
      linear := A.linear
      map_id := A.map_id
      map_comp := A.map_comp
      map_whiskerLeft := fun f _ _ θ =>
        eq_of_cell <| (cell_ext p (congrArg arr (A.map_comp f _)) (congrArg arr (A.map_comp f _))
          ((A.mapCell_map₂ _).trans ((cell_map_whiskerLeft (Functor.fn F i j) f θ).trans
            ((cell_whiskerLeft (A.over_map f).symm (A.mapCell_map₂ θ).symm).trans
              (cell_map_whiskerLeft (Functor.fn p i j) _ _).symm)))).trans
          ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)).symm
      map_whiskerRight := fun θ g =>
        eq_of_cell <| (cell_ext p (congrArg arr (A.map_comp _ g)) (congrArg arr (A.map_comp _ g))
          ((A.mapCell_map₂ _).trans ((cell_map_whiskerRight (Functor.fn F i j) θ g).trans
            ((cell_whiskerRight (A.mapCell_map₂ θ).symm (A.over_map g).symm).trans
              (cell_map_whiskerRight (Functor.fn p i j) _ _).symm)))).trans
          ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)).symm }
  obj_unit := A.obj_unit
  obj_tensor := A.obj_tensor
  fn_left c x y := heq_of_cells (A.obj_tensor c x) (A.obj_tensor c y) (A.map_left c) fun θ =>
    cell_ext p (A.map_left c _) (A.map_left c _) <| (A.mapCell_map₂ _).trans <|
      (mapCell_leftCell F c (cell θ)).trans <|
        (congrArg₂ (leftCell D') (A.over_obj c) (A.mapCell_map₂ θ)).symm.trans
          (mapCell_leftCell p (A.obj _ _ c) (cell (A.map₂ θ))).symm
  fn_right c x y := heq_of_cells (A.obj_tensor x c) (A.obj_tensor y c) (A.map_right c) fun θ =>
    cell_ext p (A.map_right c _) (A.map_right c _) <| (A.mapCell_map₂ _).trans <|
      (mapCell_rightCell F c (cell θ)).trans <|
        (congrArg₂ (rightCell D') (A.over_obj c) (A.mapCell_map₂ θ)).symm.trans
          (mapCell_rightCell p (A.obj _ _ c) (cell (A.map₂ θ))).symm
  fn_interchange f g := heq_of_cell <|
    cell_ext p ((congrArg arr (A.map_comp _ _)).trans (arr_comp (A.map_right _ f) (A.map_left _ g)))
      ((congrArg arr (A.map_comp _ _)).trans (arr_comp (A.map_left _ g) (A.map_right _ f))) <|
      (A.mapCell_map₂ _).trans <| (mapCell_cross F (arr f) (arr g)).trans <|
        (congrArg₂ (cross D') (A.over_map f) (A.over_map g)).symm.trans
          (mapCell_cross p (arr (A.map f)) (arr (A.map g))).symm

theorem lift_comp : A.lift ≫ p = F :=
  functor_ext_cells (fun _ _ => A.over_obj) (fun _ _ _ _ => A.over_map)
    fun _ _ _ _ _ _ => A.mapCell_map₂

end ValuesOver

end Lift

namespace Word

/-- Composites of the same elementary 1-morphisms between equal words agree. -/
theorem IsComposite.arr_eq {L L' : List (D.Step i m)} {x x' y y' : D.Word i m} {f : x.1 ⟶ y.1}
    {f' : x'.1 ⟶ y'.1} (hL : L = L') (hx : x = x') (hy : y = y') (h : IsComposite L x y f)
    (h' : IsComposite L' x' y' f') : arr f = arr f' := by
  subst hL hx hy; rw [h.unique h']

variable (s : ∀ i j, D.hom i j → P.hom i j)

/-- The chosen objects over the letters. -/
def lettersOver : D.Ob ⥤q P.Ob where
  obj i := i
  map {i j} a := s i j a

/-- The word of the chosen objects over the letters of a word. -/
def over (x : D.Word i j) : P.Word i j := ⟨_, (lettersOver s).mapPath x.letters, rfl⟩

theorem over_append (x : D.Word i j) (y : D.Word j l) :
    over s (x.append y) = (over s x).append (over s y) :=
  ext (Prefunctor.mapPath_comp _ _ _)

variable (p : P ⟶ D') (F : D.words ⟶ D')
  (hs : ∀ i j a, Functor.obj p i j (s i j a) = Functor.obj F i j (of a))

include hs in
theorem obj_over (x : D.Word i j) : Functor.obj p i j (over s x).1 = Functor.obj F i j x := by
  obtain ⟨_, q, rfl⟩ := x
  induction q with
  | nil => exact (Functor.obj_unit p i).trans (Functor.obj_unit F i).symm
  | @cons l j q a ih =>
    have h : (⟨_, Path.cons (V := D.Ob) q a, rfl⟩ : D.Word i j) =
        Word.append ⟨_, q, rfl⟩ (Word.of a) := Word.ext rfl
    exact (Functor.obj_tensor p _ _).trans ((congrArg₂ D'.tensor ih (hs _ _ a)).trans
      ((congrArg (Functor.obj F i j) h).trans (Functor.obj_tensor F _ _)).symm)

variable (g : ∀ i j (x y : D.Word i j), (x.1 ⟶ y.1) → ((over s x).1 ⟶ (over s y).1))

/-- The chosen elementary 1-morphism over one. -/
def stepOver : D.Step i m → P.Step i m
  | ⟨j, l, v, w, x, y, f⟩ => ⟨j, l, over s v, over s w, over s x, over s y, g j l x y f⟩

theorem map_stepOver_lwhisker (L : List (D.Step i m)) (v : D.Word j i) :
    (L.map (Step.lwhisker v)).map (stepOver s g) =
      (L.map (stepOver s g)).map (Step.lwhisker (over s v)) :=
  List.map_map.trans ((List.map_congr_left fun ⟨_, _, u, w, x, y, f⟩ _ =>
    congrArg (fun v => (⟨_, _, v, over s w, over s x, over s y, g _ _ x y f⟩ : P.Step j m))
      (over_append s v u)).trans List.map_map.symm)

theorem map_stepOver_rwhisker (L : List (D.Step i m)) (v : D.Word m j) :
    (L.map (Step.rwhisker v)).map (stepOver s g) =
      (L.map (stepOver s g)).map (Step.rwhisker (over s v)) :=
  List.map_map.trans ((List.map_congr_left fun ⟨_, _, u, w, x, y, f⟩ _ =>
    congrArg (fun w => (⟨_, _, over s u, w, over s x, over s y, g _ _ x y f⟩ : P.Step i j))
      (over_append s w v)).trans List.map_map.symm)

theorem dom_stepOver (t : D.Step i m) : over s t.dom = (stepOver s g t).dom :=
  (over_append s _ _).trans (congrArg _ (over_append s _ _))

theorem cod_stepOver (t : D.Step i m) : over s t.cod = (stepOver s g t).cod :=
  (over_append s _ _).trans (congrArg _ (over_append s _ _))

variable (hg : ∀ i j x y f, mapArr (Functor.fn p i j) (arr (g i j x y f)) =
  mapArr (Functor.fn F i j) (arr (gen f)))

include hs hg in
theorem mapArr_val (t : D.Step i m) : mapArr (Functor.fn p i m) (arr (stepOver s g t).val) =
    mapArr (Functor.fn F i m) (arr (⟨t.val, [t], isComposite_val t⟩ : Hom t.dom t.cod)) := by
  obtain ⟨j, l, v, w, x, y, f⟩ := t
  have h : (⟨_, [⟨j, l, v, w, x, y, f⟩], isComposite_val _⟩ :
      Hom (v.append (x.append w)) (v.append (y.append w))) =
        (leftMap v _ _).obj ((rightMap w _ _).obj (gen f)) :=
    Hom.ext (congrArg (fun s => [s]) (congrArg₂ (fun v w => (⟨_, _, v, w, x, y, f⟩ : D.Step i m))
      v.append_nil.symm w.nil_append.symm))
  have h₁ := (mapArr_leftArr p (over s v).1 (rightArr P (over s w).1 (arr (g _ _ x y f)))).trans
    (congrArg (leftArr D' _) (mapArr_rightArr p (over s w).1 (arr (g _ _ x y f))))
  have h₂ := (mapArr_leftArr F v (rightArr D.words w (arr (gen f)))).trans
    (congrArg (leftArr D' _) (mapArr_rightArr F w (arr (gen f))))
  rw [hg, obj_over s p F hs, obj_over s p F hs] at h₁
  exact h₁.trans (h₂.symm.trans (congrArg (fun t => mapArr (Functor.fn F i m) (arr t)) h.symm))

include hs hg in
/-- A composite over a 1-morphism between words. -/
theorem exists_over {x y : D.Word i m} (f : Hom x y) :
    ∃ G : (over s x).1 ⟶ (over s y).1,
      IsComposite (f.2.1.map (stepOver s g)) (over s x) (over s y) G ∧
        mapArr (Functor.fn p i m) (arr G) = mapArr (Functor.fn F i m) (arr f) := by
  obtain ⟨f, L, hf⟩ := f
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨𝟙 _, ⟨rfl, rfl⟩, (mapArr_id (Functor.fn p i m) _).trans ((congrArg idArr
      (obj_over s p F hs x)).trans (mapArr_id (Functor.fn F i m) x).symm)⟩
  | cons t L ih =>
    obtain ⟨rfl, f, hf, rfl⟩ := hf
    obtain ⟨G, hG, hG'⟩ := ih f hf
    refine ⟨_, ⟨dom_stepOver s g t, _, hG.of_eq (cod_stepOver s g t).symm, rfl⟩, ?_⟩
    have h : (⟨_, t :: L, rfl, f, hf, rfl⟩ : Hom t.dom y) =
        Hom.comp ⟨t.val, [t], isComposite_val t⟩ ⟨f, L, hf⟩ := Hom.ext rfl
    rw [arr_eqToHom_comp, arr_comp_eq, arr_eqToHom_comp, mapArr_hcomp _ (congrArg Sigma.fst
      (cod_stepOver s g t).symm), mapArr_val s p F hs g hg, hG']
    exact (mapArr_hcomp (Functor.fn F i m) (p := arr (⟨t.val, [t], isComposite_val t⟩ : Hom _ _))
      (q := arr (⟨f, L, hf⟩ : Hom _ _)) rfl).symm.trans (congrArg (mapArr (Functor.fn F i m))
        ((arr_comp_eq _ _).symm.trans (congrArg arr h.symm)))

include hs hg in
/-- The strict functor over one with the chosen values on letters and generating 1-morphisms. -/
theorem exists_comp_eq [∀ i j x y, ((Functor.fn p i j).map x y).Full]
    [∀ i j x y, ((Functor.fn p i j).map x y).Faithful] :
    ∃ G : D.words ⟶ P, G ≫ p = F ∧ (∀ i j x, Functor.obj G i j x = (over s x).1) ∧
      ∀ i j x y f, arr (((Functor.fn G i j).map x y).obj (gen f)) = arr (g i j x y f) := by
  choose q hq hq' using fun i j (x y : D.Word i j) (f : x ⟶ y) => exists_over s p F hs g hg f
  exact ⟨_, ValuesOver.lift_comp (p := p) (F := F)
    { obj := fun _ _ x => (over s x).1
      map := q _ _ _ _
      over_obj := obj_over s p F hs
      over_map := hq' _ _ _ _
      obj_unit := fun _ => rfl
      obj_tensor := fun x y => congrArg Sigma.fst (over_append s x y)
      map_id := fun x => (hq _ _ _ _ _).unique ⟨rfl, rfl⟩
      map_comp := fun f h => eq_of_arr <| IsComposite.arr_eq List.map_append rfl rfl
        (hq _ _ _ _ (f ≫ h)) ((hq _ _ _ _ f).comp (hq _ _ _ _ h))
      map_left := fun c _ _ f => IsComposite.arr_eq (map_stepOver_lwhisker s g _ c)
        (over_append s _ _) (over_append s _ _) (hq _ _ _ _ ((leftMap c _ _).obj f))
        ((hq _ _ _ _ f).left (over s c))
      map_right := fun c _ _ f => IsComposite.arr_eq (map_stepOver_rwhisker s g _ c)
        (over_append s _ _) (over_append s _ _) (hq _ _ _ _ ((rightMap c _ _).obj f))
        ((hq _ _ _ _ f).right (over s c)) }, fun _ _ _ => rfl,
    fun _ _ _ _ f => congrArg arr ((hq _ _ _ _ (gen f)).unique (isComposite_singleton _))⟩

variable {p F}

theorem exists_lift (h₀ : ∀ i j, Function.Surjective (Functor.obj p i j))
    (h₁ : ∀ i j x y, Function.Surjective ((Functor.fn p i j).map x y).obj)
    [∀ i j x y, ((Functor.fn p i j).map x y).Full]
    [∀ i j x y, ((Functor.fn p i j).map x y).Faithful] (F : D.words ⟶ D') :
    ∃ G : D.words ⟶ P, G ≫ p = F := by
  choose s hs using fun i j (a : D.hom i j) => h₀ i j (Functor.obj F i j (of a))
  choose g hg using fun i j (x y : D.Word i j) (f : x.1 ⟶ y.1) =>
    h₁ i j (over s x).1 (over s y).1 (castArr (((Functor.fn F i j).map x y).obj (gen f))
      (obj_over s p F hs x).symm (obj_over s p F hs y).symm)
  exact (exists_comp_eq s p F hs g fun i j x y f =>
    (congrArg arr (hg i j x y f)).trans (arr_castArr _ _ _)).imp fun _ h => h.1

end Word

/-- **Cofibrancy.**  A strict functor from a standard resolution lifts along every strict functor
that is surjective on objects and on 1-morphisms and fully faithful on 2-morphisms. -/
theorem exists_lift (p : P ⟶ D') (h₀ : ∀ i j, Function.Surjective (Functor.obj p i j))
    (h₁ : ∀ i j x y, Function.Surjective ((Functor.fn p i j).map x y).obj)
    [∀ i j x y, ((Functor.fn p i j).map x y).Full]
    [∀ i j x y, ((Functor.fn p i j).map x y).Faithful] (F : D.resolution.left ⟶ D') :
    ∃ G : D.resolution.left ⟶ P, G ≫ p = F := Word.exists_lift h₀ h₁ F

end HigherFusion.LinearGrayCat
