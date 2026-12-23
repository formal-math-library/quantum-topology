import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Generators

/-!
# Strict functors out of the standard resolution

A strict functor `F` from the standard resolution of `D` to `D'` extends to one between the
resolutions: a word goes to the word of the images of its letters.  The extension is the one functor
over `F` that preserves generators.  So the strict functors out of the resolution are the weak
functors from `D` to `D'`.

## Main definitions

* `HigherFusion.LinearGrayCat.extend F`: the extension of a strict functor.
-/

universe w u

open CategoryTheory Bicategory Quiver

namespace HigherFusion

variable {k : Type w} [Field k]

/-- Strict linear 2-functors are equal when their functors are. -/
theorem LinearTwoFun.ext_map {B C : LinearTwoCat.{w, u} k} {f : B → C} {F G : LinearTwoFun B C f}
    (h : F.map = G.map) : F = G := by
  cases F; cases G; cases h; rfl

namespace LinearGrayCat

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

namespace Word

variable {D} {D' : LinearGrayCat.{w, u} k ι} {i j l m : ι}

open LinearTwoCat (heq_obj map_obj_heq)

/-- The word with one letter. -/
abbrev of (a : D.hom i j) : D.Word i j := LinearGrayCat.of a

/-- The generating 1-morphism of a 1-morphism between the values of two words. -/
abbrev gen {x y : D.Word i j} (f : x.1 ⟶ y.1) : x ⟶ y := LinearGrayCat.gen f

variable (F : D.words ⟶ D')

/-- The images of letters. -/
def onLetters : D.Ob ⥤q D'.Ob where
  obj i := i
  map {i j} a := Functor.obj F i j (of a)

theorem composePath_onLetters (x : D.Word i j) :
    composePath ((onLetters F).mapPath x.letters) = Functor.obj F i j x := by
  obtain ⟨_, p, rfl⟩ := x
  induction p with
  | nil => exact (Functor.obj_unit F i).symm
  | cons p a ih =>
    exact (congrArg (D'.tensor · (Functor.obj F _ _ (of a))) ih).trans
      ((Functor.obj_tensor F _ _).symm.trans (congrArg _ (ext rfl)))

/-- The word of the images of the letters of a word. -/
def map (x : D.Word i j) : D'.Word i j :=
  ⟨Functor.obj F i j x, (onLetters F).mapPath x.letters, composePath_onLetters F x⟩

/-- The image of an elementary 1-morphism. -/
def mapStep : D.Step i j → D'.Step i j
  | ⟨_, _, v, w, x, y, f⟩ =>
    ⟨_, _, map F v, map F w, map F x, map F y, ((Functor.fn F _ _).map x y).obj (gen f)⟩

theorem map_append (x : D.Word i j) (y : D.Word j l) :
    map F (x.append y) = (map F x).append (map F y) :=
  ext (Prefunctor.mapPath_comp _ _ _)

/-- An elementary 1-morphism between words, as a 1-morphism. -/
theorem isComposite_val (s : D.Step i m) : IsComposite [s] s.dom s.cod s.val :=
  ⟨rfl, 𝟙 _, ⟨rfl, rfl⟩, by simp⟩

theorem heq_map_step {v : D.Word i j} {w : D.Word l m} {x y : D.Word j l} (f : x.1 ⟶ y.1) :
    HEq (((Functor.fn F i m).map _ _).obj ⟨_, [⟨j, l, v, w, x, y, f⟩], isComposite_val _⟩)
      (mapStep F ⟨j, l, v, w, x, y, f⟩).val := by
  have h : (⟨_, [⟨j, l, v, w, x, y, f⟩], isComposite_val _⟩ :
      Hom (v.append (x.append w)) (v.append (y.append w))) =
        (leftMap v _ _).obj ((rightMap w _ _).obj (gen f)) :=
    Hom.ext (congrArg (fun s => [s]) (congrArg₂ (fun v w => (⟨_, _, v, w, x, y, f⟩ : D.Step i m))
      v.append_nil.symm w.nil_append.symm))
  refine (heq_of_eq (congrArg ((Functor.fn F i m).map _ _).obj h)).trans
    ((heq_obj (Functor.obj_tensor F _ _) (Functor.obj_tensor F _ _)
      (Functor.fn_left F v _ _) ((rightMap w _ _).obj (gen f))).trans ?_)
  exact map_obj_heq (D'.left _) (Functor.obj_tensor F _ _) (Functor.obj_tensor F _ _)
    (heq_obj (Functor.obj_tensor F _ _) (Functor.obj_tensor F _ _) (Functor.fn_right F w _ _)
      (gen f))

/-- The image of a composite of elementary 1-morphisms is the composite of their images. -/
theorem IsComposite.map {L : List (D.Step i m)} {x y : D.Word i m} {f : x.1 ⟶ y.1}
    (hf : IsComposite L x y f) : IsComposite (L.map (mapStep F)) (map F x) (map F y)
      (((Functor.fn F i m).map x y).obj ⟨f, L, hf⟩) := by
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, (Functor.fn F i m).map_id x⟩
  | cons s L ih =>
    obtain ⟨rfl, g, hg, rfl⟩ := hf
    obtain ⟨_, _, v, w, a, b, p⟩ := s
    have h (x : D.Word _ _) : Word.map F (v.append (x.append w)) =
        (Word.map F v).append ((Word.map F x).append (Word.map F w)) :=
      (map_append F _ _).trans (congrArg _ (map_append F _ _))
    refine ⟨h a, _, (ih hg).of_eq (h b).symm, ?_⟩
    have h₁ := (conj_eqToHom_iff_heq _ _ (congrArg Sigma.fst (h a)) (congrArg Sigma.fst (h b))).2
      (heq_map_step F (v := v) (w := w) p)
    have h₂ : (⟨_, ⟨_, _, v, w, a, b, p⟩ :: L, rfl, g, hg, rfl⟩ : Hom (v.append (a.append w)) y) =
        Hom.comp (y := v.append (b.append w)) ⟨_, [⟨_, _, v, w, a, b, p⟩], isComposite_val _⟩
          ⟨g, L, hg⟩ := Hom.ext rfl
    refine (congrArg ((Functor.fn F i m).map _ _).obj h₂).trans
      (((Functor.fn F i m).map_comp _ _).trans ?_)
    exact (congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)))

/-- The image of a 1-morphism between words. -/
def mapMap (x y : D.Word i m) : (x ⟶ y) ⥤ (map F x ⟶ map F y) where
  obj f := ⟨((Functor.fn F i m).map x y).obj f, f.2.1.map (mapStep F), f.2.2.map F⟩
  map θ := ((Functor.fn F i m).map x y).map θ
  map_id f := ((Functor.fn F i m).map x y).map_id f
  map_comp η θ := ((Functor.fn F i m).map x y).map_comp η θ

variable (L : List (D.Step i m))

theorem map_mapStep_lwhisker (v : D.Word j i) :
    (L.map (Step.lwhisker v)).map (mapStep F) = (L.map (mapStep F)).map (Step.lwhisker (map F v)) :=
  List.map_map.trans ((List.map_congr_left fun ⟨_, _, u, w, x, y, f⟩ _ =>
    congrArg (fun v => (⟨_, _, v, map F w, map F x, map F y, ((Functor.fn F _ _).map x y).obj
      (gen f)⟩ : D'.Step j m)) (map_append F v u)).trans List.map_map.symm)

theorem map_mapStep_rwhisker (v : D.Word m j) :
    (L.map (Step.rwhisker v)).map (mapStep F) = (L.map (mapStep F)).map (Step.rwhisker (map F v)) :=
  List.map_map.trans ((List.map_congr_left fun ⟨_, _, u, w, x, y, f⟩ _ =>
    congrArg (fun w => (⟨_, _, map F u, w, map F x, map F y, ((Functor.fn F _ _).map x y).obj
      (gen f)⟩ : D'.Step i j)) (map_append F w v)).trans List.map_map.symm)

/-- The extension of a strict functor to words. -/
def mapFunctor : D.words ⟶ D'.words where
  obj _ _ := map F
  fn i j :=
    { map := mapMap F
      linear := fun x y => by
        obtain ⟨_, _⟩ := (Functor.fn F i j).linear x y
        exact ⟨⟨((Functor.fn F i j).map x y).map_add⟩,
          ⟨fun θ r => ((Functor.fn F i j).map x y).map_smul r θ⟩⟩
      map_id := fun _ => Hom.ext rfl
      map_comp := fun _ _ => Hom.ext List.map_append
      map_whiskerLeft := fun f _ _ θ => by
        rw [eqToHom_eq, eqToHom_eq]
        exact (Functor.fn F i j).map_whiskerLeft f θ
      map_whiskerRight := fun η f => by
        rw [eqToHom_eq, eqToHom_eq]
        exact (Functor.fn F i j).map_whiskerRight η f }
  obj_unit _ := ext rfl
  obj_tensor := map_append F
  fn_left v x y := heq_functor (map_append F v x) (map_append F v y)
    (fun f => map_mapStep_lwhisker F f.2.1 v) (Functor.fn_left F v x y)
  fn_right v x y := heq_functor (map_append F x v) (map_append F y v)
    (fun f => map_mapStep_rwhisker F f.2.1 v) (Functor.fn_right F v x y)
  fn_interchange f g := heq_hom (map_append F _ _) (map_append F _ _)
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_mapStep_rwhisker F f.2.1 _)
      (map_mapStep_lwhisker F g.2.1 _)))
    (List.map_append.trans (congrArg₂ (· ++ ·) (map_mapStep_lwhisker F g.2.1 _)
      (map_mapStep_rwhisker F f.2.1 _))) (Functor.fn_interchange F f g)

/-- A functor to words is determined by its values, letters and elementary 1-morphisms. -/
theorem functor_ext {F G : D ⟶ D'.words}
    (hx : ∀ i j (x : D.hom i j), (Functor.obj F i j x).letters = (Functor.obj G i j x).letters)
    (hf : ∀ i j {x y : D.hom i j} (f : x ⟶ y), (((Functor.fn F i j).map x y).obj f).2.1 =
      (((Functor.fn G i j).map x y).obj f).2.1)
    (h : ∀ i j (x y : D.hom i j), HEq ((Functor.fn F i j).map x y ⋙ value _ _)
      ((Functor.fn G i j).map x y ⋙ value _ _)) : F = G := by
  obtain ⟨F, Φ, _⟩ := F
  obtain ⟨G, Ψ, _⟩ := G
  obtain rfl : F = G := funext fun i => funext fun j => funext fun x => ext (hx i j x)
  obtain rfl : Φ = Ψ := funext fun i => funext fun j => LinearTwoFun.ext_map <|
    funext fun x => funext fun y => eq_of_heq (heq_functor rfl rfl (hf i j) (h i j x y))
  rfl

/-- Elementary 1-morphisms with equal words and 1-morphisms are equal. -/
theorem step_ext {v v' : D.Word i j} {w w' : D.Word l m} {x x' y y' : D.Word j l} {f : x.1 ⟶ y.1}
    {f' : x'.1 ⟶ y'.1} (hv : v = v') (hw : w = w') (hx : x = x') (hy : y = y') (hf : HEq f f') :
    (⟨j, l, v, w, x, y, f⟩ : D.Step i m) = ⟨j, l, v', w', x', y', f'⟩ := by
  subst hv hw hx hy; cases hf; rfl

theorem map_counit (x : D.Word i j) : map (counit D) x = x :=
  ext (Prefunctor.mapPath_id x.letters)

/-- The extension of a strict functor carries generators to generators. -/
theorem mapMap_gen {x y : D.Word i j} (f : x.1 ⟶ y.1) :
    (mapMap F x y).obj (gen f) = gen (((Functor.fn F i j).map x y).obj (gen f)) :=
  Hom.ext (congrArg (fun s => [s]) (step_ext (ext rfl) (ext rfl) rfl rfl HEq.rfl))

variable {D'' : LinearGrayCat.{w, u} k ι} (G : D'.words ⟶ D'')

theorem map_mapFunctor_comp (x : D.Word i j) : map (mapFunctor F ≫ G) x = map G (map F x) :=
  ext (Prefunctor.mapPath_comp_apply (onLetters F) (onLetters G) x.letters)

end Word

variable {D} {D' D'' : LinearGrayCat.{w, u} k ι}

/-- The extension of a strict functor from a resolution to one between resolutions. -/
def extend (F : D.resolution.left ⟶ D') : D.resolution.left ⟶ D'.resolution.left :=
  Word.mapFunctor F

theorem extend_comp_counit (F : D.resolution.left ⟶ D') : extend F ≫ counit D' = F := rfl

open Word

theorem extend_counit : extend (counit D) = 𝟙 D.resolution.left :=
  functor_ext (fun _ _ x => congrArg letters (map_counit x))
    (fun _ _ _ _ f => (List.map_congr_left fun ⟨_, _, v, w, x, y, _⟩ _ =>
      step_ext (map_counit v) (map_counit w) (map_counit x) (map_counit y)
        HEq.rfl).trans (List.map_id f.2.1))
    fun _ _ _ _ => HEq.rfl

theorem extend_extend_comp (F : D.resolution.left ⟶ D') (G : D'.resolution.left ⟶ D'') :
    extend (extend F ≫ G) = extend F ≫ extend G :=
  functor_ext (fun _ _ x => congrArg letters (map_mapFunctor_comp F G x))
    (fun _ _ _ _ _ => (List.map_congr_left fun ⟨_, _, v, w, x, y, f⟩ _ =>
      step_ext (map_mapFunctor_comp F G v) (map_mapFunctor_comp F G w) (map_mapFunctor_comp F G x)
        (map_mapFunctor_comp F G y) (heq_of_eq (congrArg ((Functor.fn G _ _).map _ _).obj
          (mapMap_gen F f)))).trans List.map_map.symm) fun _ _ _ _ => HEq.rfl

section PreservesGenerators

theorem preservesGenerators_extend (F : D.resolution.left ⟶ D') : PreservesGenerators (extend F) :=
  ⟨fun _ _ _ => ⟨_, Word.ext rfl⟩, fun _ _ _ _ f => ⟨_, mapMap_gen F f⟩⟩

/-- Equal 1-morphisms between words have the same elementary 1-morphisms. -/
theorem Word.steps_eq {i j : ι} {x y x' y' : D.Word i j} {f : x ⟶ y} {g : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (h : HEq f g) : f.2.1 = g.2.1 := by
  subst hx hy; cases h; rfl

open LinearTwoCat (heq_obj map_obj_heq)

variable {G : D.words ⟶ D'.words} (hG : PreservesGenerators G) {i j l m : ι}

include hG

theorem PreservesGenerators.obj_eq (x : D.Word i j) :
    Word.map (G ≫ counit D') x = Functor.obj G i j x := by
  refine Word.ext ?_
  obtain ⟨_, p, rfl⟩ := x
  induction p with
  | nil => exact (congrArg letters (Functor.obj_unit G i)).symm
  | @cons l j p a ih =>
    obtain ⟨b, hb⟩ := hG.1 _ _ a
    have h : (⟨_, Path.cons (V := D.Ob) p a, rfl⟩ : D.Word i j) =
        Word.append ⟨_, p, rfl⟩ (Word.of a) := Word.ext rfl
    have h' : Functor.obj G i j (⟨_, Path.cons (V := D.Ob) p a, rfl⟩ : D.Word i j) =
        Word.append (Functor.obj G i l (⟨_, p, rfl⟩ : D.Word i l)) (Word.of b) :=
      (congrArg (Functor.obj G i j) h).trans ((Functor.obj_tensor G _ _).trans
        (congrArg (Word.append _) hb))
    refine Eq.trans ?_ (congrArg letters h').symm
    have hb' : Functor.obj (G ≫ counit D') l j (Word.of a) = b := congrArg Sigma.fst hb
    exact congrArg₂ (Path.cons (V := D'.Ob)) ih hb'

/-- The image of an elementary 1-morphism. -/
theorem PreservesGenerators.steps_singleton {v : D.Word i j} {w : D.Word l m} {x y : D.Word j l}
    (f : x.1 ⟶ y.1) : (((Functor.fn G i m).map _ _).obj
      (⟨_, [⟨j, l, v, w, x, y, f⟩], isComposite_val _⟩ :
        Word.Hom (v.append (x.append w)) (v.append (y.append w)))).2.1 =
      [mapStep (G ≫ counit D') ⟨j, l, v, w, x, y, f⟩] := by
  have h : (⟨_, [⟨j, l, v, w, x, y, f⟩], isComposite_val _⟩ :
      Word.Hom (v.append (x.append w)) (v.append (y.append w))) =
        (leftMap v _ _).obj ((rightMap w _ _).obj (Word.gen f)) :=
    Word.Hom.ext (congrArg (fun s => [s]) (congrArg₂ (fun v w =>
      (⟨_, _, v, w, x, y, f⟩ : D.Step i m)) v.append_nil.symm w.nil_append.symm))
  obtain ⟨g, hg⟩ := hG.2 j l x y f
  have h₁ : HEq (((Functor.fn G i m).map _ _).obj
        ((leftMap v _ _).obj ((rightMap w _ _).obj (Word.gen f))))
      ((leftMap (Functor.obj G i j v) _ _).obj
        ((rightMap (Functor.obj G l m w) _ _).obj (Word.gen g))) :=
    (heq_obj (Functor.obj_tensor G _ _) (Functor.obj_tensor G _ _) (Functor.fn_left G v _ _)
      ((rightMap w _ _).obj (Word.gen f))).trans
    (map_obj_heq (D'.words.left _) (Functor.obj_tensor G _ _) (Functor.obj_tensor G _ _)
      ((heq_obj (Functor.obj_tensor G _ _) (Functor.obj_tensor G _ _) (Functor.fn_right G w _ _)
        (Word.gen f)).trans (heq_of_eq (congrArg ((rightMap _ _ _).obj) hg))))
  refine (congrArg (fun t => (((Functor.fn G i m).map _ _).obj t).2.1) h).trans
    ((steps_eq ((Functor.obj_tensor G _ _).trans (congrArg _ (Functor.obj_tensor G _ _)))
      ((Functor.obj_tensor G _ _).trans (congrArg _ (Functor.obj_tensor G _ _))) h₁).trans ?_)
  exact congrArg (fun s => [s]) (step_ext ((append_nil _).trans (hG.obj_eq v).symm)
    ((nil_append _).trans (hG.obj_eq w).symm) (hG.obj_eq x).symm (hG.obj_eq y).symm
    (heq_of_eq (congrArg Sigma.fst hg).symm))

theorem PreservesGenerators.steps_eq {x y : D.Word i m} (f : x ⟶ y) :
    (((Functor.fn G i m).map x y).obj f).2.1 = f.2.1.map (mapStep (G ≫ counit D')) := by
  obtain ⟨f, L, hf⟩ := f
  induction L generalizing x with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hf
    exact congrArg (fun t => t.2.1) ((Functor.fn G i m).map_id x)
  | cons s L ih =>
    obtain ⟨rfl, g, hg, rfl⟩ := hf
    obtain ⟨_, _, v, w, a, b, p⟩ := s
    have h₂ : (⟨_, ⟨_, _, v, w, a, b, p⟩ :: L, rfl, g, hg, rfl⟩ :
        Word.Hom (v.append (a.append w)) y) =
        Word.Hom.comp (y := v.append (b.append w)) ⟨_, [⟨_, _, v, w, a, b, p⟩], isComposite_val _⟩
          ⟨g, L, hg⟩ := Word.Hom.ext rfl
    refine (congrArg (fun t => (((Functor.fn G i m).map _ _).obj t).2.1) h₂).trans
      ((congrArg (fun t : Word.Hom (Functor.obj G i m _) (Functor.obj G i m y) => t.2.1)
        ((Functor.fn G i m).map_comp _ _)).trans ?_)
    exact congrArg₂ (· ++ ·) (hG.steps_singleton p) (ih _ hg)

omit hG in
/-- A strict functor between resolutions that preserves generators is the extension of its
values. -/
theorem extend_comp_counit_eq {G : D.resolution.left ⟶ D'.resolution.left}
    (hG : PreservesGenerators G) : extend (G ≫ counit D') = G :=
  functor_ext (fun _ _ x => congrArg letters (hG.obj_eq x)) (fun _ _ _ _ f => (hG.steps_eq f).symm)
    fun _ _ _ _ => HEq.rfl

/-- **Weak functors.**  The strict functors between resolutions that preserve generators are the
strict functors out of the resolution. -/
def weakFunctorEquiv :
    {G : D.resolution.left ⟶ D'.resolution.left // PreservesGenerators G} ≃
      (D.resolution.left ⟶ D') where
  toFun G := G.1 ≫ counit D'
  invFun F := ⟨extend F, preservesGenerators_extend F⟩
  left_inv G := Subtype.ext (extend_comp_counit_eq G.2)
  right_inv F := extend_comp_counit F

end PreservesGenerators

end LinearGrayCat

end HigherFusion
