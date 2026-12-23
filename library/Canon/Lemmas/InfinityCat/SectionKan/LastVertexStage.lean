import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta
import Canon.Lemmas.InfinityCat.SectionKan.Stage

/-!
# The stage of the maps that keep the last vertex

In the stage of the subcategory of `Δ¹ᵒᵖ` of the maps that keep the last vertex, the part at
time `0` is coreflective: the coreflection of an interval at time `1` is that interval with a
further last vertex, and its counit leaves that vertex out.  The point is a zero object of the
part at time `0`.  Free modules are transports along the counit (compare Lurie, *Higher
algebra*, Corollary 4.2.4.8).

## Main definitions

* `InfinityCat.SectionKan.LastVertexStage.keepsLast`: the maps that keep the last vertex.
* `InfinityCat.SectionKan.LastVertexStage.coreflection` and `InfinityCat.SectionKan.LastVertexStage.counit`.
* `InfinityCat.SectionKan.LastVertexStage.fromPoint`, `InfinityCat.SectionKan.LastVertexStage.toPoint`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.SectionKan.LastVertexStage

/-- The maps of `Δ¹ᵒᵖ` that keep the last vertex. -/
def keepsLast : MorphismProperty (DeltaN.{u} 1)ᵒᵖ :=
  fun _ _ f => (f.unop 0).toOrderHom (Fin.last _) = Fin.last _

instance : keepsLast.{u}.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change (f.unop 0).toOrderHom ((g.unop 0).toOrderHom (Fin.last _)) = Fin.last _
    rw [hg, hf]

/-- The stage. -/
abbrev Cyl : Type u := Stage (fun _ : (DeltaN.{u} 1)ᵒᵖ => True) keepsLast

/-- The part at time `0`. -/
abbrev Bot : Type u := Stage.Bottom (fun _ : (DeltaN.{u} 1)ᵒᵖ => True) keepsLast

/-- The inclusion of the part at time `0`. -/
abbrev incl : Bot.{u} ⥤ Cyl.{u} := Stage.bottom _ _

/-- The interval underlying an object of the part at time `0`. -/
abbrev base : Bot.{u} ⥤ (DeltaN.{u} 1)ᵒᵖ := incl ⋙ Stage.proj _ _

/-- An interval at time `0`. -/
abbrev atBot (X : (DeltaN.{u} 1)ᵒᵖ) : Bot.{u} := ⟨⟨X, 0, fun _ => trivial⟩, rfl⟩

/-! ### The coreflection -/

/-- The extension of a monotone map to one more point, sent to the greatest. -/
def extendOrderHom {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : Fin (a + 2) →o Fin (b + 1) where
  toFun := Fin.lastCases (Fin.last _) f
  monotone' i j hij := by
    induction j using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => simpa using f.monotone (Fin.castSucc_le_castSucc_iff.1 hij)

theorem extendOrderHom_last {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) :
    extendOrderHom f (Fin.last _) = Fin.last _ := by
  change Fin.lastCases (motive := fun _ => Fin (b + 1)) (Fin.last b) f (Fin.last _) = _
  exact Fin.lastCases_last

theorem extendOrderHom_castSucc {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) (i : Fin (a + 1)) :
    extendOrderHom f i.castSucc = f i := by
  change Fin.lastCases (motive := fun _ => Fin (b + 1)) (Fin.last b) f i.castSucc = _
  exact Fin.lastCases_castSucc i

/-- The extension of a map to the interval with a further last vertex that keeps it. -/
def extendTop {X Y : DeltaN.{u} 1} (f : X ⟶ Y) : DeltaN.addMarked.obj X ⟶ Y := fun k =>
  SimplexCategory.Hom.mk (extendOrderHom (f k).toOrderHom)

theorem extendTop_last {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (k : Fin 1) :
    (extendTop f k).toOrderHom (Fin.last _) = Fin.last _ :=
  extendOrderHom_last _

theorem skipMarked_extendTop {X Y : DeltaN.{u} 1} (f : X ⟶ Y) :
    DeltaN.skipMarked.app X ≫ extendTop f = f :=
  funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    (congrArg ((extendTop f k).toOrderHom) (Fin.succAbove_last_apply i)).trans
      (extendOrderHom_castSucc _ i)))

/-- Maps out of the interval with a further last vertex that keep it agree as soon as they agree
on the interval. -/
theorem addMarked_hom_ext {X Y : DeltaN.{u} 1} {f g : DeltaN.addMarked.obj X ⟶ Y}
    (hf : (f 0).toOrderHom (Fin.last _) = Fin.last _)
    (hg : (g 0).toOrderHom (Fin.last _) = Fin.last _)
    (h : DeltaN.skipMarked.app X ≫ f = DeltaN.skipMarked.app X ≫ g) : f = g :=
  funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    induction i using Fin.lastCases with
    | last => exact hf.trans hg.symm
    | cast i =>
      have e := congrArg (fun φ : X ⟶ Y => (φ 0).toOrderHom i) h
      exact (congrArg _ (Fin.succAbove_last_apply i).symm).trans
        (e.trans (congrArg _ (Fin.succAbove_last_apply i)))

/-- The coreflection on objects. -/
def coreflectionObj : Cyl.{u} → Bot.{u}
  | ⟨X, 0, _⟩ => atBot X
  | ⟨X, 1, _⟩ => atBot (op (DeltaN.addMarked.obj X.unop))

/-- The counit on objects. -/
def counitApp : ∀ a : Cyl.{u}, incl.obj (coreflectionObj a) ⟶ a
  | ⟨_, 0, _⟩ => 𝟙 _
  | ⟨X, 1, _⟩ => ⟨(DeltaN.skipMarked.app X.unop).op, Fin.zero_le _,
      fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- A map out of the part at time `0` factors through the coreflection. -/
def toCoreflection : ∀ {t : Bot.{u}} {a : Cyl.{u}}, (incl.obj t ⟶ a) → (t ⟶ coreflectionObj a)
  | _, ⟨_, 0, _⟩, f => ObjectProperty.homMk f
  | t, ⟨_, 1, _⟩, f => ObjectProperty.homMk ⟨(extendTop f.1.unop).op,
      le_of_eq t.property, fun _ => extendTop_last _ 0⟩

theorem toCoreflection_counit : ∀ {t : Bot.{u}} {a : Cyl.{u}} (f : incl.obj t ⟶ a),
    incl.map (toCoreflection f) ≫ counitApp a = f
  | _, ⟨_, 0, _⟩, f => Category.comp_id f
  | _, ⟨_, 1, _⟩, f => Stage.hom_ext (Quiver.Hom.unop_inj (skipMarked_extendTop f.1.unop))

theorem coreflection_hom_ext : ∀ {t : Bot.{u}} {a : Cyl.{u}} {g g' : t ⟶ coreflectionObj a},
    incl.map g ≫ counitApp a = incl.map g' ≫ counitApp a → g = g'
  | _, ⟨_, 0, _⟩, _, _, h =>
    ObjectProperty.hom_ext _ ((Category.comp_id _).symm.trans (h.trans (Category.comp_id _)))
  | _, ⟨_, 1, _⟩, g, g', h =>
    ObjectProperty.hom_ext _ (Stage.hom_ext (Quiver.Hom.unop_inj (addMarked_hom_ext
      (g.hom.2.2 rfl) (g'.hom.2.2 rfl) (congrArg (fun e => e.1.unop) h))))

/-- The coreflection onto the part at time `0`. -/
def coreflection : Cyl.{u} ⥤ Bot.{u} where
  obj := coreflectionObj
  map f := toCoreflection (counitApp _ ≫ f)
  map_id a := coreflection_hom_ext (by
    rw [toCoreflection_counit, incl.map_id, Category.id_comp, Category.comp_id])
  map_comp f g := coreflection_hom_ext (by
    rw [toCoreflection_counit, incl.map_comp, Category.assoc, toCoreflection_counit,
      reassoc_of% toCoreflection_counit]
    simp)

/-- The counit of the coreflection. -/
def counit : coreflection.{u} ⋙ incl ⟶ 𝟭 _ where
  app := counitApp
  naturality _ _ _ := toCoreflection_counit _

theorem coreflection_incl_obj : ∀ t : Bot.{u}, coreflection.obj (incl.obj t) = t
  | ⟨⟨_, 0, _⟩, _⟩ => rfl
  | ⟨⟨_, 1, _⟩, h⟩ => absurd (show (1 : Fin 2) = 0 from h) (by decide)

theorem counit_app_incl : ∀ t : Bot.{u},
    counit.app (incl.obj t) = eqToHom (congrArg incl.obj (coreflection_incl_obj t))
  | ⟨⟨_, 0, _⟩, _⟩ => rfl
  | ⟨⟨_, 1, _⟩, h⟩ => absurd (show (1 : Fin 2) = 0 from h) (by decide)

/-- The coreflection is the identity on the part at time `0`. -/
theorem incl_coreflection : incl.{u} ⋙ coreflection = 𝟭 Bot.{u} :=
  CategoryTheory.Functor.ext coreflection_incl_obj fun s t f => coreflection_hom_ext (by
    refine (toCoreflection_counit _).trans ?_
    change counit.app (incl.obj s) ≫ incl.map f =
      incl.map (eqToHom _ ≫ f ≫ eqToHom _) ≫ counit.app (incl.obj t)
    simp only [counit_app_incl, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id])

/-! ### The point -/

/-- The point, at time `0`. -/
abbrev point : Bot.{u} := atBot (op DeltaN.point)

/-- An object has one map to the point. -/
instance subsingleton_toPoint (t : Bot.{u}) : Subsingleton (t ⟶ point) :=
  ⟨fun f g => ObjectProperty.hom_ext _ (Stage.hom_ext (Quiver.Hom.unop_inj (funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact (f.hom.2.2 rfl).trans (g.hom.2.2 rfl).symm)))⟩

/-- The point has one map to an object. -/
instance subsingleton_fromPoint (t : Bot.{u}) : Subsingleton (point ⟶ t) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Stage.hom_ext (Quiver.Hom.unop_inj
    (Subsingleton.elim (α := _ ⟶ DeltaN.point.{u}) _ _)))⟩

/-- The transformation from the constant functor at the point. -/
def fromPoint : (Functor.const Bot.{u}).obj point ⟶ 𝟭 _ where
  app t := ObjectProperty.homMk
    ⟨Quiver.Hom.op (X := t.obj.obj.unop) (Y := DeltaN.point.{u})
        fun k => SimplexCategory.const (t.obj.obj.unop.shape k) ⦋0⦌ 0,
      Fin.zero_le _, fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
  naturality _ t _ := Subsingleton.elim (α := point ⟶ t) _ _

/-- The transformation to the constant functor at the point. -/
def toPoint : 𝟭 Bot.{u} ⟶ (Functor.const _).obj point where
  app t := ObjectProperty.homMk
    ⟨Quiver.Hom.op (X := DeltaN.point.{u}) (Y := t.obj.obj.unop)
        fun k => SimplexCategory.const ⦋0⦌ (t.obj.obj.unop.shape k) (Fin.last _),
      le_of_eq t.property, fun _ => rfl⟩
  naturality s _ _ := Subsingleton.elim (α := s ⟶ point) _ _

/-! ### Inert maps -/

/-- Leaving out the further last vertex is inert. -/
theorem isInert_skipMarked (X : DeltaN.{u} 1) : DeltaN.IsInert (DeltaN.skipMarked.app X) :=
  fun k i => by
    change (((Fin.last ((X.shape k).len + 1)).succAbove i : Fin _) : ℕ) =
      ((Fin.last ((X.shape k).len + 1)).succAbove 0 : Fin _) + i
    simp

/-- Adjoining a last vertex to a map that keeps the last vertex and is inert gives an inert
map. -/
theorem isInert_addMarked {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (hf : DeltaN.IsInert f)
    (hl : (f 0).toOrderHom (Fin.last _) = Fin.last _) :
    DeltaN.IsInert (DeltaN.addMarked.map f) := fun k i => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have h₀ : (((SimplexCategory.addTop.map (f 0)).toOrderHom 0 : Fin _) : ℕ) =
      ((f 0).toOrderHom 0 : ℕ) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f 0) 0)
  refine Eq.trans ?_ (congrArg (· + (i : ℕ)) h₀.symm)
  induction i using Fin.lastCases with
  | last =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f 0))).trans ?_
    have h : (Y.shape 0).len = ((f 0).toOrderHom 0 : ℕ) + (X.shape 0).len :=
      (congrArg Fin.val hl).symm.trans (hf 0 (Fin.last _))
    exact (congrArg (· + 1) h).trans (add_assoc _ _ _)
  | cast i =>
    exact (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f 0) i)).trans (hf 0 i)

end InfinityCat.SectionKan.LastVertexStage
