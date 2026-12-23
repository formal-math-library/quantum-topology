import Canon.Lemmas.HigherCat.SimplicialPower
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Equivalence

/-!
# The simplicial groupoids of constructible bundles

The constructible bundles over the `n`-simplex with a property that restrictions keep, in families
over simplices, form a simplicial groupoid.  Its classifying space is the space of such bundles, and
the restrictions to the vertices of the simplex are functors.

## Main definitions

* `HigherFusion.ConstructibleBundle.pullFunctor`,
  `HigherFusion.ConstructibleBundle.reindexFunctor`: the operators on bundles as functors.
* `HigherFusion.ConstructibleBundle.bundleGroupoid p n`: the simplicial groupoid.
* `HigherFusion.ConstructibleBundle.diagBundleGroupoid`: its classifying space.
* `HigherFusion.ConstructibleBundle.groupoidReindex`,
  `HigherFusion.ConstructibleBundle.vertexFunctor`: the restrictions along operators of the simplex,
  and to the vertices.
-/

open CategoryTheory Set Opposite Simplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (toVertexHom face lower simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp
  unzipMap unzipMap_mem unzipMap_mem_face)

namespace ConstructibleBundle

variable {P Q : ParameterSpace} {m n : ℕ}

/-- The restriction of bundles along a smooth map of the parameters, as a functor. -/
@[simps]
def pullFunctor (n : ℕ) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    ConstructibleBundle Q n ⥤ ConstructibleBundle P n where
  obj X := X.pull g hg
  map {X _} f :=
    { map := fun j w => Hom.map f j (w.1, g w.2.1, w.2.2)
      mapFrame := fun j w => Hom.mapFrame f j (w.1, g w.2.1, w.2.2)
      isFramedMap := fun j => (Hom.isFramedMap f j).pull (isSmooth_pullParam hg j) (fun _ _ => rfl)
        (X.isManifold j).subset
      link := fun i j h w hw hi => Hom.link f i j h (w.1, g w.2.1, w.2.2) hw hi }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Equal maps of the parameters give equal functors. -/
theorem pullFunctor_congr {g g' : P.Point → Q.Point} (h : g = g') (hg : IsSmooth g)
    (hg' : IsSmooth g') : pullFunctor n g hg = pullFunctor n g' hg' := by
  subst h
  rfl

section Reindex

variable (θ : Fin (m + 1) →o Fin (n + 1)) {X Y Z : ConstructibleBundle P n} (f : Hom X Y)

/-- The maps of the restriction of a morphism. -/
def Hom.reindexMap (j : Fin (m + 1)) :
    (P.prod (cube j)).Points (X.unzip (θ j)).dim → Fin (Y.unzip (θ j)).dim → ℝ :=
  ((X.reindex θ).unzip j).space.indicator fun w => f.map (θ j) (unzipPoint θ j w)

/-- Their homotopies of frames. -/
def Hom.reindexMapFrame (j : Fin (m + 1)) : (P.prod (cube j)).Points (X.unzip (θ j)).dim →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  ((X.reindex θ).unzip j).space.indicator fun w => f.mapFrame (θ j) (unzipPoint θ j w)

/-- The restriction of a morphism on the unzips. -/
theorem Hom.reindexMap_of_mem {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim}
    (hw : w ∈ ((X.reindex θ).unzip j).space) :
    f.reindexMap θ j w = f.map (θ j) (unzipPoint θ j w) ∧
      f.reindexMapFrame θ j w = f.mapFrame (θ j) (unzipPoint θ j w) :=
  ⟨indicator_of_mem hw fun w => f.map (θ j) (unzipPoint θ j w),
    indicator_of_mem hw fun w => f.mapFrame (θ j) (unzipPoint θ j w)⟩

/-- The restriction of a morphism leads to the unzips. -/
theorem Hom.reindexMap_mem {j : Fin (m + 1)} {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim}
    (hw : w ∈ ((X.reindex θ).unzip j).space) :
    (f.reindexMap θ j w, w.2) ∈ ((Y.reindex θ).unzip j).space := by
  rw [(f.reindexMap_of_mem θ hw).1]
  exact ⟨(f.isFramedMap (θ j)).mapsTo (unzipPoint θ j w) hw.1 (unzipMap_mem θ j hw.2), hw.2⟩

/-- The restriction of a morphism along an operator of the simplex. -/
def Hom.reindex : Hom (X.reindex θ) (Y.reindex θ) where
  map := f.reindexMap θ
  mapFrame := f.reindexMapFrame θ
  isFramedMap j := (f.isFramedMap (θ j)).pullOver (R' := P.prod (cube j))
    (g' := Prod.map _root_.id (unzipMap θ j)) (σ := _root_.id) (D := overCube P j)
    (D' := overCube P j)
    (isSmooth_unzipParam θ j) (fun _ hb => ⟨unzipMap_mem θ j hb, rfl⟩) Subset.rfl (fun _ hb => hb)
    (X.isManifold (θ j)).subset (Y.isManifold (θ j)).subset
  link i j h w hw hi := by
    have hb := f.reindexMap_mem θ hw
    have h₁ := f.reindexMap_of_mem θ hw
    have h₂ := Y.reindex_of_mem θ h (w := (f.reindexMap θ j w, w.2)) ⟨hb.1, hi⟩
    have h₃ := X.reindex_of_mem θ h (w := w) ⟨hw.1, hi⟩
    have h₄ := f.reindexMap_of_mem θ (w := ((X.reindex θ).link i j h w, w.2.1, lower h w.2.2))
      (((X.reindex θ).isFramedMap i j h).mapsTo w hw hi)
    rw [h₂.1, h₂.2, h₄.1, h₄.2, h₁.1, h₁.2, h₃.1, h₃.2, unzipPoint_lower]
    exact f.link (θ i) (θ j) (θ.monotone h) _ hw.1 (unzipMap_mem_face θ h hi)

/-- The restriction of bundles along an operator of the simplex, as a functor. -/
@[simps]
def reindexFunctor (P : ParameterSpace) (θ : Fin (m + 1) →o Fin (n + 1)) :
    ConstructibleBundle P n ⥤ ConstructibleBundle P m where
  obj X := X.reindex θ
  map f := Hom.reindex θ f
  map_id X := Hom.eq_id_iff.2 fun j w hw => by
    have h := (𝟙 X : Hom X X).reindexMap_of_mem θ hw
    have h' := Hom.eq_id_iff.1 (Eq.refl (𝟙 X : Hom X X)) (θ j) _ hw.1
    exact ⟨h.1.trans h'.1, fun t => (congrFun h.2 t).trans (h'.2 t)⟩
  map_comp {X _ _} f g := (Hom.comp_eq_iff.2 fun j w hw => by
    have h := Hom.reindexMap_of_mem θ (f ≫ g) hw
    have h₁ := Hom.reindexMap_of_mem θ f hw
    have h₂ := Hom.reindexMap_of_mem θ g (Hom.reindexMap_mem θ f hw)
    have h' := Hom.comp_eq_iff.1 (Eq.refl (f ≫ g)) (θ j) _ hw.1
    dsimp only [Hom.reindex]
    rw [h₂.1, h₂.2, h₁.1, h₁.2, h.1, h.2]
    exact h').symm

end Reindex

/-- The bundles over the `n`-simplex with the property `p`, in a family over a simplex, and their
restrictions. -/
abbrev StableProperty.pullFunctor (p : StableProperty) (n : ℕ) {L L' : SimplexCategoryᵒᵖ}
    (g : (simplex L'.unop.len).Point → (simplex L.unop.len).Point) (hg : IsSmooth g)
    (h : ∀ X : ConstructibleBundle (simplex L.unop.len) n, p.holds X → p.holds (X.pull g hg)) :
    ObjectProperty.FullSubcategory
      (p.holds : ConstructibleBundle (simplex L.unop.len) n → Prop) ⥤
    ObjectProperty.FullSubcategory
      (p.holds : ConstructibleBundle (simplex L'.unop.len) n → Prop) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ConstructibleBundle.pullFunctor n g hg)
    fun X => h X.obj X.property

/-- Equal maps of the parameters give equal functors. -/
theorem StableProperty.pullFunctor_congr (p : StableProperty) {L L' : SimplexCategoryᵒᵖ}
    {g g' : (simplex L'.unop.len).Point → (simplex L.unop.len).Point} (e : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g')
    (h : ∀ X : ConstructibleBundle (simplex L.unop.len) n, p.holds X → p.holds (X.pull g hg))
    (h' : ∀ X : ConstructibleBundle (simplex L.unop.len) n, p.holds X → p.holds (X.pull g' hg')) :
    p.pullFunctor n g hg h = p.pullFunctor n g' hg' h' := by
  subst e
  rfl

/-- The simplicial groupoid of the bundles over the `n`-simplex with the property `p`. -/
def bundleGroupoid (p : StableProperty) (n : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (Core (ObjectProperty.FullSubcategory
    (p.holds : ConstructibleBundle (simplex L.unop.len) n → Prop)))
  map α := (p.pullFunctor n (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
    fun _ h => p.pull _ h).core.toCatHom
  map_id L := by
    have h := p.pullFunctor_congr (n := n) (L := L) (L' := L) (simplexMap_id _)
      (isSmooth_simplexMap _) (ParameterSpace.contDiff_vec_retract _) (fun _ h => p.pull _ h)
        fun _ h => h
    exact congrArg (fun F => F.core.toCatHom) h
  map_comp {_ _ L} α β := by
    have h := p.pullFunctor_congr (n := n) (L' := L)
      (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) (isSmooth_simplexMap _)
        ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)) (fun _ h => p.pull _ h)
          fun _ h => p.pull _ (p.pull _ h)
    exact congrArg (fun F => F.core.toCatHom) h

/-- The isomorphisms of the groupoid as morphisms of constructible bundles. -/
abbrev groupoidForget (p : StableProperty) (n : ℕ) (L : SimplexCategoryᵒᵖ) :
    (bundleGroupoid p n).obj L ⥤ ConstructibleBundle (simplex L.unop.len) n :=
  Core.inclusion _ ⋙ ObjectProperty.ι _

/-- Isomorphisms of the groupoid are equal if the morphisms are. -/
theorem groupoidForget_map_injective {p : StableProperty} {L : SimplexCategoryᵒᵖ}
    {X Y : (bundleGroupoid p n).obj L} {f g : X ⟶ Y}
    (h : (groupoidForget p n L).map f = (groupoidForget p n L).map g) : f = g :=
  Core.hom_ext (ObjectProperty.hom_ext _ h)

/-- The restriction of the bundles along an operator of the simplex. -/
def groupoidReindex (p : StableProperty) (θ : Fin (m + 1) →o Fin (n + 1)) :
    bundleGroupoid p n ⟶ bundleGroupoid p m where
  app L := (ObjectProperty.lift
    (p.holds : ConstructibleBundle (simplex L.unop.len) m → Prop)
    (ObjectProperty.ι _ ⋙ reindexFunctor _ θ) fun X => p.reindex _ X.property).core.toCatHom
  naturality _ _ _ := rfl

/-- The restrictions of the bundles over the simplex to the vertices. -/
def vertexFunctor (p : StableProperty) (N : SimplexCategoryᵒᵖ) :
    bundleGroupoid p N.unop.len ⟶ HigherCat.simplicialPower (bundleGroupoid p 0) N where
  app L := (Functor.pi' fun v => ((groupoidReindex p (toVertexHom v)).app L).toFunctor).toCatHom
  naturality _ _ _ := rfl

/-- The bundles over the `n`-simplex with the property `p` are the classifying space of their
simplicial groupoid. -/
def diagBundleGroupoid (p : StableProperty) (N : SimplexCategoryᵒᵖ) :
    (fullBundles p ⋙ CobordismProgram.Bisimplicial.diag).obj N ≅
      HigherCat.diagNerve.obj (bundleGroupoid p N.unop.len) :=
  NatIso.ofComponents (fun L => ((Region.fullBundlesIso p N L).app L) ≪≫
    (HigherCat.isoChainsIso _).app L) fun _ => rfl

/-- The restriction along an operator of the simplex, in terms of classifying spaces. -/
theorem diagBundleGroupoid_inv_reindex (p : StableProperty) {N N' : SimplexCategoryᵒᵖ}
    (θ : N ⟶ N') :
    (diagBundleGroupoid p N).inv ≫ (fullBundles p ⋙ CobordismProgram.Bisimplicial.diag).map θ =
      HigherCat.diagNerve.map (groupoidReindex p θ.unop.toOrderHom) ≫
        (diagBundleGroupoid p N').inv := by
  have h : (fullBundles p ⋙ CobordismProgram.Bisimplicial.diag).map θ ≫
      (diagBundleGroupoid p N').hom = (diagBundleGroupoid p N).hom ≫
        HigherCat.diagNerve.map (groupoidReindex p θ.unop.toOrderHom) := rfl
  exact (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 h).trans (Category.assoc ..))

/-- The restrictions to the vertices, in terms of classifying spaces. -/
theorem diagBundleGroupoid_vertexFunctor (p : StableProperty) (N : SimplexCategoryᵒᵖ) :
    (diagBundleGroupoid p N).hom ≫ HigherCat.diagNerve.map (vertexFunctor p N) ≫
        (HigherCat.diagNervePower _ N).hom =
      (HigherCat.toVertexObjects (fullBundles p ⋙ CobordismProgram.Bisimplicial.diag)).app N ≫
        (HigherCat.vertexPower.obj N).map (diagBundleGroupoid p (op ⦋0⦌)).hom :=
  rfl

end ConstructibleBundle

end HigherFusion

end
