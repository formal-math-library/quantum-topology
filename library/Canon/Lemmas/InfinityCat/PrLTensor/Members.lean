import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CoherentVertices

/-!
# The operad of the members of a family of presentable infinity-categories

Let `o` be a family of presentable infinity-categories.  The finite families with members in `o`
form a simplicial category, and its homotopy coherent nerve is the full part on these families of
the operad of presentable infinity-categories.  If the index set of `o` is small this nerve lives
one universe below the operad, so it is a small model of the operad as soon as `o` contains every
presentable infinity-category up to equivalence.

## Main definitions and results

* `InfinityCat.PrLTensorOf o`, with the map `InfinityCat.PrLTensorOf.proj` to `N(Fin_*)` and the map
  `InfinityCat.PrLTensorOf.inclusion` of its lift to the operad of all presentable
  infinity-categories.
* `InfinityCat.PrLTensorOf.exists_iso`: the lift as a full part.
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- The vertex of a morphism of a simplicial subcategory. -/
theorem SimplicialSubcategory.homEquiv'_val {C : Type*} [Category.{u} C] [SimplicialCategory C]
    {O : Type*} (P : SimplicialSubcategory C O) {x y : P.Obj} (f : x ⟶ y) :
    (homEquiv' x y f : (P.hom x y : SSet.{u}) _⦋0⦌) = ⟨homEquiv' _ _ f.1, f.2⟩ :=
  (SSet.unitHomEquiv (P.hom x y : SSet.{u})).apply_symm_apply _

variable {J : Type u} (o : J → PresentableObj.{w, u})

namespace PresentableFamily

/-- The finite family of members of `o` with given indices. -/
def named (X : Σ n : ℕ, Fin n → J) : PresentableFamily.{w, u} := ⟨X.1, fun i => o (X.2 i)⟩

/-- The simplicial category of the finite families with members in `o`. -/
def subcategoryOf : SimplicialSubcategory CatFamily.{u} (Σ n : ℕ, Fin n → J) where
  obj X := toCatFamily (named o X)
  hom X Y := subcategory.hom (named o X) (named o Y)
  id_mem _ := subcategory.id_mem _
  comp_mem := subcategory.comp_mem

namespace subcategoryOf

/-- The inclusion of the families with members in `o`. -/
def toSubcategory : EnrichedFunctor SSet.{u} (subcategoryOf o).Obj subcategory.{w, u}.Obj where
  obj X := named o X
  map X Y := 𝟙 (subcategory.hom (named o X) (named o Y) : SSet.{u})
  map_id _ := Category.comp_id _
  map_comp _ _ _ := rfl

/-- The inclusion keeps the morphisms of families. -/
theorem underlying_toSubcategory_map {X Y : (subcategoryOf o).Obj} (g : X ⟶ Y) :
    ((CoherentNerve.underlying (toSubcategory o)).map g).1 = g.1 := by
  have h := (congrArg (homEquiv' _ _) (CoherentNerve.underlying_map (toSubcategory o) g)).trans
    ((homEquiv' _ _).apply_symm_apply _)
  refine (homEquiv' (toCatFamily (named o X)) (toCatFamily (named o Y))).injective ?_
  exact (congrArg Subtype.val (subcategory.{w, u}.homEquiv'_val _)).symm.trans
    ((congrArg Subtype.val h).trans (congrArg Subtype.val ((subcategoryOf o).homEquiv'_val g)))

/-- The functor to pointed finite sets. -/
def indexFunctor : (subcategoryOf o).Obj ⥤ FinPtd.{u} where
  obj X := FinPtd.of X.1
  map f := CatFamily.indexFunctor.map f.1

theorem isConstantOnEdges_indexFunctor : CoherentNerve.IsConstantOnEdges (indexFunctor o) :=
  fun X Y e => CatFamily.isConstantOnEdges_indexFunctor (X := toCatFamily (named o X))
    (Y := toCatFamily (named o Y)) e.1

end subcategoryOf

end PresentableFamily

open PresentableFamily (named subcategoryOf)

/-- The operad of the members of `o`: the homotopy coherent nerve of the simplicial category of
finite families of members of `o` and the functors that preserve small colimits separately in each
variable. -/
def PrLTensorOf : SSet.{u} := SimplicialNerve (subcategoryOf o).Obj

namespace PrLTensorOf

/-- The inclusion in the operad of all presentable infinity-categories. -/
def inclusion : SSet.uliftFunctor.{u + 1}.obj (PrLTensorOf o) ⟶ PrLTensor.{w, u} where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S.down (subcategoryOf.toSubcategory o)
  naturality _ _ _ := rfl

/-- The map to `N(Fin_*)`. -/
def proj : PrLTensorOf o ⟶ NFin.{u} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (subcategoryOf.isConstantOnEdges_indexFunctor o) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality
      (subcategoryOf.isConstantOnEdges_indexFunctor o) g.unop S

/-- The inclusion lies over `N(Fin_*)`. -/
theorem inclusion_proj : inclusion o ≫ PrLTensor.proj =
    SSet.uliftFunctor.{u + 1}.map (proj o) ≫ NFin.ofULift := by
  ext d ⟨S⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  let F := subcategoryOf.toSubcategory o
  let p := CoherentNerve.edgePath (ULift.up.{u} i) (ULift.up j) (leOfHom h : i ≤ j)
  have h₁ := CoherentNerve.underlying_comp_map (EnrichedFunctor.comp SSet S F)
    PresentableFamily.subcategory.{w, u}.inclusion p
  have h₂ := CoherentNerve.underlying_comp_map S F p
  refine (congrArg (CatFamily.indexFunctor.{u}.map) h₁).trans ?_
  refine congrArg (CatFamily.indexFunctor.{u}.map)
    (((homEquiv' _ _).symm_apply_apply _).trans ((congrArg Subtype.val h₂).trans ?_))
  exact subcategoryOf.underlying_toSubcategory_map o _

/-- The families with members in `o`, as objects of the operad. -/
def families : Set (PrLTensor.{w, u} _⦋0⦌) :=
  Set.range fun X : Σ n : ℕ, Fin n → J => PrLTensor.object fun i => o (X.2 i)

variable {o}

/-- Distinct simplices stay distinct if the members of `o` are distinct. -/
theorem inclusion_app_injective (ho : Function.Injective o) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclusion o).app d) := by
  have hn : Function.Injective (named o) := by
    rintro ⟨m, C⟩ ⟨n, D⟩ h
    obtain rfl : m = n := congrArg Sigma.fst h
    exact congrArg (Sigma.mk m) (funext fun i => ho (congrFun (eq_of_heq (Sigma.mk.inj h).2) i))
  rintro ⟨T⟩ ⟨T'⟩ h
  refine congrArg ULift.up ?_
  cases T with | mk obj map hid hcomp => ?_
  cases T' with | mk obj' map' hid' hcomp' => ?_
  obtain rfl : obj = obj' := funext fun a => hn (congrFun (EnrichedFunctor.mk.inj h).1 a)
  have h' := eq_of_heq (EnrichedFunctor.mk.inj h).2
  obtain rfl : map = map' := by
    funext i j
    ext d s
    exact ConcreteCategory.congr_hom (congr_app (congrFun₂ h' i j) d) s
  rfl

/-- A simplex whose families have members in `o` comes from one of `o`. -/
theorem exists_inclusion_eq {n : ℕ} (S : PrLTensor.{w, u} _⦋n⦌)
    (hS : ∀ i, ∃ X : Σ n : ℕ, Fin n → J, EnrichedFunctor.obj S i = named o X) :
    ∃ T, (inclusion o).app (op ⦋n⦌) T = S := by
  choose c hc using hS
  cases S with | mk obj map hid hcomp => ?_
  obtain rfl : obj = fun a => named o (c a) := funext hc
  exact ⟨⟨⟨c, map, hid, hcomp⟩⟩, rfl⟩

/-- The inclusion hits the simplices whose families have members in `o`. -/
theorem range_inclusion (o : J → PresentableObj.{w, u}) :
    Subcomplex.range (inclusion o) = fullSubcomplex PrLTensor.{w, u} (families o) := by
  refine le_antisymm (range_le_fullSubcomplex _ ?_) ?_
  · rintro ⟨y⟩
    obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
    exact ⟨X, rfl⟩
  · rintro ⟨n⟩ S hS
    refine exists_inclusion_eq S fun ⟨⟨k⟩⟩ => ?_
    obtain ⟨X, hX⟩ := hS (SimplexCategory.const ⦋0⦌ n k)
    exact ⟨X, (congrArg (fun T : PrLTensor.{w, u} _⦋0⦌ => EnrichedFunctor.obj T ⟨⟨0⟩⟩) hX).symm⟩

/-- **The lift of the operad of the members of `o` is a full part** of the operad of presentable
infinity-categories, if the members of `o` are distinct. -/
theorem exists_iso (ho : Function.Injective o) :
    ∃ e : SSet.uliftFunctor.{u + 1}.obj (PrLTensorOf o) ≅
      (fullSubcomplex PrLTensor.{w, u} (families o) : SSet.{u + 1}),
      e.hom ≫ (fullSubcomplex PrLTensor.{w, u} (families o)).ι = inclusion o := by
  have : ∀ d, Mono ((inclusion o).app d) := fun d =>
    (mono_iff_injective _).2 (inclusion_app_injective ho d)
  have : Mono (inclusion o) := NatTrans.mono_of_mono_app _
  exact ⟨asIso (Subcomplex.toRange (inclusion o)) ≪≫ Subcomplex.eqToIso (range_inclusion o),
    Subcomplex.toRange_ι (inclusion o)⟩

end PrLTensorOf

end InfinityCat

end
