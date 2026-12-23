import Canon.Lemmas.InfinityCat.TypeFamiliesDelta
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The plural types with disjoint union

Call a type plural if it has no element or at least two.  The plural types contain the empty
type and are closed under disjoint unions, so they form a full symmetric monoidal subcategory
of the types with disjoint union, in which a pushout can be missing.  The families with plural
members are a full subcategory of the finite families of types, and their pullback along the
cut functor is an infinity-category with compatible tensor products.

## Main definitions and results

* `InfinityCat.PluralType`, `InfinityCat.PluralFam`: the plural types and their finite
  families.
* `InfinityCat.PluralFam.isSymmetricMonoidal_proj`: the families of plural types are a
  symmetric monoidal infinity-category.
* `InfinityCat.PluralFam.isDeltaMonoidal_deltaProj`: plural types with `n` compatible tensor
  products.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A type is plural if it has no element or at least two. -/
def IsPlural (X : Type) : Prop :=
  ∀ x : X, ∃ y, y ≠ x

/-- The category of plural types. -/
abbrev PluralType : Type 1 :=
  ObjectProperty.FullSubcategory (C := Type) IsPlural

/-- The category of finite families of plural types. -/
abbrev PluralFam : Type 1 :=
  ObjectProperty.FullSubcategory (C := TypeFam) fun X => ∀ i, IsPlural (X.mem i)

/-- A disjoint union of plural types is plural. -/
theorem IsPlural.sigma {ι : Type} {X : ι → Type} (h : ∀ i, IsPlural (X i)) :
    IsPlural (Σ i, X i) := by
  rintro ⟨i, x⟩
  obtain ⟨y, hy⟩ := h i x
  exact ⟨⟨i, y⟩, fun e => hy (eq_of_heq (Sigma.mk.inj e).2)⟩

namespace PluralFam

/-- The inclusion in the finite families of types. -/
abbrev incl : PluralFam ⥤ TypeFam :=
  ObjectProperty.ι _

/-- The index set of a family of plural types, as a functor to pointed finite sets. -/
def index : PluralFam ⥤ FinPtd.{1} :=
  incl ⋙ TypeFam.index

/-- The map from the nerve of the families of plural types to the nerve of pointed finite
sets. -/
def proj : nerve PluralFam ⟶ NFin.{1} :=
  nerveMap index

/-- A morphism of families of plural types whose partial map is a bijection onto the disjoint
union of the target has a coCartesian edge. -/
theorem isCoCartesianEdge_of_bijective {X Y : PluralFam} (f : X ⟶ Y)
    (hf : ∀ y : Y.obj.total, ∃! x, f.hom.1.2 x = some y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 fun Z g u hu => ?_
  obtain ⟨h, ⟨h1, h2⟩, huniq⟩ := TypeFam.existsUnique_of_bijective f.hom hf g.hom u hu
  refine ⟨ObjectProperty.homMk h, ⟨h1, ObjectProperty.hom_ext _ h2⟩, fun h' hh' => ?_⟩
  exact ObjectProperty.hom_ext _ (huniq h'.hom ⟨hh'.1, congrArg (fun k => k.hom) hh'.2⟩)

/-- The map to pointed finite sets is a coCartesian fibration: the pushforward of a family of
plural types has plural members. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  let Y : PluralFam :=
    ⟨TypeFam.push α X.obj.mem, fun _ => IsPlural.sigma fun i => X.property i.1⟩
  let g : X ⟶ Y := ObjectProperty.homMk (TypeFam.toPush α X.obj.mem)
  exact ⟨ComposableArrows.mk₁ g, ComposableArrows.ext₀ rfl, nerveMap_app_mk₁ index g,
    isCoCartesianEdge_of_bijective g (TypeFam.existsUnique_toPushFun α X.obj.mem)⟩

/-! ### The fibres and the Segal condition -/

/-- The tuples of plural types as families. -/
def fam (n : ℕ) : (Fin n → PluralType) ⥤ PluralFam where
  obj X := ⟨⟨n, fun i => (X i).obj⟩, fun i => (X i).property⟩
  map φ := ObjectProperty.homMk ((TypeFam.fam n).map fun i => (φ i).hom)

/-- A plural type as a family with one member. -/
def single : PluralType ⥤ PluralFam where
  obj A := ⟨TypeFam.single.obj A.obj, fun _ => A.property⟩
  map φ := ObjectProperty.homMk (TypeFam.single.map φ.hom)

/-- A vertex of the fibre over `⟨n⟩` is a tuple of plural types. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve PluralFam) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → PluralType, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨⟨⟨n', X'⟩, hX'⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : n' = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  subst hcard
  exact ⟨fun i => ⟨X' i, hX' i⟩, rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a tuple of maps of plural types. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve PluralFam) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → PluralType) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨⟨⟨n₁, X'⟩, hX'⟩, ⟨⟨n₂, Y'⟩, hY'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have he' : (nerveMap incl).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (fibre TypeFam.proj (NFin.pt n)).obj (op ⦋1⦌) := he
  obtain ⟨X, Y, φ, hφ⟩ := TypeFam.exists_of_mem_fibre_one _ he'
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
    ((nerveMap_app_mk₁ incl f).symm.trans hφ)
  have e₁ : (⟨n₁, X'⟩ : TypeFam) = ⟨n, X⟩ := h₁
  have e₂ : (⟨n₂, Y'⟩ : TypeFam) = ⟨n, Y⟩ := h₂
  cases e₁
  cases e₂
  refine ⟨fun i => ⟨X i, hX' i⟩, fun i => ⟨Y i, hY' i⟩,
    fun i => ObjectProperty.homMk (φ i), ?_⟩
  refine congrArg ComposableArrows.mk₁ (ObjectProperty.hom_ext _ ?_)
  exact hf.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The functor from tuples is injective on objects. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun X Y h => by
  funext i
  exact ObjectProperty.FullSubcategory.ext (congrFun (TypeFam.fam_obj_injective n
    (a₁ := fun i => (X i).obj) (a₂ := fun i => (Y i).obj) (congrArg (·.obj) h)) i)

/-- The functor from tuples is faithful. -/
instance fam_faithful (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := by
    funext i
    exact ObjectProperty.hom_ext _ (congrFun ((TypeFam.fam n).map_injective
      (X := fun j => (X j).obj) (Y := fun j => (Y j).obj) (a₁ := fun j => (φ j).hom)
      (a₂ := fun j => (ψ j).hom) (congrArg (fun k => k.hom) h)) i)

/-- The functor from plural types is injective on objects. -/
theorem single_obj_injective : Function.Injective single.obj := fun _ _ h =>
  ObjectProperty.FullSubcategory.ext (TypeFam.single_obj_injective (congrArg (·.obj) h))

/-- The functor from plural types is faithful. -/
instance single_faithful : single.Faithful where
  map_injective {_ _} _ _ h :=
    ObjectProperty.hom_ext _ (TypeFam.single.map_injective (congrArg (fun k => k.hom) h))

/-- The nerve of the functor from tuples takes values in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → PluralType) (FinPtd.of.{1} n))

/-- The nerve of the functor from plural types takes values in the underlying
infinity-category. -/
theorem range_nerveMap_single_le :
    Subcomplex.range (nerveMap single) ≤ underlying proj :=
  range_le_fibre proj _ _ (nerveMap_const (J := PluralType) (FinPtd.of.{1} 1))

/-- The fibre over `⟨n⟩` is the nerve of the category of tuples of plural types. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fin n → PluralType) ≅ (fibre proj (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre over `⟨n⟩` followed by the inclusion is the nerve of the
functor from tuples. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The underlying infinity-category is the nerve of the category of plural types. -/
noncomputable def underlyingIso : nerve PluralType ≅ (underlying proj : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le) :=
    isIso_lift_nerveMap single single_obj_injective _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A :=
          ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        exact ⟨ComposableArrows.mk₀ A, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A :=
          ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        obtain ⟨B, rfl⟩ : ∃ B, Y = fun _ => B :=
          ⟨Y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        refine ⟨ComposableArrows.mk₁ (φ 0), (nerveMap_app_mk₁ _ _).trans ?_⟩
        congr 1
        refine ObjectProperty.hom_ext _ (TypeFam.hom_ext rfl
          (funext fun (x : Σ _ : Fin 1, A.obj) => ?_))
        obtain ⟨i, a⟩ := x
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
  asIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le)

/-- The isomorphism to the underlying infinity-category followed by the inclusion is the
nerve of the functor from plural types. -/
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap single :=
  rfl

/-- The morphism from a tuple of plural types to its member of index `i`. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => PluralType) i ⋙ single where
  app X := ObjectProperty.homMk (TypeFam.evalHom i fun j => (X j).obj)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((TypeFam.evalTransformation n i).naturality fun j => (f j).hom)

/-- The morphisms to the members of index `i` lie over `ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → PluralType) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{1} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{1} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The families of plural types are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => PluralType) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_of_transformation index
        (FinPtd.rho.{1} n i) (Pi.eval (fun _ : Fin n => PluralType) i) (evalTransformation n i)
        (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
        (transformationFunctor_evalTransformation_comp_index n i)
        (fun X => isCoCartesianEdge_of_bijective _
          (TypeFam.existsUnique_evalFun i fun j => (X j).obj)), ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n =>
        nerveMap (Pi.eval (fun _ : Fin n => PluralType) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => PluralType) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => PluralType) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

/-- The plural types with `n` compatible tensor products, all of them the disjoint union. -/
noncomputable abbrev deltaProj (n : ℕ) :
    pullback proj (NDelta.cut.{1} n) ⟶ NDelta.{1} n :=
  pullback.snd _ _

/-- The square defining the plural types with `n` compatible tensor products is a pullback. -/
theorem isPullback_deltaProj (n : ℕ) :
    IsPullback (pullback.fst proj (NDelta.cut.{1} n)) (deltaProj n) proj (NDelta.cut.{1} n) :=
  IsPullback.of_hasPullback _ _

/-- The plural types with `n` compatible tensor products are an infinity-category with `n`
compatible tensor products. -/
theorem isDeltaMonoidal_deltaProj (n : ℕ) : IsDeltaMonoidal n (deltaProj n) :=
  isDeltaMonoidal_of_isPullback_cut (isPullback_deltaProj n) isSymmetricMonoidal_proj

end PluralFam

end InfinityCat
