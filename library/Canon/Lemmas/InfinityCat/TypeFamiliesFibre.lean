import Canon.Lemmas.InfinityCat.TypeFamilies
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# The fibres of the families of types over pointed finite sets

The fibre of the nerve of finite families of types over the pointed set `⟨n⟩` is the nerve of
the category of `n`-tuples of types and `n`-tuples of maps; in particular the underlying
∞-category, the fibre over `⟨1⟩`, is the nerve of the category of types.

## Main definitions and results

* `InfinityCat.TypeFam.fam n`: the functor from `n`-tuples of types to finite families.
* `InfinityCat.TypeFam.single`: the functor from types to finite families, a type being the
  family with that one member.
* `InfinityCat.TypeFam.fibreIso n`: the isomorphism from the nerve of the category of
  `n`-tuples of types to the fibre over `⟨n⟩`.
* `InfinityCat.TypeFam.underlyingIso`: the isomorphism from the nerve of the category of types
  to the underlying ∞-category.
* `InfinityCat.TypeFam.exists_hom_ne`: the category of finite families of types is not a
  preorder.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeFam

/-- The functor from `n`-tuples of types, with `n`-tuples of maps as morphisms, to finite
families of types: the index set is not changed and the partial map is defined everywhere. -/
def fam (n : ℕ) : (Fin n → Type) ⥤ TypeFam where
  obj X := ⟨n, X⟩
  map φ := ⟨(some, fun x => some ⟨x.1, φ x.1 x.2⟩), fun _ => rfl⟩

/-- The functor from types to finite families of types that sends a type to the family with
that one member. -/
def single : Type ⥤ TypeFam where
  obj A := ⟨1, fun _ => A⟩
  map φ := ⟨(some, fun x => some ⟨x.1, φ x.2⟩), fun _ => rfl⟩

/-- A vertex of the fibre over `⟨n⟩` is a family of `n` types. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve TypeFam) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → Type, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : X.card = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  obtain ⟨n', X'⟩ := X
  change n' = n at hcard
  subst hcard
  exact ⟨X', rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a family of `n` maps between two families of `n`
types. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve TypeFam) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → Type) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{1}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) = ComposableArrows.mk₁ (index.map f) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ index f))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, X'⟩ := X
  obtain ⟨n₂, Y'⟩ := Y
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : f.1.1 = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ index.map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  have key : ∀ x : Σ i, X' i, ∃ b : Y' x.1, f.1.2 x = some ⟨x.1, b⟩ := by
    intro x
    have hx := f.2 x
    rw [hf'] at hx
    cases hy : f.1.2 x with
    | none =>
      rw [hy] at hx
      exact absurd hx (by simp)
    | some y =>
      rw [hy] at hx
      obtain ⟨j, b⟩ := y
      obtain rfl : j = x.1 := Option.some.inj hx
      exact ⟨b, rfl⟩
  choose φ hφ using key
  refine ⟨X', Y', fun i => ↾fun a => φ ⟨i, a⟩, ?_⟩
  congr 1
  exact hom_ext hf' (funext fun x => hφ x)

/-- The nerve of the functor from `n`-tuples of types takes values in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → Type) (FinPtd.of.{1} n))

/-- The nerve of the functor from types takes values in the underlying ∞-category. -/
theorem range_nerveMap_single_le :
    Subcomplex.range (nerveMap single) ≤ underlying proj :=
  range_le_fibre proj _ _ (nerveMap_const (J := Type) (FinPtd.of.{1} 1))

/-- The functor from `n`-tuples of types to finite families is injective on objects. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun _ _ h =>
  eq_of_heq (TypeFam.mk.inj h).2

/-- The functor from `n`-tuples of types to finite families is faithful. -/
instance fam_faithful (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have h1 : (some ⟨i, φ i a⟩ : Option (Σ j, Y j)) = some ⟨i, ψ i a⟩ :=
      congrFun (congrArg (fun f : (fam n).obj X ⟶ (fam n).obj Y => f.1.2) h) ⟨i, a⟩
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2

/-- The functor from types to finite families is injective on objects. -/
theorem single_obj_injective : Function.Injective single.obj := fun _ _ h =>
  congrFun (eq_of_heq (TypeFam.mk.inj h).2) 0

/-- The functor from types to finite families is faithful. -/
instance single_faithful : single.Faithful where
  map_injective {A B} φ ψ h := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have h1 : (some ⟨0, φ a⟩ : Option (Σ _ : Fin 1, B)) = some ⟨0, ψ a⟩ :=
      congrFun (congrArg (fun f : single.obj A ⟶ single.obj B => f.1.2) h)
        (⟨0, a⟩ : Σ _ : Fin 1, A)
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2

/-- The category of finite families of types is not a preorder: the family whose one member
is the type with two elements has an endomorphism other than the identity, the exchange of
the two elements. -/
theorem exists_hom_ne : ∃ (X : TypeFam) (f g : X ⟶ X), f ≠ g :=
  ⟨single.obj Bool, single.map (↾not), single.map (𝟙 Bool), fun h =>
    absurd (congrArg (fun φ : Bool ⟶ Bool => φ true) (single.map_injective h)) (by decide)⟩

/-- The nerve of the category of `n`-tuples of types is the fibre over `⟨n⟩` of the nerve of
finite families of types: the map induced by the nerve of `fam n` is an isomorphism. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fin n → Type) ≅ (fibre proj (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre over `⟨n⟩`, followed by the inclusion of the fibre, is the
nerve of the functor from `n`-tuples of types to finite families. -/
@[reassoc]
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The nerve of the category of types is the underlying ∞-category of the nerve of finite
families of types: the map induced by the nerve of `single` is an isomorphism. -/
noncomputable def underlyingIso : nerve Type ≅ (underlying proj : SSet.{1}) :=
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
        refine hom_ext rfl (funext fun (x : Σ _ : Fin 1, A) => ?_)
        obtain ⟨i, a⟩ := x
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
  asIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le)

/-- The isomorphism to the underlying ∞-category, followed by its inclusion, is the nerve of
the functor from types to finite families. -/
@[reassoc]
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap single :=
  rfl

/-- A simplex of the underlying ∞-category of the finite families of types that is the image
of a simplex of the nerve of the category of types is sent to this simplex by the inverse of
the isomorphism between the two. -/
theorem underlyingIso_inv_app_eq {d : SimplexCategoryᵒᵖ}
    (y : (underlying proj : SSet.{1}).obj d) (w : (nerve Type).obj d)
    (h : y.1 = (nerveMap single).app d w) : underlyingIso.inv.app d y = w := by
  have hy : y = underlyingIso.hom.app d w := Subtype.ext h
  rw [hy]
  exact congrArg (fun φ : nerve Type ⟶ nerve Type => φ.app d w) underlyingIso.hom_inv_id

end TypeFam

end InfinityCat
