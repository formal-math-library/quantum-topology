import Canon.Lemmas.InfinityCat.JoinFamilies
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Finite families in a join-semilattice form a symmetric monoidal ∞-category

For a partial order `L` with finite joins, the nerve of the category `JoinFam L` of finite
families of elements of `L`, with its map `JoinFam.proj L` to the nerve of pointed finite
sets, is a symmetric monoidal ∞-category: `L` with the join as tensor product and the least
element as unit.

The fibre over `⟨n⟩` is the nerve of the poset of families of `n` elements of `L`; the
pushforward of a family along a pointed map `α`, whose member at `b` is the join of the members
at the points sent to `b`, gives the functors associated to the edges of the nerve of pointed
finite sets.

## Main definitions and results

* `InfinityCat.JoinFam.Fibre L n`: the category of families of `n` elements of `L`, and
  `InfinityCat.JoinFam.fibreIso n`: its nerve is the fibre of `JoinFam.proj L` over `⟨n⟩`.
* `InfinityCat.JoinFam.pushMap α`: pushforward as a map between fibres, and
  `InfinityCat.JoinFam.isAssociatedFunctor_pushMap`: it is a functor associated to the edge
  of `α`.
* `InfinityCat.JoinFam.isSymmetricMonoidal_proj`: `JoinFam.proj L` is a symmetric monoidal
  ∞-category.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace JoinFam

variable {L : Type w}

section Preorder

variable [Preorder L]

variable (L) in
/-- The families of `n` elements of `L`. -/
@[ext]
structure Fibre (n : ℕ) : Type w where
  /-- The members of the family. -/
  mem : Fin n → L

/-- The category of families of `n` elements of `L`: there is a morphism from `x` to `y` when
each member of `x` is at most the corresponding member of `y`. -/
instance Fibre.category (n : ℕ) : Category.{0} (Fibre L n) where
  Hom x y := PLift (∀ a, x.mem a ≤ y.mem a)
  id _ := ⟨fun _ => le_rfl⟩
  comp f g := ⟨fun a => (f.down a).trans (g.down a)⟩

/-- There is at most one morphism between two families of `n` elements. -/
instance Fibre.subsingleton_hom {n : ℕ} (x y : Fibre L n) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The inclusion of the families of `n` elements of `L` in all finite families. -/
def fibreIncl (n : ℕ) : Fibre L n ⥤ JoinFam L where
  obj x := ⟨n, x.mem⟩
  map f := ⟨some, fun a _ h =>
    (f.down a).trans (le_of_eq (congrArg _ (Option.some_injective _ h)))⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (by funext a; rfl)

/-- The inclusion of the families of `n` elements is injective on objects. -/
theorem fibreIncl_obj_injective (n : ℕ) : Function.Injective (fibreIncl (L := L) n).obj := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Fibre.mk (eq_of_heq (JoinFam.mk.inj h).2)

/-- The inclusion of the families of `n` elements is faithful. -/
instance fibreIncl_faithful (n : ℕ) : (fibreIncl (L := L) n).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The nerve of the inclusion of the families of `n` elements takes values in the fibre over
`⟨n⟩`. -/
theorem range_nerveMap_fibreIncl_le (n : ℕ) :
    Subcomplex.range (nerveMap (fibreIncl (L := L) n)) ≤ fibre (proj L) (NFin.pt n) :=
  range_le_fibre (proj L) _ _ (nerveMap_const (J := Fibre L n) (FinPtd.of.{w} n))

/-- A vertex of the fibre over `⟨n⟩` is a family of `n` elements of `L`. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve (JoinFam L)) _⦋0⦌)
    (hx : x ∈ (fibre (proj L) (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ y : Fibre L n, x = ComposableArrows.mk₀ ((fibreIncl n).obj y) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : X.card = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{w} 0 => (s.obj 0).down) hφ).symm
  obtain ⟨n', y⟩ := X
  change n' = n at hcard
  subst hcard
  exact ⟨⟨y⟩, rfl⟩

/-- An edge of the fibre over `⟨n⟩` is an inequality between two families of `n` elements of
`L`. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve (JoinFam L)) _⦋1⦌)
    (he : e ∈ (fibre (proj L) (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (x y : Fibre L n) (φ : x ⟶ y), e = ComposableArrows.mk₁ ((fibreIncl n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{w}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} n)) =
      ComposableArrows.mk₁ ((index L).map f) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (index L) f))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, x⟩ := X
  obtain ⟨n₂, y⟩ := Y
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : f.1 = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ (index L).map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  refine ⟨⟨x⟩, ⟨y⟩, ⟨fun a => f.2 a a (congrFun hf' a)⟩, ?_⟩
  congr 1
  exact Subtype.ext hf'

/-- The nerve of the category of families of `n` elements of `L` is the fibre over `⟨n⟩` of
the nerve of finite families: the map induced by the nerve of the inclusion is an
isomorphism. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fibre L n) ≅ (fibre (proj L) (NFin.pt n) : SSet.{w}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fibreIncl (L := L) n))
      (range_nerveMap_fibreIncl_le n)) :=
    isIso_lift_nerveMap (fibreIncl (L := L) n) (fibreIncl_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨x, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ x, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨x, x', φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fibreIncl (L := L) n)) (range_nerveMap_fibreIncl_le n))

/-- The isomorphism onto the fibre over `⟨n⟩`, followed by the inclusion of the fibre, is the
nerve of the inclusion of the families of `n` elements. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso (L := L) n).hom ≫ (fibre (proj L) (NFin.pt n)).ι = nerveMap (fibreIncl n) :=
  rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- Pushforward along a pointed map `α`, as a functor between categories of families. -/
def pushFunctor {m k : ℕ} (α : Fin m → Option (Fin k)) : Fibre L m ⥤ Fibre L k where
  obj x := ⟨push α x.mem⟩
  map f := ⟨fun _ => push_le α _ fun a ha => (f.down a).trans (le_push α _ ha)⟩

/-- The morphisms from the families of `m` elements to their pushforwards along `α` form a
natural transformation. -/
def pushTransformation {m k : ℕ} (α : Fin m → Option (Fin k)) :
    fibreIncl (L := L) m ⟶ pushFunctor α ⋙ fibreIncl k where
  app x := toPush α x.mem
  naturality _ _ _ := Subtype.ext (funext fun a => (Option.bind_fun_some (α a)).symm)

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : Fin m → Option (Fin k)) :
    transformationFunctor (pushTransformation (L := L) α) ⋙ index L =
      CategoryTheory.Prod.fst (Fin 2) (Fibre L m) ⋙
        ComposableArrows.mk₁ (show FinPtd.of.{w} m ⟶ FinPtd.of k from α) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (α a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The map between the fibres of the nerve of finite families given by pushforward along a
pointed map `α`. -/
noncomputable def pushMap {m k : ℕ} (α : Fin m → Option (Fin k)) :
    (fibre (proj L) (NFin.pt m) : SSet.{w}) ⟶ fibre (proj L) (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- Pushforward along `α` is a functor associated to the edge of `α`. -/
theorem isAssociatedFunctor_pushMap {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor (proj L) (nerve.edgeMk α) (pushMap α) :=
  isAssociatedFunctor_of_transformation (index L) α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun x => isCoCartesianEdge_toPush α x.mem)

/-- The pushforward along the map `ρ^i` of a family of `n` elements is its member at `i`. -/
theorem push_rho {n : ℕ} (i : Fin n) (x : Fin n → L) (b : Fin 1) :
    push (FinPtd.rho.{w} n i) x b = x i := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  refine le_antisymm (push_le _ _ fun a ha => ?_) (le_push _ _ (if_pos rfl))
  by_cases h : a = i
  · exact le_of_eq (congrArg x h)
  · rw [FinPtd.rho, if_neg h] at ha
    exact absurd ha (by simp)

/-- The functor taking the member at `i` of a family of `n` elements: the pushforward along
the pointed map `ρ^i`. -/
abbrev memberFunctor (n : ℕ) (i : Fin n) : Fibre L n ⥤ Fibre L 1 :=
  pushFunctor (FinPtd.rho.{w} n i)

/-- The Segal map of the nerves of the categories of families: the map from families of `n`
elements to `n`-tuples of families of one element is bijective on simplices. -/
theorem segal_app_bijective (n : ℕ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((Pi.lift fun i : Fin n => nerveMap (memberFunctor (L := L) n i)).app Δ) := by
  have hπ : ∀ (i : Fin n) (σ : (nerve (Fibre L n)).obj Δ),
      (Pi.π (fun _ : Fin n => nerve (Fibre L 1)) i).app Δ
        ((Pi.lift fun i : Fin n => nerveMap (memberFunctor (L := L) n i)).app Δ σ) =
        σ ⋙ memberFunctor n i := fun i σ =>
    congrArg (fun φ => φ.app Δ σ)
      (Pi.lift_π (fun i : Fin n => nerveMap (memberFunctor (L := L) n i)) i)
  constructor
  · intro σ τ h
    have h' : ∀ i, σ ⋙ memberFunctor n i = τ ⋙ memberFunctor n i :=
      fun i => by rw [← hπ, ← hπ, h]
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext a
    have := congrArg (fun y : Fibre L 1 => y.mem 0) (Functor.congr_obj (h' a) j)
    exact (push_rho a _ 0).symm.trans (this.trans (push_rho a _ 0))
  · intro z
    let zc : Fin n → ComposableArrows (Fibre L 1) Δ.unop.len := fun i =>
      (Pi.π (fun _ : Fin n => nerve (Fibre L 1)) i).app Δ z
    let σ : ComposableArrows (Fibre L n) Δ.unop.len :=
      { obj := fun j => ⟨fun i => ((zc i).obj j).mem 0⟩
        map := fun f => ⟨fun i => ((zc i).map f).down 0⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨σ, pi_obj_ext _ _ _ fun i => (hπ i σ).trans ?_⟩
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext b
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact push_rho i _ 0

variable (L) in
/-- The nerve of the category of finite families of elements of a partial order `L` with
finite joins, with its map to the nerve of pointed finite sets, is a symmetric monoidal
∞-category: `L` with the join as tensor product. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj L) where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => pushMap (m := n) (k := 1) (FinPtd.rho.{w} n i),
      fun i => isAssociatedFunctor_pushMap _, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (memberFunctor (L := L) n i)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro Δ
      exact (isIso_iff_bijective _).2 (segal_app_bijective n Δ)
    have h2 : (Pi.lift fun i : Fin n => pushMap (L := L) (m := n) (k := 1)
          (FinPtd.rho.{w} n i)) =
        (fibreIso n).inv ≫ (Pi.lift fun i : Fin n => nerveMap (memberFunctor (L := L) n i)) ≫
          Limits.Pi.map (fun _ : Fin n => (fibreIso (L := L) 1).hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pushMap]
    rw [h2]
    have : InnerFibration (proj L) := (isCoCartesianFibration_proj (L := L)).1
    exact isEquivalence_of_isIso _

end JoinFam

end InfinityCat
