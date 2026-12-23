import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite families in an ordered commutative monoid form a symmetric monoidal ∞-category

An ordered commutative monoid `L` is a symmetric monoidal category that is a poset, with the
addition as tensor product.  Its category of operators has the finite families of elements of
`L` as objects; a morphism from `(x_a)_{a < m}` to `(y_b)_{b < k}` is a pointed map `α` from
`⟨m⟩` to `⟨k⟩` such that for every `b` the sum of the `x_a` with `α a = b` is at most `y_b`.
Unlike the join of a semilattice this tensor product need not be idempotent.

## Main definitions and results

* `InfinityCat.SumFam L`: the category of finite families of elements of `L`, with the map
  `InfinityCat.SumFam.proj L` of its nerve to the nerve of pointed finite sets.
* `InfinityCat.SumFam.isCoCartesianEdge_iff`: an edge is coCartesian exactly when every member
  of its target is at most the sum of the members of its source sent to it.
* `InfinityCat.SumFam.isSymmetricMonoidal_proj`: it is a symmetric monoidal ∞-category.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- A finite family of elements of `L`, to be added up. -/
structure SumFam (L : Type w) : Type w where
  /-- The number of members of the family. -/
  card : ℕ
  /-- The members of the family. -/
  mem : Fin card → L

namespace SumFam

variable {L : Type w} [AddCommMonoid L]

/-- The pushforward of a family along a pointed map: the sums over the fibres. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) : Fin k → L :=
  fun b => ∑ a, if α a = some b then x a else 0

/-- Pushforward along the identity changes nothing. -/
theorem push_some {m : ℕ} (x : Fin m → L) : push (some : Fin m → Option (Fin m)) x = x := by
  funext b
  simp [push]

/-- Pushforward is functorial in the pointed map. -/
theorem push_bind {m k l : ℕ} (α : Fin m → Option (Fin k)) (β : Fin k → Option (Fin l))
    (x : Fin m → L) : push (fun a => (α a).bind β) x = push β (push α x) := by
  funext c
  simp only [push]
  simp only [Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Option.eq_none_or_eq_some (α a) with h | ⟨b, h⟩
  · simp [h]
  · simp only [h, Option.bind_some, Option.some.injEq]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [Ne.symm hb']
    · simp

/-- The pushforward along `ρ^i` of a family is its member at `i`. -/
theorem push_rho {n : ℕ} (i : Fin n) (x : Fin n → L) (b : Fin 1) :
    push (FinPtd.rho.{w} n i) x b = x i := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  rw [push, Finset.sum_eq_single i]
  · simp [FinPtd.rho]
  · intro a _ ha
    simp [FinPtd.rho, ha]
  · simp

variable [PartialOrder L] [IsOrderedAddMonoid L]

/-- Pushforward is monotone in the family. -/
theorem push_mono {m k : ℕ} (α : Fin m → Option (Fin k)) {x y : Fin m → L} (h : ∀ a, x a ≤ y a)
    (b : Fin k) : push α x b ≤ push α y b :=
  Finset.sum_le_sum fun a _ => by
    split_ifs
    · exact h a
    · exact le_rfl

/-- The category of finite families of elements of an ordered commutative monoid. -/
instance category : Category.{0} (SumFam L) where
  Hom X Y := {α : Fin X.card → Option (Fin Y.card) // ∀ b, push α X.mem b ≤ Y.mem b}
  id X := ⟨some, fun b => le_of_eq (congrFun (push_some X.mem) b)⟩
  comp {X Y Z} f g := ⟨fun a => (f.1 a).bind g.1, fun c =>
    (le_of_eq (congrFun (push_bind f.1 g.1 X.mem) c)).trans
      ((push_mono g.1 f.2 c).trans (g.2 c))⟩
  id_comp f := Subtype.ext (by funext a; rfl)
  comp_id f := Subtype.ext (by funext a; simp)
  assoc f g h := Subtype.ext (by funext a; simp [Option.bind_assoc])

variable (L) in
/-- The functor to pointed finite sets that keeps the number of members of a family and the
pointed map of a morphism. -/
def index : SumFam L ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.card
  map f := f.1

/-- The functor to pointed finite sets is faithful. -/
instance faithful_index : (index L).Faithful where
  map_injective h := Subtype.ext h

variable (L) in
/-- The map from the nerve of the category of finite families to the nerve of pointed finite
sets. -/
def proj : nerve (SumFam L) ⟶ NFin.{w} :=
  nerveMap (index L)

/-- The morphism from a family to its pushforward along a pointed map. -/
def toPush {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) :
    (⟨m, x⟩ : SumFam L) ⟶ ⟨k, push α x⟩ :=
  ⟨α, fun _ => le_rfl⟩

/-- An edge is coCartesian exactly when every member of its target is at most the sum of the
members of its source that are sent to it. -/
theorem isCoCartesianEdge_iff {X Y : SumFam L} (f : X ⟶ Y) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f) ↔
      ∀ b, Y.mem b ≤ push f.1 X.mem b := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (index L) f).trans ⟨fun h b => ?_, fun h => ?_⟩
  · obtain ⟨g, ⟨hg, -⟩, -⟩ := h (toPush f.1 X.mem) (𝟙 _) (Category.comp_id _)
    have hg' : g.1 = some := hg
    have h2 := g.2 b
    rw [hg', push_some] at h2
    exact h2
  · intro Z g u hu
    have hu' : (fun a => (f.1 a).bind u) = g.1 := hu
    refine ⟨⟨u, fun c => (push_mono u h c).trans ?_⟩, ⟨rfl, Subtype.ext hu⟩, ?_⟩
    · refine (le_of_eq (congrFun (push_bind f.1 u X.mem) c).symm).trans ?_
      rw [hu']
      exact g.2 c
    · rintro k ⟨rfl, -⟩
      rfl

/-- The nerve of finite families is a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj L) := by
  refine ⟨innerFibration_nerveMap (index L), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = (index L).obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  refine ⟨ComposableArrows.mk₁ (toPush α X.mem), ComposableArrows.ext₀ rfl, ?_,
    (isCoCartesianEdge_iff _).2 fun _ => le_rfl⟩
  exact nerveMap_app_mk₁ (index L) (toPush α X.mem)

/-- The inclusion of the families of `n` elements in all finite families. -/
def fibreIncl (n : ℕ) : JoinFam.Fibre L n ⥤ SumFam L where
  obj x := ⟨n, x.mem⟩
  map {x y} f := ⟨some, fun b => (le_of_eq (congrFun (push_some x.mem) b)).trans (f.down b)⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (by funext a; rfl)

/-- The inclusion of the families of `n` elements is injective on objects. -/
theorem fibreIncl_obj_injective (n : ℕ) : Function.Injective (fibreIncl (L := L) n).obj := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg JoinFam.Fibre.mk (eq_of_heq (SumFam.mk.inj h).2)

/-- The inclusion of the families of `n` elements is faithful. -/
instance fibreIncl_faithful (n : ℕ) : (fibreIncl (L := L) n).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The nerve of the inclusion of the families of `n` elements takes values in the fibre over
`⟨n⟩`. -/
theorem range_nerveMap_fibreIncl_le (n : ℕ) :
    Subcomplex.range (nerveMap (fibreIncl (L := L) n)) ≤ fibre (proj L) (NFin.pt n) :=
  range_le_fibre (proj L) _ _ (nerveMap_const (J := JoinFam.Fibre L n) (FinPtd.of.{w} n))

/-- A vertex of the fibre over `⟨n⟩` is a family of `n` elements. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve (SumFam L)) _⦋0⦌)
    (hx : x ∈ (fibre (proj L) (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ y : JoinFam.Fibre L n, x = ComposableArrows.mk₀ ((fibreIncl n).obj y) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : X.card = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{w} 0 => (s.obj 0).down) hφ).symm
  obtain ⟨n', y⟩ := X
  change n' = n at hcard
  subst hcard
  exact ⟨⟨y⟩, rfl⟩

/-- An edge of the fibre over `⟨n⟩` is an inequality between two families of `n` elements. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve (SumFam L)) _⦋1⦌)
    (he : e ∈ (fibre (proj L) (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (x y : JoinFam.Fibre L n) (φ : x ⟶ y),
      e = ComposableArrows.mk₁ ((fibreIncl n).map φ) := by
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
  refine ⟨⟨x⟩, ⟨y⟩, ⟨fun b => ?_⟩, ?_⟩
  · have h3 := f.2 b
    rw [hf', push_some] at h3
    exact h3
  · congr 1
    exact Subtype.ext hf'

/-- The nerve of the category of families of `n` elements is the fibre over `⟨n⟩`. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (JoinFam.Fibre L n) ≅ (fibre (proj L) (NFin.pt n) : SSet.{w}) :=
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

/-- The isomorphism onto the fibre followed by the inclusion is the nerve of the inclusion. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso (L := L) n).hom ≫ (fibre (proj L) (NFin.pt n)).ι = nerveMap (fibreIncl n) :=
  rfl

/-- Pushforward along a pointed map, as a functor between categories of families. -/
def pushFunctor {m k : ℕ} (α : Fin m → Option (Fin k)) :
    JoinFam.Fibre L m ⥤ JoinFam.Fibre L k where
  obj x := ⟨push α x.mem⟩
  map f := ⟨push_mono α f.down⟩

/-- The morphisms from families to their pushforwards form a natural transformation. -/
def pushTransformation {m k : ℕ} (α : Fin m → Option (Fin k)) :
    fibreIncl (L := L) m ⟶ pushFunctor α ⋙ fibreIncl k where
  app x := toPush α x.mem
  naturality _ _ _ := Subtype.ext (funext fun a => (Option.bind_fun_some (α a)).symm)

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : Fin m → Option (Fin k)) :
    transformationFunctor (pushTransformation (L := L) α) ⋙ index L =
      CategoryTheory.Prod.fst (Fin 2) (JoinFam.Fibre L m) ⋙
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

/-- The map between fibres given by pushforward. -/
noncomputable def pushMap {m k : ℕ} (α : Fin m → Option (Fin k)) :
    (fibre (proj L) (NFin.pt m) : SSet.{w}) ⟶ fibre (proj L) (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- Pushforward along `α` is a functor associated to the edge of `α`. -/
theorem isAssociatedFunctor_pushMap {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor (proj L) (nerve.edgeMk α) (pushMap α) :=
  isAssociatedFunctor_of_transformation (index L) α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun x => (isCoCartesianEdge_iff (toPush α x.mem)).2 fun _ => le_rfl)

/-- The functor taking the member at `i` of a family of `n` elements. -/
abbrev memberFunctor (n : ℕ) (i : Fin n) : JoinFam.Fibre L n ⥤ JoinFam.Fibre L 1 :=
  pushFunctor (FinPtd.rho.{w} n i)

/-- The Segal map of the categories of families is bijective on simplices. -/
theorem segal_app_bijective (n : ℕ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((Pi.lift fun i : Fin n => nerveMap (memberFunctor (L := L) n i)).app Δ) := by
  have hπ : ∀ (i : Fin n) (σ : (nerve (JoinFam.Fibre L n)).obj Δ),
      (Pi.π (fun _ : Fin n => nerve (JoinFam.Fibre L 1)) i).app Δ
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
    have := congrArg (fun y : JoinFam.Fibre L 1 => y.mem 0) (Functor.congr_obj (h' a) j)
    exact (push_rho a _ 0).symm.trans (this.trans (push_rho a _ 0))
  · intro z
    let zc : Fin n → ComposableArrows (JoinFam.Fibre L 1) Δ.unop.len := fun i =>
      (Pi.π (fun _ : Fin n => nerve (JoinFam.Fibre L 1)) i).app Δ z
    let σ : ComposableArrows (JoinFam.Fibre L n) Δ.unop.len :=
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
/-- An ordered commutative monoid, as finite families under addition, is a symmetric monoidal
∞-category. -/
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

end SumFam

end InfinityCat
