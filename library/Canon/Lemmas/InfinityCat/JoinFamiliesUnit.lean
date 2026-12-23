import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal

/-!
# The unit object of a join-semilattice regarded as a symmetric monoidal category

For a join-semilattice `L` with a least element, the nerve of the category of finite families
of elements of `L` is a symmetric monoidal infinity-category over the nerve of pointed finite
sets, with the join as tensor product.  Its unit objects, the targets of the coCartesian edges
over the map from `⟨0⟩` to `⟨1⟩`, are the one-member family of the least element alone.

## Main definitions and results

* `InfinityCat.JoinFam.point a`, `InfinityCat.JoinFam.pointHom h`: the family with the single
  member `a`, and the morphism over the identity given by an inequality `a ≤ b`.
* `InfinityCat.JoinFam.emptyHom Y`: the morphism from the empty family to a family `Y`.
* `InfinityCat.JoinFam.exists_pointHom_of_mem_fibre_one`: the edges of the fibre over `⟨1⟩`
  are the edges of the inequalities between one-member families.
* `InfinityCat.JoinFam.zeroHom a b`: the morphism between one-member families over the map
  that sends the point to the base point.
* `InfinityCat.JoinFam.isCoCartesianEdge_emptyHom_point_bot`,
  `InfinityCat.JoinFam.δ_zero_eq_point_bot_of_isCoCartesianEdge`: an edge over the map from
  `⟨0⟩` to `⟨1⟩` is coCartesian exactly when its target is the family of the least element.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type w}

section Preorder

variable [Preorder L]

/-- The family with the single member `a`. -/
def point (a : L) : JoinFam L :=
  ⟨1, fun _ => a⟩

omit [Preorder L] in
/-- The one-member families of two different elements are different. -/
theorem point_injective : Function.Injective (point : L → JoinFam L) := fun _ _ h =>
  congrFun (eq_of_heq (JoinFam.mk.inj h).2) (0 : Fin 1)

/-- The morphism between one-member families given by an inequality, over the identity. -/
def pointHom {a b : L} (h : a ≤ b) : point a ⟶ point b :=
  ⟨some, fun _ _ _ => h⟩

/-- The morphism between one-member families over the map that sends the point to the base
point. -/
def zeroHom (a b : L) : point a ⟶ point b :=
  ⟨fun _ => none, fun _ _ h => nomatch h⟩

variable (L) in
/-- The empty family. -/
def emptyFam : JoinFam L :=
  ⟨0, Fin.elim0⟩

/-- The morphism from the empty family to a family. -/
def emptyHom (Y : JoinFam L) : emptyFam L ⟶ Y :=
  ⟨Fin.elim0, fun a => a.elim0⟩

/-- The edge of the morphism from the empty family to a one-member family lies over the edge
of the map from `⟨0⟩` to `⟨1⟩`. -/
theorem proj_app_mk₁_emptyHom (a : L) :
    (proj L).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (emptyHom (point a)) : (nerve (JoinFam L)) _⦋1⦌) =
      (NFin.fold.{w} 0).edge := by
  refine (nerveMap_app_mk₁ (index L) (emptyHom (point a))).trans ?_
  refine congrArg ComposableArrows.mk₁ ?_
  funext i
  exact i.elim0

/-- The edge of an inequality between one-member families lies over the edge of the map from
`⟨1⟩` to `⟨1⟩` that sends the point to the point. -/
theorem proj_app_mk₁_pointHom {a b : L} (h : a ≤ b) :
    (proj L).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointHom h) : (nerve (JoinFam L)) _⦋1⦌) =
      (NFin.fold.{w} 1).edge := by
  refine (nerveMap_app_mk₁ (index L) (pointHom h)).trans ?_
  refine congrArg ComposableArrows.mk₁ ?_
  funext i
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The edge of an inequality between one-member families is an edge of the fibre over
`⟨1⟩`. -/
theorem mk₁_pointHom_mem_fibre {a b : L} (h : a ≤ b) :
    ComposableArrows.mk₁ (pointHom h) ∈ (fibre (proj L) (NFin.pt 1)).obj (op ⦋1⦌) := by
  refine range_nerveMap_fibreIncl_le (L := L) 1 _ ?_
  let φ : (⟨fun _ => a⟩ : Fibre L 1) ⟶ ⟨fun _ => b⟩ := ⟨fun _ => h⟩
  exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ (fibreIncl 1) φ⟩

/-- The edge of the morphism between one-member families over the map that sends the point to
the base point is not an edge of the fibre over `⟨1⟩`. -/
theorem mk₁_zeroHom_notMem_fibre (a b : L) :
    ComposableArrows.mk₁ (zeroHom a b) ∉ (fibre (proj L) (NFin.pt 1)).obj (op ⦋1⦌) := by
  intro he
  obtain ⟨x, y, φ, hφ⟩ := exists_of_mem_fibre_one _ he
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hφ
  have h := congrArg (fun g => (index L).map g) hf
  simp only [Functor.map_comp, eqToHom_map] at h
  have e1 : ∀ p : (index L).obj (point a) = (index L).obj ((fibreIncl 1).obj x),
      eqToHom p = 𝟙 _ := fun _ => rfl
  have e2 : ∀ p : (index L).obj ((fibreIncl 1).obj y) = (index L).obj (point b),
      eqToHom p = 𝟙 _ := fun _ => rfl
  rw [e1, e2] at h
  have h0 : (none : Option (Fin 1)) = some 0 := congrFun h (0 : Fin 1)
  exact nomatch h0

/-- An edge of the fibre over `⟨1⟩` is the edge of an inequality between one-member
families. -/
theorem exists_pointHom_of_mem_fibre_one (e : (nerve (JoinFam L)) _⦋1⦌)
    (he : e ∈ (fibre (proj L) (NFin.pt 1)).obj (op ⦋1⦌)) :
    ∃ (a b : L) (h : a ≤ b), e = ComposableArrows.mk₁ (pointHom h) := by
  obtain ⟨⟨x⟩, ⟨y⟩, φ, rfl⟩ := exists_of_mem_fibre_one e he
  obtain ⟨a, rfl⟩ : ∃ a, x = fun _ => a :=
    ⟨x 0, funext fun i => congrArg x (Subsingleton.elim (α := Fin 1) _ _)⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = fun _ => b :=
    ⟨y 0, funext fun i => congrArg y (Subsingleton.elim (α := Fin 1) _ _)⟩
  exact ⟨a, b, φ.down (0 : Fin 1), rfl⟩

/-- A one-member family is a vertex of the fibre over `⟨1⟩`. -/
theorem mk₀_point_mem_fibre (a : L) :
    ComposableArrows.mk₀ (point a) ∈ (fibre (proj L) (NFin.pt 1)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff (proj L) _ _).2 rfl

/-- The vertices of two one-member families are equal exactly when their members are. -/
theorem mk₀_point_eq_iff {a b : L} :
    ComposableArrows.mk₀ (point a) = ComposableArrows.mk₀ (point b) ↔ a = b :=
  ⟨fun h => point_injective
    (congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) h), fun h => h ▸ rfl⟩

/-- The source of the edge of a morphism of families. -/
theorem δ_one_mk₁ {X Y : JoinFam L} (f : X ⟶ Y) :
    (nerve (JoinFam L)).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ X :=
  ComposableArrows.ext₀ rfl

/-- The target of the edge of a morphism of families. -/
theorem δ_zero_mk₁ {X Y : JoinFam L} (f : X ⟶ Y) :
    (nerve (JoinFam L)).δ 0 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ Y :=
  ComposableArrows.ext₀ rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- The edge of the morphism from the empty family to the family of the least element is
coCartesian: the least element is the join of the empty family. -/
theorem isCoCartesianEdge_emptyHom_point_bot :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ (emptyHom (point (⊥ : L)))) :=
  isCoCartesianEdge_of_le_sup _ fun _ => bot_le

/-- The edge of an equality between one-member families is coCartesian. -/
theorem isCoCartesianEdge_pointHom_refl (a : L) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ (pointHom (le_refl a))) :=
  isCoCartesianEdge_of_le_sup _ fun b => le_push (a := b) (b := b) _ _ rfl

/-- The target of a coCartesian edge over the edge of the map from `⟨0⟩` to `⟨1⟩` is the
family of the least element: the unit objects are this family alone. -/
theorem δ_zero_eq_point_bot_of_isCoCartesianEdge (e : (nerve (JoinFam L)) _⦋1⦌)
    (he : (proj L).app _ e = (NFin.fold.{w} 0).edge) (hc : IsCoCartesianEdge (proj L) e) :
    (nerve (JoinFam L)).δ 0 e = ComposableArrows.mk₀ (point (⊥ : L)) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hp : ComposableArrows.mk₁ ((index L).map f) =
      ComposableArrows.mk₁ (FinPtd.fold.{w} 0) :=
    (nerveMap_app_mk₁ (index L) f).symm.trans he
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, x⟩ := X
  obtain ⟨n₂, y⟩ := Y
  obtain rfl : n₁ = 0 := congrArg ULift.down h₁
  obtain rfl : n₂ = 1 := congrArg ULift.down h₂
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (index L) f).1 hc
    (z := point ⊥) (⟨Fin.elim0, fun a => a.elim0⟩ : (⟨0, x⟩ : JoinFam L) ⟶ point ⊥)
    (𝟙 (FinPtd.of.{w} 1)) (by funext i; exact i.elim0)
  have hy : y = fun _ => ⊥ := funext fun b =>
    le_bot_iff.1 (h.2 b (0 : Fin 1)
      ((congrFun hh b).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))
  rw [δ_zero_mk₁, hy]
  rfl

end JoinFam

end InfinityCat
