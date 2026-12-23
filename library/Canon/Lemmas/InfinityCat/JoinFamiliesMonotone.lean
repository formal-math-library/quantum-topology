import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal

/-!
# Monotone maps between join-semilattices as maps of their families

A monotone map `φ` between partial orders with finite joins, applied to every member of a
family, gives a functor between the categories of finite families that commutes with the
functors to pointed finite sets.  Its nerve preserves the coCartesian edges over the pointed
maps under which every point other than the base point has exactly one preimage, whatever `φ`
is.  It preserves all coCartesian edges exactly when `φ` preserves the least element and the
joins of two elements.

## Main definitions and results

* `InfinityCat.JoinFam.mapMonotone`: the functor between families given by a monotone map.
* `InfinityCat.JoinFam.isCoCartesianEdge_iff`: an edge is coCartesian exactly when every member
  of its target is at most the join of the members of its source sent to it.
* `InfinityCat.JoinFam.isCoCartesianEdge_mapMonotone_of_existsUnique`: preservation of the
  coCartesian edges over the pointed maps with exactly one preimage of every point.
* `InfinityCat.JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff`: the criterion for a
  symmetric monoidal functor.
* `InfinityCat.JoinFam.andHom`: the conjunction, a monotone map that preserves the least
  element and not the joins of two elements.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace JoinFam

variable {L L' : Type w}

section Preorder

variable [Preorder L] [Preorder L']

/-- The functor between the categories of finite families given by a monotone map `φ`: it
applies `φ` to every member of a family and keeps the pointed maps of the morphisms. -/
def mapMonotone (φ : L →o L') : JoinFam L ⥤ JoinFam L' where
  obj X := ⟨X.card, fun a => φ (X.mem a)⟩
  map f := ⟨f.1, fun a b h => φ.monotone (f.2 a b h)⟩

/-- The nerve of the functor given by a monotone map is a map over the nerve of pointed finite
sets. -/
theorem nerveMap_mapMonotone_comp_proj (φ : L →o L') :
    nerveMap (mapMonotone φ) ≫ proj L' = proj L :=
  rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- Every member of the target of a coCartesian edge is at most the join of the members of the
source sent to it. -/
theorem le_push_of_isCoCartesianEdge {X Y : JoinFam L} (f : X ⟶ Y)
    (he : IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f)) (b : Fin Y.card) :
    Y.mem b ≤ push f.1 X.mem b := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (index L) f).1 he
    (toPush f.1 X.mem) (𝟙 _) (Category.comp_id _)
  exact h.2 b b (congrFun hh b)

/-- An edge of the nerve of finite families is coCartesian exactly when every member of its
target is at most the join of the members of its source sent to it, so that the target is the
pushforward of the source. -/
theorem isCoCartesianEdge_iff {X Y : JoinFam L} (f : X ⟶ Y) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f) ↔
      ∀ b, Y.mem b ≤ push f.1 X.mem b :=
  ⟨le_push_of_isCoCartesianEdge f, isCoCartesianEdge_of_le_sup f⟩

/-- The functor of a monotone map preserves the coCartesian edges over the pointed maps under
which every point other than the base point has exactly one preimage. -/
theorem isCoCartesianEdge_mapMonotone_of_existsUnique (φ : L →o L') {X Y : JoinFam L}
    (f : X ⟶ Y) (hf : ∀ b : Fin Y.card, ∃! a, f.1 a = some b)
    (he : IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f)) :
    IsCoCartesianEdge (proj L') (ComposableArrows.mk₁ ((mapMonotone φ).map f)) := by
  refine isCoCartesianEdge_of_le_sup _ fun b => ?_
  obtain ⟨a, ha, huniq⟩ := hf b
  have h1 : Y.mem b ≤ X.mem a :=
    (le_push_of_isCoCartesianEdge f he b).trans
      (push_le f.1 X.mem fun a' ha' => le_of_eq (congrArg X.mem (huniq a' ha')))
  exact (φ.monotone h1).trans
    (le_push (L := L') f.1 (fun a => φ (X.mem a)) ha)

/-- A monotone map that preserves the least element and the joins of two elements preserves
the joins of finite families. -/
theorem map_finset_sup_of_map_sup (φ : L →o L') (h0 : φ ⊥ = ⊥)
    (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) {ι : Type*} (s : Finset ι) (x : ι → L) :
    φ (s.sup x) = s.sup fun i => φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, h2, ih]

/-- The nerve of the functor of a monotone map is a symmetric monoidal functor, for the joins
as tensor products, exactly when the map preserves the least element and the joins of two
elements. -/
theorem isSymMonFunctor_nerveMap_mapMonotone_iff (φ : L →o L') :
    IsSymMonFunctor (proj L) (proj L') (nerveMap (mapMonotone φ)) ↔
      φ ⊥ = ⊥ ∧ ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := by
  constructor
  · rintro ⟨-, h⟩
    constructor
    · have he := h _ (isCoCartesianEdge_toPush (L := L) (m := 0) (k := 1)
        (fun a => a.elim0) fun a => a.elim0)
      rw [nerveMap_app_mk₁] at he
      have hb := le_push_of_isCoCartesianEdge _ he (0 : Fin 1)
      refine le_antisymm (hb.trans ?_) bot_le
      exact push_le (L := L') _ _ fun a => a.elim0
    · intro x y
      have he := h _ (isCoCartesianEdge_toPush (L := L) (m := 2) (k := 1)
        (fun _ => some 0) ![x, y])
      rw [nerveMap_app_mk₁] at he
      have hb := le_push_of_isCoCartesianEdge _ he (0 : Fin 1)
      have hx : x ≤ push (fun _ : Fin 2 => some (0 : Fin 1)) ![x, y] 0 :=
        le_push (fun _ : Fin 2 => some (0 : Fin 1)) ![x, y] (a := 0) rfl
      have hy : y ≤ push (fun _ : Fin 2 => some (0 : Fin 1)) ![x, y] 0 :=
        le_push (fun _ : Fin 2 => some (0 : Fin 1)) ![x, y] (a := 1) rfl
      refine le_antisymm ?_ (sup_le (φ.monotone le_sup_left) (φ.monotone le_sup_right))
      refine (φ.monotone (sup_le hx hy)).trans (hb.trans ?_)
      refine push_le (L := L') _ _ fun a _ => ?_
      fin_cases a
      · exact le_sup_left
      · exact le_sup_right
  · rintro ⟨h0, h2⟩
    refine ⟨nerveMap_mapMonotone_comp_proj φ, fun e he => ?_⟩
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁]
    refine isCoCartesianEdge_of_le_sup _ fun b => ?_
    refine (φ.monotone (le_push_of_isCoCartesianEdge f he b)).trans (le_of_eq ?_)
    exact map_finset_sup_of_map_sup φ h0 h2 _ _

/-- The functor of a monotone map preserves the coCartesian edges whose image in the nerve of
pointed finite sets is given by a pointed map under which every point other than the base
point has exactly one preimage. -/
theorem isCoCartesianEdge_nerveMap_mapMonotone (φ : L →o L') (e : (nerve (JoinFam L)) _⦋1⦌)
    (he : IsCoCartesianEdge (proj L) e)
    (hf : ∀ b, ∃! a, ComposableArrows.hom ((proj L).app _ e) a = some b) :
    IsCoCartesianEdge (proj L') ((nerveMap (mapMonotone φ)).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact isCoCartesianEdge_mapMonotone_of_existsUnique φ f hf he

/-- The conjunction of two propositions, as a monotone map from the pairs of propositions to
the propositions. -/
def andHom : Prop × Prop →o Prop where
  toFun p := p.1 ∧ p.2
  monotone' _ _ h hp := ⟨h.1 hp.1, h.2 hp.2⟩

/-- The conjunction preserves the least element. -/
theorem andHom_bot : andHom ⊥ = ⊥ :=
  propext ⟨fun h => h.1, fun h => h.elim⟩

/-- The conjunction does not preserve the joins of two elements. -/
theorem andHom_sup_ne :
    andHom ((True, False) ⊔ (False, True)) ≠ andHom (True, False) ⊔ andHom (False, True) := by
  intro h
  have h1 : andHom ((True, False) ⊔ (False, True)) := ⟨Or.inl trivial, Or.inr trivial⟩
  rw [h] at h1
  rcases h1 with h2 | h2
  · exact h2.2
  · exact h2.1

end JoinFam

end InfinityCat
