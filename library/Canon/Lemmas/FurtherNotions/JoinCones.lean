import Canon.Lemmas.Quasicategory.SliceUnderNerve

/-!
# Cones in the sense of joins as natural transformations

A vertex of the slice `SSet.sliceUnder p` is a map on the join of `K` with a point that extends
`p : K ⟶ X`, and a vertex of `SSet.sliceOver p` one on the join of a point with `K`.  The cylinder
`K ⊗ Δ[1]` maps to both joins: an end of it collapses to the point.  So these vertices give natural
transformations between `p` and the constant diagram at the image of the point, whose value on the
edge of a vertex `k` is the image of the edge between `k` and the point.

## Main results

* `FurtherNotions.JoinCones.sliceUnderCylinder`, `FurtherNotions.JoinCones.sliceOverCylinder`: the
  natural transformations.
* `FurtherNotions.JoinCones.sliceUnderCylinder_app_edge`,
  `FurtherNotions.JoinCones.sliceOverCylinder_app_edge`: their values on edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits
open AugmentedSimplexCategory (tensorObjOf inl' inr')
open SSet.sliceUnder.JoinPos (unpos)

namespace FurtherNotions.JoinCones

variable {K X : SSet.{u}}

/-- The map `[n] ⟶ [n] ⊗ [0]` of an arrow `t : [n] ⟶ [1]`: it keeps the vertices where `t` is `0`
and sends the others to the last vertex. -/
def cutUnder (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) : n ⟶ tensorObjOf n ⦋0⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => unpos n.len 0 (if t i = 0 then Sum.inlₗ i else Sum.inrₗ 0)
      monotone' := fun i j hij => by
        refine (unpos n.len 0).monotone ?_
        have h := t.monotone hij
        by_cases hj : t j = 0
        · have hi : t i = 0 := le_antisymm (hj ▸ h) (Fin.zero_le _)
          rw [if_pos hi, if_pos hj]
          exact Sum.Lex.inl_le_inl_iff.2 hij
        · rw [if_neg hj]
          split_ifs
          · exact Sum.Lex.inl_le_inr _ _
          · exact le_rfl }

/-- The maps `cutUnder` are compatible with the simplicial operators. -/
theorem cutUnder_comp {m n : SimplexCategory} (θ : m ⟶ n) (t : Fin (n.len + 1) →o Fin 2) :
    θ ≫ cutUnder n t = cutUnder m (t.comp θ.toOrderHom) ≫
      (WithInitial.down (WithInitial.incl.map θ ⊗ₘ 𝟙 (WithInitial.of ⦋0⦌)) :
        tensorObjOf m ⦋0⦌ ⟶ tensorObjOf n ⦋0⦌) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.tensorHom_toOrderHom_unpos (WithInitial.incl.map θ)
    (𝟙 (WithInitial.of ⦋0⦌)) (if t (θ.toOrderHom i) = 0 then Sum.inlₗ i else Sum.inrₗ 0)).symm
  change unpos n.len 0 (if t (θ.toOrderHom i) = 0 then _ else _) = _
  by_cases h : t (θ.toOrderHom i) = 0
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- The simplex of `X` that a vertex of the slice under `p` gives on the join of a simplex of `K`
with the point. -/
noncomputable def underSimplex {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) {n : SimplexCategory}
    (σ : K.obj (op n)) : X.obj (op (tensorObjOf n ⦋0⦌)) :=
  v.1.app (op (WithInitial.of n)) σ

/-- The simplices of a vertex of the slice under `p` are compatible with simplicial operators. -/
theorem underSimplex_map {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) {m n : SimplexCategory} (θ : m ⟶ n)
    (σ : K.obj (op n)) : underSimplex v (K.map θ.op σ) = X.map
      (WithInitial.down (WithInitial.incl.map θ ⊗ₘ 𝟙 (WithInitial.of ⦋0⦌)) :
        tensorObjOf m ⦋0⦌ ⟶ tensorObjOf n ⦋0⦌).op (underSimplex v σ) := by
  refine (NatTrans.naturality_apply v.1 (WithInitial.incl.map θ).op σ).trans ?_
  rw [tensorHom_id]
  rfl

/-- The cylinder of a vertex of the slice under `p`. -/
noncomputable def sliceUnderCylinder {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) : K ⊗ Δ[1] ⟶ X where
  app n := ↾fun s => X.map (cutUnder n.unop (stdSimplex.asOrderHom s.2)).op (underSimplex v s.1)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change X.map (cutUnder m.unop _).op (underSimplex v (K.map θ.unop.op s.1)) =
      X.map θ (X.map _ _)
    rw [underSimplex_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun φ : m.unop ⟶ tensorObjOf n.unop ⦋0⦌ => X.map φ.op (underSimplex v s.1))
      (cutUnder_comp θ.unop (stdSimplex.asOrderHom s.2)).symm

/-- For the constant arrow at `0` the map is the inclusion of `[n]`. -/
theorem cutUnder_zero (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) (ht : ∀ i, t i = 0) :
    cutUnder n t = inl' n ⦋0⦌ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.inl'_toOrderHom n ⦋0⦌ i).symm
  change unpos n.len 0 (if t i = 0 then _ else _) = _
  rw [if_pos (ht i)]

/-- For the constant arrow at `1` the map is constant at the last vertex. -/
theorem cutUnder_one (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) (ht : ∀ i, t i = 1) :
    cutUnder n t = SimplexCategory.const n ⦋0⦌ 0 ≫ inr' n ⦋0⦌ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.inr'_toOrderHom n ⦋0⦌ 0).symm
  change unpos n.len 0 (if t i = 0 then _ else _) = _
  rw [if_neg (by rw [ht i]; decide)]

/-- The cylinder of a vertex of the slice under `p` starts at `p`. -/
theorem ι₀_sliceUnderCylinder {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) :
    ι₀ ≫ sliceUnderCylinder v = p := by
  ext n σ
  change X.map (cutUnder n.unop _).op _ = _
  rw [cutUnder_zero n.unop _ fun i => rfl]
  exact v.2 (op (WithInitial.of n.unop)) σ

/-- The cylinder of a vertex of the slice under `p` ends at its apex. -/
theorem ι₁_sliceUnderCylinder {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) :
    ι₁ ≫ sliceUnderCylinder v = SSet.const (sliceUnder.apex v) := by
  ext n σ
  change X.map (cutUnder n.unop _).op _ = X.map _ _
  rw [cutUnder_one n.unop _ fun i => rfl, op_comp, Functor.map_comp_apply]
  refine congrArg (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) ?_
  refine Eq.trans ?_ ((NatTrans.naturality_apply v.1
    (WithInitial.starInitial.to (WithInitial.of n.unop)).op σ).symm.trans
    (congrArg (v.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _)))
  rfl

/-- The value of the cylinder of a vertex of the slice under `p` on the edge of a vertex `k` is the
image of the edge from `k` to the point. -/
theorem sliceUnderCylinder_app_edge {p : K ⟶ X} (v : (sliceUnder p) _⦋0⦌) (k : K _⦋0⦌) :
    (sliceUnderCylinder v).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        v.1.app (op (WithInitial.of ⦋0⦌)) k := by
  change X.map (cutUnder ⦋1⦌ _).op (underSimplex v (K.map (SimplexCategory.σ 0).op k)) =
    underSimplex v k
  rw [underSimplex_map, ← Functor.map_comp_apply]
  refine Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => X.map φ.op (underSimplex v k)) ?_)
    (ConcreteCategory.congr_hom (X.map_id (op ⦋1⦌)) (underSimplex v k))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine (sliceUnder.tensorHom_toOrderHom_unpos (WithInitial.incl.map (SimplexCategory.σ 0))
    (𝟙 (WithInitial.of ⦋0⦌)) (if i = 0 then Sum.inlₗ i else Sum.inrₗ 0)).trans ?_
  fin_cases i <;> rfl

/-- The map `[n] ⟶ [0] ⊗ [n]` of an arrow `t : [n] ⟶ [1]`: it sends the vertices where `t` is `0`
to the first vertex and keeps the others. -/
def cutOver (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) : n ⟶ tensorObjOf ⦋0⦌ n :=
  SimplexCategory.Hom.mk
    { toFun := fun i => unpos 0 n.len (if t i = 0 then Sum.inlₗ 0 else Sum.inrₗ i)
      monotone' := fun i j hij => by
        refine (unpos 0 n.len).monotone ?_
        have h := t.monotone hij
        by_cases hi : t i = 0
        · rw [if_pos hi]
          split_ifs
          · exact le_rfl
          · exact Sum.Lex.inl_le_inr _ _
        · have hj : t j ≠ 0 := fun hj => hi (le_antisymm (hj ▸ h) (Fin.zero_le _))
          rw [if_neg hi, if_neg hj]
          exact Sum.Lex.inr_le_inr_iff.2 hij }

/-- The maps `cutOver` are compatible with the simplicial operators. -/
theorem cutOver_comp {m n : SimplexCategory} (θ : m ⟶ n) (t : Fin (n.len + 1) →o Fin 2) :
    θ ≫ cutOver n t = cutOver m (t.comp θ.toOrderHom) ≫
      (WithInitial.down (𝟙 (WithInitial.of ⦋0⦌) ⊗ₘ WithInitial.incl.map θ) :
        tensorObjOf ⦋0⦌ m ⟶ tensorObjOf ⦋0⦌ n) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.tensorHom_toOrderHom_unpos (𝟙 (WithInitial.of ⦋0⦌))
    (WithInitial.incl.map θ) (if t (θ.toOrderHom i) = 0 then Sum.inlₗ 0 else Sum.inrₗ i)).symm
  change unpos 0 n.len (if t (θ.toOrderHom i) = 0 then _ else _) = _
  by_cases h : t (θ.toOrderHom i) = 0
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- For the constant arrow at `1` the map is the inclusion of `[n]`. -/
theorem cutOver_one (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) (ht : ∀ i, t i = 1) :
    cutOver n t = inr' ⦋0⦌ n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.inr'_toOrderHom ⦋0⦌ n i).symm
  change unpos 0 n.len (if t i = 0 then _ else _) = _
  rw [if_neg (by rw [ht i]; decide)]

/-- For the constant arrow at `0` the map is constant at the first vertex. -/
theorem cutOver_zero (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) (ht : ∀ i, t i = 0) :
    cutOver n t = SimplexCategory.const n ⦋0⦌ 0 ≫ inl' ⦋0⦌ n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine Eq.trans ?_ (sliceUnder.inl'_toOrderHom ⦋0⦌ n 0).symm
  change unpos 0 n.len (if t i = 0 then _ else _) = _
  rw [if_pos (ht i)]

/-- The simplex of `X` that a vertex of the slice over `p` gives on the join of the point with a
simplex of `K`. -/
noncomputable def overSimplex {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) {n : SimplexCategory}
    (σ : K.obj (op n)) : X.obj (op (tensorObjOf ⦋0⦌ n)) :=
  v.1.app (op (WithInitial.of n)) σ

/-- The simplices of a vertex of the slice over `p` are compatible with simplicial operators. -/
theorem overSimplex_map {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) {m n : SimplexCategory} (θ : m ⟶ n)
    (σ : K.obj (op n)) : overSimplex v (K.map θ.op σ) = X.map
      (WithInitial.down (𝟙 (WithInitial.of ⦋0⦌) ⊗ₘ WithInitial.incl.map θ) :
        tensorObjOf ⦋0⦌ m ⟶ tensorObjOf ⦋0⦌ n).op (overSimplex v σ) := by
  refine (NatTrans.naturality_apply v.1 (WithInitial.incl.map θ).op σ).trans ?_
  rw [id_tensorHom]
  rfl

/-- The cylinder of a vertex of the slice over `p`. -/
noncomputable def sliceOverCylinder {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) : K ⊗ Δ[1] ⟶ X where
  app n := ↾fun s => X.map (cutOver n.unop (stdSimplex.asOrderHom s.2)).op (overSimplex v s.1)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change X.map (cutOver m.unop _).op (overSimplex v (K.map θ.unop.op s.1)) =
      X.map θ (X.map _ _)
    rw [overSimplex_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun φ : m.unop ⟶ tensorObjOf ⦋0⦌ n.unop => X.map φ.op (overSimplex v s.1))
      (cutOver_comp θ.unop (stdSimplex.asOrderHom s.2)).symm

/-- The apex of a vertex of the slice over `p`: the image of the point of the join. -/
noncomputable def overApex {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) : X _⦋0⦌ :=
  v.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit)

/-- The cylinder of a vertex of the slice over `p` ends at `p`. -/
theorem ι₁_sliceOverCylinder {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) :
    ι₁ ≫ sliceOverCylinder v = p := by
  ext n σ
  change X.map (cutOver n.unop _).op _ = _
  rw [cutOver_one n.unop _ fun i => rfl]
  exact v.2 (op (WithInitial.of n.unop)) σ

/-- The cylinder of a vertex of the slice over `p` starts at its apex. -/
theorem ι₀_sliceOverCylinder {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) :
    ι₀ ≫ sliceOverCylinder v = SSet.const (overApex v) := by
  ext n σ
  change X.map (cutOver n.unop _).op _ = X.map _ _
  rw [cutOver_zero n.unop _ fun i => rfl, op_comp, Functor.map_comp_apply]
  refine congrArg (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) ?_
  refine Eq.trans ?_ ((NatTrans.naturality_apply v.1
    (WithInitial.starInitial.to (WithInitial.of n.unop)).op σ).symm.trans
    (congrArg (v.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _)))
  rfl

/-- The value of the cylinder of a vertex of the slice over `p` on the edge of a vertex `k` is the
image of the edge from the point to `k`. -/
theorem sliceOverCylinder_app_edge {p : K ⟶ X} (v : (sliceOver p) _⦋0⦌) (k : K _⦋0⦌) :
    (sliceOverCylinder v).app _
      ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        v.1.app (op (WithInitial.of ⦋0⦌)) k := by
  change X.map (cutOver ⦋1⦌ _).op (overSimplex v (K.map (SimplexCategory.σ 0).op k)) =
    overSimplex v k
  rw [overSimplex_map, ← Functor.map_comp_apply]
  refine Eq.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => X.map φ.op (overSimplex v k)) ?_)
    (ConcreteCategory.congr_hom (X.map_id (op ⦋1⦌)) (overSimplex v k))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  refine (sliceUnder.tensorHom_toOrderHom_unpos (𝟙 (WithInitial.of ⦋0⦌))
    (WithInitial.incl.map (SimplexCategory.σ 0))
    (if i = 0 then Sum.inlₗ 0 else Sum.inrₗ i)).trans ?_
  fin_cases i <;> rfl

end FurtherNotions.JoinCones
