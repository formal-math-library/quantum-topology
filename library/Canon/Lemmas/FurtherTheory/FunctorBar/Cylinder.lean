import Canon.AlgebraicTopology.Quasicategory.MappingSpace

/-!
# The mapping cylinder of a map of simplicial sets

The mapping cylinder of `r : M ⟶ A` is `M × Δ[1]` with its second end replaced by `A`, along `r`.
Its simplices with first vertex over `0` are those of `M × Δ[1]`, the others are those of `A`.  A
map from `K` to the cylinder, over the interval, comes from one map from `K` to `M` as soon as a
first vertex over `0` can be added to the simplices of `K` in a natural way.

## Main definitions and results

* `FurtherTheory.MappingCylinder.cylinder r`: the mapping cylinder, with the maps `top` from
  `M × Δ[1]`, `bottom` from `A` and `toInterval` to `Δ[1]`.
* `FurtherTheory.MappingCylinder.exists_lift`, `FurtherTheory.MappingCylinder.hom_ext`: maps to the
  mapping cylinder over the interval.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace FurtherTheory.MappingCylinder

variable {A M : SSet.{u}} (r : M ⟶ A)

/-- The first vertex of a simplex of the interval. -/
def first {n : SimplexCategoryᵒᵖ} (φ : (Δ[1] : SSet.{u}).obj n) : Fin 2 :=
  (stdSimplex.objEquiv φ).toOrderHom 0

/-- The first vertex of a face of a simplex is not before the first vertex of the simplex. -/
theorem first_le_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (φ : (Δ[1] : SSet.{u}).obj n) :
    first φ ≤ first ((Δ[1] : SSet.{u}).map θ φ) :=
  (stdSimplex.objEquiv φ).toOrderHom.monotone (Fin.zero_le _)

/-- A simplex of the interval whose first vertex is `1` is constant. -/
theorem eq_const_of_first {n : SimplexCategoryᵒᵖ} {φ : (Δ[1] : SSet.{u}).obj n}
    (h : first φ ≠ 0) : φ = stdSimplex.const 1 1 n :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    Fin.eq_one_of_ne_zero _ fun hi => h (Fin.le_zero_iff.1
      (((stdSimplex.objEquiv φ).toOrderHom.monotone (Fin.zero_le i)).trans hi.le)))))

/-- A simplex of the mapping cylinder: one of `A`, or one of `M × Δ[1]` whose first vertex lies
over `0`. -/
abbrev Simplex (_ : M ⟶ A) (n : SimplexCategoryᵒᵖ) : Type u :=
  A.obj n ⊕ {x : (M ⊗ Δ[1] : SSet.{u}).obj n // first x.2 = 0}

/-- The simplex of the mapping cylinder given by one of `M × Δ[1]`. -/
def ofProd {n : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1] : SSet.{u}).obj n) : Simplex r n :=
  if h : first x.2 = 0 then .inr ⟨x, h⟩ else .inl (r.app n x.1)

/-- A face of a simplex of the mapping cylinder. -/
def face {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : Simplex r n → Simplex r m :=
  Sum.elim (fun a => .inl (A.map θ a)) fun x => ofProd r ((M ⊗ Δ[1] : SSet.{u}).map θ x.1)

/-- The faces of a simplex that comes from `M × Δ[1]` come from its faces there. -/
theorem face_ofProd {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (M ⊗ Δ[1] : SSet.{u}).obj n) :
    face r θ (ofProd r x) = ofProd r ((M ⊗ Δ[1] : SSet.{u}).map θ x) := by
  unfold ofProd
  split_ifs with h h' h'
  · exact dif_pos h'
  · exact dif_neg h'
  · exact absurd (Fin.le_zero_iff.1 ((first_le_map θ x.2).trans h'.le)) h
  · exact congrArg Sum.inl (NatTrans.naturality_apply r θ x.1).symm

/-- A simplex of `M × Δ[1]` over `0` is one of the mapping cylinder. -/
theorem ofProd_coe {n : SimplexCategoryᵒᵖ}
    (x : {x : (M ⊗ Δ[1] : SSet.{u}).obj n // first x.2 = 0}) : ofProd r x.1 = .inr x :=
  dif_pos x.2

/-- A simplex over `0` of the mapping cylinder comes from one of `M × Δ[1]` alone. -/
theorem ofProd_injective {n : SimplexCategoryᵒᵖ} {x y : (M ⊗ Δ[1] : SSet.{u}).obj n}
    (hx : first x.2 = 0) (hy : first y.2 = 0) (h : ofProd r x = ofProd r y) : x = y := by
  unfold ofProd at h
  rw [dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val (Sum.inr_injective h)

/-- The mapping cylinder of `r : M ⟶ A`: the cylinder `M × Δ[1]` with its second end replaced by
`A`, along `r`. -/
def cylinder : SSet.{u} where
  obj := Simplex r
  map θ := ↾ face r θ
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    rcases b with a | x
    · exact congrArg Sum.inl (Functor.map_id_apply A n a)
    · exact (congrArg (ofProd r) (Functor.map_id_apply (M ⊗ Δ[1] : SSet.{u}) n x.1)).trans
        (ofProd_coe r x)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    rcases b with a | x
    · exact congrArg Sum.inl (Functor.map_comp_apply A θ θ' a)
    · exact (congrArg (ofProd r) (Functor.map_comp_apply (M ⊗ Δ[1] : SSet.{u}) θ θ' x.1)).trans
        (face_ofProd r θ' _).symm

/-- The inclusion of `A` as the second end of the mapping cylinder. -/
def bottom : A ⟶ cylinder r where
  app _ := ↾ Sum.inl

instance : Mono (bottom r) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 Sum.inl_injective

/-- The map from `M × Δ[1]` to the mapping cylinder. -/
def top : M ⊗ Δ[1] ⟶ cylinder r where
  app _ := ↾ ofProd r
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (face_ofProd r θ x).symm

/-- The map from the mapping cylinder to the interval. -/
def toInterval : cylinder r ⟶ Δ[1] where
  app n := ↾ Sum.elim (fun _ => stdSimplex.const 1 1 n) fun x => x.1.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun b => by
    rcases b with a | x
    · rfl
    · change Sum.elim _ _ (ofProd r _) = (Δ[1] : SSet.{u}).map θ x.1.2
      unfold ofProd
      split_ifs with h
      · rfl
      · exact (eq_const_of_first h).symm

/-- A simplex that comes from `M × Δ[1]` lies over its second component. -/
theorem toInterval_ofProd {n : SimplexCategoryᵒᵖ} (x : (M ⊗ Δ[1] : SSet.{u}).obj n) :
    (toInterval r).app n (ofProd r x) = x.2 := by
  change Sum.elim _ _ (ofProd r x) = x.2
  unfold ofProd
  split_ifs with h
  · rfl
  · exact (eq_const_of_first h).symm

/-- The map from `M × Δ[1]` lies over the interval. -/
theorem top_toInterval : top r ≫ toInterval r = snd _ _ := by
  ext n x
  exact toInterval_ofProd r x

/-- The second end lies over `1`. -/
theorem bottom_toInterval :
    bottom r ≫ toInterval r = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
  rfl

/-- The second end of `M × Δ[1]` is mapped to `A` by `r`. -/
theorem ι₁_top : ι₁ ≫ top r = r ≫ bottom r := by
  ext n x
  change ofProd r ((ι₁ : M ⟶ M ⊗ Δ[1]).app n x) = Sum.inl (r.app n x)
  exact dif_neg (c := first ((ι₁ : M ⟶ M ⊗ Δ[1]).app n x).2 = 0) fun h => Fin.zero_ne_one h.symm

section Lift

/-- The inclusion of `[n]` in `[n + 1]` that leaves out the first vertex. -/
def skip (n : SimplexCategory) : n ⟶ SimplexCategory.addBottom.obj n :=
  SimplexCategory.δ (0 : Fin (n.len + 2))

/-- Leaving out the further first vertex is natural. -/
theorem skip_map {m n : SimplexCategory} (θ : m ⟶ n) :
    skip m ≫ SimplexCategory.addBottom.map θ = θ ≫ skip n := by
  ext i : 3
  change (SimplexCategory.addBottom.map θ).toOrderHom ((0 : Fin (m.len + 2)).succAbove i) =
    (0 : Fin (n.len + 2)).succAbove (θ.toOrderHom i)
  rw [Fin.succAbove_zero, Fin.succAbove_zero]
  exact SimplexCategory.addBottom_map_apply_succ θ i

/-- A natural way to add to each simplex of `K` a first vertex, one over the vertex `0` of the
interval. -/
structure Apex {K : SSet.{u}} (κ : K ⟶ Δ[1]) where
  /-- The simplex with the further first vertex. -/
  add (n : SimplexCategory) : K.obj (op n) → K.obj (op (SimplexCategory.addBottom.obj n))
  /-- It is natural. -/
  map_add {m n : SimplexCategory} (θ : m ⟶ n) (x : K.obj (op n)) :
    K.map (SimplexCategory.addBottom.map θ).op (add n x) = add m (K.map θ.op x)
  /-- The face opposite to the further vertex is the simplex. -/
  skip_add (n : SimplexCategory) (x : K.obj (op n)) : K.map (skip n).op (add n x) = x
  /-- The further vertex lies over `0`. -/
  first_add (n : SimplexCategory) (x : K.obj (op n)) : first (κ.app _ (add n x)) = 0

/-- The simplex of `M × Δ[1]` of a simplex of the mapping cylinder over `0`. -/
def lead {n : SimplexCategoryᵒᵖ} (b : Simplex r n) (h : first ((toInterval r).app n b) = 0) :
    (M ⊗ Δ[1] : SSet.{u}).obj n :=
  match b, h with
  | .inl _, h => absurd h.symm Fin.zero_ne_one
  | .inr x, _ => x.1

/-- A simplex over `0` comes from its simplex of `M × Δ[1]`. -/
theorem ofProd_lead {n : SimplexCategoryᵒᵖ} (b : Simplex r n)
    (h : first ((toInterval r).app n b) = 0) : ofProd r (lead r b h) = b := by
  rcases b with a | x
  · exact absurd h.symm Fin.zero_ne_one
  · exact ofProd_coe r x

variable {K : SSet.{u}} {κ : K ⟶ Δ[1]}

/-- Maps from `K` to `M` are determined by their images in the mapping cylinder. -/
theorem hom_ext (c : Apex κ) {H H' : K ⟶ M} (h : lift H κ ≫ top r = lift H' κ ≫ top r) :
    H = H' := by
  ext n x
  have e := ofProd_injective r (c.first_add n.unop x) (c.first_add n.unop x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) (c.add n.unop x))
  have e' := congrArg (M.map (skip n.unop).op) (congrArg Prod.fst e)
  have hδ (G : K ⟶ M) : M.map (skip n.unop).op (G.app _ (c.add n.unop x)) = G.app n x :=
    (NatTrans.naturality_apply G _ _).symm.trans (congrArg (G.app n) (c.skip_add n.unop x))
  exact (hδ H).symm.trans (e'.trans (hδ H'))

/-- A map from `K` to the mapping cylinder over the interval comes from a map from `K` to `M`. -/
theorem exists_lift (c : Apex κ) (h : K ⟶ cylinder r) (hκ : h ≫ toInterval r = κ) :
    ∃ H : K ⟶ M, lift H κ ≫ top r = h := by
  subst hκ
  let y (n : SimplexCategory) (x : K.obj (op n)) := lead r (h.app _ (c.add n x)) (c.first_add n x)
  have hy (n : SimplexCategory) (x : K.obj (op n)) : ofProd r (y n x) = h.app _ (c.add n x) :=
    ofProd_lead r _ _
  have hy₂ (n : SimplexCategory) (x : K.obj (op n)) :
      (y n x).2 = (h ≫ toInterval r).app _ (c.add n x) :=
    (toInterval_ofProd r _).symm.trans (congrArg ((toInterval r).app _) (hy n x))
  have hmap {m n : SimplexCategory} (θ : m ⟶ n) (x : K.obj (op n)) :
      y m (K.map θ.op x) =
        (M ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.addBottom.map θ).op (y n x) := by
    have e : ofProd r (y m (K.map θ.op x)) =
        ofProd r ((M ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.addBottom.map θ).op (y n x)) := by
      rw [hy, ← face_ofProd, hy, ← c.map_add]
      exact NatTrans.naturality_apply h _ _
    refine ofProd_injective r ?_ ?_ e
    · rw [hy₂]
      exact c.first_add _ _
    · rw [← toInterval_ofProd r, ← e, hy]
      exact c.first_add _ _
  let H : K ⟶ M :=
    { app := fun n => ↾ fun x => M.map (skip n.unop).op (y n.unop x).1
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun x => by
        change M.map (skip m.unop).op (y m.unop (K.map θ.unop.op x)).1 =
          M.map θ (M.map (skip n.unop).op (y n.unop x).1)
        rw [hmap]
        exact (Functor.map_comp_apply M _ _ (y n.unop x).1).symm.trans ((congrArg
          (fun φ => M.map (Quiver.Hom.op φ) (y n.unop x).1) (skip_map θ.unop)).trans
            (Functor.map_comp_apply M (skip n.unop).op θ _)) }
  refine ⟨H, ?_⟩
  ext n x
  change ofProd r (H.app n x, (h ≫ toInterval r).app n x) = h.app n x
  have e : (H.app n x, (h ≫ toInterval r).app n x) =
      (M ⊗ Δ[1] : SSet.{u}).map (skip n.unop).op (y n.unop x) := by
    refine Prod.ext rfl ?_
    change _ = (Δ[1] : SSet.{u}).map (skip n.unop).op (y n.unop x).2
    rw [hy₂]
    exact (congrArg ((h ≫ toInterval r).app n) (c.skip_add n.unop x)).symm.trans
      (NatTrans.naturality_apply (h ≫ toInterval r) _ _)
  rw [e, ← face_ofProd, hy]
  exact (NatTrans.naturality_apply h _ _).symm.trans (congrArg (h.app n) (c.skip_add n.unop x))

end Lift

section Apex

/-- The map from `[N + 1]` to `[N]` that sends the further first vertex to `0`. -/
def collapse (N : ℕ) : SimplexCategory.addBottom.obj ⦋N⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.σ (0 : Fin (N + 1))

/-- The map that sends the further first vertex to `0` keeps the other vertices. -/
theorem skip_collapse (N : ℕ) : skip ⦋N⦌ ≫ collapse N = 𝟙 _ :=
  SimplexCategory.δ_comp_σ_self

/-- A simplex of a standard simplex with the vertex `0` added in front. -/
def cone {N : ℕ} {n : SimplexCategory} (x : (Δ[N] : SSet.{u}).obj (op n)) :
    (Δ[N] : SSet.{u}).obj (op (SimplexCategory.addBottom.obj n)) :=
  stdSimplex.objEquiv.symm (SimplexCategory.addBottom.map (stdSimplex.objEquiv x) ≫ collapse N)

/-- Adding the vertex `0` in front is natural. -/
theorem map_cone {N : ℕ} {m n : SimplexCategory} (θ : m ⟶ n) (x : (Δ[N] : SSet.{u}).obj (op n)) :
    (Δ[N] : SSet.{u}).map (SimplexCategory.addBottom.map θ).op (cone x) =
      cone ((Δ[N] : SSet.{u}).map θ.op x) := by
  refine congrArg stdSimplex.objEquiv.symm (?_ : SimplexCategory.addBottom.map θ ≫
    SimplexCategory.addBottom.map (stdSimplex.objEquiv x) ≫ collapse N =
      SimplexCategory.addBottom.map (θ ≫ stdSimplex.objEquiv x) ≫ collapse N)
  rw [Functor.map_comp, Category.assoc]

/-- The face opposite to the added vertex is the simplex. -/
theorem skip_cone {N : ℕ} {n : SimplexCategory} (x : (Δ[N] : SSet.{u}).obj (op n)) :
    (Δ[N] : SSet.{u}).map (skip n).op (cone x) = x := by
  refine stdSimplex.objEquiv.injective (?_ : skip n ≫
    SimplexCategory.addBottom.map (stdSimplex.objEquiv x) ≫ collapse N = stdSimplex.objEquiv x)
  rw [← Category.assoc, skip_map, Category.assoc, skip_collapse, Category.comp_id]

/-- The vertex `0` can be added to the simplices of a standard simplex, if it lies over `0`. -/
def apexSimplex {N : ℕ} (ρ : ⦋N⦌ ⟶ ⦋1⦌) (hρ : ρ.toOrderHom 0 = 0) :
    Apex (stdSimplex.{u}.map ρ) where
  add _ := cone
  map_add θ x := map_cone θ x
  skip_add _ x := skip_cone x
  first_add _ _ := hρ

/-- The vertex `0` can be added to the simplices of the horn at `0`, if it lies over `0`. -/
def apexHorn {N : ℕ} (ρ : ⦋N⦌ ⟶ ⦋1⦌) (hρ : ρ.toOrderHom 0 = 0) :
    Apex (Λ[N, 0].ι ≫ stdSimplex.{u}.map ρ) where
  add _ x := ⟨cone x.1, by
    refine fun h => x.2 (Set.eq_univ_iff_forall.2 fun j => ?_)
    rcases Set.eq_univ_iff_forall.1 h j with ⟨i, rfl⟩ | hj
    · induction i using Fin.cases with
      | zero => exact Or.inr rfl
      | succ i => exact Or.inl ⟨i, rfl⟩
    · exact Or.inr hj⟩
  map_add θ x := Subtype.ext (map_cone θ x.1)
  skip_add _ x := Subtype.ext (skip_cone x.1)
  first_add _ _ := hρ

/-- The vertex `(0, 0)` can be added to the simplices of the product of a standard simplex and the
interval. -/
def apexProd (N : ℕ) : Apex (snd (Δ[N] : SSet.{u}) Δ[1]) where
  add _ x := (cone x.1, cone x.2)
  map_add θ x := Prod.ext (map_cone θ x.1) (map_cone θ x.2)
  skip_add _ x := Prod.ext (skip_cone x.1) (skip_cone x.2)
  first_add _ _ := rfl

end Apex

end FurtherTheory.MappingCylinder
