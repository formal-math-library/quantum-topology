import Canon.InfinityCat.ActivePushforward
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.Slice

/-!
# The last vertex of a simplicial subset of a standard simplex

In a simplicial subset `S` of a standard simplex every simplex that starts at the last vertex
is constant.  So over a base that receives exactly one map from each simplicial set, such as
the base `N((Δ⁰)ᵒᵖ)` with no tensor products, every edge of `S` that starts at the last vertex
is coCartesian, the constant map at the last vertex is an algebra and an active pushforward,
and the constant cocone at the last vertex is a colimit cocone, whether or not `S` is an
infinity-category.  The horn `Λ[2, 1]` is not one.

## Main results

* `InfinityCat.hom_ext_stdSimplex_subcomplex`: maps to a simplicial subset of a standard
  simplex are determined by their values on vertices.
* `InfinityCat.isCoCartesianEdge_of_δ_one_eq_last`: edges from the last vertex are coCartesian.
* `InfinityCat.isColimitCocone_const_of_app_eq_last`: the constant cocone at the last vertex is
  a colimit cocone.
* `InfinityCat.NDelta.hom_zero_ext`: the base with no tensor products is a point.
* `InfinityCat.isDeltaAlg_const_of_eq_last`, `InfinityCat.isActivePushforward_const_of_eq_last`,
  `InfinityCat.isColimitCocone_const_lastUnderlying`: the constant map at the last vertex over
  the base with no tensor products.
* `InfinityCat.not_isDeltaMonoidal_zero_horn`: the horn `Λ[2, 1]` over the base with no tensor
  products is not an infinity-category with no tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section StdSimplex

variable {N : ℕ}

/-- The vertex at the place `i` of a simplex `x` of the standard simplex is the vertex
`x i`. -/
theorem stdSimplex_map_const_op_apply {d : ℕ} (x : (Δ[N] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (Δ[N] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x =
      stdSimplex.obj₀Equiv.symm (x i) := by
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- Maps to a simplicial subset of a standard simplex are determined by their values on
vertices. -/
theorem hom_ext_stdSimplex_subcomplex {S : (Δ[N] : SSet.{u}).Subcomplex} {Z : SSet.{u}}
    (f g : Z ⟶ S) (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  ext Δ z
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  have nat : ∀ φ : Z ⟶ S,
      (Δ[N] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op (φ.app _ z).1 =
        (φ.app _ (Z.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op z)).1 := fun φ => by
    have := NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op z
    exact (congrArg Subtype.val this).symm
  have nf := nat f
  have ng := nat g
  exact stdSimplex.obj₀Equiv.symm.injective
    ((stdSimplex_map_const_op_apply (f.app _ z).1 i).symm.trans (nf.trans
      ((congrArg Subtype.val (h _)).trans (ng.symm.trans
        (stdSimplex_map_const_op_apply (g.app _ z).1 i)))))

/-- An edge of a simplicial subset of a standard simplex whose source is the last vertex has
the last vertex as its target. -/
theorem δ_zero_eq_last_of_δ_one_eq_last {S : (Δ[N] : SSet.{u}).Subcomplex}
    (e : (S : SSet.{u}) _⦋1⦌)
    (h : ((S : SSet.{u}).δ 1 e).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    ((S : SSet.{u}).δ 0 e).1 = stdSimplex.obj₀Equiv.symm (Fin.last N) := by
  have h1 : ((S : SSet.{u}).δ 1 e).1 = stdSimplex.obj₀Equiv.symm (e.1 0) := by
    change (Δ[N] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e.1 = _
    rw [SimplexCategory.δ_one_eq_const]
    exact stdSimplex_map_const_op_apply e.1 0
  have h0 : ((S : SSet.{u}).δ 0 e).1 = stdSimplex.obj₀Equiv.symm (e.1 1) := by
    change (Δ[N] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e.1 = _
    rw [SimplexCategory.δ_zero_eq_const]
    exact stdSimplex_map_const_op_apply e.1 1
  have hl : e.1 0 = Fin.last N := stdSimplex.obj₀Equiv.symm.injective (h1.symm.trans h)
  have hle : e.1 0 ≤ e.1 1 := stdSimplex.monotone_apply e.1 (by decide)
  rw [h0]
  exact congrArg _ (le_antisymm (Fin.le_last _) (hl ▸ hle))

/-- A map to a simplicial subset of a standard simplex that sends every vertex to the last
vertex is constant. -/
theorem eq_const_of_forall_app_eq_last {S : (Δ[N] : SSet.{u}).Subcomplex} {Z : SSet.{u}}
    (f : Z ⟶ S) (t : (S : SSet.{u}) _⦋0⦌)
    (ht : t.1 = stdSimplex.obj₀Equiv.symm (Fin.last N))
    (h : ∀ z : Z _⦋0⦌, (f.app _ z).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    f = const t :=
  hom_ext_stdSimplex_subcomplex _ _ fun z =>
    Subtype.ext ((h z).trans (ht.symm.trans (congrArg Subtype.val (const_app_vertex t z).symm)))

/-- A map from the interval to a simplicial subset of a standard simplex that sends the vertex
`0` to the last vertex sends the vertex `1` to the last vertex. -/
theorem app_one_eq_last_of_app_zero_eq_last {S : (Δ[N] : SSet.{u}).Subcomplex}
    (f : (Δ[1] : SSet.{u}) ⟶ S)
    (h : (f.app _ (stdSimplex.obj₀Equiv.symm 0)).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    (f.app _ (stdSimplex.obj₀Equiv.symm 1)).1 = stdSimplex.obj₀Equiv.symm (Fin.last N) := by
  have h1 : (S : SSet.{u}).δ 1 (f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      f.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    (δ_naturality_apply f 1 _).symm.trans (congrArg (f.app _) (by decide))
  have h0 : (S : SSet.{u}).δ 0 (f.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      f.app _ (stdSimplex.obj₀Equiv.symm 1) :=
    (δ_naturality_apply f 0 _).symm.trans (congrArg (f.app _) (by decide))
  exact (congrArg Subtype.val h0).symm.trans
    (δ_zero_eq_last_of_δ_one_eq_last _ ((congrArg Subtype.val h1).trans h))

/-- For a map `p` from a simplicial subset of a standard simplex to a simplicial set that
receives at most one map from each simplicial set, every edge whose source is the last vertex
is `p`-coCartesian: a horn whose initial edge starts at the last vertex is constant. -/
theorem isCoCartesianEdge_of_δ_one_eq_last {S : (Δ[N] : SSet.{u}).Subcomplex} {B : SSet.{u}}
    (hB : ∀ (Z : SSet.{u}) (f g : Z ⟶ B), f = g) (p : (S : SSet.{u}) ⟶ B)
    (e : (S : SSet.{u}) _⦋1⦌)
    (he : ((S : SSet.{u}).δ 1 e).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    IsCoCartesianEdge p e := by
  intro n σ₀ τ _ hσ
  have h0 : (σ₀.app _ ((Λ[n + 2, 0] : SSet.{u}).δ 1 (hornInitialEdge n))).1 =
      stdSimplex.obj₀Equiv.symm (Fin.last N) :=
    (congrArg Subtype.val ((δ_naturality_apply σ₀ 1 _).trans
      (congrArg ((S : SSet.{u}).δ 1) hσ))).trans he
  have hσ₀ : σ₀ = const ((S : SSet.{u}).δ 1 e) := by
    refine eq_const_of_forall_app_eq_last σ₀ _ he fun z => ?_
    obtain ⟨j, hj⟩ : ∃ j, z.1 = stdSimplex.obj₀Equiv.symm j :=
      ⟨stdSimplex.obj₀Equiv z.1, (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
    have H : ({0, 0, j} : Finset (Fin (n + 3))).card ≤ n + 2 :=
      (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := j)).trans' (by simp) |>.trans (by omega)
    have h1 : (Λ[n + 2, 0] : SSet.{u}).δ 1 (horn.edge (n + 2) 0 0 j (Fin.zero_le j) H) =
        (Λ[n + 2, 0] : SSet.{u}).δ 1 (hornInitialEdge n) :=
      Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
    have h2 : (Λ[n + 2, 0] : SSet.{u}).δ 0 (horn.edge (n + 2) 0 0 j (Fin.zero_le j) H) = z :=
      Subtype.ext ((stdSimplex.ext _ _ fun i => by fin_cases i; rfl).trans hj.symm)
    have h3 := δ_zero_eq_last_of_δ_one_eq_last
      (σ₀.app _ (horn.edge (n + 2) 0 0 j (Fin.zero_le j) H))
      ((congrArg Subtype.val ((δ_naturality_apply σ₀ 1 _).symm.trans
        (congrArg (σ₀.app _) h1))).trans h0)
    exact (congrArg (fun w => (σ₀.app _ w).1) h2).symm.trans
      ((congrArg Subtype.val (δ_naturality_apply σ₀ 0 _)).trans h3)
  exact ⟨const ((S : SSet.{u}).δ 1 e), (comp_const _ _).trans hσ₀.symm, hB _ _ _⟩

/-- A map from a cylinder to a simplicial set embedded in a simplicial subset of a standard
simplex that is constant over the vertex `0` at a vertex over the last vertex is constant. -/
theorem eq_const_of_ι₀_comp_eq_const {S : (Δ[N] : SSet.{u}).Subcomplex} {C Y : SSet.{u}}
    (j : C ⟶ S) [Mono j] (x : C _⦋0⦌)
    (hx : (j.app _ x).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) (G : Y ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ G = const x) : G = const x := by
  refine (cancel_mono j).1 ((eq_const_of_forall_app_eq_last (G ≫ j) (j.app _ x) hx
    fun w => ?_).trans (const_comp x j).symm)
  obtain ⟨y, t⟩ := w
  have hw : ∀ t' : (Δ[1] : SSet.{u}) _⦋0⦌,
      (lift (const y) (𝟙 Δ[1])).app (op ⦋0⦌) t' = ((y, t') : (Y ⊗ Δ[1]) _⦋0⦌) := fun t' =>
    Prod.ext (const_app_vertex y t') rfl
  have hzero : (((lift (const y) (𝟙 Δ[1]) ≫ G ≫ j).app _ (stdSimplex.obj₀Equiv.symm 0)).1 :
      (Δ[N] : SSet.{u}) _⦋0⦌) = stdSimplex.obj₀Equiv.symm (Fin.last N) := by
    have h1 : (lift (const y) (𝟙 Δ[1])).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (ι₀ : Y ⟶ Y ⊗ Δ[1]).app _ y :=
      (hw _).trans (Prod.ext rfl (const_app_vertex _ y).symm)
    have h2 : G.app _ ((ι₀ : Y ⟶ Y ⊗ Δ[1]).app _ y) = x :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) y) h₀).trans (const_app_vertex x y)
    exact (congrArg (fun w => (j.app _ (G.app _ w)).1) h1).trans
      ((congrArg (fun v => (j.app _ v).1) h2).trans hx)
  have hone := app_one_eq_last_of_app_zero_eq_last _ hzero
  obtain ⟨i, rfl⟩ : ∃ i, t = stdSimplex.obj₀Equiv.symm i :=
    ⟨stdSimplex.obj₀Equiv t, (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
  fin_cases i
  · exact (congrArg (fun w => (j.app _ (G.app _ w)).1) (hw _)).symm.trans hzero
  · exact (congrArg (fun w => (j.app _ (G.app _ w)).1) (hw _)).symm.trans hone

/-- In a simplicial set embedded in a simplicial subset of a standard simplex, the constant
cocone at a vertex `x` over the last vertex, on a diagram with a vertex, is a colimit cocone
with vertex `x`: every cocone under the constant diagram at `x` is constant. -/
theorem isColimitCocone_const_of_app_eq_last {S : (Δ[N] : SSet.{u}).Subcomplex}
    {C K : SSet.{u}} (j : C ⟶ S) [Mono j] (x : C _⦋0⦌)
    (hx : (j.app _ x).1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) (k₀ : K _⦋0⦌) :
    IsColimitCocone (const x : K ⊗ Δ[1] ⟶ C) x := by
  have hp : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (const x : K ⊗ Δ[1] ⟶ C) = const x := comp_const _ _
  have hG : ∀ {m : SimplexCategoryᵒᵖ}
      (a : (altSlice ((ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (const x : K ⊗ Δ[1] ⟶ C))).obj m),
      a.1.1 = const x := fun a =>
    eq_const_of_ι₀_comp_eq_const j x hx a.1.1
      (a.2.1.trans ((congrArg (fst K _ ≫ ·) hp).trans (comp_const _ _)))
  have hv : ∀ {m : SimplexCategoryᵒᵖ}
      (a : (altSlice ((ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (const x : K ⊗ Δ[1] ⟶ C))).obj m),
      a.1.2 = const x := fun {m} a => by
    have h1 : snd K (stdSimplex.obj m.unop) ≫ a.1.2 = const x :=
      a.2.2.symm.trans ((congrArg (ι₁ ≫ ·) (hG a)).trans (comp_const _ _))
    have h2 : lift (const k₀) (𝟙 (stdSimplex.obj m.unop)) ≫ snd K (stdSimplex.obj m.unop) =
        𝟙 _ := lift_snd _ _
    calc a.1.2 = (lift (const k₀) (𝟙 (stdSimplex.obj m.unop)) ≫
          snd K (stdSimplex.obj m.unop)) ≫ a.1.2 := by rw [h2, Category.id_comp]
      _ = const x := by rw [Category.assoc, h1, comp_const]
  refine ⟨comp_const _ _, fun n σ _ => ?_⟩
  refine ⟨yonedaEquiv.symm ⟨⟨const x, const x⟩, (comp_const _ _).trans (comp_const _ _).symm,
    (comp_const _ _).trans (comp_const _ _).symm⟩, ?_⟩
  ext m a
  exact altSlice.obj_ext ((hG _).trans (hG _).symm) ((hv _).trans (hv _).symm)

end StdSimplex

/-! ### The base with no tensor products -/

/-- The base with no tensor products has exactly one simplex in each dimension: the category
`Δ⁰` has one object and one morphism. -/
instance NDelta.subsingleton_obj_zero (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((NDelta.{u} 0).obj Δ) := by
  have hobj : ∀ X Y : (DeltaN.{u} 0)ᵒᵖ, X = Y := fun X Y =>
    Opposite.unop_injective (ULift.ext _ _ (funext fun k => k.elim0))
  have hhom : ∀ {X Y : (DeltaN.{u} 0)ᵒᵖ} (a b : X ⟶ Y), a = b := fun a b =>
    Quiver.Hom.unop_inj (funext fun k => k.elim0)
  exact ⟨fun x y => CategoryTheory.Functor.ext (fun _ => hobj _ _) fun _ _ _ => hhom _ _⟩

/-- The base with no tensor products receives exactly one map from each simplicial set. -/
theorem NDelta.hom_zero_ext (Z : SSet.{u}) (f g : Z ⟶ NDelta.{u} 0) : f = g := by
  ext Δ z
  exact Subsingleton.elim _ _

section Zero

variable {N : ℕ} {S : (Δ[N] : SSet.{u}).Subcomplex} (p : (S : SSet.{u}) ⟶ NDelta.{u} 0)
  (t : (S : SSet.{u}) _⦋0⦌)

/-- Over the base with no tensor products, the constant map at the last vertex of a simplicial
subset of a standard simplex is an algebra over every map to the base. -/
theorem isDeltaAlg_const_of_eq_last (ht : t.1 = stdSimplex.obj₀Equiv.symm (Fin.last N))
    {O : SSet.{u}} (π : O ⟶ NDelta.{u} 0) : IsDeltaAlg π p (const t) :=
  ⟨NDelta.hom_zero_ext _ _ _, fun e _ _ =>
    isCoCartesianEdge_of_δ_one_eq_last NDelta.hom_zero_ext p _
      ((congrArg Subtype.val ((δ_naturality_apply (const t) 1 e).symm.trans
        (const_app_vertex t _))).trans ht)⟩

/-- Over the base with no tensor products, the constant map at the last vertex of a simplicial
subset of a standard simplex is an active pushforward. -/
theorem isActivePushforward_const_of_eq_last
    (ht : t.1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) (K : SSet.{u}) :
    IsActivePushforward p (const t : K ⊗ Δ[1] ⟶ S) := fun k => by
  have h1 : yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ (const t : K ⊗ Δ[1] ⟶ S)) =
      (const t : (Δ[1] : SSet.{u}) ⟶ S).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [comp_const]
    rfl
  exact ⟨isCoCartesianEdge_of_δ_one_eq_last NDelta.hom_zero_ext p _
    ((congrArg Subtype.val ((congrArg ((S : SSet.{u}).δ 1) h1).trans
      ((δ_naturality_apply (const t) 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans
        (const_app_vertex t _)))).trans ht),
    fun i => i.elim0⟩

/-- The last vertex of a simplicial subset of a standard simplex, as an object of the
underlying infinity-category over the base with no tensor products. -/
def lastUnderlying : (deltaUnderlying 0 p : SSet.{u}) _⦋0⦌ :=
  ⟨t, (vertex_mem_fibre_iff p _ _).2 (Subsingleton.elim _ _)⟩

/-- Over the base with no tensor products, the constant cocone at the last vertex of a
simplicial subset of a standard simplex, on a diagram with a vertex, is a colimit cocone in the
underlying infinity-category. -/
theorem isColimitCocone_const_lastUnderlying
    (ht : t.1 = stdSimplex.obj₀Equiv.symm (Fin.last N)) {K : SSet.{u}} (k₀ : K _⦋0⦌) :
    IsColimitCocone (const (lastUnderlying p t) : K ⊗ Δ[1] ⟶ (deltaUnderlying 0 p : SSet.{u}))
      (lastUnderlying p t) :=
  isColimitCocone_const_of_app_eq_last (deltaUnderlying 0 p).ι _ ht k₀

end Zero

/-! ### The horn `Λ[2, 1]` -/

/-- The triangle has no retraction onto the horn `Λ[2, 1]`: it would send the edge from `0` to
`2` of the triangle to an edge of the horn with the same end points, and there is none. -/
theorem horn_two_one_ι_comp_ne_id (σ : (Δ[2] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u})) :
    Λ[2, 1].ι ≫ σ ≠ 𝟙 _ := by
  intro hσ
  have hv : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, (σ.app _ v).1 = v := fun v => by
    have hmem : v ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]
      trivial
    exact congrArg (fun φ => (φ.app (op ⦋0⦌) ⟨v, hmem⟩).1) hσ
  let E : (Δ[2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 2 0 2 (by decide)
  have hE : (σ.app _ E).1 = E := by
    apply stdSimplex.ext
    intro j
    have nat : (Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (σ.app _ E).1 =
        (σ.app _ ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op E)).1 := by
      have := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op E
      exact (congrArg Subtype.val this).symm
    rw [stdSimplex_map_const_op_apply E j, hv, stdSimplex_map_const_op_apply (σ.app _ E).1 j]
      at nat
    exact stdSimplex.obj₀Equiv.symm.injective nat
  have hmem : E ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := hE ▸ (σ.app _ E).2
  rw [mem_horn_iff_notMem_range] at hmem
  obtain ⟨j, hj, hj'⟩ := hmem
  fin_cases j
  · exact hj' ⟨0, rfl⟩
  · exact hj rfl
  · exact hj' ⟨1, rfl⟩

/-- No map from the horn `Λ[2, 1]` to the base with no tensor products is an infinity-category
with no tensor products: the horn is not an infinity-category, its two edges having no
composite. -/
theorem not_isDeltaMonoidal_zero_horn (p : (Λ[2, 1] : SSet.{u}) ⟶ NDelta.{u} 0) :
    ¬ IsDeltaMonoidal 0 p := by
  intro h
  have := h.isCoCartesianFibration.1.mem _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  have sq : CommSq (𝟙 (Λ[2, 1] : SSet.{u})) Λ[2, 1].ι p (const (NDelta.corolla 0)) :=
    ⟨NDelta.hom_zero_ext _ _ _⟩
  exact horn_two_one_ι_comp_ne_id sq.lift sq.fac_left

end InfinityCat
