/-
The homotopy fixed points of a topological group that acts on a real vector space by affine
maps lie in one path component.
-/
import Canon.HigherCat.Equivariant
import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularGroup
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Homotopy fixed points of an affine action

Let a topological group `G` act continuously on a real topological vector space `V` so that
every element acts by an affine map: it commutes with the combinations `a • x + b • y` with
`a + b = 1`. Translations and linear actions are of this kind. Then any two homotopy fixed
points `u` and `u'` of the singular simplices of `V`, equivariant maps from the universal space
of the simplicial group of `G`, are joined by an edge of the simplicial set of homotopy fixed
points: the straight-line homotopy `(1 - λ) • u + λ • u'` is equivariant.

* `HigherCat.extSing.lineSimplex b σ σ'`: the singular simplex `t ↦ (1 - λ t) • σ t + λ t • σ' t`,
  with `λ` the second coordinate of the affine map to the interval given by `b`.
* `HigherCat.extSing.lineEdge u u'`: the straight-line edge of the function complex.
* `HigherCat.extSing.π₀_mk_eq_of_affine`: homotopy fixed points of an affine action all lie in
  one path component.
* `HigherCat.extSing.π₀_mk_eq_of_translation`: the case of an action by translations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]

/-- The singular simplex `t ↦ (1 - λ t) • σ t + λ t • σ' t` of `V` on the straight lines from a
singular simplex `σ` to a singular simplex `σ'`: here `b` is a simplex of the interval, a
monotone map from the vertices of the simplex to `{0, 1}`, and `1 - λ` and `λ` are the two
coordinates of the induced affine map to the extended interval. -/
def extSing.lineSimplex {c : SimplexCategoryᵒᵖ} (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c)
    (σ σ' : C(HigherBord.ExtSimplex c.unop.len, V)) : C(HigherBord.ExtSimplex c.unop.len, V) :=
  ⟨fun t => (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 • σ t +
      (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 • σ' t,
    (((continuous_apply 0).comp (continuous_subtype_val.comp
        (HigherBord.ExtSimplex.continuous_map _))).smul σ.continuous).add
      (((continuous_apply 1).comp (continuous_subtype_val.comp
        (HigherBord.ExtSimplex.continuous_map _))).smul σ'.continuous)⟩

/-- The two weights of the straight line sum to one. -/
theorem extSing.lineWeight_add {c : SimplexCategoryᵒᵖ} (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c)
    (t : HigherBord.ExtSimplex c.unop.len) :
    (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 +
      (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 = 1 :=
  (Fin.sum_univ_two _).symm.trans (HigherBord.ExtSimplex.map b.unop.toOrderHom t).2

omit [ContinuousSMul G V] [MulAction G V] in
/-- The value of a straight-line simplex at a point of the extended simplex. -/
theorem extSing.lineSimplex_apply {c : SimplexCategoryᵒᵖ} (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c)
    (σ σ' : C(HigherBord.ExtSimplex c.unop.len, V)) (t : HigherBord.ExtSimplex c.unop.len) :
    extSing.lineSimplex b σ σ' t = (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 • σ t +
      (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 • σ' t :=
  rfl

omit [ContinuousSMul G V] [MulAction G V] in
/-- The straight-line simplices commute with the simplicial operators. -/
theorem extSing.lineSimplex_map {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d)
    (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c)
    (σ σ' : (ContinuousMap.yonedaPresheaf extSimplexTop V).obj c) :
    extSing.lineSimplex (b ≫ θ) ((ContinuousMap.yonedaPresheaf extSimplexTop V).map θ σ)
        ((ContinuousMap.yonedaPresheaf extSimplexTop V).map θ σ') =
      (ContinuousMap.yonedaPresheaf extSimplexTop V).map θ (extSing.lineSimplex b σ σ') := by
  refine ContinuousMap.ext fun s => ?_
  have h : HigherBord.ExtSimplex.map (b ≫ θ).unop.toOrderHom s =
      HigherBord.ExtSimplex.map b.unop.toOrderHom
        (HigherBord.ExtSimplex.map θ.unop.toOrderHom s) :=
    DFunLike.congr_fun (extSimplexMap_comp θ.unop b.unop) s
  refine (extSing.lineSimplex_apply (b ≫ θ) _ _ s).trans ?_
  rw [h]
  rfl

/-- The straight-line simplex over a simplex of the interval that is constant at `0` is the
first singular simplex. -/
theorem extSing.lineSimplex_of_forall_eq_zero {c : SimplexCategoryᵒᵖ}
    (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c) (hb : ∀ i, b.unop.toOrderHom i = 0)
    (σ σ' : C(HigherBord.ExtSimplex c.unop.len, V)) : extSing.lineSimplex b σ σ' = σ := by
  refine ContinuousMap.ext fun t => ?_
  have h1 : (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 = 0 := by
    rw [HigherBord.ExtSimplex.map_val, HigherBord.ExtSimplex.pushforward_apply]
    exact Finset.sum_eq_zero fun i hi =>
      absurd ((hb i).symm.trans (Finset.mem_filter.1 hi).2) (by decide)
  have h0 : (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 = 1 := by
    have := extSing.lineWeight_add b t
    rw [h1, add_zero] at this
    exact this
  rw [extSing.lineSimplex_apply, h0, h1, one_smul, zero_smul, add_zero]

/-- The straight-line simplex over a simplex of the interval that is constant at `1` is the
second singular simplex. -/
theorem extSing.lineSimplex_of_forall_eq_one {c : SimplexCategoryᵒᵖ}
    (b : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ c) (hb : ∀ i, b.unop.toOrderHom i = 1)
    (σ σ' : C(HigherBord.ExtSimplex c.unop.len, V)) : extSing.lineSimplex b σ σ' = σ' := by
  refine ContinuousMap.ext fun t => ?_
  have h0 : (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 = 0 := by
    rw [HigherBord.ExtSimplex.map_val, HigherBord.ExtSimplex.pushforward_apply]
    exact Finset.sum_eq_zero fun i hi =>
      absurd ((hb i).symm.trans (Finset.mem_filter.1 hi).2) (by decide)
  have h1 : (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 = 1 := by
    have := extSing.lineWeight_add b t
    rw [h0, zero_add] at this
    exact this
  rw [extSing.lineSimplex_apply, h0, h1, one_smul, zero_smul, zero_add]

/-- The straight-line edge of the function complex from a vertex `u` to a vertex `u'`, two maps
from the universal space of the simplicial group of `G` to the singular simplices of `V`: a
simplex `e` of the universal space goes to the singular simplex on the straight lines from
`u e` to `u' e`. -/
def extSing.lineEdge
    (u u' : ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌)) :
    ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋1⦌) where
  app c b := ↾fun e => extSing.lineSimplex b (u.app c (c.unop.const ⦋0⦌ 0).op e)
    (u'.app c (c.unop.const ⦋0⦌ 0).op e)
  naturality {c d} θ b := by
    ext e
    have hk : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    change extSing.lineSimplex (b ≫ θ)
        (u.app d (d.unop.const ⦋0⦌ 0).op
          ((universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).map θ e))
        (u'.app d (d.unop.const ⦋0⦌ 0).op
          ((universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).map θ e)) =
      (ContinuousMap.yonedaPresheaf extSimplexTop V).map θ
        (extSing.lineSimplex b (u.app c (c.unop.const ⦋0⦌ 0).op e)
          (u'.app c (c.unop.const ⦋0⦌ 0).op e))
    rw [hk, ihom_app_map u (c.unop.const ⦋0⦌ 0).op θ e,
      ihom_app_map u' (c.unop.const ⦋0⦌ 0).op θ e]
    exact extSing.lineSimplex_map θ b _ _

omit [Group G] [IsTopologicalGroup G] [MulAction G V] [ContinuousSMul G V] in
/-- The straight-line edge from `u` to `u'` starts at `u`. -/
theorem extSing.δ_one_lineEdge
    (u u' : ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌)) :
    ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
        (ContinuousMap.yonedaPresheaf extSimplexTop V)).δ 1 (extSing.lineEdge u u') = u := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext e
  have hb : (c.unop.const ⦋0⦌ 0).op = b := congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  change extSing.lineSimplex ((SimplexCategory.δ (1 : Fin 2)).op ≫ b)
    (u.app c (c.unop.const ⦋0⦌ 0).op e) (u'.app c (c.unop.const ⦋0⦌ 0).op e) = u.app c b e
  rw [hb]
  refine extSing.lineSimplex_of_forall_eq_zero _ (fun i => ?_) _ _
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 0
  rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
  rfl

omit [Group G] [IsTopologicalGroup G] [MulAction G V] [ContinuousSMul G V] in
/-- The straight-line edge from `u` to `u'` ends at `u'`. -/
theorem extSing.δ_zero_lineEdge
    (u u' : ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌)) :
    ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
        (ContinuousMap.yonedaPresheaf extSimplexTop V)).δ 0 (extSing.lineEdge u u') = u' := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext e
  have hb : (c.unop.const ⦋0⦌ 0).op = b := congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  change extSing.lineSimplex ((SimplexCategory.δ (0 : Fin 2)).op ≫ b)
    (u.app c (c.unop.const ⦋0⦌ 0).op e) (u'.app c (c.unop.const ⦋0⦌ 0).op e) = u'.app c b e
  rw [hb]
  refine extSing.lineSimplex_of_forall_eq_one _ (fun i => ?_) _ _
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 1
  rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
  rfl

/-- For an action by affine maps the straight-line edge between two equivariant maps consists
of equivariant maps: an affine map commutes with the combinations with weights that sum to
one. -/
theorem extSing.lineEdge_mem_equivariantHom
    (haff : ∀ (g : G) (a b : ℝ) (x y : V), a + b = 1 →
      g • (a • x + b • y) = a • g • x + b • g • y)
    {u u' : ((ihom (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))).obj
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌)}
    (hu : u ∈ (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌))
    (hu' : u' ∈ (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋0⦌)) :
    extSing.lineEdge u u' ∈
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (ContinuousMap.yonedaPresheaf extSimplexTop V)).obj (op ⦋1⦌) := by
  intro c b g x
  change extSing.lineSimplex b (u.app c (c.unop.const ⦋0⦌ 0).op _)
    (u'.app c (c.unop.const ⦋0⦌ 0).op _) = _
  rw [hu c (c.unop.const ⦋0⦌ 0).op g x, hu' c (c.unop.const ⦋0⦌ 0).op g x]
  refine ContinuousMap.ext fun t => ?_
  let g' : C(HigherBord.ExtSimplex c.unop.len, G) := g
  let σ : C(HigherBord.ExtSimplex c.unop.len, V) := u.app c (c.unop.const ⦋0⦌ 0).op x
  let σ' : C(HigherBord.ExtSimplex c.unop.len, V) := u'.app c (c.unop.const ⦋0⦌ 0).op x
  change (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 • g' t • σ t +
      (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 • g' t • σ' t =
    g' t • ((HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 0 • σ t +
      (HigherBord.ExtSimplex.map b.unop.toOrderHom t).1 1 • σ' t)
  exact (haff _ _ _ _ _ (extSing.lineWeight_add b t)).symm

/-- The homotopy fixed points of an action of a topological group by affine maps on a real
topological vector space lie in one path component: any two of them are joined by the
straight-line edge. -/
theorem extSing.π₀_mk_eq_of_affine
    (haff : ∀ (g : G) (a b : ℝ) (x y : V), a + b = 1 →
      g • (a • x + b • y) = a • g • x + b • g • y)
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop V)) _⦋0⦌) :
    SSet.π₀.mk u = SSet.π₀.mk u' :=
  SSet.π₀.sound (SSet.Edge.mk
    ⟨extSing.lineEdge u.1 u'.1, extSing.lineEdge_mem_equivariantHom haff u.2 u'.2⟩
    (Subtype.ext (extSing.δ_one_lineEdge _ _))
    (Subtype.ext (extSing.δ_zero_lineEdge _ _)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [ContinuousSMul G V] in
/-- An action by translations is an action by affine maps. -/
theorem extSing.smul_combination_of_translation (τ : G → V)
    (hτ : ∀ (g : G) (w : V), g • w = τ g + w) (g : G) (a b : ℝ) (x y : V) (hab : a + b = 1) :
    g • (a • x + b • y) = a • g • x + b • g • y := by
  rw [hτ, hτ, hτ, smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]

/-- The homotopy fixed points of an action by translations on a real topological vector space
lie in one path component. -/
theorem extSing.π₀_mk_eq_of_translation (τ : G → V) (hτ : ∀ (g : G) (w : V), g • w = τ g + w)
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop V)) _⦋0⦌) :
    SSet.π₀.mk u = SSet.π₀.mk u' :=
  extSing.π₀_mk_eq_of_affine (extSing.smul_combination_of_translation τ hτ) u u'

end HigherCat
