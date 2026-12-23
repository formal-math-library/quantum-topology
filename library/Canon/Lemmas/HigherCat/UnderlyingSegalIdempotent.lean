import Canon.Lemmas.HigherCat.UnderlyingSegalCounit

/-!
# The underlying n-fold Segal space is idempotent

Applied to the natural map from the underlying n-fold Segal space of `X` to `X`, the underlying
n-fold Segal space gives a levelwise weak homotopy equivalence.

The step in the first direction applied to its own projection is one already: up to the
interchange of homotopy fibre products it is a projection along a weak homotopy equivalence.
For the iterated construction the natural map, split in the first direction, is up to an
isomorphism the natural maps of the levels of the step followed by the projection from the step.
The step leaves a simplicial object whose level `0` is essentially constant unchanged up to weak
homotopy equivalence, so the induction applies.

## Main statements

* `HigherCat.isWeakEquivalence_restrictObjects_map_restrictObjectsι`: the step, applied to its
  projection.
* `HigherCat.isWeakEquivalence_underlyingSegal_map_counit_app`: the iterated construction.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-! ### An interchange -/

section Cospan

variable {A B C B' C' : SSet.{u}}

/-- In a cospan of homotopy fibre products built from a cospan `(v, g)` by isomorphisms `e`,
`e'` and `h`, the map that takes first factors is a weak homotopy equivalence to the homotopy
fibre product of `(v, g)`. -/
theorem isWeakEquivalence_hoPullback_map_fst_fst (v : A ⟶ C) (g : B ⟶ C) (e : B ⟶ B')
    (e' : C ⟶ C') (g' : B' ⟶ C') (h : B' ⟶ B') [IsIso e] [IsIso e'] [IsIso h]
    (he : g ≫ e' = e ≫ g') (hh : h ≫ g' = 𝟙 B' ≫ g')
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C] [SSet.KanComplex B']
    [SSet.KanComplex C'] :
    IsWeakEquivalence (hoPullback.map
      (f := hoPullback.map (f := v) (g := g) (f' := e') (g' := g') v e e' rfl he)
      (g := hoPullback.map (f := e) (g := h) (f' := e') (g' := g') g (𝟙 B') g' he.symm hh)
      (f' := v) (g' := g)
      (hoPullback.fst v g) (hoPullback.fst e h) (hoPullback.fst e' g')
      (hoPullback.map_fst _ _ _ _ _) (hoPullback.map_fst _ _ _ _ _)) := by
  have hr : IsWeakEquivalence
      (hoPullback.map (f := e) (g := 𝟙 B') (f' := e') (g' := g') g h g' he.symm hh.symm) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso e' g') ?_
    rw [hoPullback.map_snd]
    exact (isWeakEquivalence_hoPullback_snd_of_isIso e _).comp (isWeakEquivalence_of_isIso h)
  have := kanComplex_hoPullback v g
  have := kanComplex_hoPullback e (𝟙 B')
  have := kanComplex_hoPullback e' g'
  have h₁ := (isWeakEquivalence_of_isIso (hoPullback.interchange (f₀ := e') (g₀ := g')
    (f₁ := v) (g₁ := g) (f₂ := e) (g₂ := h) (a₁ := v) (b₁ := e) (c₁ := e') (a₂ := g)
    (b₂ := 𝟙 B') (c₂ := g') rfl he he.symm hh rfl he he.symm hh.symm)).comp
      (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
        (hoPullback.map (f := v) (g := g) (f' := e') (g' := g') v e e' rfl he) hr)
  rwa [hoPullback.interchange_fst] at h₁

/-- The same map on powers by the vertices of `a`. Let `v : A ⟶ C^a` and `g : B ⟶ C` be given
together with isomorphisms `uB`, `uC` and `h`. A map `w` into the power of `hoPullback uC g'` with
the components induced by `v` and the projections, and the power of the map `d` induced by `g`,
form a cospan; taking first factors gives a weak homotopy equivalence to
`hoPullback v (g^a)`. -/
theorem isWeakEquivalence_hoPullback_map_fst_vertexPower (a : SimplexCategoryᵒᵖ)
    [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C] [SSet.KanComplex B']
    [SSet.KanComplex C'] (v : A ⟶ (vertexPower.obj a).obj C) (g : B ⟶ C) (uB : B ⟶ B')
    (uC : C ⟶ C') (g' : B' ⟶ C') (h : B' ⟶ B') [IsIso uB] [IsIso uC] [IsIso h]
    (he : g ≫ uC = uB ≫ g') (hh : h ≫ g' = 𝟙 B' ≫ g')
    (w : hoPullback v ((vertexPower.obj a).map g) ⟶ (vertexPower.obj a).obj (hoPullback uC g'))
    (hw : ∀ i, ∃ hf hg, w ≫ vertexPower.π a _ i =
      hoPullback.map (v ≫ vertexPower.π a C i) (vertexPower.π a B i ≫ uB)
        (vertexPower.π a C i ≫ uC) hf hg)
    (d : hoPullback uB h ⟶ hoPullback uC g')
    (hd : d = hoPullback.map g (𝟙 B') g' he.symm hh)
    {α : hoPullback v ((vertexPower.obj a).map g) ⟶ A}
    {β : (vertexPower.obj a).obj (hoPullback uB h) ⟶ (vertexPower.obj a).obj B}
    {γ : (vertexPower.obj a).obj (hoPullback uC g') ⟶ (vertexPower.obj a).obj C}
    (hα : α = hoPullback.fst v ((vertexPower.obj a).map g))
    (hβ : β = (vertexPower.obj a).map (hoPullback.fst uB h))
    (hγ : γ = (vertexPower.obj a).map (hoPullback.fst uC g'))
    (φ : hoPullback w ((vertexPower.obj a).map d) ⟶ hoPullback v ((vertexPower.obj a).map g))
    {hf : w ≫ γ = α ≫ v}
    {hg : (vertexPower.obj a).map d ≫ γ = β ≫ (vertexPower.obj a).map g}
    (hφ : φ = hoPullback.map (f := w) (g := (vertexPower.obj a).map d) (f' := v)
      (g' := (vertexPower.obj a).map g) α β γ hf hg) :
    IsWeakEquivalence φ := by
  subst hα hβ hγ hφ
  have := kanComplex_vertexPower a B
  have := kanComplex_vertexPower a C
  have := kanComplex_vertexPower a B'
  have := kanComplex_vertexPower a C'
  have he' : (vertexPower.obj a).map g ≫ (vertexPower.obj a).map uC =
      (vertexPower.obj a).map uB ≫ (vertexPower.obj a).map g' := by
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have hh' : (vertexPower.obj a).map h ≫ (vertexPower.obj a).map g' =
      𝟙 _ ≫ (vertexPower.obj a).map g' := by
    rw [← Functor.map_comp, hh, Category.id_comp, Category.id_comp]
  have hl : hoPullback.map (f := v) (g := (vertexPower.obj a).map g)
        (f' := (vertexPower.obj a).map uC) (g' := (vertexPower.obj a).map g')
        v ((vertexPower.obj a).map uB) ((vertexPower.obj a).map uC) rfl he' ≫
        vertexPower.ofHoPullback a uC g' = 𝟙 _ ≫ w := by
    rw [Category.id_comp]
    refine vertexPower.hom_ext fun i => ?_
    obtain ⟨hf', hg', e⟩ := hw i
    rw [Category.assoc, vertexPower.ofHoPullback, vertexPower.lift_π, hoPullback.map_comp, e]
    exact hoPullback.map_congr _ _ rfl (vertexPower.map_π _ _) (vertexPower.map_π _ _)
  have hr : hoPullback.map (f := (vertexPower.obj a).map uB) (g := (vertexPower.obj a).map h)
        (f' := (vertexPower.obj a).map uC) (g' := (vertexPower.obj a).map g')
        ((vertexPower.obj a).map g) (𝟙 _) ((vertexPower.obj a).map g') he'.symm hh' ≫
        vertexPower.ofHoPullback a uC g' =
      vertexPower.ofHoPullback a uB h ≫ (vertexPower.obj a).map d := by
    refine vertexPower.hom_ext fun i => ?_
    rw [Category.assoc, Category.assoc, vertexPower.map_π,
      ← Category.assoc (vertexPower.ofHoPullback a uB h), vertexPower.ofHoPullback,
      vertexPower.lift_π, vertexPower.ofHoPullback, vertexPower.lift_π, hd, hoPullback.map_comp,
      hoPullback.map_comp]
    exact hoPullback.map_congr _ _ (vertexPower.map_π _ _)
      (by rw [Category.id_comp, Category.comp_id]) (vertexPower.map_π _ _)
  have key := isWeakEquivalence_hoPullback_map_fst_fst v ((vertexPower.obj a).map g)
    ((vertexPower.obj a).map uB) ((vertexPower.obj a).map uC) ((vertexPower.obj a).map g')
    ((vertexPower.obj a).map h) he' hh'
  have hθ : IsIso (hoPullback.map (f' := w) (g' := (vertexPower.obj a).map d)
      (𝟙 _) (vertexPower.ofHoPullback a uB h) (vertexPower.ofHoPullback a uC g') hl hr) :=
    hoPullback.isIso_map _ _ _ _ _
  refine IsWeakEquivalence.of_comp_left (@isWeakEquivalence_of_isIso _ _ _ hθ) ?_
  rw [hoPullback.map_comp]
  refine (congrArg IsWeakEquivalence (hoPullback.map_congr _ _ ?_ ?_ ?_)).mpr key
  · exact Category.id_comp _
  all_goals
    refine vertexPower.hom_ext fun i => ?_
    rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.ofHoPullback,
      vertexPower.lift_π, hoPullback.map_fst]

end Cospan

/-! ### The step applied to its projection -/

section Step

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- A point is its only vertex: the vertex map of the level `0` is its diagonal. -/
theorem vertexMaps_app_app_zero_π (k : (Fin n → SimplexCategory)ᵒᵖ) (v : Fin 1) :
    (((vertexMaps n).app S).app (op ⦋0⦌)).app k ≫
      vertexPower.π (op ⦋0⦌) ((S.obj (op ⦋0⦌)).obj k) v = 𝟙 _ := by
  show (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app k = _
  rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)]
  exact congrArg (fun t => NatTrans.app t k) (S.map_id (op ⦋0⦌))

/-- The vertices of a point of the step, coordinate by coordinate. -/
theorem vertexMaps_restrictObjects_π (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (i : Fin (a.unop.len + 1))
    (uB : (S.obj (op ⦋0⦌)).obj (op (zeroIndex n)) ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))))
    (hπB : ∀ j, uB ≫ vertexPower.π (op ⦋0⦌) _ j = 𝟙 _)
    (he : (S.obj (op ⦋0⦌)).map (toZero k.unop).op ≫
        (((vertexMaps n).app S).app (op ⦋0⦌)).app k =
      uB ≫ (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)) :
    ∃ hf hg, (((vertexMaps n).app ((restrictObjects n).obj S)).app a).app k ≫
        vertexPower.π a _ i =
      hoPullback.map (f := (((vertexMaps n).app S).app a).app k)
        (g := (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        (f' := (((vertexMaps n).app S).app (op ⦋0⦌)).app k)
        (g' := (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        ((((vertexMaps n).app S).app a).app k ≫ vertexPower.π a _ i)
        (vertexPower.π a _ i ≫ uB)
        (vertexPower.π a _ i ≫ (((vertexMaps n).app S).app (op ⦋0⦌)).app k) hf hg := by
  have hπC := vertexMaps_app_app_zero_π S k
  refine ⟨?_, ?_, Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (Prod.mkHom (𝟙 S) (SimplexCategory.const ⦋0⦌ a.unop i).op) (𝟙 k))).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (Prod.mkHom (𝟙 S) (SimplexCategory.const ⦋0⦌ a.unop i).op) (𝟙 k))).symm)
      rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)⟩
  · exact (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (((vertexMaps n).app S).app (op ⦋0⦌)).app k) (vertexPower.map_π _ i)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (vertexPower.π a _ i ≫ ·) he).trans (Category.assoc _ _ _).symm)))
  · simp
    rfl
  · simp
    refine vertexPower.hom_ext fun j => ?_
    exact ((Category.comp_id _).symm.trans
      (congrArg (vertexPower.π a _ i ≫ ·) (hπB j).symm)).trans (Category.assoc _ _ _).symm
  · simp
    refine vertexPower.hom_ext fun j => ?_
    exact ((Category.comp_id _).symm.trans
      (congrArg (vertexPower.π a _ i ≫ ·) (hπC j).symm)).trans (Category.assoc _ _ _).symm

/-- The degeneracy of the level `0` of the step, as a map of homotopy fibre products. -/
theorem restrictObjects_obj_zero_map_toZero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ hf hg, (((restrictObjects n).obj S).obj (op ⦋0⦌)).map (toZero k.unop).op =
      hoPullback.map (f := (((vertexMaps n).app S).app (op ⦋0⦌)).app (op (zeroIndex n)))
        (g := (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op))
        (f' := (((vertexMaps n).app S).app (op ⦋0⦌)).app k)
        (g' := (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        ((S.obj (op ⦋0⦌)).map (toZero k.unop).op) (𝟙 _)
        ((vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)) hf hg := by
  refine ⟨((((vertexMaps n).app S).app (op ⦋0⦌)).naturality _).symm, ?_,
    Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (𝟙 (S, op ⦋0⦌)) (toZero k.unop).op)).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (𝟙 (S, op ⦋0⦌)) (toZero k.unop).op)).symm)
      rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)⟩
  · refine congrArg (· ≫ (vertexPower.obj (op ⦋0⦌)).map
      ((S.obj (op ⦋0⦌)).map (toZero k.unop).op)) ?_
    show (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op) = 𝟙 _
    rw [hom_zeroIndex_ext (toZero (zeroIndex n)) (𝟙 _), op_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  all_goals
    simp
    try rfl

/-- The step applied to a map of simplicial objects, as a map of homotopy fibre products. -/
theorem restrictObjects_map_app_app {S' : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (σ : S' ⟶ S) (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ hf hg, (((restrictObjects n).map σ).app a).app k =
      hoPullback.map (f := (((vertexMaps n).app S').app a).app k)
        (g := (vertexPower.obj a).map ((S'.obj (op ⦋0⦌)).map (toZero k.unop).op))
        (f' := (((vertexMaps n).app S).app a).app k)
        (g' := (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        ((σ.app a).app k)
        ((vertexPower.obj a).map ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))
        ((vertexPower.obj a).map ((σ.app (op ⦋0⦌)).app k)) hf hg := by
  refine ⟨(congrArg (fun t => (t.app a).app k) ((vertexMaps n).naturality σ)).symm, ?_,
    Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (Prod.mkHom σ (𝟙 a)) (𝟙 k))).symm)
      rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)⟩
  · exact ((vertexPower.obj a).map_comp _ _).symm.trans ((congrArg (vertexPower.obj a).map
      ((σ.app (op ⦋0⦌)).naturality (toZero k.unop).op)).trans ((vertexPower.obj a).map_comp _ _))
  all_goals
    simp
    try rfl

/-- The step in the first direction, applied to its projection, is a levelwise weak homotopy
equivalence on the simplicial objects whose levels are Kan complexes. -/
theorem isWeakEquivalence_restrictObjects_map_restrictObjectsι
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((restrictObjects n).map ((restrictObjectsι n).app S)).app a).app k) := by
  have := hS
  have := kanComplex_vertexPower (op ⦋0⦌) ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))
  have := kanComplex_vertexPower (op ⦋0⦌) ((S.obj (op ⦋0⦌)).obj k)
  let g : (S.obj (op ⦋0⦌)).obj (op (zeroIndex n)) ⟶ (S.obj (op ⦋0⦌)).obj k :=
    (S.obj (op ⦋0⦌)).map (toZero k.unop).op
  let g₀ := (vertexPower.obj (op ⦋0⦌)).map g
  let h := (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op)
  let uB : (S.obj (op ⦋0⦌)).obj (op (zeroIndex n)) ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))) :=
    (((vertexMaps n).app S).app (op ⦋0⦌)).app (op (zeroIndex n))
  let uC : (S.obj (op ⦋0⦌)).obj k ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj k) :=
    (((vertexMaps n).app S).app (op ⦋0⦌)).app k
  let v : (S.obj a).obj k ⟶ (vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k) :=
    (((vertexMaps n).app S).app a).app k
  have hh₁ : h = 𝟙 _ := by
    show (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex n)).op) = 𝟙 _
    rw [hom_zeroIndex_ext (toZero (zeroIndex n)) (𝟙 _), op_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have : IsIso uB := isIso_vertexMaps_app_app_zero S (op (zeroIndex n))
  have : IsIso uC := isIso_vertexMaps_app_app_zero S k
  have : IsIso h := by rw [hh₁]; infer_instance
  have hπB : ∀ j, uB ≫ vertexPower.π (op ⦋0⦌) _ j = 𝟙 _ :=
    vertexMaps_app_app_zero_π S (op (zeroIndex n))
  have hπC : ∀ j, uC ≫ vertexPower.π (op ⦋0⦌) _ j = 𝟙 _ := vertexMaps_app_app_zero_π S k
  have he : g ≫ uC = uB ≫ g₀ := vertexPower.hom_ext fun j => by
    rw [Category.assoc, Category.assoc, hπC, vertexPower.map_π, ← Category.assoc, hπB,
      Category.comp_id, Category.id_comp]
  have hh : h ≫ g₀ = 𝟙 _ ≫ g₀ := by rw [hh₁]
  have hι := restrictObjectsι_app_app_app S
  let w : hoPullback v ((vertexPower.obj a).map g) ⟶
      (vertexPower.obj a).obj (hoPullback uC g₀) :=
    (((vertexMaps n).app ((restrictObjects n).obj S)).app a).app k
  have hw : ∀ i, ∃ hf hg, w ≫ vertexPower.π a _ i =
      hoPullback.map (v ≫ vertexPower.π a _ i) (vertexPower.π a _ i ≫ uB)
        (vertexPower.π a _ i ≫ uC) hf hg :=
    fun i => vertexMaps_restrictObjects_π S a k i uB hπB he
  -- the degenerate vertices of the step
  let d : hoPullback uB h ⟶ hoPullback uC g₀ :=
    (((restrictObjects n).obj S).obj (op ⦋0⦌)).map (toZero k.unop).op
  have hd : d = hoPullback.map g (𝟙 _) g₀ he.symm hh := by
    obtain ⟨_, _, e⟩ := restrictObjects_obj_zero_map_toZero S k
    exact e
  obtain ⟨_, _, e⟩ := restrictObjects_map_app_app S ((restrictObjectsι n).app S) a k
  rw [e]
  exact isWeakEquivalence_hoPullback_map_fst_vertexPower a v g uB uC g₀ h he hh w hw d hd
    (hι a k) (congrArg (vertexPower.obj a).map (hι (op ⦋0⦌) (op (zeroIndex n))))
    (congrArg (vertexPower.obj a).map (hι (op ⦋0⦌) k)) _ rfl

end Step

/-! ### The iterated construction -/

/-- The levels of the underlying n-fold Segal space of `X` are Kan complexes when those of `X`
are. -/
theorem kanComplex_underlyingSegal_obj :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      ∀ k, SSet.KanComplex (((underlyingSegal n).obj X).obj k) := by
  intro n
  induction n with
  | zero => exact fun _ h k => h k
  | succ m ih =>
    cases m with
    | zero => exact fun _ h k => h k
    | succ n =>
      intro X h k
      rw [underlyingSegal_obj_succ_succ n X]
      exact ih (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op (k.unop 0)))
        (fun k' => kanComplex_restrictObjects_obj_obj _
          (fun a κ => h (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))) _ k')
        (op fun j => k.unop j.succ)

/-- Joining the levels of a simplicial object and splitting off the first index again. -/
def joinSplitIso {n : ℕ} (V : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    (splitFirst n).obj ((joinFirst n).obj V) ≅ V :=
  NatIso.ofComponents (fun a => (joinFirstCurryObjIso V a.unop).symm) fun {a b} φ => by
    refine NatTrans.ext (funext fun κ => ?_)
    show ((V.map φ).app κ ≫ (V.obj b).map (𝟙 κ)) ≫ 𝟙 _ = 𝟙 _ ≫ (V.map φ).app κ
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.comp_id]

/-- A map `σ` to the levels of `X`, joined and split again, is `σ` up to an isomorphism. -/
theorem splitFirst_map_joinFirst_map_comp {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    {W : SimplicialObject (NUpleSimplicialSpace.{u} n)} (σ : W ⟶ (splitFirst n).obj X) :
    (splitFirst n).map ((joinFirst n).map σ ≫ (splitJoin n).app X) = (joinSplitIso W).hom ≫ σ := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun κ => ?_))
  have hr : relabelFirst n ((consFunctor n).obj (a.unop, κ.unop)) =
      𝟙 ((consFunctor n).obj (a.unop, κ.unop)) :=
    funext fun j => by induction j using Fin.cases <;> rfl
  show (σ.app a).app κ ≫ X.map (relabelFirst n ((consFunctor n).obj (a.unop, κ.unop))).op =
    𝟙 _ ≫ (σ.app a).app κ
  exact (congrArg (_ ≫ ·) ((congrArg (fun r => X.map r.op) hr).trans (X.map_id _))).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The natural map of the step, split in the first direction: up to an isomorphism, `ε` on the
levels of the step followed by the projection from the step. -/
theorem exists_iso_splitFirst_map_stepCounit {n : ℕ}
    {F : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} (ε : F ⟶ 𝟭 _)
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    ∃ e : (splitFirst n).obj ((splitFirst n ⋙ restrictObjects n ⋙
          (Functor.whiskeringRight _ _ _).obj F ⋙ joinFirst n).obj X) ≅
        (restrictObjects n).obj ((splitFirst n).obj X) ⋙ F,
      (splitFirst n).map ((stepCounit ε).app X) =
        e.hom ≫ Functor.whiskerLeft _ ε ≫ (restrictObjectsι n).app ((splitFirst n).obj X) := by
  refine ⟨joinSplitIso _, ?_⟩
  rw [stepCounit_app]
  exact splitFirst_map_joinFirst_map_comp _

/-- The natural map from the underlying n-fold Segal space, split in the first direction: up to an
isomorphism, the natural maps of the levels of the step followed by the projection from the
step. -/
theorem exists_iso_splitFirst_map_underlyingSegalCounit (n : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + 1 + 1)) :
    ∃ e : (splitFirst (n + 1)).obj ((underlyingSegal (n + 1 + 1)).obj X) ≅
        (restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1),
      (splitFirst (n + 1)).map ((underlyingSegalCounit (n + 1 + 1)).app X) =
        e.hom ≫ Functor.whiskerLeft _ (underlyingSegalCounit (n + 1)) ≫
          (restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X) :=
  underlyingSegalCounit_induction n
    (P := fun G η => ∃ e : (splitFirst (n + 1)).obj (G.obj X) ≅
        (restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1),
      (splitFirst (n + 1)).map (η.app X) =
        e.hom ≫ Functor.whiskerLeft _ (underlyingSegalCounit (n + 1)) ≫
          (restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X))
    (exists_iso_splitFirst_map_stepCounit _ X)

/-- When the levels `0` of the source and the target of `τ` are essentially constant, the
underlying n-fold Segal space takes the step applied to `τ` to a weak homotopy equivalence at the
levels where it takes `τ` to one. -/
theorem isWeakEquivalence_underlyingSegal_map_restrictObjects_map {n : ℕ}
    {W T : SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : W ⟶ T)
    (hW : ∀ a k, SSet.KanComplex ((W.obj a).obj k))
    (hT : ∀ a k, SSet.KanComplex ((T.obj a).obj k))
    (hW₀ : IsEssentiallyConstant (W.obj (op ⦋0⦌)))
    (hT₀ : IsEssentiallyConstant (T.obj (op ⦋0⦌))) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence (((underlyingSegal n).map (τ.app a)).app k)) :
    IsWeakEquivalence (((underlyingSegal n).map (((restrictObjects n).map τ).app a)).app k) := by
  have hιT := isWeakEquivalence_underlyingSegal_map_app n _ _
    (((restrictObjectsι n).app T).app a) (kanComplex_restrictObjects_obj_obj _ hT a) (hT a)
    (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant T hT hT₀ a) k
  have hιW := isWeakEquivalence_underlyingSegal_map_app n _ _
    (((restrictObjectsι n).app W).app a) (kanComplex_restrictObjects_obj_obj _ hW a) (hW a)
    (isWeakEquivalence_restrictObjectsι_app_app_app_of_isEssentiallyConstant W hW hW₀ a) k
  refine IsWeakEquivalence.of_comp_right hιT ?_
  have e : ((restrictObjects n).map τ).app a ≫ ((restrictObjectsι n).app T).app a =
      ((restrictObjectsι n).app W).app a ≫ τ.app a :=
    congrArg (fun t => t.app a) ((restrictObjectsι n).naturality τ)
  rw [← NatTrans.comp_app, ← Functor.map_comp, e, Functor.map_comp, NatTrans.comp_app]
  exact hιW.comp h

/-- The underlying n-fold Segal space of a map `f` at a level, when `f` split in the first
direction is an isomorphism followed by `σ`. -/
theorem isWeakEquivalence_underlyingSegal_succ_succ_map_app {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + 1 + 1)} (f : Y ⟶ X)
    {W : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))}
    (σ : W ⟶ (splitFirst (n + 1)).obj X) (e : (splitFirst (n + 1)).obj Y ≅ W)
    (he : (splitFirst (n + 1)).map f = e.hom ≫ σ) (k : (Fin (n + 1 + 1) → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence (((underlyingSegal (n + 1)).map (((restrictObjects (n + 1)).map
      σ).app (op (k.unop 0)))).app (op fun j => k.unop j.succ))) :
    IsWeakEquivalence (((underlyingSegal (n + 1 + 1)).map f).app k) := by
  rw [underlyingSegal_succ_succ]
  refine isWeakEquivalence_joinFirst_map_app k (Functor.whiskerRight ((restrictObjects (n + 1)).map
    ((splitFirst (n + 1)).map f)) (underlyingSegal (n + 1))) ?_
  rw [he, Functor.map_comp, Functor.whiskerRight_app, NatTrans.comp_app, Functor.map_comp,
    NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp h

/-- For a map `τ` to the step of `S` out of a simplicial object with essentially constant level
`0`, the underlying n-fold Segal space takes the step applied to `τ` followed by the projection
to `S` to a weak homotopy equivalence where it takes `τ` to one. -/
theorem isWeakEquivalence_underlyingSegal_map_restrictObjects_map_comp_restrictObjectsι {n : ℕ}
    {S W : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k)) (τ : W ⟶ (restrictObjects n).obj S)
    (hW : ∀ a k, SSet.KanComplex ((W.obj a).obj k))
    (hW₀ : IsEssentiallyConstant (W.obj (op ⦋0⦌))) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence (((underlyingSegal n).map (τ.app a)).app k)) :
    IsWeakEquivalence (((underlyingSegal n).map (((restrictObjects n).map
      (τ ≫ (restrictObjectsι n).app S)).app a)).app k) := by
  have hT := kanComplex_restrictObjects_obj_obj _ hS
  rw [Functor.map_comp, NatTrans.comp_app, Functor.map_comp, NatTrans.comp_app]
  exact (isWeakEquivalence_underlyingSegal_map_restrictObjects_map τ hW hT hW₀
    (isEssentiallyConstant_restrictObjects_obj_zero S) a k h).comp
    (isWeakEquivalence_underlyingSegal_map_app n _ _ _
      (kanComplex_restrictObjects_obj_obj _ hT a) (hT a)
      (isWeakEquivalence_restrictObjects_map_restrictObjectsι S hS a) k)

/-- The underlying n-fold Segal space takes its natural map to the identity to a levelwise weak
homotopy equivalence, on the n-uple simplicial spaces whose levels are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegal_map_counit_app :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, SSet.KanComplex (X.obj k)) →
      ∀ k, IsWeakEquivalence
        (((underlyingSegal n).map ((underlyingSegalCounit n).app X)).app k) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => isWeakEquivalence_id _
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ _ => isWeakEquivalence_id _
    | succ n =>
      intro X hX k
      have hS : ∀ a κ, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj κ) :=
        fun a κ => hX (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))
      obtain ⟨e, he⟩ := exists_iso_splitFirst_map_underlyingSegalCounit n X
      have hT := kanComplex_restrictObjects_obj_obj _ hS
      exact isWeakEquivalence_underlyingSegal_succ_succ_map_app _ _ e he k
        (isWeakEquivalence_underlyingSegal_map_restrictObjects_map_comp_restrictObjectsι hS _
          (fun b => kanComplex_underlyingSegal_obj (n + 1) _ (hT b))
          (isEssentiallyConstant_underlyingSegal (n + 1) _ (hT _)
            (isEssentiallyConstant_restrictObjects_obj_zero _)) _ _
          (ih _ (hT _) _))

end HigherCat
