import Canon.Lemmas.InfinityCat.CoherentPostcompCocone

/-!
# Gluing a strict cocone to the objects under its apex

A simplex of the alternative slice under the vertex of the apex of a strict cocone is a cylinder
that starts at the apex. Glued to the strict cocone it is a simplex of the slice under the
diagram. This is a map of slices over the coherent nerve.

## Main definitions

* `CoherentNerve.StrictCocone.precompSlice`: the map, with
  `CoherentNerve.StrictCocone.precompSlice_forget`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

namespace CoherentNerve.StrictCocone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{v}}
  {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a : C}

/-- The prism on a shape, over the prism on the point in the larger universe. -/
noncomputable def pointPrism (K : SSet.{v}) (m : SimplexCategory) :
    SSet.uliftFunctor.{u, v}.obj ((K ⊗ stdSimplex.{v}.obj m) ⊗ Δ[1]) ⟶
      ((Δ[0] : SSet.{max u v}) ⊗ stdSimplex.{max u v}.obj m) ⊗ Δ[1] where
  app d := ↾fun z => (((stdSimplex.isTerminalObj₀.from (SSet.uliftFunctor.{u, v}.obj K)).app d
      ⟨z.down.1.1⟩, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.1.2)),
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.2))
  naturality d d' φ := by
    ext z
    refine Prod.ext (Prod.ext (stdSimplex.ext _ _ fun i => ?_) rfl) rfl
    exact Subsingleton.elim (α := Fin 1) _ _

variable {m m' : SimplexCategory}
  {G : ((Δ[0] : SSet.{max u v}) ⊗ stdSimplex.{max u v}.obj m) ⊗ Δ[1] ⟶ SimplicialNerve C}
  {w : stdSimplex.{max u v}.obj m ⟶ SimplicialNerve C}

/-- A cylinder that starts at the apex is based at it. -/
theorem isBasedAt_pointPrism (hG : ι₀ ≫ G = fst _ _ ≫ SSet.const (vertexOf a)) :
    IsBasedAt (pointPrism K m ≫ G) (snd (K ⊗ stdSimplex.{v}.obj m) Δ[1]) a := fun d x hx => by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG d)
    ((pointPrism.{v, u} K m).app d ⟨x⟩).1)
  exact congrArg (G.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun i => hx ⟨i⟩))

/-- The cylinder under the diagram of a cylinder that starts at the apex. -/
noncomputable def precompCylinder (U : StrictCocone p a)
    (hG : ι₀ ≫ G = fst _ _ ≫ SSet.const (vertexOf a)) :
    (SSet.uliftFunctor.{u, v}.obj K ⊗ stdSimplex.{max u v}.obj m) ⊗ Δ[1] ⟶ SimplicialNerve C :=
  lowerPrism K m ▷ Δ[1] ≫ lowerCylinder (K ⊗ stdSimplex.obj m) ≫
    ((U.comap (fst K (stdSimplex.obj m))).comap (fst _ Δ[1])).glue (isBasedAt_pointPrism hG)

theorem ι₀_precompCylinder (U : StrictCocone p a)
    (hG : ι₀ ≫ G = fst _ _ ≫ SSet.const (vertexOf a)) :
    ι₀ ≫ U.precompCylinder hG = fst _ _ ≫ p := by
  ext d z
  exact glue_app_of_zero _ (isBasedAt_pointPrism hG) _ fun _ => rfl

theorem ι₁_precompCylinder (U : StrictCocone p a)
    (hG : ι₀ ≫ G = fst _ _ ≫ SSet.const (vertexOf a)) (hG₁ : ι₁ ≫ G = snd _ _ ≫ w) :
    ι₁ ≫ U.precompCylinder hG = snd _ _ ≫ w := by
  ext d z
  exact (glue_app_of_one _ (isBasedAt_pointPrism hG) _ fun _ => rfl).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ d)
      (((stdSimplex.isTerminalObj₀.from (SSet.uliftFunctor.{u, v}.obj K)).app d z.1, z.2) :
        ((Δ[0] : SSet.{max u v}) ⊗ stdSimplex.{max u v}.obj m).obj d))

/-- Glued diagrams are determined by the diagram over `1`. -/
theorem glue_congr_based {L : SSet.{v}} {q : SSet.uliftFunctor.{u, v}.obj L ⟶ SimplicialNerve C}
    (U : StrictCocone q a) {τ : L ⟶ Δ[1]}
    {h h' : SSet.uliftFunctor.{u, v}.obj L ⟶ SimplicialNerve C} (e : h = h')
    (H : IsBasedAt h τ a) (H' : IsBasedAt h' τ a) : U.glue H = U.glue H' := by
  subst e
  rfl

/-- The prism over the point is natural in the simplex. -/
theorem pointPrism_natural (θ : m ⟶ m') :
    pointPrism.{v, u} K m ≫ ((Δ[0] : SSet.{max u v}) ◁ stdSimplex.map θ) ▷ Δ[1] =
      SSet.uliftFunctor.{u, v}.map ((K ◁ stdSimplex.{v}.map θ) ▷ Δ[1]) ≫ pointPrism K m' :=
  rfl

theorem sigma_sId_sComp {x y y' : C} (hy : y = a) {d : SimplexCategoryᵒᵖ}
    {u : (sHom x a).obj d} (hu : (⟨x, u⟩ : Σ x : C, (sHom x a).obj d) = ⟨a, sId a d⟩)
    (Q : (sHom y y').obj d) :
    (⟨x, y', sComp u (fromEq hy Q)⟩ : Σ A B : C, (sHom A B).obj d) = ⟨y, y', Q⟩ := by
  subst hy
  obtain rfl : x = y := congrArg Sigma.fst hu
  obtain rfl : u = sId x d := eq_of_heq (Sigma.mk.inj_iff.1 hu).2
  exact congrArg (fun w => (⟨x, y', w⟩ : Σ A B : C, (sHom A B).obj d)) (sId_comp Q)

/-- Gluing to a strict cocone, as a map of slices. -/
noncomputable def precompSlice (U : StrictCocone p a) :
    altSlice (SSet.const (vertexOf a) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶
      altSlice p where
  app _ := ↾fun z => ⟨(U.precompCylinder z.2.1, z.1.2), U.ι₀_precompCylinder z.2.1,
    U.ι₁_precompCylinder z.2.1 z.2.2⟩
  naturality d d' φ := by
    ext z
    refine Subtype.ext (Prod.ext ?_ rfl)
    change lowerPrism K d'.unop ▷ Δ[1] ≫ lowerCylinder _ ≫ StrictCocone.glue _ _ =
      (SSet.uliftFunctor.{u, v}.obj K ◁ stdSimplex.map φ.unop) ▷ Δ[1] ≫
        lowerPrism K d.unop ▷ Δ[1] ≫ lowerCylinder _ ≫ StrictCocone.glue _ _
    rw [← comp_whiskerRight_assoc (SSet.uliftFunctor.{u, v}.obj K ◁ _), lowerPrism_natural,
      comp_whiskerRight_assoc]
    refine congrArg (lowerPrism K d'.unop ▷ Δ[1] ≫ ·) ?_
    refine Eq.trans ?_ (show lowerCylinder (K ⊗ stdSimplex.obj d'.unop) ≫
      SSet.uliftFunctor.{u, v}.map ((K ◁ stdSimplex.{v}.map φ.unop) ▷ Δ[1]) ≫
        StrictCocone.glue _ _ = _ from rfl)
    exact congrArg (lowerCylinder (K ⊗ stdSimplex.obj d'.unop) ≫ ·)
      (glue_congr_based _ (congrArg (· ≫ z.1.1) (pointPrism_natural φ.unop)) _
        ((isBasedAt_pointPrism z.2.1).comp ((K ◁ stdSimplex.{v}.map φ.unop) ▷ Δ[1])))

theorem precompSlice_forget (U : StrictCocone p a) :
    U.precompSlice ≫ altSlice.forget p = altSlice.forget _ :=
  rfl

/-- A strict cocone of identities under the constant diagram glues to the diagram over `1`. -/
theorem glue_eq_self {L : SSet.{v}} {h : SSet.uliftFunctor.{u, v}.obj L ⟶ SimplicialNerve C}
    {τ : L ⟶ Δ[1]} {r : SSet.uliftFunctor.{u, v}.obj L ⟶ SimplicialNerve C}
    (U : StrictCocone r a) (hr : r = SSet.const (vertexOf a))
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : L.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d),
      (⟨_, U.app σ j s⟩ : Σ x : C, (sHom x a).obj d) = ⟨a, sId a d⟩)
    (H : IsBasedAt h τ a) : U.glue H = h := by
  ext e ⟨σ⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
  have hij := (thr.{v, v} τ σ).monotone
    (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
  rcases Fin.exists_fin_two.1 ⟨thr.{v, v} τ σ i, rfl⟩ with hi | hi
  · rcases Fin.exists_fin_two.1 ⟨thr.{v, v} τ σ j, rfl⟩ with hj | hj
    · subst hr
      exact (glueApp_sigma_zero hi hj _ _ _ _ _).trans
        ((vertexOf_sigma a _ _ (Chains.push
          (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s)).trans
            (H.sigma σ i j s hj).symm)
    · refine (glueApp_sigma_zero_one hi hj _ _ _ _ _).trans ?_
      exact sigma_sId_sComp (H.obj_eq σ i hi) (hU e σ i d (Chains.cut (thr τ σ) hi s)) _
  · exact glueApp_sigma_one hi (le_antisymm (Fin.le_last _) (hi ▸ hij)) _ _ _ _ _

end CoherentNerve.StrictCocone
