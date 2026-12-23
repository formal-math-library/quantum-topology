import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.CoherentCoconeCylinder
import Canon.InfinityCat.AltSlice

/-!
# Simplices of maps out of the apex of a strict cocone, as cocones

An `m`-simplex of maps out of the apex of a strict cocone on a shape `K` gives a strict cocone on
`K ⊗ Δ[m]` with the new apex, and so an `m`-simplex of the alternative slice over it. The same
cylinder is obtained by gluing the strict cocone to the family of edges of the simplex of maps.

## Main definitions and results

* `CoherentNerve.StrictCocone.prismCylinder`: the cylinder of a strict cocone on a prism.
* `CoherentNerve.StrictCocone.sliceSimplex`: the simplex of the slice it gives.
* `CoherentNerve.StrictCocone.postcompSlice`: maps out of the apex, as cocones.
* `CoherentNerve.StrictCocone.glue_eq_glue_postcomp`: the comparison with a glued family of edges.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

namespace CoherentNerve.StrictCocone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K K' : SSet.{v}}
  {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a b : C}

/-- Strict cocones with the same values are equal. -/
theorem ext_app {U U' : StrictCocone p a}
    (h : ∀ (e : SimplexCategoryᵒᵖ) (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d),
      U.app σ j s = U'.app σ j s) : U = U' := by
  refine StrictCocone.ext ?_
  funext e σ j d s
  exact h e σ j d s

/-- The cylinder of a strict cocone commutes with restriction of the shape. -/
theorem cylinder_comap (U : StrictCocone p a) (g : K' ⟶ K) :
    SSet.uliftFunctor.{u, v}.map g ▷ Δ[1] ≫ U.cylinder = (U.comap g).cylinder :=
  rfl

/-- The product with a simplex, read in the universe of the shape. -/
noncomputable def lowerPrism (K : SSet.{v}) (m : SimplexCategory) :
    SSet.uliftFunctor.{u, v}.obj K ⊗ stdSimplex.{max u v}.obj m ⟶
      SSet.uliftFunctor.{u, v}.obj (K ⊗ stdSimplex.{v}.obj m) where
  app _ := ↾fun z => ⟨(z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
  naturality _ _ _ := rfl

theorem lowerPrism_natural {m m' : SimplexCategory} (θ : m ⟶ m') :
    SSet.uliftFunctor.{u, v}.obj K ◁ stdSimplex.{max u v}.map θ ≫ lowerPrism K m' =
      lowerPrism K m ≫ SSet.uliftFunctor.{u, v}.map (K ◁ stdSimplex.{v}.map θ) :=
  rfl

theorem lowerPrism_fst (K : SSet.{v}) (m : SimplexCategory) :
    lowerPrism.{v, u} K m ≫ SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) =
      fst _ _ :=
  rfl

variable {m m' : SimplexCategory}

/-- The cylinder of a strict cocone under the pullback of a diagram to a prism. -/
noncomputable def prismCylinder
    (U : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b) :
    (SSet.uliftFunctor.{u, v}.obj K ⊗ stdSimplex.{max u v}.obj m) ⊗ Δ[1] ⟶ SimplicialNerve C :=
  lowerPrism K m ▷ Δ[1] ≫ U.cylinder

theorem ι₀_prismCylinder
    (U : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b) :
    ι₀ ≫ prismCylinder U = fst _ _ ≫ p := by
  rw [prismCylinder, ι₀_comp_assoc, ι₀_cylinder, ← Category.assoc, lowerPrism_fst]

theorem ι₁_prismCylinder
    (U : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b) :
    ι₁ ≫ prismCylinder U = snd _ _ ≫ SSet.const (vertexOf b) := by
  rw [prismCylinder, ι₁_comp_assoc, ι₁_cylinder, comp_const, comp_const]

/-- The simplex of the slice given by a strict cocone on a prism. -/
noncomputable def sliceSimplex
    (U : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b) :
    (altSlice p).obj (op m) :=
  ⟨(prismCylinder U, SSet.const (vertexOf b)), ι₀_prismCylinder U, ι₁_prismCylinder U⟩

/-- The simplices of the slice of strict cocones on prisms are natural in the simplex. -/
theorem map_sliceSimplex (θ : m ⟶ m')
    (U : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m')) ≫ p) b)
    (U' : StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b)
    (h : U.comap (K ◁ stdSimplex.map θ) = U') :
    (altSlice p).map θ.op (sliceSimplex U) = sliceSimplex U' := by
  subst h
  refine Subtype.ext (Prod.ext ?_ (comp_const _ _))
  change (SSet.uliftFunctor.{u, v}.obj K ◁ stdSimplex.map θ) ▷ Δ[1] ≫
    lowerPrism K m' ▷ Δ[1] ≫ U.cylinder = lowerPrism K m ▷ Δ[1] ≫ _
  rw [← comp_whiskerRight_assoc, lowerPrism_natural, comp_whiskerRight_assoc]
  exact congrArg (_ ≫ ·) (cylinder_comap U _)

variable (U : StrictCocone p a)

/-- The strict cocone on a prism of a simplex of maps out of the apex. -/
noncomputable def postcompPrism (f : (sHom a b).obj (op m)) :
    StrictCocone (SSet.uliftFunctor.{u, v}.map (fst K (stdSimplex.{v}.obj m)) ≫ p) b :=
  (U.comap (fst K (stdSimplex.obj m))).postcomp (snd K (stdSimplex.obj m)) f

theorem comap_postcompPrism (θ : m ⟶ m') (f : (sHom a b).obj (op m')) :
    (U.postcompPrism f).comap (K ◁ stdSimplex.map θ) =
      U.postcompPrism ((sHom a b).map θ.op f) := by
  refine ext_app fun e σ j d s => ?_
  refine congrArg (sComp (U.app σ.1 j s)) ?_
  exact Functor.map_comp_apply (sHom a b) θ.op
    (lastMap ((snd K (stdSimplex.obj m)).app e σ) s).op f

variable (b) in
/-- The maps out of the apex, as cocones. -/
noncomputable def postcompSlice : liftedHom a b ⟶ altSlice p where
  app n := ↾fun f => sliceSimplex (U.postcompPrism (m := n.unop) f.down)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun f =>
    (map_sliceSimplex φ.unop _ _ (U.comap_postcompPrism φ.unop f.down)).symm

/-- The cocones of maps out of the apex to `b` have vertex `b`. -/
theorem postcompSlice_forget :
    U.postcompSlice b ≫ altSlice.forget p = SSet.const (vertexOf b) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem glueApp_sigma_zero_one {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1) (hle : ε ≤ ε')
    {x x' y y' : C} (hy : ε = 0 → y = a) {d : SimplexCategoryᵒᵖ} (P : (sHom x x').obj d)
    (Q : (sHom y y').obj d) (u : ε = 0 → (sHom x a).obj d) :
    (⟨_, _, glueApp ε ε' hle hy P Q u⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨x, y', sComp (u hε) (fromEq (hy hε) Q)⟩ := by
  subst hε hε'
  rfl

/-- A composite with a map that is known with its ends. -/
theorem sigma_sComp_fromEq {x y y' : C} (hy : y = a) {d : SimplexCategoryᵒᵖ}
    (u : (sHom x a).obj d) {Q : (sHom y y').obj d} {Q' : (sHom a b).obj d}
    (h : (⟨y, y', Q⟩ : Σ A B : C, (sHom A B).obj d) = ⟨a, b, Q'⟩) :
    (⟨x, y', sComp u (fromEq hy Q)⟩ : Σ A B : C, (sHom A B).obj d) = ⟨x, b, sComp u Q'⟩ := by
  subst hy
  obtain rfl : y' = b := congrArg (fun z => z.2.1) h
  obtain rfl : Q = Q' := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  rfl

/-- A strict cocone glued to a diagram that is constant at `b` over `1` and on each crossing
takes the values of a simplex of maps at the last elements before the crossing is the composite
with this simplex glued to the constant diagram. -/
theorem glue_eq_glue_postcomp {h : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C}
    {τ : K ⟶ Δ[1]} (H : IsBasedAt h τ a) (β : K ⟶ stdSimplex.obj m)
    (f : (sHom a b).obj (op m))
    (hone : ∀ (e : SimplexCategoryᵒᵖ) (σ : K.obj e) (i j : ULift.{v} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d), thr.{v, v} τ σ i = 1 →
      (⟨(h.app e ⟨σ⟩).obj ⟨i⟩, (h.app e ⟨σ⟩).obj ⟨j⟩, ((h.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ :
        Σ A B : C, (sHom A B).obj d) = ⟨b, b, sId b d⟩)
    (hleg : ∀ (e : SimplexCategoryᵒᵖ) (σ : K.obj e) (i j : ULift.{v} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d) (hi : thr.{v, v} τ σ i = 0),
      thr.{v, v} τ σ j = 1 →
      (⟨(h.app e ⟨σ⟩).obj ⟨i⟩, (h.app e ⟨σ⟩).obj ⟨j⟩, ((h.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d s⟩ :
        Σ A B : C, (sHom A B).obj d) =
        ⟨a, b, (sHom a b).map (lastMap (β.app e σ) (Chains.cut (thr τ σ) hi s)).op f⟩) :
    U.glue H = (U.postcomp β f).glue (isBasedAt_vertexOf b τ) := by
  ext e ⟨σ⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d s => ?_
  have hij := (thr.{v, v} τ σ).monotone
    (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
  rcases Fin.exists_fin_two.1 ⟨thr.{v, v} τ σ i, rfl⟩ with hi | hi
  · rcases Fin.exists_fin_two.1 ⟨thr.{v, v} τ σ j, rfl⟩ with hj | hj
    · exact (glueApp_sigma_zero hi hj _ _ _ _ _).trans
        (glueApp_sigma_zero hi hj _ _ _ _ _).symm
    · refine (glueApp_sigma_zero_one hi hj _ _ _ _ _).trans
        (Eq.trans ?_ (glueApp_sigma_zero_one hi hj _ _ _ _ _).symm)
      refine (sigma_sComp_fromEq _ _ (hleg e σ i j d s hi hj)).trans
        (Eq.trans ?_ (sigma_sComp_fromEq (a := b) rfl _ (vertexOf_sigma b _ _ (Chains.push
          (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s))).symm)
      exact congrArg (fun w => (⟨_, b, w⟩ : Σ A B : C, (sHom A B).obj d)) (sComp_id _).symm
  · have hj : thr.{v, v} τ σ j = 1 := le_antisymm (Fin.le_last _) (hi ▸ hij)
    exact (glueApp_sigma_one hi hj _ _ _ _ _).trans ((hone e σ i j d s hi).trans
      ((vertexOf_sigma b _ _ (Chains.push
        (SimplexCategory.const e.unop ⦋0⦌ 0).toOrderHom.uliftMap s)).symm.trans
          (glueApp_sigma_one hi hj _ _ _ _ _).symm))

end CoherentNerve.StrictCocone
