/-
The functors over the base between the relative nerves of two diagrams, and their restriction along
a map of diagrams.
-/
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerve
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# Functors between relative nerves

For diagrams `F` and `G` of simplicial sets on a small category `C` the simplicial set
`Canon.RelativeNerve.functorSpace F G` consists of the families of maps between the relative nerves
over the nerve of `C` that keep a class of edges.  The official simplicial set of maps over a base
that keep given classes of edges is `SSet.edgePreservingFunctors`.

## Main definition

* `Published2.Links.HigherCategory.functorSpaceIso`: the two simplicial sets are isomorphic.

## Main result

* `Published2.Links.HigherCategory.precomp_functorSpaceIso_hom`: restriction along a map of diagrams
  is the official restriction along the map of relative nerves.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

universe u

noncomputable section

namespace Published2.Links.HigherCategory

open Canon.RelativeNerve (functorSpace mapNat precomp IsCocartesianEdge isCocartesianEdge_mapNat)

section Families

variable {A X S : SSet.{u}} {f : A ⟶ S} {q : X ⟶ S} {n : SimplexCategoryᵒᵖ}

/-- The family of maps `A ⊗ Δ[n] ⟶ X` which a simplex of the official simplicial set of maps over
`S` is. -/
def family (x : (relativeFunctorSpace f q).obj n) : A ⊗ stdSimplex.obj n.unop ⟶ X :=
  uncurry (yonedaEquiv.symm ((pullback.fst ((ihom A).map q) _).app n x))

/-- A simplex is determined by its family of maps. -/
theorem family_injective : Function.Injective (family (f := f) (q := q) (n := n)) := fun x y h => by
  apply (yonedaEquiv (X := relativeFunctorSpace f q) (n := n.unop)).symm.injective
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  exact uncurry_injective h

/-- Every family of maps over `S` is the family of a simplex. -/
theorem exists_family_eq (H : A ⊗ stdSimplex.obj n.unop ⟶ X) (hH : H ≫ q = fst A _ ≫ f) :
    ∃ x : (relativeFunctorSpace f q).obj n, family x = H := by
  have hc : curry H ≫ (ihom A).map q = stdSimplex.isTerminalObj₀.from _ ≫
      const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    rw [← curry_natural_right, hH, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_fst_assoc]
  refine ⟨yonedaEquiv (n := n.unop)
    (pullback.lift (curry H) (stdSimplex.isTerminalObj₀.from _) hc), ?_⟩
  have h := SSet.yonedaEquiv_comp (n := n.unop)
    (pullback.lift (curry H) (stdSimplex.isTerminalObj₀.from _) hc)
    (pullback.fst ((ihom A).map q) _)
  rw [pullback.lift_fst] at h
  exact (congrArg (fun t => uncurry (yonedaEquiv.symm t)) h.symm).trans (by
    rw [Equiv.symm_apply_apply, uncurry_curry])

/-- The maps of a family are maps over `S`. -/
theorem family_comp (x : (relativeFunctorSpace f q).obj n) : family x ≫ q = fst A _ ≫ f := by
  have hc := congrArg (fun φ => (yonedaEquiv (n := n.unop)).symm x ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [family, ← uncurry_natural_right]
  refine (congrArg uncurry ((SSet.yonedaEquiv_symm_comp _ _).trans hc)).trans ?_
  rw [← comp_const (stdSimplex.isTerminalObj₀.from _), ← SSet.yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]

/-- A value of a family of maps lies over the simplex at which it is taken. -/
theorem app_family_app (x : (relativeFunctorSpace f q).obj n) {m : SimplexCategoryᵒᵖ}
    (y : (A ⊗ stdSimplex.obj n.unop).obj m) : q.app m ((family x).app m y) = f.app m y.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (family_comp x) m) y
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  exact h

end Families

variable {C : Type u} [SmallCategory C] (F G : C ⥤ SSet.{u})

/-- The projection of the proof's relative nerve to the nerve of the category. -/
def projection : Canon.relativeNerve F ⟶ nerve C :=
  (relativeNerveIso F).hom ≫ Export.relativeNerve.proj F

/-- The value of a family of functors on a simplex, at the whole simplex of parameters. -/
def evaluation : Canon.relativeNerve F ⊗ functorSpace F G ⟶ Canon.relativeNerve G where
  app m := ↾fun x => x.2.hom.app m (x.1, stdSimplex.objEquiv.symm (𝟙 _))
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans ?_ (NatTrans.naturality_apply x.2.hom u
      (show (Canon.relativeNerve F ⊗ stdSimplex.obj m.unop).obj m from
        (x.1, stdSimplex.objEquiv.symm (𝟙 _))))
    refine congrArg (x.2.hom.app m') (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    exact (Category.id_comp u.unop).trans (Category.comp_id u.unop).symm

/-- The evaluation is a map over the nerve of the category. -/
theorem evaluation_projection :
    evaluation F G ≫ projection G = fst _ _ ≫ projection F := by
  ext m x
  exact x.2.base_eq m _

/-- A family of functors between the relative nerves, as an official simplex. -/
def functorSpaceMap : functorSpace F G ⟶ relativeFunctorSpace (projection F) (projection G) :=
  pullback.lift (curry (evaluation F G)) (stdSimplex.isTerminalObj₀.from _) (by
    rw [← curry_natural_right, evaluation_projection, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc])

/-- The official simplex has the same family of maps. -/
theorem family_functorSpaceMap {n : SimplexCategoryᵒᵖ} (Φ : (functorSpace F G).obj n) :
    family ((functorSpaceMap F G).app n Φ) = Φ.hom := by
  have h : (yonedaEquiv (n := n.unop)).symm
      ((pullback.fst ((ihom (Canon.relativeNerve F)).map (projection G)) _).app n
        ((functorSpaceMap F G).app n Φ)) =
        (yonedaEquiv (n := n.unop)).symm Φ ≫ curry (evaluation F G) := by
    refine ((SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp Φ (functorSpaceMap F G)).symm)).trans ?_
    rw [Category.assoc, functorSpaceMap, pullback.lift_fst]
  rw [family, h, uncurry_natural_left, uncurry_curry]
  ext m ⟨a, θ⟩
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective θ
  change Φ.hom.app m (a, stdSimplex.objEquiv.symm (𝟙 _ ≫ g)) = _
  rw [Category.id_comp]
  rfl

/-- The family of maps of a simplex, restricted along a monotone map. -/
theorem family_map {A X S : SSet.{u}} {f : A ⟶ S} {q : X ⟶ S} {n m : SimplexCategoryᵒᵖ}
    (φ : n ⟶ m) (x : (relativeFunctorSpace f q).obj n) :
    family ((relativeFunctorSpace f q).map φ x) = (A ◁ SSet.stdSimplex.map φ.unop) ≫ family x := by
  rw [family, family, ← uncurry_natural_left]
  refine congrArg uncurry (Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left φ.unop _).symm)
  exact congrArg yonedaEquiv.symm
    (NatTrans.naturality_apply (pullback.fst ((ihom A).map q) _) φ x)

/-- The functor at a vertex of a simplex is the member of its family there. -/
theorem toHom_map_app {A X S : SSet.{u}} {f : A ⟶ S} {q : X ⟶ S} {n : SimplexCategoryᵒᵖ}
    (x : (relativeFunctorSpace f q).obj n) (g : ⦋0⦌ ⟶ n.unop) (e : A _⦋1⦌) :
    (relativeFunctorSpace.toHom ((relativeFunctorSpace f q).map g.op x)).app _ e =
      (family x).app _ (e, (stdSimplex.obj n.unop).map (SimplexCategory.σ 0).op
        (stdSimplex.objEquiv.symm g)) := by
  change (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ family _).app _ e = _
  rw [family_map]
  refine congrArg ((family x).app _) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    congrArg g.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)))

/-- The functors of the proof are the maps that keep the class of edges. -/
theorem mem_range_functorSpaceMap_iff {n : SimplexCategoryᵒᵖ}
    (x : (relativeFunctorSpace (projection F) (projection G)).obj n) :
    x ∈ Set.range ((functorSpaceMap F G).app n) ↔
      x ∈ (edgePreservingFunctors (projection F) (projection G) IsCocartesianEdge
        IsCocartesianEdge).obj n := by
  refine Iff.trans ?_ (ArrowVertex.mem_largestWith_zero_iff
    (k := n.unop.len) (s := x)).symm
  constructor
  · rintro ⟨Φ, rfl⟩ g e he
    refine (toHom_map_app _ g e).symm.subst (motive := IsCocartesianEdge) ?_
    rw [family_functorSpaceMap]
    exact Φ.cocartesian _ e he
  · intro h
    refine ⟨{ hom := family x, base_eq := fun l y => ?_, cocartesian := fun v e he => ?_ },
      family_injective (family_functorSpaceMap F G _)⟩
    · exact app_family_app x y
    · have := h (stdSimplex.objEquiv v) e he
      exact (toHom_map_app x (stdSimplex.objEquiv v) e).subst (motive := IsCocartesianEdge) this

/-- A functor simplex is determined by the official simplex. -/
theorem functorSpaceMap_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((functorSpaceMap F G).app n) := fun Φ Ψ h => by
  refine Canon.RelativeNerve.FunctorSimplex.ext ?_
  rw [← family_functorSpaceMap F G Φ, h, family_functorSpaceMap]

/-- **The functor spaces agree.**  For every two diagrams of simplicial sets on a small category the
simplicial set `Canon.RelativeNerve.functorSpace F G` is isomorphic to the official simplicial set
`SSet.edgePreservingFunctors` of the maps between the relative nerves over the nerve of the category
which keep the edges with an equivalence as last component. -/
def functorSpaceIso : functorSpace F G ≅ (edgePreservingFunctors (projection F) (projection G)
    IsCocartesianEdge IsCocartesianEdge : SSet.{u}) :=
  NatIso.ofComponents (fun n => Equiv.toIso (Equiv.ofBijective
    (fun Φ => ⟨(functorSpaceMap F G).app n Φ, (mem_range_functorSpaceMap_iff F G _).1 ⟨Φ, rfl⟩⟩)
    ⟨fun _ _ h => functorSpaceMap_app_injective F G n (congrArg Subtype.val h), fun x => by
      obtain ⟨Φ, hΦ⟩ := (mem_range_functorSpaceMap_iff F G x.1).2 x.2
      exact ⟨Φ, Subtype.ext hΦ⟩⟩)) fun {n m} φ => by
    refine ConcreteCategory.hom_ext _ _ fun Φ => Subtype.ext ?_
    exact NatTrans.naturality_apply (functorSpaceMap F G) φ Φ

/-- The isomorphism keeps the family of maps. -/
theorem family_functorSpaceIso {n : SimplexCategoryᵒᵖ} (Φ : (functorSpace F G).obj n) :
    family ((functorSpaceIso F G).hom.app n Φ).1 = Φ.hom :=
  family_functorSpaceMap F G Φ

/-- The official restriction along a map `g` over the base composes the family of maps with `g`. -/
theorem family_restrict {A A' X S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} {IA : A _⦋1⦌ → Prop}
    {IA' : A' _⦋1⦌ → Prop} {IX : X _⦋1⦌ → Prop} (q : X ⟶ S) (g : A' ⟶ A) (hg : g ≫ f = f')
    (hi : ∀ e, IA' e → IA (g.app _ e)) {n : SimplexCategoryᵒᵖ}
    (x : (edgePreservingFunctors f q IA IX : SSet.{u}).obj n) :
    family ((edgePreservingFunctors.restrict (IC := IX) q g hg hi).app n x).1 =
      (g ▷ _) ≫ family x.1 := by
  have h : (pullback.fst ((ihom A').map q) _).app n
      ((edgePreservingFunctors.restrict (IC := IX) q g hg hi).app n x).1 =
        ((pre g).app X).app n ((pullback.fst ((ihom A).map q) _).app n x.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (pullback.fst ((ihom A).map q) _ ≫ (pre g).app X) _ _) n) x.1
  rw [family, h]
  refine (congrArg uncurry (SSet.yonedaEquiv_symm_comp _ _).symm).trans ?_
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, family]

variable {F} in
/-- **Restriction along a map of diagrams.**  For every map `α : F' ⟶ F` of diagrams of simplicial
sets on a small category `Canon.RelativeNerve.precomp α` is the official restriction
`SSet.edgePreservingFunctors.restrict` along the map of relative nerves that `α` gives. -/
theorem precomp_functorSpaceIso_hom {F' : C ⥤ SSet.{u}} (α : F' ⟶ F) :
    precomp α ≫ (functorSpaceIso F' G).hom = (functorSpaceIso F G).hom ≫
      edgePreservingFunctors.restrict (projection G) (mapNat α) (f' := projection F') rfl
        fun _ => isCocartesianEdge_mapNat α := by
  ext n Φ
  refine Subtype.ext (family_injective ?_)
  refine (family_functorSpaceIso F' G _).trans ?_
  refine Eq.trans ?_ (family_restrict (projection G) (mapNat α) (f' := projection F') rfl
    (fun _ => isCocartesianEdge_mapNat α) ((functorSpaceIso F G).hom.app n Φ)).symm
  rw [family_functorSpaceIso]
  rfl

end Published2.Links.HigherCategory
