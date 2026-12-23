import Canon.FactorizationHomology.Models.OperadicTypes
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.Lemmas.FactorizationHomology.FinsuppColimit
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion

/-!
# The functor of a commutative monoid on a class of manifolds

For a commutative monoid `A` a manifold `M` of a class goes to the set `π₀ M →₀ A`, one copy of `A`
for each component of `M` and finitely many labels different from zero.  An embedding adds the
labels of the components that land in the same component.  With values in sets with the cartesian
product this is a symmetric monoidal functor.

## Main definitions and results

* `FurtherTheory.GluedHomology.Mfld.components P`: the functor of connected components.
* `FurtherTheory.GluedHomology.ofMonoid P A`: the map `M ↦ (π₀ M →₀ A)`.
* `FurtherTheory.GluedHomology.ofMonoid_app_pt`, `FurtherTheory.GluedHomology.ofMonoid_app_edge`:
  its values at a manifold and at an embedding.
* `FurtherTheory.GluedHomology.isSymMonFunctor_ofMonoid`,
  `FurtherTheory.GluedHomology.isSymMonFunctor_ι_comp_ofMonoid`: it is symmetric monoidal, and so is
  its restriction to disks.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat Topology FactorizationHomology

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{0} n)

namespace Mfld

/-- The functor that sends a manifold of the class to its set of connected components. -/
def components : Mfld P ⥤ Type where
  obj M := ConnectedComponents M
  map f := ↾f.1.continuous.connectedComponentsMap
  map_id M := ConcreteCategory.hom_ext _ _ fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

variable {P}

/-- The functor of connected components is constant along paths of embeddings. -/
theorem components_map_eq_of_path ⦃M N : Mfld P⦄ (γ : C(stdSimplex ℝ (Fin 2), M ⟶ N))
    (t t' : stdSimplex ℝ (Fin 2)) : (components P).map (γ t) = (components P).map (γ t') := by
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have h : Continuous fun t => (ConnectedComponents.mk ((γ t).1 x) : ConnectedComponents N) :=
    ConnectedComponents.continuous_coe.comp
      ((continuous_eval_const x).comp ((continuous_val M N).comp γ.continuous))
  exact (isPreconnected_range h).subsingleton ⟨t, rfl⟩ ⟨t', rfl⟩

/-- A component of a disjoint union is a component of exactly one of its members. -/
theorem bijective_components_of_isDisjointUnion {ι : Type} {M : ι → Mfld P} {S : Mfld P}
    {inc : ∀ i, M i ⟶ S} (hS : IsDisjointUnion (forget P) M S inc) :
    Function.Bijective fun c : Σ i, (components P).obj (M i) =>
      (components P).map (inc c.1) c.2 := by
  obtain ⟨hinj, hdisj, hcover, -, -⟩ := hS
  let e : (Σ i, (M i : Type)) ≃ₜ (S : Type) :=
    (Equiv.ofBijective (fun p : Σ i, (M i : Type) => (inc p.1).1 p.2) ⟨by
      rintro ⟨i, x⟩ ⟨j, y⟩ h
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hdisj hij) ⟨x, rfl⟩ ⟨y, h.symm⟩
      exact congrArg (Sigma.mk i) (hinj i h), fun x => by
      obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
      exact ⟨⟨i, y⟩, hy⟩⟩).toHomeomorphOfContinuousOpen
      (continuous_sigma fun i => (inc i).1.continuous)
      (isOpenMap_sigma.2 fun i => (Hom.isOpenEmbedding (inc i)).isOpenMap)
  let k : (Σ i, (M i : Type)) → Σ i, ConnectedComponents (M i) :=
    Sigma.map id fun _ => ConnectedComponents.mk
  have hk₀ : Continuous k := Continuous.sigma_map fun _ => ConnectedComponents.continuous_coe
  have hk : Continuous (k ∘ e.symm) := hk₀.comp e.symm.continuous
  refine Function.bijective_iff_has_inverse.2 ⟨hk.connectedComponentsLift, ?_, ?_⟩
  · rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg k (e.symm_apply_apply ⟨i, x⟩)
  · intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply z)

end Mfld

/-- The functor of components on families of manifolds is constant on edges. -/
theorem isConstantOnEdges_components :
    CoherentNerve.IsConstantOnEdges (OperadicNerve.Fam.typeFunctor (U := Mfld.forget P)
      (hC := Mfld.continuous_comp) (Mfld.components P)) :=
  OperadicNerve.Fam.isConstantOnEdges_typeFunctor _ Mfld.components_map_eq_of_path

variable (A : Type) [AddCommMonoid A]

/-- The map of a commutative monoid `A` from the manifolds of a class to sets with the cartesian
product: a family `(M_i)` goes to the family of the sets of finitely supported functions to `A` on
the components of `M_i`. -/
def ofMonoid : MfldOp P ⟶ nerve TypeProd :=
  OperadicNerve.toNerve (isConstantOnEdges_components P) ≫ nerveMap (TypeProd.free A)

/-- The map of a commutative monoid lies over the nerve of pointed finite sets. -/
theorem ofMonoid_comp_proj : ofMonoid P A ≫ TypeProd.proj = MfldOp.proj P :=
  rfl

variable {P}

/-- The value of the map of a commutative monoid at a manifold. -/
theorem ofMonoid_app_pt (M : Mfld P) :
    (ofMonoid P A).app _ (MfldOp.pt M) =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) :=
  (congrArg (fun x => (nerveMap (TypeProd.free A)).app (op ⦋0⦌) x)
    (OperadicNerve.toNerve_app_vertex (isConstantOnEdges_components P) _)).trans
      (ComposableArrows.ext₀ rfl)

/-- The value of the map of a commutative monoid at an embedding: the pushforward, which adds the
labels of the components that land in the same component. -/
theorem ofMonoid_app_edge {N N' : Mfld P} (g : N ⟶ N') :
    (ofMonoid P A).app _
        ((OperadicNerve.ofNerveUnderlying (U := Mfld.forget P) (hC := Mfld.continuous_comp)
          fun _ _ => Mfld.injective_forget_map).app (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 =
      (underlying TypeProd.proj).ι.app _ (TypeProd.underlyingIso.hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Mfld.components P ⋙ finsuppFunctor A).map g))) := by
  have h1 := OperadicNerve.ofNerveUnderlying_app_mk₁ (U := Mfld.forget P)
    (hC := Mfld.continuous_comp) (fun _ _ => Mfld.injective_forget_map) g
  refine (congrArg ((ofMonoid P A).app (op ⦋1⦌)) h1).trans ?_
  refine (congrArg ((nerveMap (TypeProd.free A)).app (op ⦋1⦌))
    (OperadicNerve.toNerve_app_edge (isConstantOnEdges_components P) _)).trans ?_
  refine (nerveMap_app_mk₁ _ _).trans ?_
  refine Eq.trans ?_ (nerveMap_app_mk₁ TypeProd.single _).symm
  refine congrArg ComposableArrows.mk₁ ((congrArg (TypeProd.free A).map
    (?_ : _ = TypeFam.single.map ((Mfld.components P).map g))).trans
      (TypeProd.free_map_single_map A _))
  refine TypeFam.hom_ext ?_ ?_ <;> rfl

variable (P)

/-- On chains of embeddings the map of a commutative monoid is the nerve of the functor
`M ↦ (π₀ M →₀ A)`, with values in one-member families. -/
theorem ofNerve_comp_ofMonoid :
    MfldOp.ofNerve P ≫ ofMonoid P A =
      nerveMap ((Mfld.components P ⋙ finsuppFunctor A) ⋙ TypeProd.single) := by
  have h1 : OperadicNerve.Fam.single (fun _ _ => Mfld.injective_forget_map) ⋙
      OperadicNerve.Fam.typeFunctor (U := Mfld.forget P) (hC := Mfld.continuous_comp)
        (Mfld.components P) = Mfld.components P ⋙ TypeFam.single :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun M N g => heq_of_eq (TypeFam.hom_ext rfl rfl)
  have h2 : MfldOp.ofNerve P ≫ OperadicNerve.toNerve (isConstantOnEdges_components P) =
      nerveMap (Mfld.components P ⋙ TypeFam.single) := by
    rw [← h1]
    ext d x
    exact CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_components P) d.unop.len _
  have h3 : TypeFam.single ⋙ TypeProd.free A = finsuppFunctor A ⋙ TypeProd.single :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g =>
      heq_of_eq (TypeProd.free_map_single_map A g)
  rw [ofMonoid, ← Category.assoc, h2]
  change nerveMap ((Mfld.components P ⋙ TypeFam.single) ⋙ TypeProd.free A) = _
  rw [Functor.assoc, h3]
  rfl

/-- The map of a commutative monoid is a symmetric monoidal functor: a disjoint union of manifolds
goes to the product of the values at the members. -/
theorem isSymMonFunctor_ofMonoid :
    IsSymMonFunctor (MfldOp.proj P) TypeProd.proj (ofMonoid P A) := by
  refine ⟨rfl, fun e he => (TypeProd.isSymMonFunctor_nerveMap_free A).2 _ ?_⟩
  let D := OperadicNerve.memberSubcomplex (Mfld.forget P) Mfld.continuous_comp fun _ => True
  have hD : ∀ {K : SSet.{1}} (σ : K ⟶ MfldOp P), Subcomplex.range σ ≤ D :=
    fun _ _ _ _ _ _ => trivial
  refine OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (Mfld.components P)
    (isConstantOnEdges_components P) (fun _ => True)
    (let ⟨S₀, _, h⟩ := Mfld.exists_empty P; ⟨S₀, trivial, h⟩)
    (fun M N _ _ => let ⟨S, l, r, h⟩ := Mfld.exists_sum M N; ⟨S, l, r, trivial, h⟩)
    (fun _ _ _ _ hS => Mfld.bijective_components_of_isDisjointUnion hS) ⟨e, fun _ _ => trivial⟩ ?_
  intro m σ₀ τ h₀ h₁
  obtain ⟨σ, h₂, h₃⟩ := he m (σ₀ ≫ D.ι) τ h₀ (congrArg Subtype.val h₁)
  exact ⟨Subcomplex.lift σ (hD σ), (cancel_mono D.ι).1 h₂, h₃⟩

/-- The restriction to disks of the map of a commutative monoid is a symmetric monoidal functor. -/
theorem isSymMonFunctor_ι_comp_ofMonoid :
    IsSymMonFunctor ((DiskOp P).ι ≫ MfldOp.proj P) TypeProd.proj ((DiskOp P).ι ≫ ofMonoid P A) := by
  refine ⟨by rw [Category.assoc, ofMonoid_comp_proj], fun e he => ?_⟩
  exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (Mfld.components P)
      (isConstantOnEdges_components P) Mfld.IsDiskUnion (Mfld.exists_empty P)
      Mfld.exists_sum_of_isDiskUnion
      (fun _ _ _ _ hS => Mfld.bijective_components_of_isDisjointUnion hS) e he)

end FurtherTheory.GluedHomology
