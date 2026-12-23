import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveZero

/-!
# The uple space of composite algebras of the nerve of a partial order

With no tensor products the base `N((Δ⁰)ᵒᵖ)` is a point, an algebra is an object, and a chain of
maps of algebras is a simplex.  For the nerve of a partial order `P` every chain consists of
composite algebras and every equivalence of chains is an identity, so the uple space of
composite algebras is the nerve of `P` with discrete levels.

## Main results

* `HigherCat.eq_map_const_of_mem_core`: in a simplicial set whose maps are determined on
  vertices and whose invertible edges are loops, every simplex of the core is degenerate on a
  vertex.
* `HigherCat.algChainMap`: the map sending a simplex to the chain that it classifies.
* `HigherCat.algChainMap_naturality`: the chain classified by a simplex is natural in the
  simplicial set.
* `HigherCat.isAlgUple_discreteSpace_nerve`: the nerve of a partial order with discrete levels
  is the uple space of composite algebras of the nerve.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace InfinityCat

/-- The constant maps are natural in the target. -/
theorem curry_snd_comp_map (X : SSet.{u}) {C D : SSet.{u}} (φ : C ⟶ D) :
    MonoidalClosed.curry (snd X C) ≫ (ihom X).map φ = φ ≫ MonoidalClosed.curry (snd X D) := by
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
    whiskerLeft_snd]

/-- The simplicial set of maps to the base with no tensor products has at most one simplex in
each dimension. -/
instance NDelta.subsingleton_ihom_zero (O : SSet.{u}) (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton (((ihom O).obj (NDelta.{u} 0)).obj Δ) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective
    (MonoidalClosed.uncurry_injective (NDelta.hom_zero_ext _ _ _))⟩

/-- With no tensor products, every simplex of the simplicial set of maps from the nerve of the
opposite of `Δ⁰_{/I}` to the nerve of a preorder is a simplex of the simplicial set of
composite algebras. -/
theorem compositeAlg_zero_nerve {P : Type u} [Preorder P] (p : nerve P ⟶ NDelta.{u} 0)
    (I : Fin 0 → SimplexCategory) : compositeAlg p I = ⊤ := by
  refine top_le_iff.1 fun Δ y _ => ?_
  refine ⟨⟨?_, (mem_fullSubcomplex_iff _).2 fun v => (isComposite_zero_nerve p I _).2.2.1⟩,
    (mem_fullSubcomplex_iff _).2 fun v => isComposite_zero_nerve p I _⟩
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨SimplexCategory.const _ _ 0, Subsingleton.elim _ _⟩

end InfinityCat

namespace HigherCat

/-! ### Simplicial sets of maps to a simplicial set whose maps are determined on vertices -/

section Vertices

variable {A T Z : SSet.{u}}

/-- The value at a vertex `(a, z)` of the map of two variables given by a map `f` to the
simplicial set of maps from `A` to `T` is the value of `f` at `z`, evaluated at `a`. -/
theorem lift_const_comp_uncurry (a : A _⦋0⦌) (f : Z ⟶ (ihom A).obj T) :
    lift (const a) (𝟙 Z) ≫ MonoidalClosed.uncurry f = f ≫ evAt (const a) T := by
  have h : lift (const a) (𝟙 Z) ≫ A ◁ f =
      f ≫ (λ_ _).inv ≫ (const a : 𝟙_ SSet.{u} ⟶ A) ▷ (ihom A).obj T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [MonoidalClosed.uncurry_eq, evAt, ← Category.assoc, h]
  simp

/-- If maps to `T` are determined by their values on vertices, two maps to the simplicial set
of maps from `A` to `T` are equal as soon as their values at every vertex agree at every
vertex of `A`. -/
theorem ihom_hom_ext
    (hT : ∀ (Y : SSet.{u}) (f g : Y ⟶ T), (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g)
    (f g : Z ⟶ (ihom A).obj T)
    (h : ∀ (a : A _⦋0⦌) (z : Z _⦋0⦌),
      (evAt (const a) T).app _ (f.app _ z) = (evAt (const a) T).app _ (g.app _ z)) : f = g := by
  apply MonoidalClosed.uncurry_injective
  refine hT _ _ _ ?_
  rintro ⟨a, z⟩
  have hw : (lift (const a) (𝟙 Z)).app (op ⦋0⦌) z = ((a, z) : (A ⊗ Z) _⦋0⦌) :=
    Prod.ext (const_app_vertex a z) rfl
  have key : ∀ φ : Z ⟶ (ihom A).obj T, (MonoidalClosed.uncurry φ).app _ ((a, z) : (A ⊗ Z) _⦋0⦌) =
      (evAt (const a) T).app _ (φ.app _ z) := fun φ => by
    rw [← hw]
    exact congrArg (fun ψ : Z ⟶ T => ψ.app (op ⦋0⦌) z) (lift_const_comp_uncurry a φ)
  rw [key f, key g, h a z]

/-- If maps to `T` are determined by their values on vertices, so are maps to the simplicial
set of maps from `A` to `T`. -/
theorem ihom_hom_ext_of_forall_app_eq
    (hT : ∀ (Y : SSet.{u}) (f g : Y ⟶ T), (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g)
    (f g : Z ⟶ (ihom A).obj T) (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g :=
  ihom_hom_ext hT f g fun a z => congrArg ((evAt (const a) T).app _) (h z)

/-- If maps to `T` are determined by their values on vertices and the two ends of every
invertible edge of `T` are equal, the two ends of every invertible edge of the simplicial set
of maps from `A` to `T` are equal. -/
theorem eq_of_isInvertibleEdge_ihom
    (hT : ∀ (Y : SSet.{u}) (f g : Y ⟶ T), (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g)
    (hT' : ∀ (x y : T _⦋0⦌) (e : Edge x y), IsInvertibleEdge e → x = y)
    {x y : ((ihom A).obj T) _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e) : x = y := by
  have h : (const x : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj T) = const y :=
    ihom_hom_ext hT _ _ fun a z => by
      rw [const_app_vertex, const_app_vertex]
      exact hT' _ _ (e.map (evAt (const a) T)) (he.map _)
  exact (yonedaEquiv_const x).symm.trans ((congrArg yonedaEquiv h).trans (yonedaEquiv_const y))

/-- If maps to `W` are determined by their values on vertices and the two ends of every
invertible edge of `W` are equal, every simplex of the core of `W` is the degenerate simplex
on its first vertex. -/
theorem eq_map_const_of_mem_core {W : SSet.{u}}
    (hW : ∀ (Y : SSet.{u}) (f g : Y ⟶ W), (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g)
    (hW' : ∀ (x y : W _⦋0⦌) (e : Edge x y), IsInvertibleEdge e → x = y)
    {Δ : SimplexCategoryᵒᵖ} (x : W.obj Δ) (hx : x ∈ (core W).obj Δ) :
    x = W.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
      (W.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x) := by
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  have h : yonedaEquiv.symm x = const (W.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x) := by
    refine hW _ _ _ fun z => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    rw [const_app_vertex]
    have h1 : (yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i) =
        W.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x := rfl
    have he := hW' _ _ _ (hx (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)))
    have hδ : ∀ j : Fin 2, W.δ j (W.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op x) =
        W.map (SimplexCategory.δ j ≫ SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op x :=
      fun j => (Functor.map_comp_apply W _ _ x).symm
    rw [hδ, hδ, SimplexCategory.δ_one_eq_const, SimplexCategory.δ_zero_eq_const,
      SimplexCategory.const_comp, SimplexCategory.const_comp] at he
    exact h1.trans he.symm
  have h2 := congrArg yonedaEquiv h
  rw [Equiv.apply_symm_apply] at h2
  exact h2

/-- If `O` has a vertex and receives at most one map from each simplicial set, the map from `C`
to the simplicial set of maps from `O` to `C` that sends a simplex to the map with that value
is an isomorphism. -/
theorem isIso_curry_snd {O : SSet.{u}} (v : O _⦋0⦌)
    (hO : ∀ (Y : SSet.{u}) (f g : Y ⟶ O), f = g) (C : SSet.{u}) :
    IsIso (MonoidalClosed.curry (snd O C)) := by
  refine ⟨evAt (const v) C, ?_, ?_⟩
  · rw [evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, whiskerRight_snd,
      ← leftUnitor_hom, Iso.inv_hom_id]
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      MonoidalClosed.uncurry_id_eq_ev, evAt]
    have key : snd O ((ihom O).obj C) ≫ (λ_ _).inv ≫
        (const v : 𝟙_ SSet.{u} ⟶ O) ▷ (ihom O).obj C = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hO _ _ _
      · rw [Category.assoc, Category.assoc, whiskerRight_snd, ← leftUnitor_hom, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (snd _ _), key, Category.id_comp]

/-- The map from the discrete simplicial set on a type to a simplicial set given by a family
of vertices. -/
def discreteVertexMap {S : Type u} {X : SSet.{u}} (g : S → X _⦋0⦌) : discrete.obj S ⟶ X where
  app Δ := ↾fun s => X.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (g s)
  naturality Δ Δ' φ := by
    ext s
    have h : (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ≫ φ =
        (SimplexCategory.const Δ'.unop ⦋0⦌ 0).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact (congrArg (fun ψ => X.map ψ (g s)) h).symm.trans (Functor.map_comp_apply X _ _ (g s))

/-- On vertices, the map given by a family of vertices is the family. -/
theorem discreteVertexMap_app_zero {S : Type u} {X : SSet.{u}} (g : S → X _⦋0⦌) (s : S) :
    (discreteVertexMap g).app (op ⦋0⦌) s = g s := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g s) = g s
  rw [SimplexCategory.const_eq_id]
  simp

/-- The map given by an injective family of vertices is a monomorphism. -/
theorem mono_discreteVertexMap {S : Type u} {X : SSet.{u}} {g : S → X _⦋0⦌}
    (hg : Function.Injective g) : Mono (discreteVertexMap g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Δ
  rw [mono_iff_injective]
  intro s t h
  have h' := congrArg (X.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op) h
  have key : ∀ r : S, X.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
      ((discreteVertexMap g).app Δ r) = g r := fun r =>
    (Functor.map_comp_apply X _ _ (g r)).symm.trans (by
      have h0 : (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ≫
          (SimplexCategory.const ⦋0⦌ Δ.unop 0).op = 𝟙 _ :=
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
      rw [h0]
      simp)
  exact hg ((key s).symm.trans (h'.trans (key t)))

end Vertices

/-! ### The chain classified by a simplex -/

section Chain

variable (C : SSet.{u})

/-- The vertex of the level `K` of the uple space of all maps to `C`, with no tensor products,
given by a simplex of `C`: the chain that the simplex classifies, each of its terms taken as
the map from the point `N((Δ⁰_{/I})ᵒᵖ)` with that value. -/
noncomputable def algChainVertex (K : Fin (0 + 1) → SimplexCategory)
    (σ : C.obj (op (K (Fin.last 0)))) : (((algAmbient 0).obj C).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (yonedaEquiv.symm σ ≫
    MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C))

/-- The structure maps of the uple space of all maps send the chain classified by a simplex to
the chain classified by its image under the corresponding structure map of `C`. -/
theorem map_algChainVertex {K K' : Fin (0 + 1) → SimplexCategory} (f : K ⟶ K')
    (σ : C.obj (op (K' (Fin.last 0)))) :
    (((algAmbient 0).obj C).map f.op).app _ (algChainVertex C K' σ) =
      algChainVertex C K (C.map (f (Fin.last 0)).op σ) := by
  have h1 : (((algAmbient 0).obj C).map f.op).app _ (algChainVertex C K' σ) =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last 0)) ≫
        (yonedaEquiv.symm σ ≫
          MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K')) C)) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} 0).map ((initFunctor 0).map f))).app
          C) := rfl
  have e1 : MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K')) C) ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} 0).map ((initFunctor 0).map f))).app C =
      MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C) :=
    (MonoidalClosed.curry_pre_app _ _).trans
      (congrArg MonoidalClosed.curry (whiskerRight_snd _ _))
  have e2 : stdSimplex.{u}.map (f (Fin.last 0)) ≫ yonedaEquiv.symm σ =
      yonedaEquiv.symm (C.map (f (Fin.last 0)).op σ) := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  exact (congrArg (stdSimplex.{u}.map (f (Fin.last 0)) ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2).trans (congrArg (_ ≫ ·) e1)))

/-- With no tensor products, the simplices of `C` are the chains: sending a simplex to the chain
that it classifies is a bijection onto the vertices of the level `K` of the uple space of all
maps to `C`. -/
theorem algChainVertex_bijective (K : Fin (0 + 1) → SimplexCategory) :
    Function.Bijective (algChainVertex C K) := by
  have hiso := isIso_curry_snd
    (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} ((initFunctor 0).obj K))))) :
      (NDelta.over.{u} ((initFunctor 0).obj K)) _⦋0⦌)
    (NDelta.hom_over_zero_ext _) C
  constructor
  · intro σ τ h
    exact yonedaEquiv.symm.injective ((cancel_mono _).1 ((homVertexEquiv _ _).injective h))
  · intro v
    refine ⟨yonedaEquiv ((homVertexEquiv _ _).symm v ≫
      inv (MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C))), ?_⟩
    have h : yonedaEquiv.symm (yonedaEquiv ((homVertexEquiv _ _).symm v ≫
        inv (MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C)))) ≫
        MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C) =
        (homVertexEquiv _ _).symm v := by
      rw [Equiv.symm_apply_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (congrArg (homVertexEquiv _ _) h).trans ((homVertexEquiv _ _).apply_symm_apply v)

/-- The map from the simplicial space with discrete levels of `C` to the uple space of all maps
to `C`, with no tensor products, that sends a simplex to the chain that it classifies. -/
noncomputable def algChainMap : discreteSpace.obj C ⟶ (algAmbient 0).obj C where
  app K := discreteVertexMap (algChainVertex C K.unop)
  naturality K K' f := discrete_source_hom_ext fun σ => by
    have h1 : (discreteVertexMap (algChainVertex C K'.unop)).app (op ⦋0⦌)
        (C.map (f.unop (Fin.last 0)).op σ) =
        algChainVertex C K'.unop (C.map (f.unop (Fin.last 0)).op σ) :=
      discreteVertexMap_app_zero _ _
    have h2 : (((algAmbient 0).obj C).map f).app (op ⦋0⦌)
        ((discreteVertexMap (algChainVertex C K.unop)).app (op ⦋0⦌) σ) =
        algChainVertex C K'.unop (C.map (f.unop (Fin.last 0)).op σ) :=
      (congrArg ((((algAmbient 0).obj C).map f).app (op ⦋0⦌))
        (discreteVertexMap_app_zero _ _)).trans (map_algChainVertex C f.unop σ)
    exact h1.trans h2.symm

end Chain

/-! ### Naturality of the chain classified by a simplex -/

/-- The chain classified by a simplex is natural in the simplicial set. -/
theorem algAmbient_map_algChainVertex {C D : SSet.{u}} (φ : C ⟶ D)
    (K : Fin (0 + 1) → SimplexCategory) (σ : C.obj (op (K (Fin.last 0)))) :
    (((algAmbient 0).map φ).app (op K)).app _ (algChainVertex C K σ) =
      algChainVertex D K (φ.app _ σ) := by
  have h1 : (((algAmbient 0).map φ).app (op K)).app _ (algChainVertex C K σ) =
      homVertexEquiv _ _ ((yonedaEquiv.symm σ ≫
        MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C)) ≫
          (ihom (NDelta.over.{u} ((initFunctor 0).obj K))).map φ) := rfl
  have e2 : yonedaEquiv.symm σ ≫ φ = yonedaEquiv.symm (φ.app _ σ) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  rw [Category.assoc, curry_snd_comp_map, ← Category.assoc, e2]

/-- The map that sends a simplex to the chain that it classifies is natural in the simplicial
set. -/
theorem algChainMap_naturality {C D : SSet.{u}} (φ : C ⟶ D) :
    algChainMap C ≫ (algAmbient 0).map φ = discreteSpace.map φ ≫ algChainMap D := by
  ext K : 2
  induction K using Opposite.rec with | _ K
  refine discrete_source_hom_ext fun σ => ?_
  have h1 : ((algChainMap C).app (op K)).app (op ⦋0⦌) σ = algChainVertex C K σ :=
    discreteVertexMap_app_zero _ _
  have h2 : ((algChainMap D).app (op K)).app (op ⦋0⦌) (φ.app _ σ) =
      algChainVertex D K (φ.app _ σ) :=
    discreteVertexMap_app_zero _ _
  exact (congrArg ((((algAmbient 0).map φ).app (op K)).app (op ⦋0⦌)) h1).trans
    ((algAmbient_map_algChainVertex φ K σ).trans h2.symm)

/-! ### The nerve of a partial order -/

section PartialOrder

variable {P : Type u} [PartialOrder P]

/-- The two ends of an invertible edge of the nerve of a partial order are equal. -/
theorem eq_of_isInvertibleEdge_nerve {x y : (nerve P) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : x = y := by
  obtain ⟨g, -, -, -⟩ := he
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  exact congrArg nerveEquiv.symm (le_antisymm (leOfHom f) (leOfHom g))

/-- With no tensor products, the map that sends a simplex of the nerve of a partial order to
the chain that it classifies embeds the nerve, with discrete levels, as the uple space of
composite algebras: every chain consists of composite algebras, and an equivalence of chains is
an identity. -/
theorem isAlgEmbedding_algChainMap (p : nerve P ⟶ NDelta.{u} 0) :
    IsAlgEmbedding p (algChainMap (nerve P)) := by
  intro K
  have hN : ∀ (Y : SSet.{u}) (f g : Y ⟶ nerve P),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g := fun Y f g h => nerve_hom_ext_of_isThin h
  have hT : ∀ (Y : SSet.{u})
      (f g : Y ⟶ (ihom (NDelta.over.{u} ((initFunctor 0).obj K))).obj (nerve P)),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => ihom_hom_ext_of_forall_app_eq hN f g h
  have hT' : ∀ (x y : ((ihom (NDelta.over.{u} ((initFunctor 0).obj K))).obj (nerve P)) _⦋0⦌)
      (e : Edge x y), IsInvertibleEdge e → x = y :=
    fun x y e he => eq_of_isInvertibleEdge_ihom hN (fun _ _ => eq_of_isInvertibleEdge_nerve) e he
  have htop := compositeAlg_zero_nerve p ((initFunctor 0).obj K)
  refine ⟨mono_discreteVertexMap (algChainVertex_bijective _ K).1, le_antisymm ?_ ?_⟩
  · rintro Δ _ ⟨σ, rfl⟩
    change (nerve P).obj (op (K (Fin.last 0))) at σ
    refine (algLevel p ((initFunctor 0).obj K) (K (Fin.last 0))).map _ ?_
    let g : stdSimplex.{u}.obj (K (Fin.last 0)) ⟶
        (compositeAlg p ((initFunctor 0).obj K) : SSet.{u}) :=
      Subcomplex.lift (yonedaEquiv.symm σ ≫
        MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) (nerve P)))
        (htop ▸ le_top)
    exact ⟨⟨homVertexEquiv _ _ g, vertex_mem_core _ _⟩, rfl⟩
  · rintro Δ _ ⟨s, rfl⟩
    have hs := ((coreMap ((ihom (stdSimplex.{u}.obj (K (Fin.last 0)))).map
      (compositeAlg p ((initFunctor 0).obj K)).ι)).app Δ s).2
    have hx := eq_map_const_of_mem_core
      (fun Y f g h => ihom_hom_ext_of_forall_app_eq hT f g h)
      (fun x y e he => eq_of_isInvertibleEdge_ihom hT hT' e he) _ hs
    obtain ⟨σ, hσ⟩ := (algChainVertex_bijective (nerve P) K).2 _
    exact ⟨σ, (congrArg _ hσ).trans hx.symm⟩

/-- With no tensor products, the nerve of a partial order with discrete levels is the uple
space of composite algebras of the nerve: an algebra with no multiplication is an element, a
chain of maps of algebras is a chain of inequalities, and an equivalence of chains is an
identity. -/
theorem isAlgUple_discreteSpace_nerve (p : nerve P ⟶ NDelta.{u} 0) :
    IsAlgUple p (discreteSpace.obj (nerve P)) :=
  ⟨algChainMap (nerve P), isAlgEmbedding_algChainMap p⟩

end PartialOrder

end HigherCat
