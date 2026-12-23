import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# The uple space of composite algebras of an isomorphism onto the base

For an isomorphism onto the base `N((Δⁿ)ᵒᵖ)`, in particular for the identity, the trivial
infinity-category with `n` compatible tensor products, there is exactly one algebra of each
shape, it is composite, and it has only the identity map.  So the uple space of composite
algebras is the constant uple space at the point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)

/-- The vertices of the simplicial set of composite algebras of shape `I` are the composite
algebras of shape `I`. -/
theorem homVertexEquiv_mem_compositeAlg_iff (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C) :
    homVertexEquiv _ _ M ∈ (compositeAlg p I).obj (op ⦋0⦌) ↔ DeltaAlg.IsComposite p I M := by
  constructor
  · rintro ⟨-, h⟩
    have h' := (vertex_mem_fullSubcomplex_iff _).1 h
    change DeltaAlg.IsComposite p I ((homVertexEquiv _ _).symm (homVertexEquiv _ _ M)) at h'
    rwa [Equiv.symm_apply_apply] at h'
  · intro h
    refine ⟨⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv _ _) h.2.2.1.1
    · change IsDeltaAlg _ p ((homVertexEquiv _ _).symm (homVertexEquiv _ _ M))
      rw [Equiv.symm_apply_apply]
      exact h.2.2.1
    · change DeltaAlg.IsComposite p I ((homVertexEquiv _ _).symm (homVertexEquiv _ _ M))
      rwa [Equiv.symm_apply_apply]

/-- Every algebra occurring in a chain of an uple space embedded as the uple space of
composite algebras is composite: the value at a vertex `j` of the simplex of the chain given by
a vertex of the level `(I, [m])` is a composite algebra of shape `I`. -/
theorem isComposite_of_app_eq_homVertexEquiv {Y : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : Y ⟶ (algAmbient n).obj C} (h : IsAlgEmbedding p ι) (K : Fin (n + 1) → SimplexCategory)
    (y : (Y.obj (op K)) _⦋0⦌)
    (c : stdSimplex.{u}.obj (K (Fin.last n)) ⟶
      (ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C)
    (hc : (ι.app (op K)).app _ y = homVertexEquiv _ _ c)
    (j : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    DeltaAlg.IsComposite p ((initFunctor n).obj K) ((homVertexEquiv _ _).symm (c.app _ j)) := by
  have hmem : (ι.app (op K)).app _ y ∈ (Subcomplex.range (ι.app (op K))).obj _ := ⟨y, rfl⟩
  rw [(h K).2] at hmem
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨c', hc'⟩ := (homVertexEquiv _ _).surjective z.1
  have key : homVertexEquiv _ _ (c' ≫ (compositeAlg p ((initFunctor n).obj K)).ι) =
      homVertexEquiv _ _ c := by
    rw [← hc, ← hz]
    exact congrArg (((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
      (compositeAlg p ((initFunctor n).obj K)).ι).app (op ⦋0⦌)) hc'
  have hc2 : c = c' ≫ (compositeAlg p _).ι := ((homVertexEquiv _ _).injective key).symm
  have hj : c.app _ j ∈ (compositeAlg p ((initFunctor n).obj K)).obj (op ⦋0⦌) := by
    rw [hc2]
    exact (c'.app _ j).2
  rw [← homVertexEquiv_mem_compositeAlg_iff, Equiv.apply_symm_apply]
  exact hj

/-- The range of the map from the point with value a vertex is the simplicial subset generated
by that vertex. -/
theorem range_const_eq_ofSimplex {X : SSet.{u}} (v : X _⦋0⦌) :
    Subcomplex.range (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) = Subcomplex.ofSimplex v := by
  refine le_antisymm ?_ ?_
  · rintro Δ _ ⟨s, rfl⟩
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  · exact (Subcomplex.ofSimplex_le_iff _ _).2
      ⟨stdSimplex.objEquiv.symm (𝟙 _), const_app_vertex _ _⟩

/-! ### The vertices of a map from the base -/

/-- The vertex of the level `K` of the uple space of all maps to `T` given by a map `σ` from
the base: the constant chain at the composite of `σ` with the projection from the nerve of the
opposite of `Δⁿ_{/I}`. -/
noncomputable def sectVertex {T : SSet.{u}} (σ : NDelta.{u} n ⟶ T)
    (K : Fin (n + 1) → SimplexCategory) : (((algAmbient n).obj T).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _
    (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} ((initFunctor n).obj K) ≫ σ)))

/-- The structure maps of the uple space of all maps send the vertices of a map from the base
to each other. -/
theorem map_sectVertex {T : SSet.{u}} (σ : NDelta.{u} n ⟶ T)
    {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') :
    (((algAmbient n).obj T).map f.op).app _ (sectVertex σ K') = sectVertex σ K := by
  have h1 : (((algAmbient n).obj T).map f.op).app _ (sectVertex σ K') =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
        SSet.const (homVertexEquiv _ _
          (NDelta.overProj.{u} ((initFunctor n).obj K') ≫ σ)) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app
          T) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  exact (congrArg (fun φ => stdSimplex.{u}.map (f (Fin.last n)) ≫ φ) (const_comp _ _)).trans
    (comp_const _ _)

/-- Composition with a map `φ` sends the vertex of a map `σ` from the base to the vertex of
`σ ≫ φ`. -/
theorem algAmbient_map_sectVertex {T T' : SSet.{u}} (σ : NDelta.{u} n ⟶ T) (φ : T ⟶ T')
    (K : Fin (n + 1) → SimplexCategory) :
    (((algAmbient n).map φ).app (op K)).app _ (sectVertex σ K) = sectVertex (σ ≫ φ) K := by
  have h1 : (((algAmbient n).map φ).app (op K)).app _ (sectVertex σ K) =
      homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
          (NDelta.overProj.{u} ((initFunctor n).obj K) ≫ σ)) ≫
        (ihom (NDelta.over.{u} ((initFunctor n).obj K))).map φ) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  rw [const_comp]
  rfl

/-! ### Isomorphisms onto the base -/

section Iso

variable {S : SSet.{u}} (q : S ⟶ NDelta.{u} n) [IsIso q]

/-- For an isomorphism `q` onto the base, any two maps into the simplicial set of composite
algebras of shape `I` are equal: there is only one algebra, and it has only identity maps. -/
theorem compositeAlg_iso_hom_ext (I : Fin n → SimplexCategory) (X : SSet.{u})
    (f g : X ⟶ (compositeAlg q I : SSet.{u})) : f = g := by
  ext Δ k
  have key : ∀ y : (compositeAlg q I : SSet.{u}).obj Δ,
      ((ihom (NDelta.over.{u} I)).map q).app Δ y.1 ∈
        (Subcomplex.ofSimplex (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj Δ :=
    fun y => y.2.1.1
  have h := eq_of_mem_ofSimplex_vertex _ (key (f.app Δ k)) (key (g.app Δ k))
  have h2 := congrArg (((ihom (NDelta.over.{u} I)).map (inv q)).app Δ) h
  simp only [← CategoryTheory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id] at h2
  exact Subtype.ext h2

/-- The vertex of the level `K` of the uple space of all maps to `S` given by the constant
chain at the map that lies over the projection from the nerve of the opposite of `Δⁿ_{/I}`. -/
noncomputable def isoVertex (K : Fin (n + 1) → SimplexCategory) :
    (((algAmbient n).obj S).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _
    (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} ((initFunctor n).obj K) ≫ inv q)))

/-- The structure maps of the uple space of all maps to `S` send the constant chains at the
maps over the projections to each other. -/
theorem map_isoVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') :
    (((algAmbient n).obj S).map f.op).app _ (isoVertex q K') = isoVertex q K := by
  have h1 : (((algAmbient n).obj S).map f.op).app _ (isoVertex q K') =
      homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
        SSet.const (homVertexEquiv _ _
          (NDelta.overProj.{u} ((initFunctor n).obj K') ≫ inv q)) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app
          S) := rfl
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  exact (congrArg (fun φ => stdSimplex.{u}.map (f (Fin.last n)) ≫ φ) (const_comp _ _)).trans
    (comp_const _ _)

/-- For an isomorphism `q` onto the base, the space of chains of composite algebras at the
level `K` is the point at the constant chain at the map over the projection. -/
theorem algLevel_iso_eq (K : Fin (n + 1) → SimplexCategory) :
    algLevel q ((initFunctor n).obj K) (K (Fin.last n)) =
      Subcomplex.ofSimplex (isoVertex q K) := by
  have ha : homVertexEquiv _ _ (NDelta.overProj.{u} ((initFunctor n).obj K) ≫ inv q) ∈
      (compositeAlg q ((initFunctor n).obj K)).obj (op ⦋0⦌) :=
    (homVertexEquiv_mem_compositeAlg_iff _ _ _).2 (isComposite_overProj_comp_inv q _)
  have hz : homVertexEquiv (stdSimplex.{u}.obj (K (Fin.last n))) _
      (SSet.const (⟨_, ha⟩ : (compositeAlg q ((initFunctor n).obj K) : SSet.{u}) _⦋0⦌)) ∈
      (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg q ((initFunctor n).obj K) : SSet.{u}))).obj (op ⦋0⦌) :=
    vertex_mem_core _ _
  refine le_antisymm ?_ ?_
  · rintro Δ _ ⟨s, rfl⟩
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    have hs : s = (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (compositeAlg q ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}).map
        (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ⟨_, hz⟩ := by
      apply Subtype.ext
      apply yonedaEquiv.symm.injective
      apply MonoidalClosed.uncurry_injective
      exact compositeAlg_iso_hom_ext q _ _ _ _
    rw [hs]
    rfl
  · exact (Subcomplex.ofSimplex_le_iff _ _).2 ⟨⟨_, hz⟩, rfl⟩

/-- For an isomorphism `q` onto the base, an infinity-category with `n` compatible tensor
products whose underlying infinity-category is a point, the uple space of composite algebras
is the constant uple space at the point. -/
theorem isAlgUple_const_point_of_isIso :
    IsAlgUple q (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) := by
  refine ⟨{ app := fun K => SSet.const (isoVertex q K.unop)
            naturality := fun K K' f => ?_ }, fun K => ⟨?_, ?_⟩⟩
  · refine (Category.id_comp _).trans ?_
    rw [const_comp]
    exact congrArg SSet.const (map_isoVertex q f.unop).symm
  · exact stdSimplex.isTerminalObj₀.mono_from _
  · exact (range_const_eq_ofSimplex _).trans (algLevel_iso_eq q K).symm

end Iso

/-! ### The identity of the base -/

/-- For the identity of the base, any two maps into the simplicial set of composite algebras
of shape `I` are equal: there is only one algebra, and it has only identity maps. -/
theorem compositeAlg_id_hom_ext (I : Fin n → SimplexCategory) (X : SSet.{u})
    (f g : X ⟶ (compositeAlg (𝟙 (NDelta.{u} n)) I : SSet.{u})) : f = g :=
  compositeAlg_iso_hom_ext _ I X f g

/-- The vertex of the level `K` of the uple space of all maps to the base given by the constant
chain at the projection from the nerve of the opposite of `Δⁿ_{/I}` to the base. -/
noncomputable def projVertex (K : Fin (n + 1) → SimplexCategory) :
    (((algAmbient n).obj (NDelta.{u} n)).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _
    (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} ((initFunctor n).obj K))))

/-- For the identity of the base, the constant chain at the map over the projection is the
constant chain at the projection. -/
theorem isoVertex_id (K : Fin (n + 1) → SimplexCategory) :
    isoVertex (𝟙 (NDelta.{u} n)) K = projVertex K := by
  unfold isoVertex projVertex
  rw [IsIso.inv_id, Category.comp_id]

/-- The structure maps of the uple space of all maps to the base send the constant chains at
the projections to each other. -/
theorem map_projVertex {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') :
    (((algAmbient n).obj (NDelta.{u} n)).map f.op).app _ (projVertex K') = projVertex K := by
  rw [← isoVertex_id, ← isoVertex_id]
  exact map_isoVertex _ f

/-- For the identity of the base, the space of chains of composite algebras at the level `K`
is the point at the constant chain at the projection. -/
theorem algLevel_id_eq (K : Fin (n + 1) → SimplexCategory) :
    algLevel (𝟙 (NDelta.{u} n)) ((initFunctor n).obj K) (K (Fin.last n)) =
      Subcomplex.ofSimplex (projVertex K) := by
  rw [← isoVertex_id]
  exact algLevel_iso_eq _ K

/-- A real example: for the identity of the base, the trivial infinity-category with `n`
compatible tensor products, the uple space of composite algebras is the constant uple space at
the point: there is exactly one algebra of each shape, it is composite, and it has only the
identity map. -/
theorem isAlgUple_id_const_point :
    IsAlgUple (𝟙 (NDelta.{u} n)) (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) :=
  isAlgUple_const_point_of_isIso _


end HigherCat
