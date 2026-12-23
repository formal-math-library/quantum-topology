import Canon.InfinityFoundations.CoCartesianFibrationCategory
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.Straightening.MarkedMapping

/-!
# The mapping complexes of the ∞-category of coCartesian fibrations

For coCartesian fibrations `X` and `Y` over `S` the mapping complex of
`InfinityFoundations.coCartesianFibrationCategory` is the marked mapping complex
`InfinityCat.Straightening.mapMarked`, for the coCartesian edges of `X`: an edge of maps over `S`
is invertible exactly when its components are coCartesian.  So the mapping complexes are Kan
complexes, and the coherent nerve is a quasicategory.

## Main results

* `InfinityCat.Straightening.mappingSpaceIso`.
* `InfinityCat.Straightening.kanComplex_coCartesianMappingSpace`.
* `InfinityCat.Straightening.quasicategory_coCartesianFibrationCategory`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite HomotopicalAlgebra SSet.modelCategoryQuillen InfinityFoundations

namespace InfinityCat.Straightening

variable {P Y S : SSet.{u}} {b : P ⟶ S} {q : Y ⟶ S}

/-- Every edge of a Kan complex is invertible. -/
theorem isInvertibleEdge_of_kan {Z : SSet.{u}} [KanComplex Z] {x y : Z _⦋0⦌} (f : Edge x y) :
    IsInvertibleEdge f := by
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_kanComplex f
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' f.edge) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The edges of the maps over the base that preserve marked edges are invertible. -/
theorem isInvertibleEdge_of_preservesMarked (hq : IsCoCartesianFibration q)
    {M : Set (P _⦋1⦌)} {h : (mapOver b q) _⦋1⦌} (hh : h ∈ (mapMarked b M q).obj _) :
    IsInvertibleEdge (Edge.mk' h) := by
  have := kanComplex_mapMarked (b := b) hq M
  exact isInvertibleEdge_of_edge_eq rfl
    ((isInvertibleEdge_of_kan (Edge.mk' (X := (mapMarked b M q : SSet.{u})) ⟨h, hh⟩)).map
      (mapMarked b M q).ι)

/-- The components of an invertible edge of maps over the base are coCartesian. -/
theorem isCoCartesianEdge_component_of_invertible (hq : IsCoCartesianFibration q)
    (h : (mapOver b q) _⦋1⦌) (hh : IsInvertibleEdge (Edge.mk' h)) (k : P _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h.1)) := by
  let Φ : mapOver b q ⟶ Y := lift (SSet.const k) (𝟙 _) ≫ mapOver.ev b q
  have hΦ : Φ.app _ h = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h.1) := rfl
  rw [← hΦ]
  refine isCoCartesianEdge_of_vertical_invertible hq ((Edge.mk' h).map Φ) (hh.map Φ)
    (s := b.app _ k) ?_
  change q.app _ (Φ.app _ h) = _
  have e : Φ ≫ q = SSet.const (b.app _ k) := by
    rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, const_comp]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app e _) h).trans ?_
  change S.map _ (b.app _ k) = S.map _ (b.app _ k)
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]

/-- A simplex of maps over the base preserves marked edges as soon as its vertices do and its
edges are invertible. -/
theorem preservesMarked_of_vertices_edges (hq : IsCoCartesianFibration q) {M : Set (P _⦋1⦌)}
    {n : SimplexCategoryᵒᵖ} (h : (mapOver b q).obj n)
    (hv : ∀ v : ⦋0⦌ ⟶ n.unop, ∀ e ∈ M, IsCoCartesianEdge q
      (((mapOver b q).map v.op h).1.app _ (e, (Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 _)))))
    (he : ∀ j : ⦋1⦌ ⟶ n.unop, IsInvertibleEdge (Edge.mk' ((mapOver b q).map j.op h))) :
    PreservesMarked M q h.1 := by
  rintro ⟨x, j⟩ hx
  let g := (mapOver b q).map (stdSimplex.objEquiv j).op h
  let i₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hval : ∀ (y : P _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌), g.1.app _ ((y, t) : (P ⊗ Δ[1]) _⦋1⦌) =
      h.1.app _ ((y, (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _ t) :
        (P ⊗ stdSimplex.obj n.unop) _⦋1⦌) := fun _ _ => rfl
  have hj : (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _ i₁ = j := by
    refine (stdSimplex.objEquiv (n := n.unop) (m := op ⦋1⦌)).injective ?_
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl))
  have hc := isCoCartesianEdge_component_of_invertible hq g (he _)
  -- the edge is the long side of a triangle of the cylinder
  let T : Y _⦋2⦌ := g.1.app _ ((P.σ 1 x, (Δ[1] : SSet.{u}).σ 0 i₁) : (P ⊗ Δ[1]) _⦋2⦌)
  have hT : ∀ i : Fin 3, Y.δ i T = g.1.app _
      ((P.δ i (P.σ 1 x), (Δ[1] : SSet.{u}).δ i ((Δ[1] : SSet.{u}).σ 0 i₁)) : (P ⊗ Δ[1]) _⦋1⦌) :=
    fun i => (δ_naturality_apply g.1 i _).symm
  have h₁ : Y.δ 1 T = h.1.app _ ((x, j) : (P ⊗ stdSimplex.obj n.unop) _⦋1⦌) := by
    have e : P.δ (1 : Fin 3) (P.σ 1 x) = x := δ_comp_σ_self_apply (n := 1) (1 : Fin 2) x
    rw [hT, e]
    refine (congrArg (fun t => g.1.app _ ((x, t) : (P ⊗ Δ[1]) _⦋1⦌))
      (δ_comp_σ_succ_apply (n := 1) 0 i₁)).trans ((hval x i₁).trans ?_)
    rw [hj]
  rw [← h₁]
  refine isCoCartesianEdge_long (p := q) hq T ?_ ?_
  · have e₁ : P.δ (2 : Fin 3) (P.σ 1 x) = x := δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) x
    have e₂ : (Δ[1] : SSet.{u}).δ (2 : Fin 3) ((Δ[1] : SSet.{u}).σ 0 i₁) =
        (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 i₁) :=
      δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) i₁
    rw [hT, e₁, e₂, hval]
    rcases hx with hx | ⟨z, rfl⟩
    · let v : ⦋0⦌ ⟶ n.unop := SimplexCategory.δ 1 ≫ stdSimplex.objEquiv j
      have h' := hv v x hx
      have e : h.1.app _ ((x, (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _
          ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 i₁))) :
            (P ⊗ stdSimplex.obj n.unop) _⦋1⦌) =
          ((mapOver b q).map v.op h).1.app _
            (x, (Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 _))) := by
        refine congrArg (fun t => h.1.app _ ((x, t) : (P ⊗ stdSimplex.obj n.unop) _⦋1⦌)) ?_
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i => ?_)))
        fin_cases i <;> rfl
      exact e ▸ h'
    · have e : h.1.app _ ((P.σ 0 z, (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _
          ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 i₁))) :
            (P ⊗ stdSimplex.obj n.unop) _⦋1⦌) =
          Y.σ 0 (h.1.app _ ((z, (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _
            ((Δ[1] : SSet.{u}).δ 1 i₁)) : (P ⊗ stdSimplex.obj n.unop) _⦋0⦌)) := by
        rw [σ_naturality_apply]
        exact σ_naturality_apply h.1 (0 : Fin 1) ((z, (SSet.stdSimplex.map (stdSimplex.objEquiv j)).app _
          ((Δ[1] : SSet.{u}).δ 1 i₁)) : (P ⊗ stdSimplex.obj n.unop) _⦋0⦌)
      exact e ▸ isCoCartesianEdge_degenerateEdge hq _
  · have e : g.1.app _ ((P.δ 0 (P.σ 1 x), (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 0 i₁)) :
        (P ⊗ Δ[1]) _⦋1⦌) =
        SSet.yonedaEquiv (lift (SSet.const (P.δ 0 x)) (𝟙 Δ[1]) ≫ g.1) := by
      rw [component_eq]
      refine congrArg (g.1.app _) (Prod.ext ?_ (δ_comp_σ_self_apply (n := 1) 0 i₁))
      refine (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl x).trans ?_
      change P.map _ (P.δ 0 x) = P.map _ (P.δ 0 x)
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    rw [hT, e]
    exact hc _

variable {A B : Over S}

/-- The image in the maps over the base of a vertex of the mapping complex is the map itself. -/
theorem homEquiv'_symm_left_app (v : (sHom A B) _⦋0⦌) (x : A.left _⦋1⦌) :
    ((homEquiv' A B).symm v).left.app _ x =
      ((overSHomIsoMapOver A B).hom.app _ v).1.app _
        ((x, (Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 _))) : (A.left ⊗ Δ[0]) _⦋1⦌) := by
  obtain ⟨f, rfl⟩ := (homEquiv' A B).surjective v
  rw [Equiv.symm_apply_apply]
  rfl

/-- **A simplex of maps over the base is in the mapping complex exactly when it preserves the
coCartesian edges as a simplex of the marked mapping complex.** -/
theorem mem_coCartesianMappingSpace_iff (hB : IsCoCartesianFibration B.hom)
    {n : SimplexCategoryᵒᵖ} (a : (sHom A B).obj n) :
    a ∈ (coCartesianMappingSpace A B).obj n ↔
      ((overSHomIsoMapOver A B).hom.app n a) ∈
        (mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom).obj n := by
  let ψ := (overSHomIsoMapOver A B).hom
  constructor
  · rintro ⟨he, hv⟩
    refine preservesMarked_of_vertices_edges hB _ (fun v e hx => ?_) fun j => ?_
    · have h := hv v e hx
      rw [homEquiv'_symm_left_app] at h
      rw [← NatTrans.naturality_apply ψ v.op a]
      exact h
    · exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply ψ j.op a) ((he j).map ψ)
  · intro h
    refine ⟨fun j => ?_, fun v e hx => ?_⟩
    · have h₁ := isInvertibleEdge_of_preservesMarked hB
        ((mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom).map j.op h)
      refine isInvertibleEdge_of_edge_eq ?_ (h₁.map (overSHomIsoMapOver A B).inv)
      change (overSHomIsoMapOver A B).inv.app _
        ((mapOver A.hom B.hom).map j.op (ψ.app n a)) = (sHom A B).map j.op a
      rw [← NatTrans.naturality_apply ψ j.op a]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (overSHomIsoMapOver A B).hom_inv_id _) _
    · have h' : PreservesMarked {e | IsCoCartesianEdge A.hom e} B.hom
          (ψ.app _ ((sHom A B).map v.op a)).1 := by
        change ψ.app _ ((sHom A B).map v.op a) ∈
          (mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom).obj _
        have e' : ψ.app _ ((sHom A B).map v.op a) =
            (mapOver A.hom B.hom).map v.op (ψ.app n a) := NatTrans.naturality_apply ψ v.op a
        rw [e']
        exact (mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom).map v.op h
      rw [homEquiv'_symm_left_app]
      exact h' _ (Or.inl hx)

/-- **The mapping complex of coCartesian fibrations is the marked mapping complex** for the
coCartesian edges. -/
noncomputable def mappingSpaceIso (A : Over S) (hB : IsCoCartesianFibration B.hom) :
    (coCartesianMappingSpace A B : SSet.{u}) ≅
      (mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom : SSet.{u}) where
  hom := Subcomplex.lift ((coCartesianMappingSpace A B).ι ≫ (overSHomIsoMapOver A B).hom) (by
    rintro n _ ⟨a, rfl⟩
    exact (mem_coCartesianMappingSpace_iff hB a.1).1 a.2)
  inv := Subcomplex.lift
    ((mapMarked A.hom {e | IsCoCartesianEdge A.hom e} B.hom).ι ≫ (overSHomIsoMapOver A B).inv) (by
    rintro n _ ⟨a, rfl⟩
    exact (mem_coCartesianMappingSpace_iff hB _).2
      ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (overSHomIsoMapOver A B).inv_hom_id n) a.1).symm ▸ a.2))
  hom_inv_id := by
    ext n a
    apply Subtype.ext
    change (overSHomIsoMapOver A B).inv.app n ((overSHomIsoMapOver A B).hom.app n a.1) = a.1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (overSHomIsoMapOver A B).hom_inv_id n) a.1
  inv_hom_id := by
    ext n a
    apply Subtype.ext
    change (overSHomIsoMapOver A B).hom.app n ((overSHomIsoMapOver A B).inv.app n a.1) = a.1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (overSHomIsoMapOver A B).inv_hom_id n) a.1

/-- **The mapping complexes of coCartesian fibrations are Kan complexes.** -/
theorem kanComplex_coCartesianMappingSpace (A : Over S) (hB : IsCoCartesianFibration B.hom) :
    KanComplex (coCartesianMappingSpace A B : SSet.{u}) := by
  have := kanComplex_mapMarked (b := A.hom) hB {e | IsCoCartesianEdge A.hom e}
  refine ⟨?_⟩
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff ?_).2 this.mem
  exact Arrow.isoMk (mappingSpaceIso A hB) (Iso.refl _) (Limits.terminal.hom_ext _ _)

/-- **The ∞-category of coCartesian fibrations over a simplicial set is a quasicategory.** -/
theorem quasicategory_coCartesianFibrationCategory (S : SSet.{u}) :
    Quasicategory (coCartesianFibrationCategory S) :=
  have : ∀ X Y : (coCartesianSubcategory S).Obj, KanComplex (SimplicialCategory.sHom X Y) :=
    fun X Y => kanComplex_coCartesianMappingSpace X.1 Y.2
  inferInstanceAs (Quasicategory (SimplicialNerve (coCartesianSubcategory S).Obj))

end InfinityCat.Straightening
