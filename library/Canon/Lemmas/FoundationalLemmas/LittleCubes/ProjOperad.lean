import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.RelativeProduct
import Canon.Lemmas.FoundationalLemmas.LittleCubes.InertLifts
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Quasicategory
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# The coherent nerve of little cubes is an infinity-operad

The map `InfinityCat.LittleCubesOperad.proj k` to the nerve of pointed finite sets is an
infinity-operad: inert maps have strictly coCartesian lifts, and `⟨n⟩` is the product of `n`
copies of `⟨1⟩` relative to the projection (Lurie, *Higher Algebra*, Proposition 2.1.1.27).

## Main results

* `FoundationalLemmas.LittleCubes.isInfinityOperad_proj`: `E_k` over `N(Fin_*)` is an
  infinity-operad.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat

noncomputable section

namespace FoundationalLemmas.LittleCubes

variable {k : ℕ}

/-- The spaces of morphisms of little cubes give Kan complexes. -/
theorem kanComplex_sHom (X Y : CubeFam k) : SSet.KanComplex (sHom X Y) :=
  TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))

/-- The projection sends the vertex of `⟨n⟩` to `⟨n⟩`. -/
theorem proj_vertex (n : ℕ) :
    (LittleCubesOperad.proj k).app (op ⦋0⦌) (LittleCubesOperad.vertex k n) = NFin.pt n :=
  ComposableArrows.ext₀ rfl

/-- The projection sends the edge of a morphism to its map of pointed sets. -/
theorem proj_edge {m n : ℕ} (f : pointedSet k m ⟶ pointedSet k n) :
    (LittleCubesOperad.proj k).app (op ⦋1⦌) (LittleCubesOperad.edge f) =
      ComposableArrows.mk₁ (C := FinPtd.{0}) ((CubeFam.indexFunctor k).map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor k) 1 _).trans
    (ComposableArrows.ext₁ rfl rfl
      (((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- An edge over a projection `ρ^i` out of the vertex of `⟨n⟩` is the edge of `single i c`. -/
theorem exists_eq_edge_single {n : ℕ} {i : Fin n} {e : (LittleCubesOperad k) _⦋1⦌}
    (he₁ : (LittleCubesOperad k).δ 1 e = LittleCubesOperad.vertex k n)
    (he₂ : (LittleCubesOperad.proj k).app (op ⦋1⦌) e = (NFin.rho.{0} n i).edge) :
    ∃ c, e = LittleCubesOperad.edge (single i c) := by
  obtain ⟨m, l, f, rfl⟩ := LittleCubesOperad.exists_eq_edge e
  obtain rfl : m = n :=
    LittleCubesOperad.bijective_vertex.1 ((LittleCubesOperad.δ_one_edge f).symm.trans he₁)
  have h := (proj_edge f).symm.trans he₂
  obtain rfl : l = 1 :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).card) h
  obtain ⟨c, rfl⟩ := exists_eq_single (show CubeFam.Hom.index f = FinPtd.rho.{0} m i from
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h))
  exact ⟨c, rfl⟩

/-- The edge of an inert lift is coCartesian. -/
theorem isCoCartesianEdge_inertHom {m n : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of n)
    (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (LittleCubesOperad.proj k)
      (LittleCubesOperad.edge (inertHom (k := k) α hα)) :=
  have := fun Z => kanComplex_sHom (pointedSet k m) Z
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (CubeFam.indexFunctor k)
    (CubeFam.isConstantOnEdges_indexFunctor k) (LittleCubesOperad.proj k) (fun _ _ => rfl)
    (inertHom α hα) (isStrictlyCoCartesian_inertHom α hα)

/-- Any family of edges over the projections exhibits `⟨n⟩` as a relative product. -/
theorem isRelativeProduct_single (n : ℕ) (c : Fin n → RectEmb k) :
    IsRelativeProduct (LittleCubesOperad.proj k) (LittleCubesOperad.vertex k n)
      fun i => LittleCubesOperad.edge (single i (c i)) := by
  have := kanComplex_sHom (k := k)
  refine CoherentNerve.isRelativeProduct_ofNerve (CubeFam.indexFunctor k)
    (CubeFam.isConstantOnEdges_indexFunctor k) (LittleCubesOperad.proj k) (fun _ _ => rfl)
    (X := pointedSet k n) (Y := fun _ => pointedSet k 1) (fun i => single i (RectEmb.id k))
    (fun i => single i (c i)) (fun i => ?_) existsUnique_comp_single
  rw [CubeFam.homEquiv'_eq, CubeFam.homEquiv'_eq]
  exact (FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (pointedSet k n ⟶ pointedSet k 1)) _ _).2 (joined_single i (c i))

/-- The coherent nerve of the little `k`-cubes over the nerve of pointed finite sets is an
infinity-operad. -/
theorem isInfinityOperad_proj (k : ℕ) : IsInfinityOperad (LittleCubesOperad.proj k) := by
  refine ⟨quasicategory_littleCubesOperad k, fun x g hi hg => ?_, fun n x e hx he => ?_,
    fun n c hc => ?_⟩
  · obtain ⟨m, rfl⟩ := LittleCubesOperad.bijective_vertex.2 x
    obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of m :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hg
    obtain ⟨l⟩ := b
    exact ⟨LittleCubesOperad.edge (inertHom α hi), LittleCubesOperad.δ_one_edge _,
      (proj_edge _).trans (congrArg ComposableArrows.mk₁ (index_inertHom α hi)),
      isCoCartesianEdge_inertHom α hi⟩
  · obtain ⟨m, rfl⟩ := LittleCubesOperad.bijective_vertex.2 x
    obtain rfl : m = n := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card)
      ((proj_vertex m).symm.trans hx)
    choose c hc using fun i => exists_eq_edge_single (he i).1 (he i).2.1
    obtain rfl : e = fun i => LittleCubesOperad.edge (single i (c i)) := funext hc
    exact isRelativeProduct_single m c
  · have hρ : ∀ i : Fin n, FinPtd.IsInert (FinPtd.rho.{0} n i) := fun i =>
      NFin.isInertEdge_rho n i
    refine ⟨LittleCubesOperad.vertex k n,
      fun i => LittleCubesOperad.edge (inertHom (FinPtd.rho.{0} n i) (hρ i)), proj_vertex n,
      fun i => ⟨LittleCubesOperad.δ_one_edge _, ?_,
        (proj_edge _).trans (congrArg ComposableArrows.mk₁ (index_inertHom _ (hρ i))),
        isCoCartesianEdge_inertHom _ (hρ i)⟩⟩
    obtain ⟨m, hm⟩ := LittleCubesOperad.bijective_vertex.2 (c i)
    obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card)
      ((proj_vertex m).symm.trans ((congrArg _ hm).trans (hc i)))
    exact (LittleCubesOperad.δ_zero_edge _).trans hm

end FoundationalLemmas.LittleCubes
