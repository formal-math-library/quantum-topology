import Canon.Lemmas.InfinityCat.SmallModel
import Canon.Lemmas.InfinityCat.TerminalObject

/-!
# Final vertices in quasicategories with small colimits and small fillers

Let `E` be a quasicategory with small colimits and small fillers.  A vertex `w` that receives an
edge from every vertex gives a strongly final vertex: the small model `J` of the full simplicial
subset on `w` has a colimit, and transformations from `J` to `w` deform into `J`.  Such a vertex
exists as soon as a small set of vertices `S` is reached by every vertex, in the sense that every
vertex is the colimit of a small diagram with a transformation to a diagram with vertices in
`S`: the colimit of the small model of `S` will do.

## Main results

* `InfinityCat.exists_isStronglyFinal_of_edges`: a weakly final vertex gives a final one.
* `InfinityCat.exists_isStronglyFinal_of_cover`: so does a small set of vertices that is reached
  by every vertex.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The simplices of a simplicial set that are degenerate on a vertex. -/
def constantSimplices (K : SSet.{u}) : K.Subcomplex where
  obj d := {x | ∃ k : K _⦋0⦌, K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k = x}
  map θ := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [← Functor.map_comp_apply]; rfl⟩

/-- Every vertex is a degenerate simplex on a vertex. -/
theorem mem_constantSimplices {K : SSet.{u}} (k : K _⦋0⦌) :
    k ∈ (constantSimplices K).obj (op ⦋0⦌) :=
  ⟨k, by simp [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]⟩

/-- The simplices degenerate on vertices go to those of a simplicial subset with the vertices of
the image. -/
theorem range_constantSimplices_le {K E : SSet.{u}} (f : K ⟶ E) (J : E.Subcomplex)
    (hf : ∀ k, f.app _ k ∈ J.obj (op ⦋0⦌)) :
    Subcomplex.range ((constantSimplices K).ι ≫ f) ≤ J := by
  rintro d _ ⟨⟨_, k, rfl⟩, rfl⟩
  exact (NatTrans.naturality_apply f _ k).symm ▸ J.map _ (hf k)

variable {E : SSet.{u}} [Quasicategory E]

/-- A vertex that receives an edge from every vertex of a quasicategory with small colimits and
small fillers gives a strongly final vertex. -/
theorem exists_isStronglyFinal_of_edges (hfill : HasSmallFillers.{w} E)
    (hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E)
    (w : E _⦋0⦌) (hw : ∀ x : E _⦋0⦌, Nonempty (Edge x w)) :
    ∃ u : E _⦋0⦌, IsStronglyFinal u := by
  obtain ⟨J, hJ, hJ₀, hmodel⟩ := hfill.exists_smallModel_of_vertices {w}
  obtain ⟨P, u, hP₀, hP⟩ := hcolim (J : SSet.{u}) hJ J.ι
  let k₀ : (J : SSet.{u}) _⦋0⦌ := ⟨w, (hJ₀ w).2 rfl⟩
  have hwJ : Subcomplex.range (SSet.const w : (J : SSet.{u}) ⟶ E) ≤ J := by
    rintro d _ ⟨y, rfl⟩
    exact J.map _ k₀.2
  refine ⟨u, isStronglyFinal_of_weaklyFinal (k₀ := k₀) (fun n => hcolim _ fun d =>
    Countable.toSmall _) hw hP hP₀ hP.choose rfl fun q hq₀ hq₁ => ?_⟩
  let A : ((J : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (⊥ : (J : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hend : ∀ d (b : (J : SSet.{u}).obj d) (i : Fin 2),
      ((b, endSimplex d i) : ((J : SSet.{u}) ⊗ Δ[1]).obj d) ∈ A.obj d := fun d b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hA : ∀ z, z ∈ A.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨g, hgJ, H, H₀, H₁, HA⟩ := hmodel _ A hA q (by
    rintro d _ ⟨⟨⟨b, t⟩, hbt⟩, rfl⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with ht | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (fun φ : (J : SSet.{u}) ⟶ E => φ.app d b) hq₀).symm ▸ b.2
      · exact (congrArg (fun φ : (J : SSet.{u}) ⟶ E => φ.app d b) hq₁).symm ▸ hwJ d ⟨b, rfl⟩
    · exact hb.elim)
  have hgA : A.ι ≫ g = A.ι ≫ q := RelHomotopic.comp_eq ⟨H, H₀, H₁, HA⟩
  have hg : ∀ d (b : (J : SSet.{u}).obj d) (i : Fin 2),
      g.app d (b, endSimplex d i) = q.app d (b, endSimplex d i) := fun d b i =>
    congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d ⟨_, hend d b i⟩) hgA
  refine ⟨Subcomplex.lift g hgJ, H, ?_, ?_, H₀, by rw [Subcomplex.lift_ι, H₁], ?_, ?_⟩
  · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp, ← hq₀]
    ext d b
    exact hg d b 0
  · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    refine Eq.trans ?_ hq₁
    ext d b
    exact hg d b 1
  · rw [← hq₀]
    ext d ⟨b, s⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨_, hend d b 0⟩, s)) HA
  · rw [← hq₁]
    ext d ⟨b, s⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨_, hend d b 1⟩, s)) HA

/-- A quasicategory with small colimits and small fillers has a strongly final vertex when every
vertex is the colimit of a small diagram with a transformation to a diagram with vertices in a
given small set. -/
theorem exists_isStronglyFinal_of_cover (hfill : HasSmallFillers.{w} E)
    (hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E)
    (S : Set (E _⦋0⦌)) [Small.{w} S]
    (hS : ∀ x : E _⦋0⦌, ∃ (K : SSet.{u}) (h T : K ⊗ Δ[1] ⟶ E), IsColimitCocone h x ∧
      ι₀ ≫ T = ι₀ ≫ h ∧ ∀ k, (ι₁ ≫ T).app _ k ∈ S) :
    ∃ u : E _⦋0⦌, IsStronglyFinal u := by
  obtain ⟨J, hJ, hJ₀, hmodel⟩ := hfill.exists_smallModel_of_vertices S
  obtain ⟨P, u, hP₀, hP⟩ := hcolim (J : SSet.{u}) hJ J.ι
  refine exists_isStronglyFinal_of_edges hfill hcolim u fun x => ?_
  obtain ⟨K, h, T, hh, hT₀, hT⟩ := hS x
  obtain ⟨g, hgJ, H, H₀, H₁, -⟩ := hmodel K (constantSimplices K) mem_constantSimplices (ι₁ ≫ T)
    (range_constantSimplices_le _ _ fun k => (hJ₀ _).2 (hT k))
  obtain ⟨G, hG₀, hG₁, -⟩ :=
    MapEdge.exists_cls_eq (MapEdge.cls T hT₀ rfl ≫ MapEdge.cls H H₀ H₁)
  exact exists_edge_colimit hP₀ hP.choose hh (Subcomplex.lift g hgJ) G hG₀
    (by rw [hG₁, Subcomplex.lift_ι])

end InfinityCat
