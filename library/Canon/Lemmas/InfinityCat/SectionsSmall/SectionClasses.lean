import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Small sets of classes of sections

Let `p : E ⟶ K` be an inner fibration of quasicategories, `K` with small sets of simplices and `E`
with small fillers.  A section of `p` can be moved along invertible edges over the vertices of `K`,
so sections with values isomorphic to members of given small sets are homotopic over `K`, through
homotopies with invertible edges, to members of one small set of sections.

See more: Lurie, *Higher topos theory*, Proposition 5.4.4.3.

## Main results

* `InfinityCat.exists_section_move`: moving a section along invertible edges at the vertices.
* `InfinityCat.exists_small_sections`: a small set of sections meeting every class.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {E K : SSet.{u}} {p : E ⟶ K}

/-- The simplices of the union of the vertices are the constant ones. -/
theorem mem_iSup_ofSimplex_vertex_iff {d : SimplexCategoryᵒᵖ} (b : K.obj d) :
    b ∈ (⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k).obj d ↔
      ∃ k, b = K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k := by
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff]
  exact exists_congr fun k => ⟨fun ⟨φ, h⟩ => h.symm.trans
    (congrArg (fun r : d.unop ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)),
      fun h => ⟨_, h.symm⟩⟩

/-- The vertex of a constant simplex. -/
theorem map_map_const_vertex {d : SimplexCategoryᵒᵖ} (v : (⦋0⦌ : SimplexCategory) ⟶ d.unop)
    (k : K _⦋0⦌) : K.map v.op (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k) = k := by
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (v ≫ _) (𝟙 _), op_id,
    Functor.map_id_apply]

/-- A map out of a product with the vertices of a simplicial set from simplices at the vertices. -/
theorem exists_hom_tensor_vertices {X : SSet.{u}} {Z : SSet.{u}} (c : K _⦋0⦌ → (Z ⟶ X)) :
    ∃ g : Z ⊗ (↑(⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k : K.Subcomplex) : SSet.{u}) ⟶ X,
      ∀ (d : SimplexCategoryᵒᵖ) (z : Z.obj d)
        (b : (↑(⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k : K.Subcomplex) : SSet.{u}).obj d) (k),
        b.1 = K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k → g.app d (z, b) = (c k).app d z := by
  refine ⟨{ app := fun d => TypeCat.ofHom fun x =>
              (c (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x.2.1)).app d x.1
            naturality := fun d d' φ => ?_ }, fun d z b k hk => ?_⟩
  · ext ⟨z, b⟩
    obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
    change (c (K.map (SimplexCategory.const ⦋0⦌ d'.unop 0).op (K.map φ b.1))).app d' (Z.map φ z) =
      X.map φ ((c (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b.1)).app d z)
    rw [NatTrans.naturality_apply, hk, map_map_const_vertex, ← Functor.map_comp_apply K φ,
      ← Quiver.Hom.op_unop φ, ← op_comp, map_map_const_vertex]
  · change (c (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b.1)).app d z = _
    rw [hk, map_map_const_vertex]

variable [Quasicategory E] [Quasicategory K] [InnerFibration p]

omit [Quasicategory E] in
/-- **A section moves along invertible edges at the vertices.** -/
theorem exists_section_move {s : K ⟶ E} (hs : s ≫ p = 𝟙 K) (c : K _⦋0⦌ → E _⦋1⦌)
    (hc₁ : ∀ k, E.δ 1 (c k) = s.app _ k) (hcp : ∀ k, p.app _ (c k) = K.σ 0 k)
    (hc : ∀ k, Nonempty (Edge.mk' (c k)).InvStruct) :
    ∃ H : Δ[1] ⊗ K ⟶ E, lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = s ∧
      H ≫ p = snd _ _ ∧
      ∀ k, SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ H) = c k := by
  let A : K.Subcomplex := ⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k
  have hA : ∀ b : K _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (mem_iSup_ofSimplex_vertex_iff b).2 ⟨b, by
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]⟩
  obtain ⟨g, hg⟩ := exists_hom_tensor_vertices (K := K) (X := E)
    fun k => SSet.yonedaEquiv.symm (c k)
  have hedge : ∀ k (hk : k ∈ A.obj (op ⦋0⦌)), SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u})) ⟨k, hk⟩) ≫ g) = c k := fun k hk => by
    rw [SSet.yonedaEquiv_comp]
    refine (hg (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) ((const (Y := (A : SSet.{u})) ⟨k, hk⟩).app _
      (SSet.yonedaEquiv (𝟙 _))) k ?_).trans (yonedaEquiv_symm_app_id (c k))
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
  obtain ⟨l, hlg, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA g s (snd _ _) (by
      ext d b
      obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
      refine (hg d _ b k hk).trans ?_
      change _ = s.app d b.1
      rw [hk, NatTrans.naturality_apply, ← hc₁ k]
      refine ((SSet.yonedaEquiv_symm_app_objEquiv_symm (x := c k)
        (SimplexCategory.const d.unop ⦋1⦌ 0))).trans ?_
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
      congr 3)
    (by
      ext d ⟨t, b⟩
      obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
      change p.app d (g.app d (t, b)) = b.1
      rw [hg d t b k hk, ← NatTrans.comp_app_apply, yonedaEquiv_symm_comp, hcp, hk]
      obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SimplicialObject.σ, ← Functor.map_comp_apply,
        ← op_comp]
      exact congrArg (fun r : d.unop ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _))
    (hs.trans (lift_snd _ _).symm)
    fun n b _ _ => by
      rw [hedge]
      exact isCoCartesianEdge_of_invStruct p (hc _)
  refine ⟨l, hl₀, hlp, fun k => ?_⟩
  rw [← hedge k (hA k), ← hlg, lift_whiskerLeft_assoc]
  refine congrArg (fun φ => SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) φ ≫ l)) ?_
  ext d t
  rfl

/-- **A small set of sections meets every class of sections with values near small sets.** -/
theorem exists_small_sections (hE : HasSmallFillers.{w} E) (hK : ∀ d, Small.{w} (K.obj d))
    (P : K _⦋0⦌ → Set (E _⦋0⦌)) [∀ k, Small.{w} (P k)] :
    ∃ R : Set (K ⟶ E), Small.{w} R ∧ (∀ r ∈ R, r ≫ p = 𝟙 K) ∧
      ∀ s : K ⟶ E, s ≫ p = 𝟙 K → (∀ k, s.app _ k ∈ P k) →
        ∃ r ∈ R, ∃ L : K ⊗ Δ[1] ⟶ E, ι₀ ≫ L = s ∧ ι₁ ≫ L = r ∧ L ≫ p = fst _ _ ∧
          ∀ k, Nonempty (Edge.mk' (homotopyTrace L k)).InvStruct := by
  let A : K.Subcomplex := ⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k
  have hA : ∀ b : K _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (mem_iSup_ofSimplex_vertex_iff b).2 ⟨b, by
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]⟩
  have := hK (op ⦋0⦌)
  let V := ∀ k : K _⦋0⦌, P k
  have hKf : HasSmallFillers.{w} K := hasSmallFillers_of_small hK
  let a : V → ((A : SSet.{u}) ⟶ E) := fun v =>
    { app := fun d => TypeCat.ofHom fun b => E.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (v (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op b.1)).1
      naturality := fun d d' φ => by
        ext b
        obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
        change E.map _ (v (K.map _ (K.map φ b.1))).1 = E.map φ (E.map _ (v _).1)
        rw [hk, map_map_const_vertex, ← Functor.map_comp_apply K φ, ← Quiver.Hom.op_unop φ,
          ← op_comp, map_map_const_vertex, ← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun r : d'.unop ⟶ ⦋0⦌ => E.map r.op _) (Subsingleton.elim _ _) }
  choose R hR hRp hRcov using fun v : V => exists_small_lifts (p := p) hE hKf hK A hA (a v) (𝟙 K)
  refine ⟨⋃ v, R v, small_iUnion _, ?_, fun s hs hv => ?_⟩
  · rintro r ⟨_, ⟨v, rfl⟩, hr⟩
    exact (hRp v r hr).2
  let v : V := fun k => ⟨s.app _ k, hv k⟩
  have hsv : A.ι ≫ s = a v := by
    ext d b
    obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
    change s.app d b.1 = E.map _ (s.app _ (K.map _ b.1))
    rw [hk, map_map_const_vertex, NatTrans.naturality_apply]
  obtain ⟨r, hr, L, L₀, L₁, LA, Lp⟩ := hRcov v s hsv hs
  refine ⟨r, Set.mem_iUnion.2 ⟨v, hr⟩, L, L₀, L₁, Lp.trans (Category.comp_id _), fun k => ?_⟩
  exact nonempty_invStruct_of_eq (homotopyTrace_of_rel LA (hA k))

end InfinityCat
