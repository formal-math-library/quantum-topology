import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Extending maps first to the vertices and then to the higher simplices

The degeneracies of the vertices of a simplicial set form a simplicial subset, and a map out of it
is a function on vertices.  So a lifting problem along any simplicial subset is solved by choosing
the missing vertices and then filling boundaries of simplices of positive dimension.

## Main results

* `InfinityCat.exists_extension_vertices`: a map on a simplicial subset extends to all vertices
  with prescribed values.
* `InfinityCat.exists_lift_of_vertices_and_boundaries`: the lifting criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable (K : SSet.{u})

/-- The degeneracies of the vertices of a simplicial set. -/
def vertexSkeleton : K.Subcomplex where
  obj d := {x | ∃ k : K _⦋0⦌, K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k = x}
  map {d d'} f := by
    rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [← Functor.map_comp_apply, show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ f =
      (SimplexCategory.const d'.unop ⦋0⦌ 0).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

variable {K}

/-- Every vertex lies in the skeleton. -/
theorem mem_vertexSkeleton (k : K _⦋0⦌) : k ∈ (vertexSkeleton K).obj (op ⦋0⦌) :=
  ⟨k, by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
    simp⟩

/-- A function on vertices is a map out of the skeleton of vertices. -/
theorem exists_hom_vertexSkeleton {Y : SSet.{u}} (f : K _⦋0⦌ → Y _⦋0⦌) :
    ∃ φ : (vertexSkeleton K : SSet.{u}) ⟶ Y,
      ∀ (d : SimplexCategoryᵒᵖ) (k : K _⦋0⦌)
        (h : K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k ∈ (vertexSkeleton K).obj d),
        φ.app d ⟨_, h⟩ = Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f k) := by
  -- the first vertex of a simplex of the skeleton
  let v : ∀ d : SimplexCategoryᵒᵖ, K.obj d → K _⦋0⦌ := fun d x =>
    K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x
  have hv : ∀ d k, v d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k) = k := fun d k => by
    simp only [v]
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 _ from
        Subsingleton.elim _ _, op_id]
    simp
  refine ⟨{ app := fun d => ↾fun x => Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (f (v d x.1))
            naturality := fun d d' g => ?_ }, fun d k h => ?_⟩
  · ext ⟨x, k, rfl⟩
    change Y.map _ (f (v d' (K.map g (K.map _ k)))) = Y.map g (Y.map _ (f (v d (K.map _ k))))
    rw [← Functor.map_comp_apply, show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ g =
      (SimplexCategory.const d'.unop ⦋0⦌ 0).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      hv, hv, ← Functor.map_comp_apply, show (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ g =
      (SimplexCategory.const d'.unop ⦋0⦌ 0).op from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  · change Y.map _ (f (v d _)) = _
    rw [hv]

/-- A simplex of the skeleton lies in a simplicial subset exactly when its vertex does. -/
theorem vertex_mem_of_mem (A : K.Subcomplex) {d : SimplexCategoryᵒᵖ} {k : K _⦋0⦌}
    (h : K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k ∈ A.obj d) :
    k ∈ A.obj (op ⦋0⦌) := by
  have h' := A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op h
  rwa [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 _ from
      Subsingleton.elim _ _, op_id, Functor.map_id_apply] at h'

/-- A map on a simplicial subset extends to the union with all vertices, with prescribed values
at the vertices that it does not have. -/
theorem exists_extension_vertices {E : SSet.{u}} (A : K.Subcomplex) (f : (A : SSet.{u}) ⟶ E)
    (g : K _⦋0⦌ → E _⦋0⦌) :
    ∃ f' : ((A ⊔ vertexSkeleton K : K.Subcomplex) : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE le_sup_left ≫ f' = f ∧
        ∀ (k : K _⦋0⦌) (h : k ∈ (A ⊔ vertexSkeleton K).obj (op ⦋0⦌)),
          k ∉ A.obj (op ⦋0⦌) → f'.app _ ⟨k, h⟩ = g k := by
  classical
  obtain ⟨φ, hφ⟩ := exists_hom_vertexSkeleton (K := K) (Y := E)
    fun k => if h : k ∈ A.obj (op ⦋0⦌) then f.app _ ⟨k, h⟩ else g k
  obtain ⟨F, hFA, hFV⟩ := exists_glue A (vertexSkeleton K) (A ⊔ vertexSkeleton K) le_rfl f φ
    fun d x hA hB => by
      have hB' := hB
      obtain ⟨k, rfl⟩ := hB
      have hk : k ∈ A.obj (op ⦋0⦌) := vertex_mem_of_mem A hA
      refine (congrArg (f.app d) (Subtype.ext rfl)).trans
        ((NatTrans.naturality_apply f (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, hk⟩).trans ?_)
      exact (congrArg _ (dif_pos hk).symm).trans (hφ d k hB').symm
  refine ⟨F, ?_, fun k h hk => ?_⟩
  · ext d x
    exact hFA d x.1 _ x.2
  · rw [hFV _ k h (mem_vertexSkeleton k)]
    have h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
    have := hφ (op ⦋0⦌) k (by rw [h0]; exact mem_vertexSkeleton k)
    simp only [h0, dif_neg hk] at this
    refine this.trans ?_
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- A lifting problem along a simplicial subset has a solution when the missing vertices can be
chosen in a set of allowed values and every boundary of a simplex of positive dimension, with
allowed vertices outside the subset, fills. -/
theorem exists_lift_of_vertices_and_boundaries {E S : SSet.{u}} (p : E ⟶ S) (A : K.Subcomplex)
    (f : (A : SSet.{u}) ⟶ E) (v : K ⟶ S) (hfv : f ≫ p = A.ι ≫ v)
    (g : K _⦋0⦌ → E _⦋0⦌) (hg : ∀ k, k ∉ A.obj (op ⦋0⦌) → p.app _ (g k) = v.app _ k)
    (hfill : ∀ (n : ℕ) (b : K _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) →
      ∀ a : (∂Δ[n + 1] : SSet.{u}) ⟶ E, a ≫ p = ∂Δ[n + 1].ι ≫ yonedaEquiv.symm b ≫ v →
        (∀ i : Fin (n + 2), (∀ h : K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b ∈ A.obj _,
            a.app _ (boundaryVertex n i) = f.app _ ⟨_, h⟩) ∧
          (K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b ∉ A.obj _ →
            a.app _ (boundaryVertex n i) = g (K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b))) →
        ∃ τ : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ τ = a ∧ τ ≫ p = yonedaEquiv.symm b ≫ v) :
    ∃ F : K ⟶ E, A.ι ≫ F = f ∧ F ≫ p = v ∧
      ∀ k, k ∉ A.obj (op ⦋0⦌) → F.app _ k = g k := by
  classical
  obtain ⟨f', hf', hfg⟩ := exists_extension_vertices A f g
  have hA : ∀ w : K _⦋0⦌, w ∈ (A ⊔ vertexSkeleton K).obj (op ⦋0⦌) := fun w =>
    Or.inr (mem_vertexSkeleton w)
  have hf'A : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d) (h : x ∈ (A ⊔ vertexSkeleton K).obj d)
      (h' : x ∈ A.obj d), f'.app d ⟨x, h⟩ = f.app d ⟨x, h'⟩ := fun d x h h' => by
    rw [← hf']
    rfl
  have hv' : f' ≫ p = (A ⊔ vertexSkeleton K).ι ≫ v := by
    ext d ⟨x, hx | ⟨k, rfl⟩⟩
    · refine (congrArg (p.app d) (hf'A d x (Or.inl hx) hx)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hfv d) ⟨x, hx⟩
    · have e : f'.app d ⟨_, Or.inr ⟨k, rfl⟩⟩ =
          E.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f'.app _ ⟨k, hA k⟩) :=
        (congrArg (f'.app d) (Subtype.ext rfl)).trans
          (NatTrans.naturality_apply f' (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, hA k⟩)
      refine (congrArg (p.app d) e).trans ((NatTrans.naturality_apply p _ _).trans
        ((congrArg _ ?_).trans (NatTrans.naturality_apply v _ _).symm))
      by_cases hk : k ∈ A.obj (op ⦋0⦌)
      · refine (congrArg _ (hf'A _ k _ hk)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hfv _) ⟨k, hk⟩
      · exact (congrArg _ (hfg k _ hk)).trans (hg k hk)
  obtain ⟨F, hF, hFv⟩ := SSet.EdgeExtension.exists_lift_of_boundaries p hA f' v hv'
    fun n b _ hb a ha hvert => hfill n b (fun h => hb (Or.inl h)) a ha fun i =>
      ⟨fun h => (hvert i).trans (hf'A _ _ _ h), fun h => (hvert i).trans (hfg _ _ h)⟩
  refine ⟨F, ?_, hFv, fun k hk => ?_⟩
  · rw [← hf', ← hF]
    rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) ⟨k, hA k⟩).trans (hfg k _ hk)

end InfinityCat
