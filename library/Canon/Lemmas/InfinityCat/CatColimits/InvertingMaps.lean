import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# The space of maps that invert a class of edges

The maps from a simplicial set to an infinity-category that invert a class of edges span a union
of components of the core of the infinity-category of maps.  In every simplex of it the value at
an edge of the class over an edge of the simplex is invertible.

## Main definitions and results

* `InfinityCat.invertingMaps`: the space of maps.
* `InfinityCat.isInvertibleEdge_app_of_mem_invertingMaps`: the values of its simplices at edges
  of the class.
* `InfinityCat.mem_invertingVertices_iff_of_edge`: the maps joined by an invertible edge invert
  the class together.
* `InfinityCat.invertingRestrict`: restriction along a map that keeps the classes.
-/

universe w

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet
  CartesianMonoidalCategory MonoidalClosed

namespace InfinityCat

/-- Restriction of a simplex of maps is composition. -/
theorem pre_app_app {A A' B : SSet.{w}} (i : A ⟶ A') {d d' : SimplexCategoryᵒᵖ}
    (f : ((ihom A').obj B).obj d) (θ : d ⟶ d') (x : A.obj d') :
    (((pre i).app B).app d f).app d' θ x = f.app d' θ (i.app d' x) := by
  change f.app d' (θ ≫ 𝟙 d') (i.app d' x) = _
  rw [Category.comp_id]

open Truncated in
/-- In a quasicategory, with an invertible edge as last edge of a triangle the other two are
invertible together. -/
theorem isInvertibleEdge_δ_two_iff {E : SSet.{w}} [Quasicategory E] (t : E _⦋2⦌)
    (h₀ : E.IsInvertibleEdge (E.δ 0 t)) :
    E.IsInvertibleEdge (E.δ 2 t) ↔ E.IsInvertibleEdge (E.δ 1 t) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [h.d₀, SSet.isInvertibleEdge_iff_isIso_homMk] at h₀
  rw [h.d₂, h.d₁, SSet.isInvertibleEdge_iff_isIso_homMk, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk h.toTruncated]
  exact (isIso_comp_right_iff _ _).symm

open Truncated in
/-- In a quasicategory, with an invertible edge as first edge of a triangle the other two are
invertible together. -/
theorem isInvertibleEdge_δ_zero_iff {E : SSet.{w}} [Quasicategory E] (t : E _⦋2⦌)
    (h₂ : E.IsInvertibleEdge (E.δ 2 t)) :
    E.IsInvertibleEdge (E.δ 0 t) ↔ E.IsInvertibleEdge (E.δ 1 t) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [h.d₂, SSet.isInvertibleEdge_iff_isIso_homMk] at h₂
  rw [h.d₀, h.d₁, SSet.isInvertibleEdge_iff_isIso_homMk, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk h.toTruncated]
  exact (isIso_comp_left_iff _ _).symm

variable {A A' : SSet.{w}} (S : A _⦋1⦌ → Prop) (S' : A' _⦋1⦌ → Prop) (T : SSet.{w})

/-- The vertices of the maps that invert a class of edges. -/
def invertingVertices : Set (((ihom A).obj T) _⦋0⦌) :=
  {f | ∀ c : A _⦋1⦌, S c → T.IsInvertibleEdge (f.app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c)}

/-- The space of maps that invert a class of edges. -/
noncomputable def invertingMaps : ((ihom A).obj T).Subcomplex :=
  core _ ⊓ fullSubcomplex _ (invertingVertices S T)

variable {S S' T}

/-- The values of an edge of the core at an object are invertible. -/
theorem isInvertibleEdge_app_degenerate [Quasicategory T] 
    {e : ((ihom A).obj T) _⦋1⦌} (he : e ∈ (core ((ihom A).obj T)).obj _) (x : A _⦋0⦌) :
    T.IsInvertibleEdge (e.app _ (𝟙 _) (A.σ 0 x)) := by
  obtain ⟨I⟩ := (he (𝟙 _)).nonempty_invStruct
  refine cast (congrArg _ ?_) (LocalizationExistence.isInvertibleEdge_app (evalAt (K := A) T x)
    (show ((ihom A).obj T).IsInvertibleEdge e from ⟨I.ofEq (Functor.map_id_apply _ _ _)⟩))
  exact congrArg (fun z => e.app _ (𝟙 _) z)
    (congrArg (fun φ => A.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- The faces of the triangle that an edge of maps gives at an edge. -/
theorem δ_ev_σ (e : ((ihom A).obj T) _⦋1⦌) (c : A _⦋1⦌) {i j : Fin 2} {k : Fin 3}
    {c' : A _⦋1⦌} (hc : A.δ k (A.σ i c) = c') {ψ : (op ⦋1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌}
    (hψ : SimplexCategory.δ k ≫ SimplexCategory.σ j = ψ.unop) :
    T.δ k (((ihom.ev A).app T).app (op ⦋2⦌) (A.σ i c, ((ihom A).obj T).σ j e)) =
      e.app (op ⦋1⦌) ψ c' := by
  refine (δ_naturality_apply ((ihom.ev A).app T) k _).symm.trans ?_
  change (((ihom A).obj T).map (SimplexCategory.δ k).op
    (((ihom A).obj T).map (SimplexCategory.σ j).op e)).app (op ⦋1⦌) (𝟙 _) (A.δ k (A.σ i c)) = _
  rw [hc]
  exact congrArg (fun φ => e.app (op ⦋1⦌) φ c') (Quiver.Hom.unop_inj
    ((congrArg (𝟙 _ ≫ ·) hψ).trans (Category.id_comp _)))

/-- Along an invertible edge of maps that inverts an edge at its two ends: the value at the edge
over the edge of maps is invertible. -/
theorem isInvertibleEdge_app_edge [Quasicategory T] {e : ((ihom A).obj T) _⦋1⦌}
    (he : e ∈ (core ((ihom A).obj T)).obj _) (c : A _⦋1⦌)
    (h₀ : T.IsInvertibleEdge
      ((((ihom A).obj T).δ 0 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c)) :
    T.IsInvertibleEdge (e.app _ (𝟙 _) c) := by
  let t : T _⦋2⦌ := ((ihom.ev A).app T).app (op ⦋2⦌) (A.σ 0 c, ((ihom A).obj T).σ 1 e)
  have f₀ : T.δ 0 t = (((ihom A).obj T).δ 0 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c := by
    refine δ_ev_σ e c (SSet.δ_comp_σ_self_apply (S := A) (i := 0) c)
      (ψ := (SimplexCategory.δ (0 : Fin 2)).op ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ?_
    decide
  have f₁ : T.δ 1 t = e.app _ (𝟙 _) c := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_succ_apply (S := A) (i := 0) c) (ψ := 𝟙 _) (by decide)
  have f₂ : T.δ 2 t = e.app _ (𝟙 _) (A.σ 0 (A.δ 1 c)) := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_of_gt_apply (S := A) (i := 1) (j := 0) (by decide) c)
      (ψ := 𝟙 _) (by decide)
  rw [← f₁]
  refine (isInvertibleEdge_δ_two_iff t ?_).1 ?_
  · exact f₀ ▸ h₀
  · exact f₂ ▸ isInvertibleEdge_app_degenerate he _

/-- An edge of maps that is invertible and inverts an edge at its start inverts it at its end. -/
theorem isInvertibleEdge_app_target [Quasicategory T] {e : ((ihom A).obj T) _⦋1⦌}
    (he : e ∈ (core ((ihom A).obj T)).obj _) (c : A _⦋1⦌)
    (h₁ : T.IsInvertibleEdge
      ((((ihom A).obj T).δ 1 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c)) :
    T.IsInvertibleEdge
      ((((ihom A).obj T).δ 0 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c) := by
  let t : T _⦋2⦌ := ((ihom.ev A).app T).app (op ⦋2⦌) (A.σ 0 c, ((ihom A).obj T).σ 1 e)
  let s : T _⦋2⦌ := ((ihom.ev A).app T).app (op ⦋2⦌) (A.σ 1 c, ((ihom A).obj T).σ 0 e)
  have g₀ : T.δ 0 s = e.app _ (𝟙 _) (A.σ 0 (A.δ 0 c)) := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_of_le_apply (S := A) (i := 0) (j := 0) (by decide) c)
      (ψ := 𝟙 _) (by decide)
  have g₁ : T.δ 1 s = e.app _ (𝟙 _) c := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_self_apply (S := A) (i := 1) c) (ψ := 𝟙 _) (by decide)
  have g₂ : T.δ 2 s = (((ihom A).obj T).δ 1 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c := by
    refine δ_ev_σ e c (SSet.δ_comp_σ_succ_apply (S := A) (i := 1) c)
      (ψ := (SimplexCategory.δ (1 : Fin 2)).op ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ?_
    decide
  have hmid : T.IsInvertibleEdge (e.app _ (𝟙 _) c) := by
    rw [← g₁]
    refine (isInvertibleEdge_δ_two_iff s ?_).1 ?_
    · exact g₀ ▸ isInvertibleEdge_app_degenerate he _
    · exact g₂ ▸ h₁
  have f₀ : T.δ 0 t = (((ihom A).obj T).δ 0 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c := by
    refine δ_ev_σ e c (SSet.δ_comp_σ_self_apply (S := A) (i := 0) c)
      (ψ := (SimplexCategory.δ (0 : Fin 2)).op ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ?_
    decide
  have f₁ : T.δ 1 t = e.app _ (𝟙 _) c := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_succ_apply (S := A) (i := 0) c) (ψ := 𝟙 _) (by decide)
  have f₂ : T.δ 2 t = e.app _ (𝟙 _) (A.σ 0 (A.δ 1 c)) := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_of_gt_apply (S := A) (i := 1) (j := 0) (by decide) c)
      (ψ := 𝟙 _) (by decide)
  rw [← f₀]
  exact (isInvertibleEdge_δ_zero_iff t (f₂ ▸ isInvertibleEdge_app_degenerate he _)).2
    (f₁ ▸ hmid)

/-- An edge of maps that is invertible and inverts an edge at its end inverts it at its start. -/
theorem isInvertibleEdge_app_source [Quasicategory T] {e : ((ihom A).obj T) _⦋1⦌}
    (he : e ∈ (core ((ihom A).obj T)).obj _) (c : A _⦋1⦌)
    (h₀ : T.IsInvertibleEdge
      ((((ihom A).obj T).δ 0 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c)) :
    T.IsInvertibleEdge
      ((((ihom A).obj T).δ 1 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c) := by
  let s : T _⦋2⦌ := ((ihom.ev A).app T).app (op ⦋2⦌) (A.σ 1 c, ((ihom A).obj T).σ 0 e)
  have g₀ : T.δ 0 s = e.app _ (𝟙 _) (A.σ 0 (A.δ 0 c)) := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_of_le_apply (S := A) (i := 0) (j := 0) (by decide) c)
      (ψ := 𝟙 _) (by decide)
  have g₁ : T.δ 1 s = e.app _ (𝟙 _) c := by
    exact δ_ev_σ e c (SSet.δ_comp_σ_self_apply (S := A) (i := 1) c) (ψ := 𝟙 _) (by decide)
  have g₂ : T.δ 2 s = (((ihom A).obj T).δ 1 e).app _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c := by
    refine δ_ev_σ e c (SSet.δ_comp_σ_succ_apply (S := A) (i := 1) c)
      (ψ := (SimplexCategory.δ (1 : Fin 2)).op ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ?_
    decide
  rw [← g₂]
  exact (isInvertibleEdge_δ_two_iff s (g₀ ▸ isInvertibleEdge_app_degenerate he _)).2
    (g₁ ▸ isInvertibleEdge_app_edge he c h₀)

/-- An invertible edge of maps joins only maps that invert a class together. -/
theorem mem_invertingVertices_iff_of_edge [Quasicategory T] {e : ((ihom A).obj T) _⦋1⦌}
    (he : e ∈ (core _).obj _) :
    ((ihom A).obj T).δ 1 e ∈ invertingVertices S T ↔
      ((ihom A).obj T).δ 0 e ∈ invertingVertices S T :=
  ⟨fun h c hc => isInvertibleEdge_app_target he c (h c hc),
    fun h c hc => isInvertibleEdge_app_source he c (h c hc)⟩

/-- In a simplex of the space of maps the values at edges of the class over the edges of the
simplex are invertible. -/
theorem isInvertibleEdge_app_of_mem_invertingMaps [Quasicategory T] {d : SimplexCategoryᵒᵖ}
    {f : ((ihom A).obj T).obj d} (hf : f ∈ (invertingMaps S T).obj d)
    (θ : d ⟶ op ⦋1⦌) (c : A _⦋1⦌) (hc : S c) :
    T.IsInvertibleEdge (f.app _ θ c) := by
  have h := (invertingMaps S T).map θ hf
  have key := isInvertibleEdge_app_edge h.1 c (h.2 (SimplexCategory.δ (0 : Fin 2)) c hc)
  refine cast (congrArg T.IsInvertibleEdge ?_) key
  exact congrArg (fun φ => f.app _ φ c) (Category.comp_id θ)

variable (i : A' ⟶ A) (hi : ∀ c, S' c → S (i.app _ c))

include hi in
/-- Restriction along a map that keeps the classes keeps the vertices. -/
theorem pre_map_vertex_mem {d : SimplexCategoryᵒᵖ} (f : ((ihom A).obj T).obj d)
    (v : d ⟶ op ⦋0⦌) (hv : ((ihom A).obj T).map v f ∈ invertingVertices S T) :
    ((ihom A').obj T).map v (((pre i).app T).app d f) ∈ invertingVertices S' T := by
  intro c hc
  have h := hv _ (hi c hc)
  change T.IsInvertibleEdge ((((pre i).app T).app d f).app _
    (v ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) c)
  rw [pre_app_app]
  exact h

include hi in
/-- Restriction along a map that keeps the classes keeps the spaces of maps. -/
theorem pre_mem_invertingMaps {d : SimplexCategoryᵒᵖ} {f : ((ihom A).obj T).obj d}
    (hf : f ∈ (invertingMaps S T).obj d) :
    ((pre i).app T).app d f ∈ (invertingMaps S' T).obj d :=
  ⟨((coreMap ((pre i).app T)).app d ⟨f, hf.1⟩).2,
    fun v => pre_map_vertex_mem i hi f v.op (hf.2 v)⟩

/-- Restriction along a map that keeps the classes, on the spaces of maps. -/
noncomputable def invertingRestrict :
    (invertingMaps S T : SSet.{w}) ⟶ (invertingMaps S' T : SSet.{w}) :=
  Subcomplex.lift ((invertingMaps S T).ι ≫ (pre i).app T) (by
    rintro d _ ⟨f, rfl⟩
    exact pre_mem_invertingMaps i hi f.2)

/-- The values of a restricted simplex. -/
theorem invertingRestrict_app {d d' : SimplexCategoryᵒᵖ}
    (f : (invertingMaps S T : SSet.{w}).obj d) (θ : d ⟶ d') (x : A'.obj d') :
    ((invertingRestrict (S' := S') i hi).app d f).1.app d' θ x = f.1.app d' θ (i.app d' x) :=
  pre_app_app i f.1 θ x

end InfinityCat
