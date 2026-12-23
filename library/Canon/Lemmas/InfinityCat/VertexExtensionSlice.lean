/-
Colimits in simplicial sets in which maps extend from the vertices.
-/
import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.VertexExtension

/-!
# Colimit cocones and extension from the vertices

In a simplicial set in which maps extend from the vertices every cocone is a colimit cocone.

* `InfinityCat.ExtendsFromVertices.isColimitCocone`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.ExtendsFromVertices

variable {C K : SSet.{u}}

/-- A boundary in the slice is filled: the apex and then the cylinder extend from their
vertices. -/
theorem isStronglyInitial_altSlice (hC : ExtendsFromVertices C) {p : K ⟶ C}
    (x : (altSlice p) _⦋0⦌) : IsStronglyInitial x := by
  intro n σ _
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨w, hw⟩ := hC (∂Δ[n + 1] : Subcomplex _).ι inferInstance (bijective_boundary_ι n) v
  let S : (K ⊗ Δ[n + 1]).Subcomplex := (⊥ : K.Subcomplex).unionProd ∂Δ[n + 1]
  have hS : ∀ d (q : (K ⊗ Δ[n + 1]).obj d), q ∈ S.obj d → q.2 ∈ (∂Δ[n + 1]).obj d :=
    fun d q hq ↦ ((Subcomplex.mem_unionProd_iff _ _ q).1 hq).resolve_right fun h ↦ h.elim
  let e : (S : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact hS d _ q.2))
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ p) (snd _ _ ≫ w)
    (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁, ← hw]; rfl)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (q : (K ⊗ Δ[n + 1]).obj d) (j : Fin 2),
      (q, endSimplex d j) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d q j ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨F, hF⟩ := hC (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι inferInstance
    ⟨fun _ _ h => Subtype.ext h, fun q => ⟨⟨q, (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (by simp [boundary_obj_eq_univ]))⟩, rfl⟩⟩ f
  have hF' : ∀ d q (hq : q ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      F.app d q = f.app d ⟨q, hq⟩ := fun d q hq ↦ congrArg (fun φ ↦ φ.app d ⟨q, hq⟩) hF
  refine ⟨altSlice.lift F w ?_ ?_, ?_⟩
  · ext d q
    exact (hF' d _ (hends d q 0)).trans (hf₀ d _ rfl)
  · ext d q
    exact (hF' d _ (hends d q 1)).trans (hf₁ d _ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨k, z⟩, c⟩
    have hk : (k, z.1) ∈ S.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl z.2)
    exact (hF' d ((k, z.1), c) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hk))).trans
      (hfG d _ hk)

/-- Every cocone is a colimit cocone. -/
theorem isColimitCocone (hC : ExtendsFromVertices C) {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ h = const x) : IsColimitCocone h x :=
  ⟨hx, hC.isStronglyInitial_altSlice _⟩

end InfinityCat.ExtendsFromVertices
