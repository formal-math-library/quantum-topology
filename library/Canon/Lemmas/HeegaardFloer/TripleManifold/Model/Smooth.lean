/-
The smooth four-manifold of a Heegaard triple, glued from open handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Identification
import Canon.Manifold.Orientation.ModelChange

/-!
# The smooth four-manifold of a triple

Open handlebodies of the three families of circles of a triple are glued to the four-manifold of the
triple.

## Main result

* `FloerAnalysis.TripleManifold.exists_isGluing_isTripleManifold`: the smooth four-manifold.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

/-- The rays through the vertices are the boundary points of the interval. -/
theorem projIcc_ray_mem_boundary_iff {t : ℂ} (ht : t ∈ triangle) {i : Fin 3}
    (hi : coord i t ∈ Ioo (-1) 1) :
    projIcc (0 : ℝ) 1 zero_le_one (ray i t) ∈ (𝓡∂ 1).boundary unitInterval ↔ t ∈ vertices := by
  have h0 := coord_add_coord_add_coord i t
  have h1 : 1 + coord i t ≠ 0 := by linarith [hi.1]
  have h2 := ray_mem_Icc (triangle_subset_largeTriangle ht) i
  have h3 : (⟨ray i t, h2⟩ : unitInterval) = ⊥ ↔ ray i t = 0 := Subtype.ext_iff
  have h4 : (⟨ray i t, h2⟩ : unitInterval) = ⊤ ↔ ray i t = 1 := Subtype.ext_iff
  rw [boundary_Icc, projIcc_of_mem _ h2, mem_vertices_iff ht i, mem_insert_iff, mem_singleton_iff,
    h3, h4, ray, div_eq_zero_iff, div_eq_one_iff_eq h1]
  simp only [h1, hi.2.ne, or_false, false_or]
  constructor <;> rintro (h | h)
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · exact .inl (by linarith)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- **Open handlebodies are glued to the four-manifold of the triple.** -/
theorem exists_isGluing_isTripleManifold [CompactSpace S]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (hoS : ∀ p, oS.toFun p = PlanarDomain.complexOrientation)
    {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] [∀ i, T2Space (V i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] [∀ i, IsManifold (𝓡 3) ∞ (V i)]
    {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {k : ∀ i, S × ℝ → V i}
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (![a, b, c] i) (k i)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
      (o : Manifold.Orientation (𝓡∂ 4) X) (j : ∀ i, unitInterval × V i → X) (f : ℂ × S → X)
      (ι : Fin 3 → S → handlebody d) (h : Space ι ≃ₜ X), IsGluing k j f ∧
        (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i)) ∧
        (∀ (t : triangle) p, h (Quot.mk _ (.inl (t, p))) = f (t, p)) ∧
        (∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves o (j i)) ∧
        (∀ (i : Fin 3) (t : side i), range (fun u => h (Quot.mk _ (.inr ⟨i, t, u⟩))) =
          (fun v => j i (projIcc 0 1 zero_le_one (ray i t), v)) '' (k i '' (univ ×ˢ Ioi 0))ᶜ) ∧
        IsTripleManifold a b c o h := by
  choose e ι hι hιg using fun i => exists_isHandlebodyOf (hV i)
  obtain ⟨X, _, _, _, o, j, f, hG, hj, hjo, hf⟩ := exists_isGluing oS
    (fun i => (hV i).isLocalDiffeomorph) (fun i => (hV i).injective) fun i => (hV i).preserves
  have hX : T2Space X :=
    hG.t2Space (fun i => (hV i).isOpenEmbedding) fun i => (hV i).isClosed_image_Ici
  obtain ⟨h, h₁, h₂⟩ := hG.exists_homeomorph (fun i => (hV i).isOpenEmbedding) hι
  have := compactSpace_space ι
  have hXc : CompactSpace X := h.compactSpace
  let Y := Manifold.ProdOverHalfSpace 3 X
  let E : X ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ Y := Manifold.ProdOverHalfSpace.diffeomorph 3 X ∞
  have hEj (i : Fin 3) : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ fun y => E (j i y) :=
    fun y => (hj i y).comp (𝓡∂ 4) Y (E.isLocalDiffeomorph _)
  have hb (i : Fin 3) (y : unitInterval × V i) :
      E (j i y) ∈ (𝓡∂ 4).boundary Y ↔ y.1 ∈ (𝓡∂ 1).boundary unitInterval := by
    have h3 : E (j i y) ∈ (𝓡∂ 4).boundary Y ↔
        y ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary (unitInterval × V i) := by
      rw [← IsLocalDiffeomorph.preimage_boundary (by simp) (hEj i)]
      rfl
    rw [h3, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Manifold.ProdOverHalfSpace.orientation 3 o, fun i y => E (j i y), fun q => E (f q), ι,
    h.trans E.toHomeomorph, ⟨fun i => E.toHomeomorph.isOpenEmbedding.comp (hG.isOpenEmbedding i),
      fun y => ?_, fun i q => congrArg E (hG.apply_end i q),
      fun i l x y hxy => hG.exists_toPlane_eq i l x y (E.injective hxy)⟩, hEj,
    fun t p => congrArg E (h₁ t p), fun i => (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      ((hj i).contMDiff.mdifferentiable (by simp))).2 (hjo i), fun i t => ?_, hιg, ?_, oS, hoS,
    fun q => ?_⟩
  · obtain ⟨x, rfl⟩ := E.surjective y
    obtain ⟨i, y, rfl⟩ := hG.exists_eq x
    exact ⟨i, y, rfl⟩
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(e i).symm u, ((e i).symm u).2, (congrArg E (h₂ i t u)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨e i ⟨v, hv⟩, (congrArg E (h₂ i t _)).trans ?_⟩
      rw [(e i).symm_apply_apply]
  · rintro ⟨⟨t, p⟩ | ⟨i, t, u⟩⟩
    · show E (h (Quot.mk _ (.inl (t, p)))) ∈ _ ↔ (t : ℂ) ∈ vertices
      obtain ⟨i, hi, hi'⟩ := exists_toPlane_ofPlane (q := ((t : ℂ), p)) t.2
      rw [h₁, ← hi, ← hG.apply_end, hb]
      exact projIcc_ray_mem_boundary_iff t.2 hi'
    · show E (h (Quot.mk _ (.inr ⟨i, t, u⟩))) ∈ _ ↔ (t : ℂ) ∈ vertices
      rw [h₂, hb]
      exact projIcc_ray_mem_boundary_iff t.2.1 (by simp [t.2.2])
  · have h3 : (fun q : openTriangle × S => (h.trans E.toHomeomorph)
        (Quot.mk _ (.inl (⟨q.1, interior_subset q.1.2⟩, q.2)))) =
        fun q => E ((f ∘ Prod.map Subtype.val id) q) := funext fun q => congrArg E (h₁ _ q.2)
    rw [h3]
    have h4 := hf (q.1, q.2) q.1.2
    have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : openTriangle → ℂ) q.1 :=
      contMDiff_subtype_val.mdifferentiable (n := 1) (by simp) _
    have h6 := h5.prodMap (mdifferentiableAt_id (I := 𝓘(ℝ, ℂ)) (x := q.2))
    refine (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ (h4.1.comp q h6)).2 ?_
    exact Manifold.Orientation.PreservesAt.comp (g := f) (f := Prod.map Subtype.val id) (x := q)
      h4.2 (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.restrictOpens_preserves _ _ _)
        (Manifold.Orientation.preservesAt_id _ _) h5 mdifferentiableAt_id) h4.1 h6

end FloerAnalysis.TripleManifold
