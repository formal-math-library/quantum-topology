/-
The vertices of a homotopy fibre product of simplicial sets.
-/
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The vertices of a homotopy fibre product

The vertices of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` are the triples of a
vertex `x` of `X`, a vertex `y` of `Y` and an edge of `Z` from `f x` to `g y`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.HomotopyFibreProductLemmas

variable {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The vertex of the homotopy fibre product given by two vertices and an edge between their
images. -/
noncomputable def vertexOfEdge (t : Σ (x : X _⦋0⦌) (y : Y _⦋0⦌), SSet.Edge (f.app _ x) (g.app _ y)) :
    (hoPullback f g) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.const t.1) (SSet.const t.2.1)
    (pathSpace.ofHom (SSet.yonedaEquiv.symm t.2.2.edge))
    (by rw [SSet.const_comp, pathSpace.ofHom_ev, intervalVertex_zero_comp_edge])
    (by rw [SSet.const_comp, pathSpace.ofHom_ev, intervalVertex_one_comp_edge]))

/-- The first projection of that vertex is the first of the two vertices. -/
theorem fst_vertexOfEdge (t : Σ (x : X _⦋0⦌) (y : Y _⦋0⦌), SSet.Edge (f.app _ x) (g.app _ y)) :
    (hoPullback.fst f g).app _ (vertexOfEdge f g t) = t.1 := by
  rw [vertexOfEdge, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]

/-- The second projection of that vertex is the second of the two vertices. -/
theorem snd_vertexOfEdge (t : Σ (x : X _⦋0⦌) (y : Y _⦋0⦌), SSet.Edge (f.app _ x) (g.app _ y)) :
    (hoPullback.snd f g).app _ (vertexOfEdge f g t) = t.2.1 := by
  rw [vertexOfEdge, ← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]

/-- A path of the path space determines the edge that it runs along. -/
theorem ofHom_injective : Function.Injective (pathSpace.ofHom (Z := Z)) := by
  intro γ γ' h
  have h' := MonoidalClosed.curry_injective h
  have e : CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[0] = 𝟙 _ := by simp
  rw [← Category.id_comp γ, ← Category.id_comp γ', ← e, Category.assoc, h', Category.assoc]

/-- A vertex of the homotopy fibre product is the same thing as a vertex of each factor and an edge
between their images. -/
theorem bijective_vertexOfEdge : Function.Bijective (vertexOfEdge f g) := by
  constructor
  · rintro ⟨x, y, e⟩ ⟨x', y', e'⟩ h
    obtain rfl : x = x' := by
      simpa only [fst_vertexOfEdge] using congrArg ((hoPullback.fst f g).app (op ⦋0⦌)) h
    obtain rfl : y = y' := by
      simpa only [snd_vertexOfEdge] using congrArg ((hoPullback.snd f g).app (op ⦋0⦌)) h
    have h' := congrArg (· ≫ hoPullback.path f g) (SSet.yonedaEquiv.injective h)
    simp only [hoPullback.mk_path] at h'
    obtain rfl : e = e' := SSet.Edge.ext (SSet.yonedaEquiv.symm.injective (ofHom_injective h'))
    rfl
  · intro v
    obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (SSet.yonedaEquiv.symm v ≫ hoPullback.path f g)
    have h₀ : SSet.const ((f.app _ ((hoPullback.fst f g).app _ v))) =
        SSet.stdSimplex.δ 1 ≫ γ := by
      rw [SSet.stdSimplex.δ_one_eq_const, ← pathSpace.ofHom_ev, hγ, Category.assoc,
        ← hoPullback.condition₀]
      exact SSet.yonedaEquiv.injective (by simp)
    have h₁ : SSet.const ((g.app _ ((hoPullback.snd f g).app _ v))) =
        SSet.stdSimplex.δ 0 ≫ γ := by
      rw [SSet.stdSimplex.δ_zero_eq_const, ← pathSpace.ofHom_ev, hγ, Category.assoc,
        ← hoPullback.condition₁]
      exact SSet.yonedaEquiv.injective (by simp)
    refine ⟨⟨_, _, SSet.Edge.mk (SSet.yonedaEquiv γ)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← h₀, SSet.yonedaEquiv_const])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← h₁, SSet.yonedaEquiv_const])⟩, ?_⟩
    refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext ?_ ?_ ?_)
    · simp only [vertexOfEdge, Equiv.symm_apply_apply, hoPullback.mk_fst]
      exact SSet.yonedaEquiv.injective (by simp)
    · simp only [vertexOfEdge, Equiv.symm_apply_apply, hoPullback.mk_snd]
      exact SSet.yonedaEquiv.injective (by simp)
    · simp only [vertexOfEdge, Equiv.symm_apply_apply, hoPullback.mk_path]
      exact (congrArg _ (SSet.yonedaEquiv.symm_apply_apply γ)).trans hγ

/-- The vertices of the homotopy fibre product of `f` and `g` are the triples of a vertex `x` of
`X`, a vertex `y` of `Y` and an edge of `Z` from `f x` to `g y`. -/
noncomputable def vertexEquiv : (hoPullback f g) _⦋0⦌ ≃
    Σ (x : X _⦋0⦌) (y : Y _⦋0⦌), SSet.Edge (f.app _ x) (g.app _ y) :=
  (Equiv.ofBijective _ (bijective_vertexOfEdge f g)).symm

/-- The two vertices listed in the triple of a vertex of the homotopy fibre product are its images
under the two projections. -/
theorem vertexEquiv_fst_snd (v : (hoPullback f g) _⦋0⦌) :
    (vertexEquiv f g v).1 = (hoPullback.fst f g).app _ v ∧
      (vertexEquiv f g v).2.1 = (hoPullback.snd f g).app _ v := by
  obtain ⟨t, rfl⟩ := (vertexEquiv f g).symm.surjective v
  rw [Equiv.apply_symm_apply]
  exact ⟨(fst_vertexOfEdge f g t).symm, (snd_vertexOfEdge f g t).symm⟩

end Published2.HomotopyFibreProductLemmas
