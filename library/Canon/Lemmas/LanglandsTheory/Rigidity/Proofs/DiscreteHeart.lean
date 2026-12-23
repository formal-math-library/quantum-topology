import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.LanglandsTheory.Rigidity.Proofs.DiscreteValues

/-!
# Values in the heart have discrete mapping spaces

The mapping spaces of a full subcomplex are those of the ambient quasicategory, so between
objects of the heart of a t-structure they are discrete.  Hence two maps with values in the heart
are naturally equivalent over a category as soon as they are so in the homotopy category.

## Main results

* `LanglandsTheory.exists_filler_mapSpace_fullSubcomplex`.
* `LanglandsTheory.areNaturallyEquivalentOver_of_tStructure`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace LanglandsTheory

variable {D : SSet.{u}}

/-- If the spheres of dimension at least one fill in the mapping spaces between members of a
class, they fill in those of the full subcomplex on the class. -/
theorem exists_filler_mapSpace_fullSubcomplex (Q : Set (D _⦋0⦌))
    (h : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ D.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ D.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)
    (x y : (InfinityCat.fullSubcomplex D Q : SSet.{u}) _⦋0⦌) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ (InfinityCat.fullSubcomplex D Q : SSet.{u}).mapSpace x y) :
    ∃ σ : Δ[n + 2] ⟶ (InfinityCat.fullSubcomplex D Q : SSet.{u}).mapSpace x y,
      ∂Δ[n + 2].ι ≫ σ = β := by
  let i := (InfinityCat.fullSubcomplex D Q).ι
  obtain ⟨σ, hσ⟩ := h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) _
    ((vertex_mem_fullSubcomplex_iff _).1 y.2) n (β ≫ mapSpaceMap i x y)
  have hend : ∀ (j : Fin 2) (p : D _⦋0⦌),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[n + 2]) ≫ mapSpace.arrows σ =
        SSet.const p → ∀ q : (Δ[n + 2] : SSet.{u}) _⦋0⦌,
      (mapSpace.arrows σ).app _ (stdSimplex.obj₀Equiv.symm j, q) = p := fun j p hp q =>
    (congrArg (fun a => (mapSpace.arrows σ).app _ (a, q)) (SSet.const_app_vertex
      (stdSimplex.obj₀Equiv.symm j : (Δ[1] : SSet.{u}) _⦋0⦌) q).symm).trans
      ((congrArg (fun φ : (Δ[n + 2] : SSet.{u}) ⟶ D => φ.app _ q) hp).trans
        (SSet.const_app_vertex _ _))
  have hr := range_le_fullSubcomplex (P := Q) (mapSpace.arrows σ) fun ⟨t, q⟩ => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · exact (hend 0 _ (mapSpace.lift_const_zero_comp_arrows σ) q).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 x.2
    · exact (hend 1 _ (mapSpace.lift_const_one_comp_arrows σ) q).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 y.2
  refine ⟨mapSpace.ofArrows (Subcomplex.lift _ hr) ?_ ?_, mapSpace.hom_ext ?_⟩
  · rw [← cancel_mono i, Category.assoc, Subcomplex.lift_ι, mapSpace.lift_const_zero_comp_arrows,
      const_comp]
    rfl
  · rw [← cancel_mono i, Category.assoc, Subcomplex.lift_ι, mapSpace.lift_const_one_comp_arrows,
      const_comp]
    rfl
  · rw [mapSpace.arrows_comp, mapSpace.arrows_ofArrows, ← cancel_mono i, Category.assoc,
      Subcomplex.lift_ι, ← mapSpace.arrows_comp, hσ]
    exact InfinityCat.arrows_comp_mapSpaceMap i β

variable {B : Type u} [Category.{v} B] {C D : SSet.{max u v}} [Quasicategory D]

/-- Two maps with values in the heart of a t-structure that are related, over the nerve of a
category, by vertical invertible edges, natural in the homotopy category, are naturally
equivalent over that base. -/
theorem areNaturallyEquivalentOver_of_tStructure (q : D ⟶ nerve B) {Cp Cn : Set (D _⦋0⦌)}
    (h : IsTStructure D Cp Cn) (F G : C ⟶ D) (hF : ∀ x, F.app _ x ∈ Cp ∩ Cn)
    (hG : ∀ x, G.app _ x ∈ Cp ∩ Cn) (hq : F ≫ q = G ≫ q)
    (e : ∀ x : C _⦋0⦌, Edge (F.app _ x) (G.app _ x))
    (hvert : ∀ x, q.app _ (e x).edge = (nerve B).σ 0 (q.app _ (F.app _ x)))
    (hinv : ∀ x, IsIso (HomotopyCategory.homMk (e x).toTruncated))
    (hnat : ∀ {x y : C _⦋0⦌} (a : Edge x y),
      HomotopyCategory.homMk (e x).toTruncated ≫ HomotopyCategory.homMk (a.map G).toTruncated =
        HomotopyCategory.homMk (a.map F).toTruncated ≫ HomotopyCategory.homMk (e y).toTruncated) :
    AreNaturallyEquivalentOver q F G :=
  areNaturallyEquivalentOver_of_discrete q (Cp ∩ Cn)
    (exists_filler_mapSpace_fullSubcomplex _ fun _ hx _ hy n β =>
      exists_filler_mapSpace_of_tStructure h hx.1 hy.2 n β) F G hF hG hq e hvert hinv hnat

end LanglandsTheory
