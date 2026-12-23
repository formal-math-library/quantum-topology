import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Targets of coCartesian edges

The targets of two coCartesian edges with one source over one edge of a quasicategory are
isomorphic in the homotopy category of the fibre.

## Main results

* `InfinityCat.IsCoCartesianFibration.nonempty_iso_of_isCoCartesianEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- CoCartesian edges with one source over one edge have isomorphic targets. -/
theorem IsCoCartesianFibration.nonempty_iso_of_isCoCartesianEdge [Quasicategory S]
    (hp : IsCoCartesianFibration p) {t : S _⦋0⦌} {x y : (fibre p t : SSet.{u}) _⦋0⦌}
    {e e' : X _⦋1⦌} (he : IsCoCartesianEdge p e) (he' : IsCoCartesianEdge p e')
    (hpe : p.app _ e' = p.app _ e) (h₁ : X.δ 1 e' = X.δ 1 e) (hx : X.δ 0 e = x.1)
    (hy : X.δ 0 e' = y.1) : Nonempty (SSet.hoObj x ≅ SSet.hoObj y) := by
  have : InnerFibration p := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hsym : ∀ a : X _⦋1⦌,
      (SSet.yonedaEquiv (n := ⦋1⦌)).symm a ≫ p = SSet.yonedaEquiv.symm (p.app _ a) := fun a =>
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  obtain ⟨c, c₀, c₁, cp, hc⟩ := hp.exists_invertible_between_ends (K := Δ[0])
    (snd _ _ ≫ SSet.yonedaEquiv.symm e) (snd _ _ ≫ SSet.yonedaEquiv.symm e')
    (by rw [Category.assoc, Category.assoc, hsym, hsym, hpe])
    (by rw [ι₀_snd_yonedaEquiv_symm, ι₀_snd_yonedaEquiv_symm, h₁])
    (fun k => by rw [component_snd_yonedaEquiv_symm]; exact he)
    (fun k => by rw [component_snd_yonedaEquiv_symm]; exact he')
  let k₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let d : X _⦋1⦌ := SSet.yonedaEquiv (lift (const k₀) (𝟙 Δ[1]) ≫ c)
  have hpt : p.app _ d = S.σ 0 t := by
    have hx' : p.app _ (X.δ 0 e) = t := by
      rw [hx]
      exact (vertex_mem_fibre_iff p t x.1).1 x.2
    rw [← SSet.yonedaEquiv_comp, Category.assoc, cp, component_fst_comp]
    refine congrArg (S.σ 0) (Eq.trans ?_ hx')
    rw [← Category.assoc, ι₁_snd_yonedaEquiv_symm, const_comp, const_app_vertex]
  have hd₁ : X.δ 1 d = x.1 := by
    refine Eq.trans ?_ hx
    rw [δ_one_component, c₀, ι₁_snd_yonedaEquiv_symm, const_app_vertex]
  have hd₀ : X.δ 0 d = y.1 := by
    refine Eq.trans ?_ hy
    rw [δ_zero_component, c₁, ι₁_snd_yonedaEquiv_symm, const_app_vertex]
  have hmem : d ∈ (fibre p t).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff t _).2 ⟨SimplexCategory.σ 0, hpt.symm⟩
  let f : Edge x y := Edge.mk ⟨d, hmem⟩ (Subtype.ext hd₁) (Subtype.ext hd₀)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre f
    (isCoCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' d)
      ((isInvertibleEdge_iff_edge _).1 (hc k₀)))
  exact ⟨{ hom := Truncated.HomotopyCategory.homMk f.toTruncated
           inv := Truncated.HomotopyCategory.homMk I.inv.toTruncated
           hom_inv_id := (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
             (Truncated.HomotopyCategory.homMk_id _)
           inv_hom_id := (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
             (Truncated.HomotopyCategory.homMk_id _) }⟩

end InfinityCat
