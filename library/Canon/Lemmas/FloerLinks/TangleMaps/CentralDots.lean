/-
Pieces with dots at centres of triangles.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.InnerDots
import Canon.Lemmas.FoamCategories.Reidemeister.DottedFoams

/-!
# Central dots

A dot at the centre of a triangle of a piece is on one facet of every foam with this triangle.  So a
piece with such dots is realised when its triangles are.

## Main definitions

* `FloerLinks.TangleMaps.HasCentralDots`: every dot is at the centre of a triangle.

## Main results

* `FloerLinks.TangleMaps.HasCentralDots.exists_isRealizedBy`: dots may be put on a foam.
-/

open GlFoam GlFoam.Triangulation FoamCat Set

namespace FloerLinks.TangleMaps

open Trace hiding Space

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {T S : LocalTerm N}

/-- Every dot is at the centre of a triangle of the piece. -/
def HasCentralDots (T : LocalTerm N) : Prop :=
  ∀ d ∈ T.dots, ∃ q ∈ T.pieces, d.1 = centre q.1

/-- The dots moved off the ends are central. -/
theorem hasCentralDots_innerTerm (hU : StrictConvex ℝ U) {W : FoamBetween Γ Γ'}
    (hW : T.IsRealizedBy U W) : HasCentralDots (innerTerm U T) := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  obtain ⟨k, rfl⟩ := List.get_of_mem ha
  obtain ⟨site, hsite, -⟩ := hW.2.2.2.2
  obtain ⟨t, ht, -, e⟩ := exists_innerPoint_eq hU hW ha (hsite k).1
  refine ⟨(W.vertex t, W.thickness (W.toFoam.facet t)), ?_, e⟩
  change _ ∈ T.pieces
  rw [hW.1]
  exact ⟨t, 0, ht, funext fun i => by rw [add_zero], rfl⟩

namespace HasCentralDots

/-- No dots are central. -/
theorem of_nil (h : T.dots = []) : HasCentralDots T := fun d hd => by simp [h] at hd

/-- A stack has central dots. -/
theorem stackTerm (hT : HasCentralDots T) (hS : HasCentralDots S) :
    HasCentralDots (stackTerm T S) := by
  intro d hd
  rcases List.mem_append.1 hd with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  · obtain ⟨q, hq, e⟩ := hT a ha
    refine ⟨_, Or.inl ⟨q, hq, rfl⟩, ?_⟩
    simp only [e, centre, lowerHalf, Fin.sum_univ_three]
    exact Prod.ext rfl (by simp; ring)
  · obtain ⟨q, hq, e⟩ := hS a ha
    refine ⟨_, Or.inr ⟨q, hq, rfl⟩, ?_⟩
    simp only [e, centre, upperHalf, Fin.sum_univ_three]
    exact Prod.ext rfl (by simp; ring)

/-- Central dots of a realised piece lie strictly between the ends. -/
theorem hasInnerDots (hd : HasCentralDots T) (hU : StrictConvex ℝ U) {W : FoamBetween Γ Γ'}
    (hW : T.IsRealizedBy U W) : HasInnerDots T := by
  intro d h
  obtain ⟨q, hq, e⟩ := hd d h
  rw [hW.1] at hq
  obtain ⟨t, r, ht, hq, -⟩ := hq
  rw [e, hq, centre_rotate]
  exact (centre_mem_interior hU W ht).2

/-- **Central dots may be put on a foam.** -/
theorem exists_isRealizedBy (hd : HasCentralDots T) (hU : StrictConvex ℝ U)
    {W : FoamBetween Γ Γ'} (hW : LocalTerm.IsRealizedBy ((1, T.pieces, []) : LocalTerm N) U W) :
    ∃ V : FoamBetween Γ Γ', T.IsRealizedBy U V := by
  have key : ∀ k : Fin T.dots.length, ∃ t, (∀ i, (W.vertex t i).1 ∈ U) ∧
      T.dots[k].1 = centre (W.vertex t) := fun k => by
    obtain ⟨q, hq, e⟩ := hd _ (List.getElem_mem k.2)
    rw [show T.pieces = _ from hW.1] at hq
    obtain ⟨t, r, ht, hq, -⟩ := hq
    exact ⟨t, ht, e.trans (by rw [hq, centre_rotate])⟩
  choose t ht e using key
  refine ⟨dotted W T.dots fun k => W.toFoam.facet (t k), hW.1, hW.2.1, hW.2.2.1, fun d h => ?_,
    hasDots_dotted _ _ _ fun k => ?_⟩
  · obtain ⟨k, rfl⟩ := List.get_of_mem h
    exact (congrArg (fun x : (ℝ × ℝ) × ℝ => x.1) (e k)).symm ▸ (centre_mem_interior hU W (ht k)).1
  · rw [e k]
    refine ⟨mem_iUnion.2 ⟨t k, inner_subset_hull _ (centre_mem_inner W.vertex _)⟩, fun t' h => ?_⟩
    rw [(IsSpatial.of_isEmbedded W.embedded).inner_inj (centre_mem_inner W.vertex _) h]

end HasCentralDots

end FloerLinks.TangleMaps
