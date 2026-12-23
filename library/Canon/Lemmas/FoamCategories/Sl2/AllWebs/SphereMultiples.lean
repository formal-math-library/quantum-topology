/-
Foams between all sl2 webs modulo the sphere with three dots.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CentralRelation
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths

/-!
# Foams modulo the sphere with three dots

If the sphere with three dots is set equal to zero, the combinations of foams between two webs that
vanish are its multiples, up to the relation of the universal construction.

* `FoamCat.Sl2.AllWebs.exists_sphere_mul`: **the multiples.**
-/

open CategoryTheory PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {z : Option Level} {u v : List Row} {σ : Cell}

/-- The sphere with three dots multiplies every colouring by the same number. -/
theorem evaluation_sphere {K : Type*} [Field K] (x : Fin 2 → K) {s : List Pair}
    (hs : IsPath fits rowStep z (u ++ v) s) :
    evaluation x (foamCell z u .sphere v) (single s 1) = single s (x 0 ^ 2) := by
  have hs' : IsPath fits rowStep z (u ++ [] ++ v) s := by rwa [List.append_nil]
  obtain ⟨b, c, d, rfl, hb, hd, -⟩ := hs'.exists_context fun _ _ _ _ => fits_act
  rw [evaluation_foamCell_of_isPath x hs' hb hd fun h _ _ => ⟨rfl, rfl, trivial⟩]
  exact embed_single ..

/-- **Foams modulo the sphere with three dots**: what vanishes in addition are its multiples. -/
theorem exists_sphere_mul
    (hσ : σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations True) z u v) :
    ∃ c ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v, σ - foamCell z u .sphere [] * c ∈
      ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z u v := by
  have e : ∀ (z : Option Level) (u : List Row),
      whisk ℤ u [] (foamCell z [] .sphere []) = foamCell z u .sphere [] := fun z u => by
    simpa using whisk_foamCell (z := z) (k := ℤ) u [] [] .sphere []
  have hcentral : ∀ (z : Option Level) (r : Row), whisk ℤ [r] [] (foamCell z [] .sphere []) -
      whisk ℤ [] [r] (foamCell (r.act z) [] .sphere []) ∈
        ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z [r] [r] := fun z r => by
    have e' : whisk ℤ [] [r] (foamCell (r.act z) [] .sphere []) = foamCell z [] .sphere [r] :=
      whisk_foamCell (z := z) [] [r] [] .sphere []
    rw [e, e']
    refine (mem_ideal_iff (d := 4) (sub_mem (foamCell_mem_cells [r] .sphere [])
      (foamCell_mem_cells [] .sphere [r])) (sub_mem (foamCell_mem_homogeneousPart fun _ _ => rfl)
        (foamCell_mem_homogeneousPart fun _ _ => rfl))).2 fun s hs => ?_
    have h₁ := evaluation_sphere (u := [r]) (v := []) oppositeVars hs
    have h₂ := evaluation_sphere (u := []) (v := [r]) oppositeVars hs
    rw [evaluation] at h₁ h₂ ⊢
    rw [map_sub, LinearMap.sub_apply, h₁, h₂, sub_self]
  have hR' : ∀ (z : Option Level) (u v : List Row) (ρ : Cell), ρ ∈ relations True z u v →
      ρ ∈ relations False z u v ∨ u = [] ∧ v = [] ∧ ρ = foamCell z [] .sphere [] := by
    rintro z u v ρ (h | ⟨-, h⟩)
    exacts [.inl (.inl h), .inr h]
  obtain ⟨c, hc, h⟩ := exists_of_mem_ideal_central
    (fun z => foamCell_mem_cells (z := z) [] .sphere []) hR' hcentral hσ
  exact ⟨c, hc, by rwa [e] at h⟩

end FoamCat.Sl2.AllWebs
