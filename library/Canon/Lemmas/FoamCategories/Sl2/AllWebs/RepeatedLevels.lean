/-
Repeated levels of sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths

/-!
# Repeated levels

In the 2-category of all webs and foams a level that is repeated only stretches the web: repeating
it, and repeating it no longer, are inverse to each other.

* `FoamCat.Sl2.AllWebs.stretch_mul_shrink`, `FoamCat.Sl2.AllWebs.shrink_mul_stretch`: one level.
* `FoamCat.Sl2.AllWebs.exists_inverse_of_filter_eq`: **webs that differ by repeated levels are
  isomorphic**, by foams of degree zero.
-/

open PresentedBicategory
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {Z : Prop} {k : Type} [CommRing k] {x : Option Level}

/-- Two combinations of foams that send colourings to each other are inverse there. -/
theorem evaluation_mul_sub_one {K : Type*} [Field K] (y : Fin 2 → K) {σ τ : Cell} {s t : List Pair}
    (h₁ : evaluation y σ (single s 1) = single t 1)
    (h₂ : evaluation y τ (single t 1) = single s 1) :
    evaluation y (σ * τ - 1) (single s 1) = 0 := by
  rw [evaluation] at h₁ h₂ ⊢
  rw [map_sub, LinearMap.sub_apply, pathOp_mul, LinearMap.comp_apply, h₁, h₂, pathOp_one,
    LinearMap.id_apply, sub_self]

variable (Z k x) in
/-- A level is repeated, and then it no longer is. -/
theorem stretch_mul_shrink (u v : List Row) :
    foamCell x u .stretch v k * foamCell x u .shrink v k - 1 ∈ relations Z x (u ++ v) (u ++ v) := by
  refine .inl ⟨foamCell x u .stretch v * foamCell x u .shrink v - 1, ?_, ⟨0, ?_⟩, fun s hs => ?_,
    by rw [map_sub, map_mul, map_one, toRing_foamCell, toRing_foamCell]⟩
  · have h := mul_mem_cells (foamCell_mem_cells (z := x) (k := ℤ) u .stretch v)
      (foamCell_mem_cells u .shrink v)
    rw [List.append_nil] at h
    exact sub_mem h (one_mem_cells x _)
  · exact sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (foamCell_mem_homogeneousPart fun _ _ => rfl) (foamCell_mem_homogeneousPart fun _ _ => rfl))
        (zero_add 0)) one_mem_homogeneousPart
  · have hs' : IsPath fits rowStep x (u ++ [] ++ v) s := by rwa [List.append_nil]
    obtain ⟨b, c, d, rfl, hb, hd, hc, hrep⟩ := hs'.exists_context fun _ _ _ _ => fits_act
    obtain ⟨⟨c, rfl⟩, e, he, hfit⟩ := hc
    obtain rfl : c = e := by simpa using he
    exact evaluation_mul_sub_one oppositeVars
      ((evaluation_foamCell_of_isPath oppositeVars hs' hb hd (p := .stretch)
        fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..))
      ((evaluation_foamCell_of_isPath oppositeVars
        (hrep [0] [c, c] ⟨c, c, [], rfl, rowStep_zero_self hfit.2.1, c, rfl⟩ rfl rfl) hb hd
          (p := .shrink) fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..))

variable (Z k x) in
/-- A level is no longer repeated, and then it is again. -/
theorem shrink_mul_stretch (u v : List Row) :
    foamCell x u .shrink v k * foamCell x u .stretch v k - 1 ∈
      relations Z x (u ++ [0] ++ v) (u ++ [0] ++ v) := by
  refine .inl ⟨foamCell x u .shrink v * foamCell x u .stretch v - 1, ?_, ⟨0, ?_⟩, fun s hs => ?_,
    by rw [map_sub, map_mul, map_one, toRing_foamCell, toRing_foamCell]⟩
  · exact sub_mem (mul_mem_cells (foamCell_mem_cells u .shrink v) (foamCell_mem_cells u .stretch v))
      (one_mem_cells x _)
  · exact sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (foamCell_mem_homogeneousPart fun _ _ => rfl) (foamCell_mem_homogeneousPart fun _ _ => rfl))
        (zero_add 0)) one_mem_homogeneousPart
  · obtain ⟨b, c, d, rfl, hb, hd, hc, hrep⟩ := hs.exists_context fun _ _ _ _ => fits_act
    obtain ⟨⟨a, c, _, rfl, h, c', hc'⟩, -⟩ := hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
    obtain rfl := rowStep_zero h
    exact evaluation_mul_sub_one oppositeVars
      ((evaluation_foamCell_of_isPath oppositeVars hs hb hd (p := .shrink)
        fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..))
      ((evaluation_foamCell_of_isPath oppositeVars (hrep [] [a] ⟨a, rfl⟩ rfl rfl) hb hd
        (p := .stretch) fun h h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..))

variable (Z k x) in
/-- **Webs that differ by repeated levels are isomorphic**, by foams of degree zero. -/
theorem exists_inverse_of_filter_eq {u u' : List Row}
    (h : u.filter (· ≠ 0) = u'.filter (· ≠ 0)) :
    ∃ σ ∈ cells k Row.act Gen.reg Gen.dom Gen.cod x u u',
      ∃ τ ∈ cells k Row.act Gen.reg Gen.dom Gen.cod x u' u,
        σ ∈ PreCell.homogeneousPart k Gen.degree 0 ∧ τ ∈ PreCell.homogeneousPart k Gen.degree 0 ∧
          σ * τ - 1 ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) x u u ∧
            τ * σ - 1 ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) x u' u' := by
  let P : List Row → List Row → Prop := fun u u' =>
    ∃ σ ∈ cells k Row.act Gen.reg Gen.dom Gen.cod x u u',
      ∃ τ ∈ cells k Row.act Gen.reg Gen.dom Gen.cod x u' u,
        σ ∈ PreCell.homogeneousPart k Gen.degree 0 ∧ τ ∈ PreCell.homogeneousPart k Gen.degree 0 ∧
          σ * τ - 1 ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) x u u ∧
            τ * σ - 1 ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) x u' u'
  have hsymm : ∀ {u u'}, P u u' → P u' u := fun ⟨σ, hσ, τ, hτ, h₁, h₂, h₃, h₄⟩ =>
    ⟨τ, hτ, σ, hσ, h₂, h₁, h₄, h₃⟩
  have htrans : ∀ {u v w}, P u v → P v w → P u w := by
    rintro u v w ⟨σ, hσ, τ, hτ, h₁, h₂, h₃, h₄⟩ ⟨σ', hσ', τ', hτ', h₁', h₂', h₃', h₄'⟩
    refine ⟨σ * σ', mul_mem_cells hσ hσ', τ' * τ, mul_mem_cells hτ' hτ,
      mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h₁ h₁') (zero_add 0),
      mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h₂' h₂) (zero_add 0), ?_, ?_⟩
    · have e : σ * σ' * (τ' * τ) - 1 = σ * (σ' * τ' - 1) * τ + (σ * τ - 1) := by
        rw [mul_sub, sub_mul, mul_one, sub_add_sub_cancel]
        simp only [mul_assoc]
      rw [e]
      exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hσ h₃') hτ) h₃
    · have e : τ' * τ * (σ * σ') - 1 = τ' * (τ * σ - 1) * σ' + (τ' * σ' - 1) := by
        rw [mul_sub, sub_mul, mul_one, sub_add_sub_cancel]
        simp only [mul_assoc]
      rw [e]
      exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hτ' h₄) hσ') h₄'
  have hrefl : ∀ u, P u u := fun u => ⟨1, one_mem_cells x u, 1, one_mem_cells x u,
    one_mem_homogeneousPart, one_mem_homogeneousPart, by simp, by simp⟩
  have hstep : ∀ u v, P (u ++ 0 :: v) (u ++ v) := fun u v => by
    have h₁ := foamCell_mem_cells (z := x) (k := k) u .stretch v
    have h₂ := foamCell_mem_cells (z := x) (k := k) u .shrink v
    have h₃ := shrink_mul_stretch Z k x u v
    rw [List.append_nil] at h₁ h₂
    rw [List.append_assoc] at h₁ h₂ h₃
    exact ⟨_, h₂, _, h₁, foamCell_mem_homogeneousPart fun _ _ => rfl,
      foamCell_mem_homogeneousPart fun _ _ => rfl,
      mem_ideal_of_mem h₃ (sub_mem (mul_mem_cells h₂ h₁) (one_mem_cells x _)),
      mem_ideal_of_mem (stretch_mul_shrink Z k x u v)
        (sub_mem (mul_mem_cells h₁ h₂) (one_mem_cells x _))⟩
  have hfilter : ∀ v u, P (u ++ v) (u ++ v.filter (· ≠ 0)) := by
    intro v
    induction v with
    | nil => exact fun u => hrefl _
    | cons r v ih =>
      intro u
      by_cases hr : r = 0
      · subst hr
        simpa using htrans (hstep u v) (ih u)
      · simpa [hr] using ih (u ++ [r])
  exact htrans (hfilter u []) (h ▸ hsymm (hfilter u' []))

end FoamCat.Sl2.AllWebs
