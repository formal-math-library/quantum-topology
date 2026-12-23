/-
The foam homology of the circle and of the curl.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSpan
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.PlainCircle
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle

/-!
# The foam homology of the circle and of the curl

Over a field a diagram of one circle without crossings has one line of homology in each of the
bidegrees `(0, 2 i + 1 - N)` with `i < N` and nothing else: the cups with `i` dots give the lines.
The drawn curl has the same homology, by the first Reidemeister move.

## Main results

* `FoamCat.IsPlainCircle.finrank_part`, `FoamCat.IsPlainCircle.subsingleton_part`: its homology.
* `FoamCat.DrawnExamples.finrank_part_curl`, `FoamCat.DrawnExamples.subsingleton_part_curl`: the
  homology of the curl.
-/

open GlFoam

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

namespace Crossingless

variable {k : Type} {D : DrawnDiagram}

/-- Without crossings the homology of a bidegree without chains at zero vanishes. -/
theorem eq_zero_of_mem_part [CommRing k] (h : D.numCrossings = 0) {p : ℤ × ℤ}
    (hb : p.1 = 0 → D.specialPart N ℤ k 0 p.2 = ⊥) {y : KhR N k D}
    (hy : y ∈ KhR.part N k D p) : y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨e⟩ := nonempty_homology_crossingless N k D h p.1 p.2
  suffices hp : D.specialPart N ℤ k p.1 p.2 = ⊥ by
    rw [show z = 0 from e.map_eq_zero_iff.1 (Subtype.ext
      ((Submodule.mem_bot k).1 (hp.le (e z).2))), map_zero]
  by_cases hp : p.1 = 0
  · rw [hp]
    exact hb hp
  · have := chain_subsingleton N ℤ D h hp
    suffices h0 : ∀ x : D.SpecialChain N ℤ k p.1, x = 0 from
      eq_bot_iff.2 fun x _ => (Submodule.mem_bot k).2 (h0 x)
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]

/-- Over a field the homology without crossings in a bidegree whose chains at zero lie on a line
lies on a line. -/
theorem exists_part_le [Field k] (h : D.numCrossings = 0) {p : ℤ × ℤ}
    {u : D.SpecialChain N ℤ k p.1} (hu : D.specialPart N ℤ k p.1 p.2 ≤ k ∙ u) :
    ∃ g ∈ KhR.part N k D p, KhR.part N k D p ≤ k ∙ g := by
  obtain ⟨e⟩ := nonempty_homology_crossingless N k D h p.1 p.2
  by_cases hmem : u ∈ D.specialPart N ℤ k p.1 p.2
  · refine ⟨KhR.of N k D p.1 p.2 (e.symm ⟨u, hmem⟩), LinearMap.mem_range_self _ _, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hu (e z).2)
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    rw [← map_smul]
    exact congrArg _ (e.injective (Subtype.ext (by simp [hc])))
  · refine ⟨0, zero_mem _, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hu (e z).2)
    obtain rfl : c = 0 := by
      by_contra hne
      refine hmem ?_
      rw [← inv_smul_smul₀ hne u, hc]
      exact Submodule.smul_mem _ _ (e z).2
    rw [show z = 0 from e.map_eq_zero_iff.1 (Subtype.ext (by rw [← hc, zero_smul]; rfl)), map_zero]
    exact zero_mem _

end Crossingless

/-- The map of homology keeps the bidegree up to its degree. -/
theorem homologyMap_of_mem {k : Type} [CommRing k] {D D' : DrawnDiagram} {d : ℤ}
    (F : GradedChainMap N D D' d) (p : ℤ × ℤ) (z : (D.specialHomology N ℤ k p.1 p.2 : Type)) :
    F.homologyMap k (KhR.of N k D p.1 p.2 z) ∈ KhR.part N k D' (p.1, p.2 + d) :=
  ⟨F.bidegreeMap k p.1 p.2 z, (F.homologyMap_of p.1 p.2 z).symm⟩

end FoamCat

namespace FoamCat.RoundCircle

variable {N : ℕ} {k : Type} [Field k]

/-- The homology of the empty link is one line, in the bidegree `(0, 0)`. -/
theorem exists_source_generator (N : ℕ) (k : Type) [Field k] :
    ∃ w ∈ KhR.part N k source.diagram (0, 0), w ≠ 0 ∧
      KhR.part N k source.diagram (0, 0) ≤ k ∙ w ∧
      ∀ p, p ≠ (0, 0) → ∀ y ∈ KhR.part N k source.diagram p, y = 0 := by
  show ∃ w ∈ KhR.part N k Witness.emptyDiagram (0, 0), w ≠ 0 ∧
      KhR.part N k Witness.emptyDiagram (0, 0) ≤ k ∙ w ∧
      ∀ p, p ≠ (0, 0) → ∀ y ∈ KhR.part N k Witness.emptyDiagram p, y = 0
  obtain ⟨u₀, hu₀⟩ := Crossingless.exists_specialPart_empty_le N k
  have h00 : Witness.emptyDiagram.specialPart N ℤ k ((0 : ℤ), (0 : ℤ)).1 ((0 : ℤ), (0 : ℤ)).2 ≤
      k ∙ u₀ := by
    have h := hu₀ 0
    rw [if_pos rfl] at h
    exact h
  have hnc : Witness.emptyDiagram.numCrossings = 0 := rfl
  obtain ⟨w, hw, hwle⟩ := Crossingless.exists_part_le (p := ((0 : ℤ), (0 : ℤ))) hnc h00
  refine ⟨w, hw, fun h => ?_, hwle, fun p hp y hy => ?_⟩
  · have hnt := Crossingless.nontrivial_empty N k
    obtain ⟨z, hz⟩ := exists_ne (0 : (Witness.emptyDiagram.specialHomology N ℤ k 0 0 : Type))
    have hz' := hwle (LinearMap.mem_range_self (KhR.of N k Witness.emptyDiagram 0 0) z)
    rw [h, Submodule.span_zero_singleton, Submodule.mem_bot] at hz'
    exact hz (KhR.of_injective 0 0 (hz'.trans (map_zero _).symm))
  · refine Crossingless.eq_zero_of_mem_part hnc (fun h1 => ?_) hy
    have h := hu₀ p.2
    rw [if_neg fun h2 => hp (Prod.ext h1 h2)] at h
    exact le_bot_iff.1 h

/-- The top line of the circle and the vanishing above it and off the degree `0`; a homogeneous
map onto the homology of the empty link of degree `1 - N` is not zero on the top line. -/
theorem exists_target_generator
    (F : GradedChainMap N target.diagram source.diagram (1 - (N : ℤ)))
    (hF : Function.Surjective (F.homologyMap k)) :
    ∃ g ∈ KhR.part N k target.diagram (0, (N : ℤ) - 1), F.homologyMap k g ≠ 0 ∧
      KhR.part N k target.diagram (0, (N : ℤ) - 1) ≤ k ∙ g ∧
      ∀ p : ℤ × ℤ, (p.1 ≠ 0 ∨ (N : ℤ) - 1 < p.2) →
        ∀ y ∈ KhR.part N k target.diagram p, y = 0 := by
  classical
  obtain ⟨w, -, hw0, -, hzero⟩ := exists_source_generator N k
  obtain ⟨x₀, hx₀⟩ := Crossingless.exists_specialPart_diamond_le N k ((N : ℤ) - 1)
  obtain ⟨g, hg, hgle⟩ := Crossingless.exists_part_le (N := N) (k := k) (D := target.diagram)
    (p := (0, (N : ℤ) - 1)) rfl (u := x₀) hx₀
  refine ⟨g, hg, fun h => ?_, hgle, fun p hp y hy => Crossingless.eq_zero_of_mem_part rfl (fun h1 =>
    Crossingless.specialPart_diamond_eq_bot N k fun i hi => by omega) hy⟩
  have hall : F.homologyMap k = 0 := KhR.hom_ext fun i j z => by
    rw [LinearMap.zero_apply]
    by_cases hp : i = 0 ∧ j = (N : ℤ) - 1
    · obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hgle (LinearMap.mem_range_self _ z))
      rw [← hc, map_smul, h, smul_zero]
    · refine hzero _ (fun hq => hp ?_) _ (homologyMap_of_mem F (i, j) z)
      simp only [Prod.mk.injEq] at hq
      exact ⟨hq.1, by omega⟩
  obtain ⟨v, hv⟩ := hF w
  exact hw0 (by rw [← hv, hall, LinearMap.zero_apply])

end FoamCat.RoundCircle

namespace FoamCat

variable {N : ℕ}

namespace Crossingless

/-- A space of homology of the circle is a line when it is not zero. -/
private theorem finrank_part_eq_one {k : Type} [Field k] {q : ℤ}
    {x : KhR N k (DrawnCurves.diamond true 1 one_pos)}
    (hx : x ∈ KhR.part N k (DrawnCurves.diamond true 1 one_pos) (0, q)) (h0 : x ≠ 0) :
    Module.finrank k (KhR.part N k (DrawnCurves.diamond true 1 one_pos) (0, q)) = 1 := by
  obtain ⟨u, hu⟩ := exists_specialPart_diamond_le N k q
  obtain ⟨g, -, hg⟩ := exists_part_le (N := N) (D := DrawnCurves.diamond true 1 one_pos)
    (p := ((0 : ℤ), q)) rfl hu
  have h : KhR.part N k (DrawnCurves.diamond true 1 one_pos) (0, q) = k ∙ x := by
    refine le_antisymm (hg.trans ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hg hx)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2
      ⟨c⁻¹, inv_smul_smul₀ (fun h => h0 (by rw [h, zero_smul])) g⟩)
  rw [h, finrank_span_singleton h0]

/-- The diamond has one line of homology in each of the bidegrees `(0, 2 i + 1 - N)`: the cup with
`i` dots carries the class of the empty link there. -/
theorem finrank_part_diamond (N : ℕ) (k : Type) [Field k] {i : ℕ} (hi : i < N) :
    Module.finrank k (KhR.part N k (DrawnCurves.diamond true 1 one_pos)
      (0, 2 * (i : ℤ) + 1 - N)) = 1 := by
  obtain ⟨F, hF⟩ := (exists_cup_cap_chainMaps N i).1
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1 - i)).2
  have h : (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id :=
    homologyMap_comp_eq_neg_id k F G (by omega) <| toFun_comp_eq_neg_id rfl rfl F G fun r s => by
      rw [hF, hG]
      exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
        (by omega) (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
        ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s)
  obtain ⟨w, ⟨z, rfl⟩, hw, -⟩ := RoundCircle.exists_source_generator N k
  have hm := homologyMap_of_mem F (0, 0) z
  rw [show (0 : ℤ) + (2 * (i : ℤ) - ((N : ℤ) - 1)) = 2 * (i : ℤ) + 1 - N by ring] at hm
  refine finrank_part_eq_one hm fun h0 => hw (neg_eq_zero.1 ?_)
  have h' := LinearMap.congr_fun h (KhR.of N k Witness.emptyDiagram 0 0 z)
  rwa [LinearMap.comp_apply, h0, map_zero, eq_comm] at h'

/-- The diamond has no other homology. -/
theorem part_diamond_eq_bot (N : ℕ) (k : Type) [CommRing k] {p : ℤ × ℤ}
    (hp : p.1 = 0 → ∀ i < N, p.2 ≠ 2 * (i : ℤ) + 1 - N) :
    KhR.part N k (DrawnCurves.diamond true 1 one_pos) p = ⊥ :=
  eq_bot_iff.2 fun _ hx => (Submodule.mem_bot k).2
    (eq_zero_of_mem_part rfl (fun h => specialPart_diamond_eq_bot N k (hp h)) hx)

end Crossingless

/-- Homotopy equivalent diagrams have equal homology. -/
theorem nonempty_part_equiv_of_homotopy {D D' : DrawnDiagram}
    (h : D.GradedHomotopyEquivalent N ℤ D') (k : Type) [CommRing k] (p : ℤ × ℤ) :
    Nonempty (KhR.part N k D p ≃ₗ[k] KhR.part N k D' p) := by
  obtain ⟨e⟩ := h.nonempty_specialHomology_equiv k p.1 p.2
  have h : ∀ D : DrawnDiagram, Nonempty ((D.specialHomology N ℤ k p.1 p.2 : Type) ≃ₗ[k]
      KhR.part N k D p) := fun D =>
    ⟨LinearEquiv.ofInjective (KhR.of N k D p.1 p.2) (KhR.of_injective p.1 p.2)⟩
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := And.intro (h D) (h D')
  exact ⟨(e₁.symm.trans e).trans e₂⟩

namespace IsPlainCircle

variable {D : DrawnDiagram}

/-- **The homology of a circle**: one line in each of the bidegrees `(0, 2 i + 1 - N)`. -/
theorem finrank_part (h : IsPlainCircle D) (k : Type) [Field k] {i : ℕ} (hi : i < N) :
    Module.finrank k (KhR.part N k D (0, 2 * (i : ℤ) + 1 - N)) = 1 := by
  obtain ⟨e⟩ := nonempty_part_equiv_of_homotopy (h.gradedHomotopyEquivalent diamond N) k
    (0, 2 * (i : ℤ) + 1 - N)
  exact e.finrank_eq.trans (Crossingless.finrank_part_diamond N k hi)

/-- A circle has no other homology. -/
theorem subsingleton_part (h : IsPlainCircle D) (k : Type) [CommRing k] {p : ℤ × ℤ}
    (hp : p.1 = 0 → ∀ i < N, p.2 ≠ 2 * (i : ℤ) + 1 - N) : Subsingleton (KhR.part N k D p) := by
  obtain ⟨e⟩ := nonempty_part_equiv_of_homotopy (h.gradedHomotopyEquivalent diamond N) k p
  rw [Crossingless.part_diamond_eq_bot N k hp] at e
  exact e.toEquiv.subsingleton

end IsPlainCircle

namespace DrawnExamples

open GlFoam.DrawnDiagram

/-- **The first move keeps homology**: the curl has that of the circle. -/
theorem nonempty_part_curl_equiv (hN : 2 ≤ N) (k : Type) [CommRing k] (p : ℤ × ℤ) :
    Nonempty (KhR.part N k curl.diagram p ≃ₗ[k] KhR.part N k RoundCircle.target.diagram p) := by
  obtain ⟨e⟩ := nonempty_part_equiv_of_homotopy
    (IsPlainCircle.diamond.gradedHomotopyEquivalent_curl hN) k p
  exact ⟨e.symm⟩

/-- **The homology of the curl**: one line in each of the bidegrees `(0, 2 i + 1 - N)`. -/
theorem finrank_part_curl (hN : 2 ≤ N) (k : Type) [Field k] {i : ℕ} (hi : i < N) :
    Module.finrank k (KhR.part N k curl.diagram (0, 2 * (i : ℤ) + 1 - N)) = 1 := by
  obtain ⟨e⟩ := nonempty_part_curl_equiv hN k (0, 2 * (i : ℤ) + 1 - N)
  exact e.finrank_eq.trans (Crossingless.finrank_part_diamond N k hi)

/-- The curl has no other homology. -/
theorem subsingleton_part_curl (hN : 2 ≤ N) (k : Type) [CommRing k] {p : ℤ × ℤ}
    (hp : p.1 = 0 → ∀ i < N, p.2 ≠ 2 * (i : ℤ) + 1 - N) :
    Subsingleton (KhR.part N k curl.diagram p) := by
  obtain ⟨e⟩ := nonempty_part_curl_equiv hN k p
  have : Subsingleton (KhR.part N k RoundCircle.target.diagram p) :=
    IsPlainCircle.diamond.subsingleton_part k hp
  exact e.toEquiv.subsingleton

end DrawnExamples

end FoamCat

end
