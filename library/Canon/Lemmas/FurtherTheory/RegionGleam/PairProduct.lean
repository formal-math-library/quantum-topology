/-
The product of the normal coordinates of short pushes.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.EdgeTransition
import Canon.Lemmas.FurtherTheory.RegionGleam.PairsNear

/-!
# The normal product of pairs

Over a compact part of the surface off the boundary and the singular points the product of the
normal coordinates of the pairs is, for short pushes, continuous and without zeros, and along a
segment its turning is the turning of two curves lifting the pairs.

## Main definitions

* `FurtherTheory.RegionGleam.pairProduct`: the product.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.eventually_pairProduct`: short pushes.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The product of the normal coordinates of a pair of points. -/
def pairProduct {E : Type*} (g : (Fin 4 → ℝ) → E) (π : Sym2 E) : ℂ :=
  Sym2.lift ⟨normalPair g, fun _ _ => mul_comm _ _⟩ π

/-- The product of a pair given by two points. -/
@[simp]
theorem pairProduct_mk {E : Type*} (g : (Fin 4 → ℝ) → E) (e e' : E) :
    pairProduct g s(e, e') = normalPair g e e' := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)}
  {P : (Fin k → ℝ) → ℝ → Sym2 E}

/-- The product of the normal coordinates is continuous on pairs of points of a patch. -/
theorem IsSidePatch.continuousOn_normalPair (h : IsSidePatch ω X g κ O) :
    ContinuousOn (fun p : E × E => normalPair g p.1 p.2)
      ((O ∩ W.space) ×ˢ (O ∩ W.space)) := by
  have hn : ContinuousOn (fun e => normalCoord (cubeCoord g e)) (O ∩ W.space) :=
    continuous_normalCoord.comp_continuousOn (h.continuousOn_coord.mono h.inter_subset_image)
  exact (hn.comp continuousOn_fst fun p hp => hp.1).mul
    (hn.comp continuousOn_snd fun p hp => hp.2)

/-- **Short pushes over a compact part off the boundary.**  Their points lie in given
neighbourhoods of the sheet, over the core and off the polyhedron, and the product of their normal
coordinates is continuous and without zeros. -/
theorem IsSheetChart.eventually_pairProduct (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) {A : Set (Fin k → ℝ)} (hA : IsCompact A)
    (hAN : A ⊆ N) (hAB : Disjoint A (C.boundary 2).space)
    (hP : ∀ z ∈ A, IsPushOffAt W.space X C.space (C.boundary 2).space f P z) {U : Set E}
    (hU : ∀ z ∈ A, U ∈ 𝓝[W.space] f z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ z ∈ A, ∀ e ∈ P z s, e ∈ U ∧ e ∉ X ∧ e ∈ O ∩ W.space ∩ coreRegion g κ) ∧
        ContinuousOn (fun z => pairProduct g (P z s)) A ∧
          (∀ z ∈ A, pairProduct g (P z s) ≠ 0) ∧
          ∀ z ∈ A, ∃ M ∈ 𝓝[A] z, ∃ α β : (Fin k → ℝ) → E,
            ContinuousOn α M ∧ ContinuousOn β M ∧ ∀ w ∈ M, P w s = s(α w, β w) := by
  have hAC : A ⊆ C.space := hAN.trans hc.subset
  have hev := eventually_pair_forall hA hAC hP
    (p := fun _ e => e ∈ U ∧ e ∈ O ∧ e ∈ coreRegion g κ) fun z hz => tendsto_snd.eventually
      (Eventually.and (hU z hz) (Eventually.and
        (mem_nhdsWithin_of_mem_nhds (hc.patch.isOpen.mem_nhds (hc.mem z (hAN hz)).1.1))
        (hc.coreRegion_mem_nhds h (hAN hz) (disjoint_left.1 hAB hz))))
  filter_upwards [hev, eventually_lifts hA hAC hP] with s hs hl
  have hmem : ∀ z ∈ A, ∀ e ∈ P z s, e ∈ U ∧ e ∉ X ∧ e ∈ O ∩ W.space ∩ coreRegion g κ :=
    fun z hz e he => by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hs z hz e he
      exact ⟨h1, fun hX => disjoint_left.1 hAB hz (h5.1 hX), ⟨h2, h4⟩, h3⟩
  refine ⟨hmem, continuousOn_pairFun (normalPair g) (fun e e' => mul_comm _ _)
    hc.patch.continuousOn_normalPair hl fun z hz e he => (hmem z hz e he).2.2.1,
    fun z hz => ?_, hl⟩
  obtain ⟨⟨e, e'⟩, he⟩ := Quot.exists_rep (P z s)
  have hez : P z s = s(e, e') := he.symm
  have hne : ∀ x ∈ P z s, normalCoord (cubeCoord g x) ≠ 0 := fun x hx => by
    obtain ⟨-, hX, hOW, hcore⟩ := hmem z hz x hx
    rw [← sideValue_eq_normalCoord hcore 1]
    exact hc.patch.sideValue_ne hOW hX abs_one
  rw [hez, pairProduct_mk]
  exact mul_ne_zero (hne e (hez ▸ Sym2.mem_mk_left e e')) (hne e' (hez ▸ Sym2.mem_mk_right e e'))

end FurtherTheory.RegionGleam

end
