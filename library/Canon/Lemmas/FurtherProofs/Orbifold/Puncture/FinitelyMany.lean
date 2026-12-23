/-
Finitely many bundles over a four-orbifold with conical points carry solutions of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExtendedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals

/-!
# Finitely many bundles with solutions

Near isolated points of the strata of a four-orbifold bubbles of small charge change the bundle.  A
regular datum has solutions of dimension zero on finitely many bundles which are the same on the
ends, as it has finitely many of them without these points.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.exists_areIsomorphicAlong`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Function TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ ι : Type} [Fintype κ] [Fintype ι]

namespace ModTwoSlice

variable {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C C₀ : Set M}
  {ν : ℕ} {P : Family F Unit} {β : Type} {T₁ : β → MetricFrame I M 4}
  {F₁ : ∀ i, QuaternionBundle (T₁ i)} {hF : ∀ i, (F₁ i).IsRelative F C₀}

/-- **Finitely many bundles** carry solutions of dimension zero: among infinitely many of them two
are isomorphic, by a gauge transformation far out. -/
theorem IsConical.exists_areIsomorphicAlong [Infinite β] (h : IsConical F W G N₀ q c r O C ν)
    (hν : 1 < ν) (hC₀ : IsClosed C₀) (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀) (hCC : C₀ ⊆ C)
    (hP : P.IsCylindrical W) (hPq : ∀ i, ∀ᶠ x in 𝓝 (q i), (P.metric ()).toFun x = 1)
    {hPC₀ : P.IsWithin C₀}
    (hPr : ∀ n, ((hF n).carryFamily hC₀ hPC₀).IsRegularBelow ((hF n).ends W hWC₀) C univ 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hPρ : P.IsWithin {x | ρ ≤ W.time x})
    (hFc : ∀ n i, (F₁ n).IsConeAt N₀.datum (q i) (c i) (r i))
    {x : β → ∀ k, (N k).datum.CriticalClass} {z : β → Unit × (M → FormSpace)}
    (hz : ∀ n, z n ∈ (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).solutions
      (((hF n).ends W hWC₀).ofDimension (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ())
        (x n) 0)) :
    ∃ m n, m ≠ n ∧ F.AreIsomorphicAlong {x | ρ ≤ W.time x} (F₁ m) (F₁ n) := by
  obtain ⟨K, T', F', W', j, p, hK, hCK₀, hj, h1⟩ := W.exists_puncture_of_isRelative h.injective
    h.isConeAt h.mem_iff (K := interior {x | (P.metric ()).toFun x = 1} ∩ Cᶜ)
      (fun i => inter_mem (interior_mem_nhds.2 (hPq i))
        (h.isClosed.isOpen_compl.mem_nhds (h.notMem i))) hC₀ hWC₀ fun i hi => h.notMem i (hCC hi)
  have hCK : Disjoint C K := disjoint_right.2 fun x hx => (hK hx).2
  choose T₁' F₁' hF' p₁ using fun n => h1 (hF n) (hFc n)
  replace p₁ := fun n => (p₁ n).some
  have := sigmaCompactSpace_quotient I O
  have hρC : {x | ρ ≤ W.time x} ⊆ C₀ := fun x hx => hWC₀ x (hρ.trans_le hx)
  have h0 (i : ι) := h.isLink.term_eq_zero
  have hN (k : κ) := (N k).isMorse
  -- the datum without the points
  obtain ⟨P', hP', hPS, hPc⟩ := p.exists_isPulled_of_isOpen h0
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous) (hCK₀.mono_left hρC) hPρ
      isOpen_interior (hK.trans inter_subset_left) fun _ => interior_subset
  replace hPc := hPc hP
  have hPS₀ (S : Set O) (hS : j ⁻¹' C₀ ⊆ S) := hPS S ((preimage_mono hρC).trans hS)
  have hC₀' := p.isClosed_outer hC₀
  have hPC₀' := hPS₀ (p.outer C₀) subset_union_left
  have hWC₀' := p.mem_outer hWC₀
  have h2 (n : β) : (p₁ n).IsPulled ((hF' n).carryFamily hC₀' hPC₀')
      ((hF n).carryFamily hC₀ hPC₀) :=
    hP'.carryFamily hC₀ hCK₀ hPC₀ hC₀' subset_union_left hPS₀ (hF n) (hF' n) (p₁ n)
  have hPn (n : β) := hP.carry_of_isRelative (hF n) hC₀ hPC₀ hWC₀
  have hPn' (n : β) := hPc.carry_of_isRelative (hF' n) hC₀' hPC₀' hWC₀'
  have hr (n : β) := (h2 n).isRegularBelow h0 (fun k => (hN k).isRegular) (fun _ => N₀.isRegular)
    (fun _ => h.isLink.subsingleton) h.exists_time_pos (hPn n) (hPn' n) hCK (fun S hS =>
      (hF' n).isWithin_carryFamily_of_isWithin hC₀' hPC₀' (hPS₀ S ((preimage_mono hCC).trans hS)))
        (hPr n)
  -- the solutions without the points
  choose s hs using fun n => (p₁ n).exists_pull_mem_withLimits h0
  obtain ⟨m, n, hmn, U, b, g, hU, hg, hA⟩ := Family.IsRegularBelow.exists_isBundleMap hC₀' hWC₀'
    (union_subset_union_left _ (preimage_mono hCC)) hr hPc h.hasIndexStep (zero_lt_one.trans hν)
      h.isSharp h.hasSignChart h.not_isClopenOnStrata
        (fun U hU hne => p.exists_pos_time h.exists_time_pos hU hne)
          (h.exists_time_pos_outer p hj).2 (Sum.rec hN fun _ => N₀.isMorse) hρ
            (hPS _ fun y hy => p.le_time hρ hy) (x := fun n => Sum.rec (x n) (s n))
              (z := fun n => ((), (p₁ n).pull (z n).2)) fun n => by
    obtain ⟨h3, h4, h5⟩ := hz n
    have hA := h3.isField.1
    exact ⟨((h2 n).isSolution_iff hA).2 h3, (hs n _ _ hA).1 h4, ((h2 n).hasDimension_iff h0
      (fun k => (hN k).isRegular) (fun _ => N₀.isRegular) h.exists_time_pos (hPn n) (hPn' n)
        contDiff_const h3 h4).2 h5⟩
  have hT := (hF m).isIdentification_frame.trans (hF n).isIdentification_frame.symm
  exact ⟨m, n, hmn, p.areIsomorphicAlong (p₁ m) (p₁ n) (by simpa using hT) (hz m).1.isField.1
    (hz n).1.isField.1 hU hρ hg hA⟩

end ModTwoSlice

end FurtherProofs.Orbifold
