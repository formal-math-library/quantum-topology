/-
The multiplicities in the Seifert invariants of a fibration.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Manifold3.SeifertInvariants

/-!
# The multiplicities of a Seifert symbol

The first entries of the pairs of a Seifert invariant are the multiplicities of the exceptional
fibres, so they can be read from any disjoint tubes whose cores include all exceptional fibres.

## Main results

* `FurtherTheory.map_fst_pairs_eq`
-/

open Manifold3 Manifold3.SeifertFibration Set
open scoped Manifold

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

open Classical in
/-- The multiplicities of disjoint tubes around all exceptional fibres are, without the ones, those
of the fibres that are not regular. -/
private theorem exists_finset_alpha {m : Quotient S.fibres → ℕ}
    (hm : ∀ V : S.FibredTube, V.α = m (S.fibreMk V.centre)) {ι : Type*} [Fintype ι]
    {V : ι → S.FibredTube}
    (hV : Pairwise fun i k => Disjoint (range (V i).toFun) (range (V k).toFun))
    (hreg : ∀ x, (∀ i, x ∉ (V i).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1) :
    ∃ E : Finset (Quotient S.fibres), (∀ b, b ∈ E ↔ m b ≠ 1) ∧
      (Finset.univ.val.map fun i => (V i).α).filter (· ≠ 1) = E.val.map m := by
  have hinj : Function.Injective fun i => S.fibreMk (V i).centre := fun i k h => by
    by_contra hne
    exact disjoint_left.1 (hV hne) (mem_range_self _)
      ((V k).mem_range_of_rel _ _ (S.fibreMk_eq_iff.1 h.symm) (mem_range_self _))
  refine ⟨(Finset.univ.map ⟨_, hinj⟩).filter fun b => m b ≠ 1, fun b => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, and_iff_right_iff_imp]
    intro hb
    by_contra! hne
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨W, hx, hW⟩ := hreg x fun i hi => hne i ((V i).mem_core_iff.1 hi).symm
    exact hb (by rw [W.mem_core_iff.1 hx, ← hm, hW])
  · rw [Finset.filter_val, Finset.map_val, Multiset.filter_map, Multiset.filter_map,
      Multiset.map_map]
    simp only [Function.Embedding.coeFn_mk, Function.comp_def, hm]

/-- **The multiplicities of a Seifert symbol** are those of any disjoint tubes whose cores include
all exceptional fibres, without the ones. -/
theorem map_fst_pairs_eq [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {I : SeifertSymbol} (h : S.HasInvariants o I)
    {ι : Type*} [Fintype ι] {V : ι → S.FibredTube}
    (hV : Pairwise fun i k => Disjoint (range (V i).toFun) (range (V k).toFun))
    (hreg : ∀ x, (∀ i, x ∉ (V i).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1) :
    I.pairs.map Prod.fst = (Finset.univ.val.map fun i => (V i).α).filter (· ≠ 1) := by
  classical
  obtain ⟨-, r, V', σ, β, hV', -, -, -, -, hpairs⟩ := h
  let m : Quotient S.fibres → ℕ := fun b =>
    if hb : ∃ W : S.FibredTube, S.fibreMk W.centre = b then hb.choose.α else 1
  have hm : ∀ W : S.FibredTube, W.α = m (S.fibreMk W.centre) := fun W => by
    have hb : ∃ W' : S.FibredTube, S.fibreMk W'.centre = S.fibreMk W.centre := ⟨W, rfl⟩
    obtain ⟨j, hj, hj0⟩ := W.exists_isTubeChart
    obtain ⟨k, hk, hk0⟩ := hb.choose.exists_isTubeChart
    rw [show m _ = hb.choose.α from dif_pos hb]
    exact hj.multiplicity_eq hk (hj0.trans (hb.choose_spec.symm.trans hk0.symm))
  obtain ⟨E, hE, hα⟩ := exists_finset_alpha hm hV hreg
  obtain ⟨E', hE', hα'⟩ := exists_finset_alpha hm
    (V := fun i : Fin r => V' i.succ) (fun i k hik => hV'.1 ((Fin.succ_injective r).ne hik))
    (FurtherNotions.exists_regular_of_isTubeSystem hV')
  have hall : ∀ a ∈ Finset.univ.val.map fun i : Fin r => (V' i.succ).α, a ≠ 1 := fun a ha => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    have := hV'.2.2.1 i
    omega
  rw [hα, show E = E' from Finset.ext fun b => (hE b).trans (hE' b).symm, ← hα',
    Multiset.filter_eq_self.2 hall, hpairs, Multiset.map_map]
  rfl

end FurtherTheory
