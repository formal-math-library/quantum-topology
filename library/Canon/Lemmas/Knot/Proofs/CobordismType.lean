/-
The surface of a connected link cobordism has a genus.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SurfaceType
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SphereCobordismOffPoint
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SurfaceType

/-!
# The genus of a connected cobordism

The surface of a link cobordism is a compact oriented surface whose boundary circles are the
components of the two links.  So a connected one is of type `(g, n₀ + n₁, 0)` for some genus `g`.

## Main results

* `Knot.LinkCobordism.exists_isOfType`: the type of a connected link cobordism.
* `Knot.SphereCobordism.existsUnique_hasGenus_iff`: the knot cobordisms that have a genus are the
  connected ones.
-/

open scoped Manifold ContDiff
open Set Function

namespace Knot

/-- **The type of a link cobordism.**  A connected cobordism between links with `n₀` and `n₁`
components is a surface of some genus with `n₀ + n₁` boundary circles. -/
theorem LinkCobordism.exists_isOfType {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : LinkCobordism L₀ L₁) [ConnectedSpace S.surface] :
    ∃ g, Surface.IsOfType S.surface g (n₀ + n₁) 0 := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := S.exists_chartedSpace
  let _ := cs
  have _ := hm
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  obtain ⟨o⟩ := FarFloer.HaydenSundberg.isOrientableB_of_isPositiveChart (F := S.surface)
    inter_subset_left hsd.contMDiff hinj fun x => by
      obtain ⟨V, χ, h1, h2⟩ := S.exists_chart' x.1 x.2.1
      exact ⟨V, χ, h1, h2⟩
  obtain ⟨g, n, hg⟩ := FurtherTheorems.MaximalMarkings.exists_isOfType_of_compactSpace o
    finrank_euclideanSpace_fin
  -- the boundary circles
  obtain ⟨ε₀, hε₀, h₀⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, h₁⟩ := S.top'
  have hm₀ : ∀ x : EuclideanSpace ℝ (Fin 3),
      (x, (0 : ℝ)) ∈ S.surface ↔ x ∈ L₀.carrier := fun x => by
    rw [← (h₀ 0 hε₀).1 x]
    exact ⟨fun h => h.1, fun h => ⟨h, le_rfl, zero_le_one⟩⟩
  have hm₁ : ∀ x : EuclideanSpace ℝ (Fin 3),
      (x, (1 : ℝ)) ∈ S.surface ↔ x ∈ L₁.carrier := fun x => by
    rw [← (h₁ 1 (by linarith)).1 x]
    exact ⟨fun h => h.1, fun h => ⟨h, zero_le_one, le_rfl⟩⟩
  let A : Fin n₀ ⊕ Fin n₁ → Set S.surface := Sum.elim
    (fun i => {z | z.1.2 = 0 ∧ z.1.1 ∈ range (L₀ i)})
    fun i => {z | z.1.2 = 1 ∧ z.1.1 ∈ range (L₁ i)}
  have hA : {z : S.surface | ¬ Surface.IsPlanarAt z} = ⋃ i, A i := by
    rw [← Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, hbd]
    ext ⟨⟨x, t⟩, hz⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, Sum.exists, A, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (rfl | rfl)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ((hm₀ x).1 hz)
        exact .inl ⟨i, rfl, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ((hm₁ x).1 hz)
        exact .inr ⟨i, rfl, hi⟩
    · rintro (⟨i, h, -⟩ | ⟨i, h, -⟩)
      exacts [.inl h, .inr h]
  have hconn : ∀ i, IsConnected (A i) := by
    rintro (i | i)
    · have hr : A (.inl i) = range fun s => (⟨(L₀ i s, 0), (hm₀ _).2 (mem_iUnion.2
          ⟨i, mem_range_self s⟩)⟩ : S.surface) := by
        ext ⟨⟨x, t⟩, hz⟩
        simp only [A, Sum.elim_inl, mem_ofPred_eq, mem_range, Subtype.mk.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨h, s, hs⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨h.symm, s, hs⟩⟩
      rw [hr]
      exact isConnected_range (((L₀.contMDiff i).continuous.prodMk continuous_const).subtype_mk _)
    · have hr : A (.inr i) = range fun s => (⟨(L₁ i s, 1), (hm₁ _).2 (mem_iUnion.2
          ⟨i, mem_range_self s⟩)⟩ : S.surface) := by
        ext ⟨⟨x, t⟩, hz⟩
        simp only [A, Sum.elim_inr, mem_ofPred_eq, mem_range, Subtype.mk.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨h, s, hs⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨h.symm, s, hs⟩⟩
      rw [hr]
      exact isConnected_range (((L₁.contMDiff i).continuous.prodMk continuous_const).subtype_mk _)
  have hcl : ∀ i, IsClosed (A i) := by
    rintro (i | i)
    · exact (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).inter
        ((L₀.isCompact_range i).isClosed.preimage (continuous_fst.comp continuous_subtype_val))
    · exact (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).inter
        ((L₁.isCompact_range i).isClosed.preimage (continuous_fst.comp continuous_subtype_val))
  have hdisj : Pairwise (Disjoint on A) := by
    rintro (i | i) (j | j) hij <;> refine disjoint_left.2 fun z hz hz' => ?_
    · obtain ⟨-, s, hs⟩ := hz
      obtain ⟨-, t, ht⟩ := hz'
      exact hij (congrArg Sum.inl (L₀.injective (hs.trans ht.symm)).1)
    · exact zero_ne_one (hz.1.symm.trans hz'.1)
    · exact one_ne_zero (hz.1.symm.trans hz'.1)
    · obtain ⟨-, s, hs⟩ := hz
      obtain ⟨-, t, ht⟩ := hz'
      exact hij (congrArg Sum.inr (L₁.injective (hs.trans ht.symm)).1)
  have hcard := FinitePieces.card_connectedComponents hconn hcl hdisj
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hcard
  have hn : Nat.card (ConnectedComponents {z : S.surface // ¬ Surface.IsPlanarAt z}) = n := by
    obtain ⟨D, P, hD, hDd, hDP, -, ⟨e⟩⟩ := hg
    exact Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph D _
      (Surface.StandardModel.exists_chart g) (fun j => (hD j).continuous)
      (fun j => (hD j).injective) hDd P.finite_toSet hDP e
  obtain rfl : n = n₀ + n₁ := by
    rw [← hn, ← hcard]
    exact FinitePieces.card_connectedComponents_congr (Homeomorph.setCongr hA)
  exact ⟨g, hg⟩

/-- **The genus of a knot cobordism.**  The knot cobordisms with a genus are the connected ones, and
each of them has one genus only. -/
theorem SphereCobordism.existsUnique_hasGenus_iff
    {K₀ K₁ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (C : SphereCobordism K₀ K₁) : (∃! g, C.HasGenus g) ↔ ConnectedSpace C.surface := by
  constructor
  · rintro ⟨g, hg, -⟩
    exact Surface.IsOfType.connectedSpace hg
  · intro _
    obtain ⟨k, k', S, -, -, ⟨e⟩, -⟩ := C.exists_linkCobordism
    have : ConnectedSpace S.surface := e.symm.surjective.connectedSpace e.symm.continuous
    obtain ⟨g, hg⟩ := S.exists_isOfType
    exact ⟨g, hg.of_homeomorph e, fun g' hg' => hg'.genus_unique (hg.of_homeomorph e)⟩

end Knot
