/-
Fibre classes that are seen from a part of a union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FibreVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VertexTypes

/-!
# Visible fibre classes

Let the neighbours of a vertex of a tree of tori belong to fibre classes that have no member in a
subgroup of the group of the vertex.  Then every fibre class that is seen from this subgroup belongs
to the vertex.  In a union of two manifolds a class of the one part that does not meet the surface
has no member in the group of the other part, so such classes are examples.

## Main results

* `UniversalPairing.IsPieceVertex.stabilizer_le_of_meets`: the visible fibre classes.
* `UniversalPairing.not_meets_unionRight`: classes of one part that do not meet the surface.
-/

open scoped Manifold
open Set Function MulAction BordismB FieldTheoryResults.UniversalPairing Canon.TreeSplitting
open Canon (Piece)

noncomputable section

namespace UniversalPairing

/-- **Visible fibre classes belong to the vertex**, if its neighbours belong to fibre classes that
have no member in the subgroup. -/
theorem IsPieceVertex.stabilizer_le_of_meets {Γ V : Type} [Group Γ] [MulAction Γ V]
    {T : SimpleGraph V} {v : V} (hT : IsPieceVertex Γ T v) {K : Subgroup Γ}
    (hK : K ≤ stabilizer Γ v)
    (hfree : ∀ w, T.Adj v w → ∃ d : PowerClass Γ, IsFibreVertex T w d ∧ ¬ d.Meets K)
    {c : PowerClass Γ} (hc : IsFibreClass c) (h : c.Meets K ∨ IsLarge (stabilizer Γ c ⊓ K)) :
    stabilizer Γ c ≤ stabilizer Γ v := by
  rcases h with ⟨t, ht, rfl⟩ | h
  · obtain ⟨w, hw⟩ := hT.exists_stabilizer_le hc
    by_contra hcv
    obtain ⟨k, hk, hkv⟩ := SetLike.not_le_iff_exists.1 hcv
    have hvw : v ≠ w := fun e => hcv (e ▸ hw)
    have ht1 : t ≠ 1 := fun e => hc.ne_one (by rw [e])
    have htv : t • v = v := hK ht
    have htw : t • w = w := hw (PowerClass.mem_stabilizer_self t)
    obtain ⟨a, ha, hda⟩ := exists_adj_dist_add_one hT.isTree.connected hvw
    have hta := smul_eq_of_step hT.isTree hT.adj_smul htv htw ha hda
    obtain ⟨d, hd, hdK⟩ := hfree a ha
    refine hdK ⟨t, ht, ?_⟩
    by_cases haw : a = w
    · -- an element that keeps the class moves the vertex
      subst haw
      obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mem_stabilizer_mk.1 hk
      have hka : k • a = a := hw hk
      have h1 : T.Adj a (k • v) := by simpa only [hka] using hT.adj_smul k ha.symm
      have h2 : t ^ n • k • v = k • v := by
        rw [← e, mul_smul, mul_smul, inv_smul_smul]
        exact congrArg (k • ·) ((stabilizer Γ v).zpow_mem htv m)
      rw [← PowerClass.mk_zpow t hn]
      exact hd.mk_eq ha.symm h1 (Ne.symm hkv)
        (fun h => hc.ne_one (PowerClass.mk_eq_mk_one.2 ⟨n, hn, h⟩))
        ((stabilizer Γ a).zpow_mem hta n) ((stabilizer Γ v).zpow_mem htv n) h2
    · obtain ⟨b, hb, hdb⟩ := exists_adj_dist_add_one hT.isTree.connected haw
      refine hd.mk_eq ha.symm hb ?_ ht1 hta htv
        (smul_eq_of_step hT.isTree hT.adj_smul hta htw hb hdb)
      rintro rfl
      omega
  · exact hT.stabilizer_le hc h inf_le_left (inf_le_right.trans hK)

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} [ConnectedSpace X.carrier]

/-- **A class of the first part of a union that does not meet the surface** has no member in the
group of the second part. -/
theorem not_meets_unionRight (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {p : A.carrier}
    {q : B.carrier} {x₀ : X.carrier} (γ : Path x₀ (unionLeft h p)) (δ : Path x₀ (unionRight h q))
    {c : PowerClass (FundamentalGroup A.carrier p)}
    (hc : ∀ e : Piece p (range (boundaryInclusion A)),
      ¬ c.Meets (stabilizer (FundamentalGroup A.carrier p) e)) :
    ¬ (c.map (peripheral (unionLeft h) γ)).Meets (peripheral (unionRight h) δ).range := by
  intro hB
  have hl := isVertexModel_left h hSA hSB γ
  have hr := isVertexModel_right h hSA hSB δ
  rw [hr.range_eq] at hB
  obtain ⟨v, hv, hv'⟩ := exists_adj_between (isTree_union h x₀)
    (p := .inl (Piece.of (mem_range_self p) (Path.Homotopic.Quotient.mk γ)))
    (q := .inr (Piece.of (mem_range_self q) (Path.Homotopic.Quotient.mk δ))) Sum.inl_ne_inr
  obtain ⟨e, rfl⟩ := hl.adj_iff.1 hv
  exact hc e (hl.meets_iff.1 ((hl.exists_map_eq.2 ⟨c, rfl⟩).of_between (isTree_union h x₀)
    (preservesAdj_seamGraph _ _ x₀) hB hv'))

end UniversalPairing
