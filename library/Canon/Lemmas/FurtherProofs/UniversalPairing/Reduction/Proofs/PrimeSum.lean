/-
The laws of the count of irreducible summands.
-/
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Additive
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SummandCount

/-!
# Sums over the irreducible summands

The number of irreducible summands of each class, and the number of products of a circle and a
sphere, are additive for disjoint unions.  Cutting along disjoint spheres and capping keeps the
first, and changes the second by the number of spheres and of components.

## Main results

* `UniversalPairing.summandCount_disjointUnion`, `UniversalPairing.handleNumber_disjointUnion`,
  `UniversalPairing.primeSum_disjointUnion`
* `UniversalPairing.summandCount_of_isIrreducible`,
  `UniversalPairing.handleNumber_of_isIrreducible`, `UniversalPairing.counts_of_sphere`
* `UniversalPairing.counts_eq_of_isPuncturing`: cutting along disjoint spheres and capping.
-/

open Set Metric Filter Function Topology TopManifold BordismB KneserMilnor
open FieldTheoryResults.UniversalPairing (componentNumber)
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

open scoped Classical in
/-- The summands are counted by the pieces of any decomposition. -/
theorem summandCount_mk_apply (X P : ClosedOrientedManifold 3)
    {F : Set (Set (toTopological X).carrier)} (hF : IsDecomposition F) :
    summandCount (DiffeoClass.mk X) (DiffeoClass.mk P) =
      if Nonempty (P.carrier ≃ₜ S3) then 0 else capCount F (toTopological P) := by
  have hX : (toTopological (DiffeoClass.mk X).out).Homeomorphic (toTopological X) :=
    homeomorphic_toTopological (Quotient.out_eq (DiffeoClass.mk X))
  have hP : (toTopological (DiffeoClass.mk P).out).Homeomorphic (toTopological P) :=
    homeomorphic_toTopological (Quotient.out_eq (DiffeoClass.mk P))
  have hiff : Nonempty ((DiffeoClass.mk P).out.carrier ≃ₜ S3) ↔ Nonempty (P.carrier ≃ₜ S3) := by
    obtain ⟨Φ, -⟩ := hP
    exact ⟨fun ⟨Ψ⟩ => ⟨Φ.symm.trans Ψ⟩, fun ⟨Ψ⟩ => ⟨Φ.trans Ψ⟩⟩
  show pieceCount _ _ = _
  rw [pieceCount]
  by_cases h : Nonempty (P.carrier ≃ₜ S3)
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (mt hiff.1 h), if_neg h, capCount_congr hP]
    exact (counts_eq_of_homeomorphic hX (hasCounts_toTopological X)
      (isDecomposition_decomposition _) hF).2 _ h

/-- The products of a circle and a sphere are counted by any decomposition. -/
theorem handleNumber_mk (X : ClosedOrientedManifold 3) {F : Set (Set (toTopological X).carrier)}
    (hF : IsDecomposition F) :
    handleNumber (DiffeoClass.mk X) = excess F - 1 + componentNumber (DiffeoClass.mk X) := by
  rw [handleNumber, (counts_eq_of_homeomorphic
    (homeomorphic_toTopological (Quotient.out_eq (DiffeoClass.mk X)))
    (hasCounts_toTopological X) (isDecomposition_decomposition _) hF).1]

/-- The count is determined by its values on manifolds. -/
theorem summandCount_ext {f g : DiffeoClass 3 →₀ ℕ}
    (h : ∀ P : ClosedOrientedManifold 3, f (DiffeoClass.mk P) = g (DiffeoClass.mk P)) : f = g :=
  Finsupp.ext fun P => Quotient.inductionOn P h

/-- **The summands of a disjoint union.** -/
theorem summandCount_disjointUnion (X Y : DiffeoClass 3) :
    summandCount (X.disjointUnion Y) = summandCount X + summandCount Y := by
  classical
  induction X using Quotient.inductionOn with | _ A =>
  induction Y using Quotient.inductionOn with | _ B =>
  have hA := isDecomposition_decomposition A
  have hB := isDecomposition_decomposition B
  have h := isTwoParts_sum A B
  refine summandCount_ext fun P => ?_
  rw [Finsupp.add_apply]
  refine (summandCount_mk_apply (A.sum B) P ((h.isDecomposition_sumFamily_iff hA.isSphereFamily
    hB.isSphereFamily).2 ⟨hA, hB⟩)).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (summandCount_mk_apply A P hA) (summandCount_mk_apply B P hB)).symm)
  split_ifs
  · rfl
  · exact h.capCount_sumFamily hA.isSphereFamily hB.isSphereFamily
      ((hasCounts_toTopological A).finite_cutComponents _ hA)
      ((hasCounts_toTopological B).finite_cutComponents _ hB) _

/-- A sum over the summands of a disjoint union. -/
theorem primeSum_disjointUnion (c : DiffeoClass 3 → ℝ) (X Y : DiffeoClass 3) :
    primeSum c (X.disjointUnion Y) = primeSum c X + primeSum c Y := by
  rw [primeSum, summandCount_disjointUnion]
  exact Finsupp.sum_add_index' (fun P => by simp) fun P m n => by push_cast; ring

/-- **The products of a circle and a sphere in a disjoint union.** -/
theorem handleNumber_disjointUnion (X Y : DiffeoClass 3) :
    handleNumber (X.disjointUnion Y) = handleNumber X + handleNumber Y := by
  have hn := componentNumber_disjointUnion X Y
  induction X using Quotient.inductionOn with | _ A =>
  induction Y using Quotient.inductionOn with | _ B =>
  have hA := isDecomposition_decomposition A
  have hB := isDecomposition_decomposition B
  have h := isTwoParts_sum A B
  have h1 := handleNumber_mk (A.sum B) ((h.isDecomposition_sumFamily_iff hA.isSphereFamily
    hB.isSphereFamily).2 ⟨hA, hB⟩)
  have h2 := handleNumber_mk A hA
  have h3 := handleNumber_mk B hB
  rw [h.excess_sumFamily hA hB ((hasCounts_toTopological A).finite_cutComponents _ hA)
    ((hasCounts_toTopological B).finite_cutComponents _ hB)] at h1
  change handleNumber (DiffeoClass.mk (A.sum B)) = handleNumber (DiffeoClass.mk A) +
    handleNumber (DiffeoClass.mk B)
  change componentNumber (DiffeoClass.mk (A.sum B)) = componentNumber (DiffeoClass.mk A) +
    componentNumber (DiffeoClass.mk B) at hn
  rw [h1, h2, h3, hn]
  push_cast
  ring

/-- A connected manifold which need not be cut has no products of a circle and a sphere. -/
theorem handleNumber_of_isDecomposition_empty (X : ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] (hF : IsDecomposition (∅ : Set (Set (toTopological X).carrier))) :
    handleNumber (DiffeoClass.mk X) = 0 := by
  have hone : componentNumber (DiffeoClass.mk X) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  have : ConnectedSpace (toTopological X).carrier := ‹ConnectedSpace X.carrier›
  rw [handleNumber_mk X hF, excess, cutComponents_empty, hone]
  simp

/-- A closed manifold caps itself. -/
theorem capsTo_univ (X : ClosedOrientedManifold 3) :
    CapsTo (univ : Set (toTopological X).carrier) (toTopological X) :=
  ⟨X.compactSpace, id, ⟨isOpen_univ.isOpenEmbedding_subtypeVal, by simp⟩,
    preservesOn_id (toTopological X).isTopologicalManifold _ isOpen_univ⟩

/-- An irreducible manifold need not be cut. -/
theorem isDecomposition_empty_of_isIrreducible {X : ClosedOrientedManifold 3}
    [ConnectedSpace X.carrier] (hX : Manifold3.IsIrreducible X.carrier) :
    IsDecomposition (∅ : Set (Set (toTopological X).carrier)) :=
  have : ConnectedSpace (toTopological X).carrier := ‹ConnectedSpace X.carrier›
  isDecomposition_empty (.inr ⟨_, capsTo_univ X, hX⟩)

/-- **An irreducible manifold** has no products of a circle and a sphere. -/
theorem handleNumber_of_isIrreducible (X : ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (hX : Manifold3.IsIrreducible X.carrier) : handleNumber (DiffeoClass.mk X) = 0 :=
  handleNumber_of_isDecomposition_empty X (isDecomposition_empty_of_isIrreducible hX)

/-- **An irreducible manifold** other than the sphere is its only summand. -/
theorem summandCount_of_isIrreducible (X : ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (hX : Manifold3.IsIrreducible X.carrier) (hs : ¬ Nonempty (X.carrier ≃ₜ S3)) :
    summandCount (DiffeoClass.mk X) = .single (DiffeoClass.mk X) 1 := by
  classical
  have : ConnectedSpace (toTopological X).carrier := ‹ConnectedSpace X.carrier›
  refine summandCount_ext fun P => ?_
  rw [summandCount_mk_apply X P (isDecomposition_empty_of_isIrreducible hX), capCount,
    cutComponents_empty, Finsupp.single_apply]
  by_cases h : DiffeoClass.mk X = DiffeoClass.mk P
  · have hh := homeomorphic_toTopological h
    rw [if_pos h, if_neg fun ⟨Φ⟩ => hs (hh.elim fun Ψ _ => ⟨Ψ.trans Φ⟩), ncard_eq_one]
    exact ⟨univ, Set.ext fun U => ⟨fun hU => hU.1, by
      rintro rfl
      exact ⟨rfl, (capsTo_univ X).of_homeomorphic hh⟩⟩⟩
  · rw [if_neg h, ite_eq_left_iff]
    refine fun _ => (ncard_eq_zero ((finite_singleton univ).subset fun U hU => hU.1)).2
      (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨rfl, hc⟩
    exact h (mk_eq_mk_of_homeomorphic
      ((capsTo_univ X).unique isOpen_univ isPreconnected_univ univ_nonempty hc))

/-- **The sphere** has no summands. -/
theorem counts_of_sphere (X : ClosedOrientedManifold 3) (Φ : X.carrier ≃ₜ S3) :
    summandCount (DiffeoClass.mk X) = 0 ∧ handleNumber (DiffeoClass.mk X) = 0 := by
  classical
  have : ConnectedSpace S3 := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  have : ConnectedSpace X.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have : ConnectedSpace (toTopological X).carrier := ‹ConnectedSpace X.carrier›
  have ht : IsTrivialPiece (univ : Set (toTopological X).carrier) :=
    isTrivialPiece_univ (X := X.carrier) Φ
  refine ⟨summandCount_ext fun P => ?_,
    handleNumber_of_isDecomposition_empty X (isDecomposition_empty (.inl ht))⟩
  rw [summandCount_mk_apply X P (isDecomposition_empty (.inl ht)), capCount, cutComponents_empty,
    Finsupp.zero_apply, ite_eq_left_iff]
  refine fun hP => (ncard_eq_zero ((finite_singleton univ).subset fun U hU => hU.1)).2
    (eq_empty_of_forall_notMem ?_)
  rintro _ ⟨rfl, hc⟩
  exact hP (hc.nonempty_homeomorph_of_trivial ht)

/-- **Cutting along disjoint spheres and capping.** -/
theorem counts_eq_of_isPuncturing {X X' : ClosedOrientedManifold 3} {F : Set (Set X.carrier)}
    (hF : IsSphereFamily F) {g : X.carrier → X'.carrier} (hg : IsPuncturing (cut F) g)
    (hd : cut F ⊆ closure {z | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
      X.orientation.PreservesAt X'.orientation g z}) :
    summandCount (DiffeoClass.mk X) = summandCount (DiffeoClass.mk X') ∧
      handleNumber (DiffeoClass.mk X) = handleNumber (DiffeoClass.mk X') + F.ncard +
        componentNumber (DiffeoClass.mk X) - componentNumber (DiffeoClass.mk X') := by
  have h : IsCutAlong (M := toTopological X) (M' := toTopological X') F g :=
    ⟨hF, hg, preservesOn_toTopological hF.isOpen_cut hg.1 hd⟩
  obtain ⟨G, hG, hGg⟩ := exists_isDecomposition_avoiding (M := toTopological X')
    (exists_isOpenEmbedding_mem_range X') (isDecomposition_decomposition X') hg.2
  obtain ⟨H, hH, (h1 : H.ncard = Set.ncard (α := Set X.carrier) F + G.ncard), h2, h3⟩ :=
    h.isDecomposition hG hGg
  refine ⟨summandCount_ext fun P => ?_, ?_⟩
  · rw [summandCount_mk_apply X P hH, summandCount_mk_apply X' P hG]
    split_ifs with hP
    · rfl
    · exact h3 _ hP
  · rw [handleNumber_mk X hH, handleNumber_mk X' hG, excess, excess, h1, h2]
    push_cast
    ring

end UniversalPairing
