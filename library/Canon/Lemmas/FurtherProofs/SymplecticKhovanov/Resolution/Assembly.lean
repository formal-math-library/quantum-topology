/-
The symplectic Khovanov cohomology of a closed braid word.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedData
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ClosedWords
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Weights
import Canon.SymplecticKhovanov.Invariant

/-!
# Closed braid words

The symplectic Khovanov cohomology of a braid word over a field of characteristic zero is the
Khovanov homology of the diagram of its closure.

## Main results

* `SymplecticKhovanov.exists_cohomologyOver_equiv_homology`: some data.
* `SymplecticKhovanov.nonempty_cohomologyOver_equiv_of_word`: all data.
-/

open Set Function EmbeddedKahler SeidelSmith Braid MeasureTheory
open FurtherTheory.SymplecticKhovanov SymplecticKhovanov.ArcWord
open scoped ContDiff Manifold DirectSum
open HeegaardFloer (CoherentOrientation)

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined
  DottedSpace.addCommGroup DottedSpace.module

namespace SymplecticKhovanov

/-- Isomorphic spaces have the same circles. -/
theorem _root_.SeidelSmith.DottedSpace.HasCircles.of_isSame_zero {F : Type} [Field F]
    {V W : DottedSpace F} {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {r : Fin m → C}
    (h : V.IsSame W 0) (hW : V.HasCircles r) : W.HasCircles r := by
  obtain ⟨z, hz, hzX⟩ := hW
  obtain ⟨e, he, heX⟩ := h
  refine ⟨z.map e, fun l => ?_, fun p l => ?_⟩
  · rw [Module.Basis.map_apply, ← add_zero (∑ c, _)]
    exact he _ _ (hz l)
  · rw [Module.Basis.map_apply, ← heX, hzX]
    split_ifs
    · exact map_zero e
    · rw [map_smul, Module.Basis.map_apply]

/-- Every braid word has data whose symplectic Khovanov cohomology is the Khovanov homology of its
closure. -/
theorem exists_cohomologyOver_equiv_homology {F : Type} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    ∃ (D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w)))
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
      ∀ k : ℤ, Nonempty (D.cohomologyOver F o k ≃ₗ[F]
        ⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨m, hm, B, K, L, E, V, θ, r, hres, hev, hE, hsize, hB, hL, hEX, D, hD⟩ :=
    exists_foldedWord F hn w
  obtain ⟨o⟩ := nonempty_orientations hn D
  refine ⟨D, o, fun k => ?_⟩
  -- one manifold and one structure for all pairs
  let X : Option ((Fin w.length → Bool) ⊕ (Fin w.length → Bool) × Fin w.length) →
    GradedSubmanifold m := fun i => i.elim K (Sum.elim L fun p => E p.1 p.2)
  obtain ⟨T, hBT, ht⟩ := B.exists_carries_transverse hm X
  obtain ⟨M, _, _, _, _, ι, J, deg, hr, hX⟩ := GradedSubmanifold.exists_isSpherePair_forall hm ht
  rw [(toClass_eq_iff hm).2 hBT] at hB hD
  rw [← hr] at hres hE
  obtain ⟨degV, hdeg⟩ : ∃ d : M × (Fin w.length → ℂ) → ℤ,
      ∀ S x, d (x, vertex S) = deg (some (.inl S)) x + w.length :=
    ⟨fun p => deg (some (.inl (invFun vertex p.2))) p.1 + w.length, fun S x =>
      congrArg (fun S => deg (some (.inl S)) x + _) (leftInverse_invFun vertex_injective S)⟩
  obtain ⟨C, R, A, hC, hJ, hCR, hA, hAt, hAr, hI, hV, hv, hweight⟩ :=
    hasWeight (F := F) hm hr hres hev (hX none) (fun S => hX (some (.inl S))) hdeg
  -- the dots
  have hS (x : M) (k) := rootValue_mem (injective_symmetricPoints m) (hr ▸ mem_range_self x) k
  have hdots (i) := (hX i).exists_hasDots (fun k => lineCondition _ (hv k))
    (fun k => isClosed_graph_lineCondition (hv k) (hS · k)) F
  choose U hU using hdots
  have hclass i : (dottedClass F (T.toClass hm) ((X i).toClass hm)).IsSame (U i) m :=
    isSame_dottedClass (P := ⟨2 * m, M, J, ι ⁻¹' T.carrier, ι ⁻¹' (X i).carrier, deg i, fun x =>
      rootValue (fun k => (symmetricPoints m k : ℂ)) (ι x)⟩) hm (.mk hr (areJoined_self
        (X i).isExactPath (X i).isGrading) (hX i)) ⟨hv, hU i⟩
  obtain ⟨e, he, hcirc⟩ : ∃ e : Fin (2 * m) → (closureDiagram w).Edge, Surjective e ∧
      ∀ S : (closureDiagram w).State, ((U (some (.inl S))).shift (-m)).HasCircles fun p =>
        (closureDiagram w).circleOf S (e p) := by
    rw [hsize]
    obtain ⟨e, he, hcirc⟩ := (plaitDots F).exists_hasCircles h2 hn w
    refine ⟨e, he, fun S => .of_isSame_zero ?_ (hcirc S)⟩
    have h1 := (hclass (some (.inl S))).trans ((U (some (.inl S))).isSame_shift (-m))
    rw [add_neg_cancel, hB, show (X (some (.inl S))).toClass hm = _ from hL S] at h1
    rw [← hsize]
    exact h1
  have hedge (S : (closureDiagram w).State) (k : (closureDiagram w).Crossing) :
      ∃ c : ℕ, Module.finrank F (U (some (.inr (S, k)))).carrier = 2 ^ c := by
    obtain ⟨c, hc⟩ := ArcCalculus.Dots.exists_finrank_edge (isTurning_ranks_plaitDots F) h2 hn w
      S k
    refine ⟨c, ?_⟩
    have h1 := (hclass (some (.inr (S, k)))).finrank_eq
    rw [hB, show (X (some (.inr (S, k)))).toClass hm = _ from hEX S k] at h1
    exact h1.symm.trans hc
  -- the two complexes over the states
  obtain ⟨Y, hY, hstate⟩ := hres.exists_isStateComplex (P := closureDiagram w)
    (isPlanar_closureDiagram w) (closureOrientation w) hE (hX none) (fun S => hX (some (.inl S)))
    (fun S k => hX (some (.inr (S, k)))) hC hJ hCR hA hAt hAr hI hdeg
    (fun p c => isClosed_fibre_lineCondition (hv p) (hS · p) c) (s := m)
    (fun S => (hU (some (.inl S))).sub_int m) hcirc
    (fun S k => ⟨_, hU (some (.inr (S, k))), hedge S k⟩) hV
  obtain ⟨y, hy, o₀, o₁, φ, b, c, hc, hφb⟩ := hweight Y hY
  obtain ⟨d₀, z, hz, hzX⟩ := hstate o₀
  obtain ⟨d₁, z', hz', hzX'⟩ := hstate o₁
  choose X₀ hX₀ using fun p => hzX p (y p) (hy p)
  choose X₁ hX₁ using fun p => hzX' p (y p) (hy p)
  have (S : (closureDiagram w).State) : Finite ↥(ι ⁻¹' T.carrier ∩ ι ⁻¹' (L S).carrier) :=
    ((finite_inter_of_transverse (hX (some (.inl S))).isGradedLagrangian_fst.2.1
      (hX (some (.inl S))).isGradedLagrangian_snd.2.1 T.isExactPath.isCompact
      (L S).isExactPath.isCompact (hX (some (.inl S))).inf_eq_bot).preimage
        (hX none).isKahlerEmbedding.1.isEmbedding.injective.injOn).to_subtype
  obtain ⟨h3⟩ := hφb.nonempty_gradedCohomology_equiv hc hz hz' he hX₀ hX₁ k
  -- the cohomology of the data
  obtain ⟨D', ⟨o'⟩⟩ := exists_orientations hm T K
  rw [writhe_closureOrientation] at h3
  let l := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  obtain ⟨h4⟩ := (hres.nonempty_cohomologyOver_equiv hm hr (hX none) (fun S => hX (some (.inl S)))
    hC hJ hCR hA hAt hAr hdeg D' F o' o₀ (k + l + m)).2
  obtain ⟨h5, h6⟩ := hD o (k + l)
  have h7 := finite_cohomologyOver F D' o' (k + l + m)
  have h8 := LinearEquiv.ofFinrankEq _ _ (h6.trans (rankClass_toClass F hm D' o' (k + l)))
  have h9 : k + l + m + w.length = k + (l + m + w.length) := by ring
  rw [h9] at h4
  have h10 : floerDegree (BraidGroup.mk n (FreeGroup.mk w)) k = k + l + n := by
    rw [floerDegree, add_right_comm]
  change Nonempty (D.floer.cohomologyOver F o (floerDegree _ k) ≃ₗ[F] _)
  rw [h10]
  exact ⟨(h8.trans h4).trans h3⟩

/-- **Braid words have Khovanov homology** as their symplectic Khovanov cohomology over a field of
characteristic zero, for all data and all coherent orientations. -/
theorem nonempty_cohomologyOver_equiv_of_word {F : Type} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (D : InvariantData n (BraidGroup.mk n (FreeGroup.mk w)))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Nonempty (D.cohomologyOver F o k ≃ₗ[F]
      ⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) := by
  obtain ⟨D', o', h⟩ := exists_cohomologyOver_equiv_homology (F := F) hn w
  exact (nonempty_cohomologyOver_equiv_of_data hn F D D' o o' _).map2 LinearEquiv.trans (h k)

end SymplecticKhovanov
