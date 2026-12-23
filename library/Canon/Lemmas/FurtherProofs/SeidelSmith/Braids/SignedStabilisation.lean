import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedData
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Stabilisation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Cluster
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Linked
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse

/-!
# The second Markov move, with signs

The regular pairs of data for a braid and of data for its stabilisation are connected, so their
Floer cohomology with signs is the same, moved by two degrees if the new crossing is positive.

## Main definition

* `SeidelSmith.IsRegularPairOf`: regular pairs of data.

## Main results

* `SeidelSmith.nonempty_cohomologyOver_equiv_stabilise`
-/

open Set Function EmbeddedKahler HeegaardFloer SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Manifold

namespace SeidelSmith

section Ways

variable {m : ℕ} {β : BraidGroup m} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}
  {p : Path x x} {p₀ p₁ : Path x y} {K₀ K₁ : Set (Slice m)} {a₀ a₁ : Slice m → ℝ}
  {ν : Fin (2 * m) → ℂ} {P Q : MarkedPair ℝ}

/-- The pair `P` is a regular pair of the Lagrangian submanifold of the data `D` and its image. -/
abbrev IsRegularPairOf (D : InvariantData m β) (P : MarkedPair ℝ) : Prop :=
  IsPairOf m (fibreVolume m) (fibre m fun k => (D.points k : ℂ)) D.lagrangian D.grading
    ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading (fun _ => 0) P

/-- Regular pairs of data exist. -/
theorem exists_isRegularPairOf (hm : 1 ≤ m) (D : InvariantData m β) :
    ∃ P, IsRegularPairOf D P := by
  obtain ⟨p, hp⟩ := exists_hasTrace_loop D.isBraidLoop.1 (isConfigurationOf_real D.strictMono)
  obtain ⟨c, q, -, hq, -, h⟩ := joinedAlong_image hm D hp
  have h0 := areJoined_right h.symm
  have h1 := areJoined_right h
  have hx := isConfigurationOf_points D hp
  rw [sub_self, fibre_eq_of_isConfigurationOf (by simpa using hq 0) hx] at h0
  rw [fibre_eq_of_isConfigurationOf (by simpa using hq 1) hx] at h1
  exact exists_isPairOf_fibre hm hx.1 h0.1 h0.2
    (isSpherePower_of_isNested D.isNestedMatchingLagrangian) h1.1 h1.2
    (isSpherePower_image hm D) _

/-- **Two ways** from data to a regular pair. -/
theorem IsRegularPairOf.isSame_of_joinedAlong (hm : 1 ≤ m) {D : InvariantData m β}
    (hP : IsRegularPairOf D P) (hp : HasTrace D.loop p) (H : (p.trans p₀).Homotopic p₁)
    (h₀ : JoinedAlong p₀ D.lagrangian D.grading K₀ a₀)
    (h₁ : JoinedAlong p₁ D.lagrangian D.grading K₁ a₁) (hν : IsConfigurationOf ν y)
    (hQ : IsPairOf m (fibreVolume m) (fibre m ν) K₀ a₀ K₁ a₁ (fun _ => 0) Q) :
    P.IsSame univ Q 0 := by
  obtain ⟨c, q, hc, hq, hqp, h₀⟩ := h₀
  have h₂ := ((joinedAlong_image hm D hp).symm.trans h₁).areJoined hm hc hq
    (hqp.trans (homotopic_symm_trans H).symm)
  unfold IsRegularPairOf at hP
  rw [fibre_eq_of_isConfigurationOf (isConfigurationOf_points D hp) (by simpa using hq 0)] at hP
  rw [fibre_eq_of_isConfigurationOf hν (by simpa using hq 1)] at hQ
  exact IsPairOf.isSame_fibre (v := fun _ => 0) hm hc (fun r hr => (hq ⟨r, hr⟩).1) h₀ h₂
    contDiff_const (fun _ _ _ _ => trivial) hP hQ

/-- **Two ways** from data to a regular pair for a potential. -/
theorem IsRegularPairOf.isSame_of_linkedAlong (hm : 1 ≤ m) {D : InvariantData m β}
    (hP : IsRegularPairOf D P) (hp : HasTrace D.loop p) (H : (p.trans p₀).Homotopic p₁)
    (h₀ : LinkedAlong p₀ D.lagrangian D.grading K₀ a₀)
    (h₁ : LinkedAlong p₁ D.lagrangian D.grading K₁ a₁) (hν : IsConfigurationOf ν y) {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin (2 * m) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω X] {Ψ : Slice m → ℝ} {ι : X → Slice m}
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X} {deg : X → ℤ} (hr : range ι = fibre m ν)
    (h : IsPotentialPair m (fibreVolume m) Ψ K₀ a₀ K₁ a₁ ι J deg) :
    P.IsSame univ ⟨2 * m, X, J, ι ⁻¹' K₀, ι ⁻¹' K₁, deg, fun _ => 0⟩ 0 := by
  obtain ⟨c, q, -, -, -, hc, hq, hqp, -⟩ := id h₀
  have h₂ := ((joinedAlong_image hm D hp).symm.linkedAlong.trans h₁).of_homotopic
    ((homotopic_symm_trans H).trans hqp.symm)
  unfold IsRegularPairOf at hP
  rw [fibre_eq_of_isConfigurationOf (isConfigurationOf_points D hp) (by simpa using hq 0)] at hP
  rw [fibre_eq_of_isConfigurationOf hν (by simpa using hq 1)] at hr
  exact IsPairOf.isSame_of_linkedAlong (v := fun _ => 0) hm hc hq (h₀.of_homotopic hqp.symm) h₂ hr h
    contDiff_const (fun _ _ _ _ => trivial) hP

end Ways

variable {n : ℕ}

/-- Some data for a braid and for its stabilisation have the same Floer cohomology. -/
theorem exists_data_stabilise_over (R : Type) [CommRing R] (b : Bool) (i : Fin n)
    (hi : i.val + 1 = n) (β : BraidGroup n) : ∃ (D : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
      (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
        BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])))
      (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet),
      ∀ k : ℤ, Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R]
        D'.floer.cohomologyOver R o' (k + if b then 2 else 0)) := by
  have hn : 1 ≤ n := by omega
  obtain ⟨D, A, B, a, a', x, y, p, p₀, p₁, hp, H, hy, h₀, h₁, hA, hB, ht, hlink⟩ :=
    exists_data_ways b i hi β
  obtain ⟨Z, _, _, _, _, j, hj, hjr⟩ := exists_isKahlerEmbedding_fibre hn hy.choose
  have hL := isSpherePower_of_isNested D.isNestedMatchingLagrangian
  obtain ⟨η, ⟨D', X, Y, P, P₀, P₁, α, b₀, b₁, hP, H', hY, k₀, k₁, n₀, n₁⟩, Ψ, hend⟩ :=
    (hlink.and (exists_isSame_cluster (S := (univ : Set ℝ)) i hi hA.1 hA.2
      (h₀.linkedAlong.isSpherePower hL) hB.1 hB.2 (h₁.linkedAlong.isSpherePower hL) ht hj
        hjr)).exists
  have hL' := isSpherePower_of_isNested D'.isNestedMatchingLagrangian
  obtain ⟨X, _, _, _, _, ι, hι, hιr⟩ :=
    exists_isKahlerEmbedding_fibre (n := n + 1) (by omega) hY.choose
  obtain ⟨J', deg', J, deg, hpair, hpot, hsame⟩ := hend X ι b₀ b₁ (α + if b then -1 else 1) α
    (if b then 2 else 0) hι hιr k₀.isGrading k₁.isGrading (k₀.isSpherePower hL')
      (k₁.isSpherePower hL') n₀ n₁ (by cases b <;> norm_num)
  obtain ⟨T, hT⟩ := exists_isRegularPairOf hn D
  obtain ⟨T', hT'⟩ := exists_isRegularPairOf (by omega) D'
  have s := ((hT'.isSame_of_linkedAlong (by omega) hP H' k₀ k₁ hY hιr hpot).trans
    (hsame (fun _ => 0) contDiff_const (mapsTo_univ _ _))).trans
      (hT.isSame_of_joinedAlong hn hp H h₀ h₁ hy
        (.mk hjr (areJoined_self hB.1 hB.2) hpair)).symm
  rw [neg_zero, zero_add, add_zero] at s
  have key := s.sameSigned_floerData (isRegularFibre_fibre (by omega)
    (Complex.ofReal_injective.comp D'.strictMono.injective)) contDiff_const (mapsTo_univ _ _) hT'
      (isRegularFibre_fibre hn (Complex.ofReal_injective.comp D.strictMono.injective))
        contDiff_const (mapsTo_univ _ _) hT D'.floer D.floer R
  obtain ⟨o'⟩ := key.1.1
  obtain ⟨o⟩ := nonempty_orientations hn D
  exact ⟨D, o, D', o', fun k => (key.2 o' o k).map LinearEquiv.symm⟩

/-- **The second Markov move**: a positive crossing moves the Floer cohomology by two degrees, and a
negative one leaves it where it is. -/
theorem nonempty_cohomologyOver_equiv_stabilise (R : Type) [CommRing R] (b : Bool) (i : Fin n)
    (hi : i.val + 1 = n) {β : BraidGroup n} (D : InvariantData n β)
    (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R]
      D'.floer.cohomologyOver R o' (k + if b then 2 else 0)) := by
  obtain ⟨D₁, o₁, D₁', o₁', h⟩ := exists_data_stabilise_over R b i hi β
  obtain ⟨e₁⟩ := nonempty_cohomologyOver_equiv_of_data (by omega) R D D₁ o o₁ k
  obtain ⟨e₂⟩ := h k
  obtain ⟨e₃⟩ := nonempty_cohomologyOver_equiv_of_data (by omega) R D₁' D' o₁' o'
    (k + if b then 2 else 0)
  exact ⟨(e₁.trans e₂).trans e₃⟩

end SeidelSmith
