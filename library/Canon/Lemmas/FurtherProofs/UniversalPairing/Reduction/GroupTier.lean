/-
The masses of the bundles of all finite groups, put before a chain of functions.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Moments
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Decides

/-!
# Finite groups before a chain

The defect of the mass of the flat `G`-bundles, for a finite group `G`, on two manifolds with the
same boundary is not positive, and it is zero only if the bundles with a given restriction to the
boundary have the same mass on both.  So a chain of functions which decides manifolds that no finite
group tells apart decides all manifolds once the masses for all finite groups are put before it.

## Main definitions

* `UniversalPairing.groupMass G`: the mass of the flat `G`-bundles, as a real function.

## Main results

* `UniversalPairing.defect_groupMass`: the defect of the mass.
* `UniversalPairing.exists_decides_of_sameBundles`: the longer chain.
-/

open Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

universe u

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The mass of the flat `G`-bundles on closed manifolds. -/
def groupMass (G : Type) [Group G] : DiffeoClass m → ℝ :=
  Quotient.lift (fun X => (bundleIntegral ∅ univ fun _ : PathTransport X.carrier G => 1).re)
    fun X Y h => by
      obtain ⟨φ, -⟩ := h
      have h := bundleIntegral_comap_homeomorph φ.toHomeomorph ∅
        (univ : Set (PathTransport Y.carrier G)) (fun _ => 1) fun _ _ _ _ _ => rfl
      rw [preimage_empty] at h
      exact congrArg Complex.re h

/-- The mass does not depend on the orientation. -/
theorem groupMass_reverse (G : Type) [Group G] (P : DiffeoClass m) :
    groupMass G P.reverse = groupMass G P := by
  induction P using Quotient.inductionOn with
  | _ X => rfl

/-- **The defect of the mass of the bundles** is not positive, and it is zero only if the bundles
with a given restriction to the boundary have the same mass on both manifolds. -/
theorem defect_groupMass (G : Type) [Group G] [Finite G] (A B : SigmaManifold S) :
    defect (groupMass G) (.mk A) (.mk B) ≤ 0 ∧
      (defect (groupMass G) (.mk A) (.mk B) = 0 → boundaryMass G A = boundaryMass G B) := by
  let C : Bool → SigmaManifold S := fun x => bif x then B else A
  let α : ∀ x, Labelling G Unit Unit (C x) := fun x =>
    { Point := fun _ => Unit
      finite := fun _ => inferInstance
      state := fun _ => ()
      label := fun _ => 0
      mark := fun _ => () }
  have hp : ∀ x y ρ σ, (α x).power (α y) (fun _ _ => 0) 0 ρ σ = 1 := fun x y ρ σ => by
    rw [Labelling.power_eq_sum]
    simp [α]
  have hm : ∀ x τ, labelMoment α x τ () 0 = (boundaryMass G (C x) τ).re := fun x τ => by
    simp [labelMoment, boundaryMean, boundaryMass, α, finsum_eq_sum_of_fintype]
  have h : IsEvenMoment α (fun _ _ => 0) 0 (groupMass (m := m + 1) G) :=
    ⟨fun x y ρ σ k l _ _ => (hp x y _ _).trans (hp x y ρ σ).symm, fun x y a b X i j hX => by
      simp only [hp, Complex.ofReal_one]
      rfl⟩
  obtain ⟨h1, h2⟩ := h.defect_nonpos_and (fun _ _ => rfl) fun _ _ _ i hi => (i.not_lt_zero hi).elim
  refine ⟨h1, fun h0 => funext fun τ => ?_⟩
  have h3 := (hm false τ).symm.trans ((h2 h0 τ ()).trans (hm true τ))
  rw [← Complex.conj_eq_iff_re.1 (conj_boundaryMass G A τ),
    ← Complex.conj_eq_iff_re.1 (conj_boundaryMass G B τ)]
  exact congrArg _ h3

/-- **Finite groups before a chain**: some chain decides all manifolds with the same boundary which
the chain `c` decides if no finite group tells them apart. -/
theorem exists_decides_of_sameBundles {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (c : ι → DiffeoClass (m + 1) → ℝ) (hc : ∀ i P, c i P.reverse = c i P) :
    ∃ (κ : Type (max u 1)) (_ : LinearOrder κ) (_ : WellFoundedLT κ)
      (c' : κ → DiffeoClass (m + 1) → ℝ), (∀ i P, c' i P.reverse = c' i P) ∧
        ∀ {S : ClosedOrientedManifold m} (A B : SigmaManifold S),
          (SameBundles (.mk A) (.mk B) → Decides c A B) → Decides c' A B := by
  classical
  let κ := Σ' (G : Type) (_ : Group G), Finite G
  let : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT κ := ⟨(WellOrderingRel.isWellOrder (α := κ)).wf⟩
  refine ⟨κ ⊕ₗ ι, inferInstance, ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩,
    fun i => Sum.elim (fun G : κ => @groupMass (m + 1) G.1 G.2.1) c (ofLex i), ?_, ?_⟩
  · rintro (⟨G, _, _⟩ | i) P
    exacts [groupMass_reverse G P, hc i P]
  · intro S A B h
    have hG : ∀ G : κ, defect (@groupMass (m + 1) G.1 G.2.1) (.mk A) (.mk B) ≤ 0 :=
      fun ⟨G, _, _⟩ => (defect_groupMass G A B).1
    have hs : (∀ G : κ, defect (@groupMass (m + 1) G.1 G.2.1) (.mk A) (.mk B) = 0) →
        SameBundles (.mk A) (.mk B) := fun h0 => sameBundles_mk.2 fun G _ _ =>
      (defect_groupMass G A B).2 (h0 ⟨G, _, ‹_›⟩)
    refine ⟨?_, fun h0 => (h (hs fun G => h0 (toLex (.inl G)))).2 fun i => h0 (toLex (.inr i))⟩
    rintro (G | i) hi
    · exact hG G
    · exact (h (hs fun G => hi (toLex (.inl G)) (Sum.Lex.inl_lt_inr G i))).1 i fun j hj =>
        hi (toLex (.inr j)) (Sum.Lex.inr_lt_inr_iff.2 hj)

end UniversalPairing
