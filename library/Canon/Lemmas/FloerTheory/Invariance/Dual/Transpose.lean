/-
Lemmas only: transposed matchings and differentials twisted by signs.
-/
import Canon.Lemmas.FloerTheory.Invariance.SourceCancellation
import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels

/-!
# Transposed matchings

The transpose of a chain map into a complex with cancelling pairs is a chain map out of the
transposed complex, and the pairs, the partners and the absence of cycles are kept.  So a matching
cancels on the transposed counts in every flavour, although over the integers the homology of
these is no function of that of the counts.  Signs of the generators that change along a
differential change neither its cycles nor its boundaries.  Together these carry the cancellation
for a move of one family of circles to the other family (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9).

## Main results

* `FloerTheory.nonempty_linearEquiv_of_matching_swap_zero`,
  `FloerTheory.nonempty_linearEquiv_of_matching_swap`: transposes of matchings into the target.
* `FloerTheory.nonempty_linearEquiv_of_signs`: differentials twisted by signs.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open Function (swap)
open scoped Polynomial

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R] {G G' G'' Q : Type*} {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R}

/-- Transposes exchange the factors of a convolution. -/
theorem convolve_swap (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) :
    convolve (swap b) (swap a) = swap (convolve a b) := by
  funext z x n
  show convolve (swap b) (swap a) z x n = convolve a b x z n
  rw [convolve, convolve]
  refine finsum_congr fun y => ?_
  refine Finset.sum_nbij' (fun i => n - i) (fun i => n - i) ?_ ?_ ?_ ?_ fun i _ => ?_
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i _; exact sub_sub_cancel n i
  · intro i _; exact sub_sub_cancel n i
  rw [sub_sub_cancel]
  exact mul_comm _ _

/-- Finite support is kept by transposing. -/
theorem hasFiniteSupport_swap {a : G → G' → ℤ → R} (h : HasFiniteSupport a) :
    HasFiniteSupport (swap a) where
  neg x y n hn := h.neg y x n hn
  finite x y := h.finite y x

/-- The pairs read from their second members to their first. -/
abbrev swappedPairs (e : G ⊕ (Q ⊕ Q) ≃ G') : G ⊕ (Q ⊕ Q) ≃ G' :=
  ((Equiv.refl G).sumCongr (Equiv.sumComm Q Q)).trans e

omit [CommRing R] in
/-- The steps of the transposed block out of the source are those of the block, backwards. -/
theorem sourceBlockCoeff_swap (f : G → G' → ℤ → R) (e : G ⊕ (Q ⊕ Q) ≃ G') (a b : G ⊕ Q) (n : ℤ) :
    sourceBlockCoeff (swap f) (swap c') ((Equiv.sumAssoc G Q Q).trans (swappedPairs e)) a b n =
      blockCoeff f c' ((matchingSplit G Q).trans e) b a n := by
  rcases a with x | q <;> rcases b with y | r <;> rfl

/-- A relation inside the opposite of one without cycles has no cycle. -/
theorem not_transGen_of_swap {α : Type*} {r r' : α → α → Prop}
    (h : ∀ a, ¬ Relation.TransGen r a a) (h' : ∀ a b, r' a b → r b a) (a : α) :
    ¬ Relation.TransGen r' a a := fun ha => h a <| by
  have key : ∀ {b c}, Relation.TransGen r' b c → Relation.TransGen r c b := fun hbc => by
    induction hbc with
    | single hs => exact .single (h' _ _ hs)
    | tail _ hs ih => exact .head (h' _ _ hs) ih
  exact key ha

variable [Finite G] [Finite Q] (e : G ⊕ (Q ⊕ Q) ≃ G') {f : G → G' → ℤ → R}

/-- **The transpose of a matching, on levels bounded below**: the hypotheses are those of
`FloerTheory.nonempty_linearEquiv_of_matching_zero`. -/
theorem nonempty_linearEquiv_of_matching_swap_zero (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hsq' : convolve c' c' = 0) (hcomm : convolve f c' = convolve c f)
    (hpartner : ∀ x, IsUnit (f x (e (.inl x)) 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b 0 ≠ 0) a a)
    {F : Flavour} (hF : BddBelow F.levels) :
    Nonempty (levelHomology (swap c') F.levels ≃ₗ[R[X]] levelHomology (swap c) F.levels) :=
  nonempty_linearEquiv_of_sourceMatching_zero (f := swap f) (swappedPairs e)
    (fun x y => hc y x) (fun x y => hc' y x) (fun x y => hf y x)
    ((convolve_swap c' c').trans (congrArg swap hsq'))
    ((convolve_swap _ _).trans ((congrArg swap hcomm.symm).trans (convolve_swap _ _).symm))
    hpartner hpair
    (not_transGen_of_swap hcycle
      fun _ _ hab => ⟨hab.1.symm, sourceBlockCoeff_swap f e _ _ 0 ▸ hab.2⟩) hF

/-- **The transpose of a matching, in every flavour**: the hypotheses are those of
`FloerTheory.nonempty_linearEquiv_of_matching`. -/
theorem nonempty_linearEquiv_of_matching_swap (hc : HasFiniteSupport c)
    (hc' : HasFiniteSupport c') (hf : HasFiniteSupport f) (hsq' : convolve c' c' = 0)
    (hcomm : convolve f c' = convolve c f) (hpartner : ∀ x, IsUnit (f x (e (.inl x)) 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b n ≠ 0) a a) (F : Flavour) :
    Nonempty (levelHomology (swap c') F.levels ≃ₗ[R[X]] levelHomology (swap c) F.levels) :=
  nonempty_linearEquiv_of_sourceMatching (f := swap f) (swappedPairs e)
    (hasFiniteSupport_swap hc) (hasFiniteSupport_swap hc') (hasFiniteSupport_swap hf)
    ((convolve_swap c' c').trans (congrArg swap hsq'))
    ((convolve_swap _ _).trans ((congrArg swap hcomm.symm).trans (convolve_swap _ _).symm))
    hpartner hpair
    (not_transGen_of_swap hcycle
      fun _ _ ⟨n, hne, hab⟩ =>
        ⟨n, hne.imp_left Ne.symm, sourceBlockCoeff_swap f e _ _ n ▸ hab⟩) F

omit [Finite G] [Finite Q] in
/-- **Signs that change along a differential**: multiplying every coefficient by the sign of its
end keeps the homology of all levels, as the signs anticommute with the differential, so keep its
cycles and its boundaries. -/
theorem nonempty_linearEquiv_of_signs {C : G → G → ℤ → R} (s : G → ℤˣ)
    (hC : ∀ x y n, C x y n = ((s y : ℤ) : R) * c x y n)
    (hs : ∀ x y n, c x y n ≠ 0 → s y = -s x) (L : Set ℤ) :
    Nonempty (levelHomology C L ≃ₗ[R[X]] levelHomology c L) := by
  classical
  let u : G → Rˣ := fun x => Units.map (Int.castRingHom R).toMonoidHom (s x)
  let σ : (G × L →₀ R) ≃ₗ[R] (G × L →₀ R) :=
    Finsupp.basisSingleOne.equiv
      ((Finsupp.basisSingleOne : Module.Basis (G × L) R (G × L →₀ R)).unitsSMul fun p => u p.1)
      (Equiv.refl _)
  have hσ : ∀ (p : G × L) (r : R), σ (Finsupp.single p r) = Finsupp.single p (r * u p.1) :=
    fun p r => by
      have h1 : σ (Finsupp.single p 1) = Finsupp.single p (u p.1 : R) := by
        have := Module.Basis.equiv_apply (Finsupp.basisSingleOne) p
          ((Finsupp.basisSingleOne : Module.Basis (G × L) R (G × L →₀ R)).unitsSMul fun p => u p.1)
          (Equiv.refl (G × L))
        simpa [σ, Module.Basis.unitsSMul_apply, Units.smul_def] using this
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h1, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, mul_one]
  set δ := levelDifferential c L with hδdef
  have hCσ : ∀ v, levelDifferential C L v = σ (δ v) := fun v => LinearMap.congr_fun
    (f := levelDifferential C L) (g := σ.toLinearMap ∘ₗ δ) (Finsupp.lhom_ext fun p r => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, δ, levelDifferential,
        Finsupp.linearCombination_single, map_smul]
      rw [show σ (∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) =
        ∑ᶠ p' : G × L, σ (Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) from
          σ.toAddEquiv.map_finsum _]
      refine congrArg (r • ·) (finsum_congr fun p' => ?_)
      rw [hσ, hC, mul_comm]
      rfl) v
  have hanti : ∀ v, δ (σ v) = -σ (δ v) := fun v => LinearMap.congr_fun
    (f := δ ∘ₗ σ.toLinearMap) (g := -(σ.toLinearMap ∘ₗ δ)) (Finsupp.lhom_ext fun p r => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hσ, δ,
        levelDifferential, Finsupp.linearCombination_single, map_smul, ← smul_neg]
      rw [mul_smul]
      congr 1
      rw [show σ (∑ᶠ p' : G × L, Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) =
          ∑ᶠ p' : G × L, σ (Finsupp.single p' (c p.1 p'.1 ((p.2 : ℤ) - p'.2))) from
            σ.toAddEquiv.map_finsum _,
        ← finsum_neg_distrib]
      refine ((DistribMulAction.toAddEquiv _ (u p.1)).map_finsum _).trans
        (finsum_congr fun p' => ?_)
      simp only [DistribMulAction.toAddEquiv_apply, Units.smul_def, Finsupp.smul_single,
        smul_eq_mul,
        hσ, ← Finsupp.single_neg]
      rcases eq_or_ne (c p.1 p'.1 ((p.2 : ℤ) - p'.2)) 0 with h | h
      · simp [h]
      · simp [u, hs _ _ _ h, mul_comm]) v
  have hcyc : stableCycles (lowerLevel R G L) (levelDifferential C L) =
      stableCycles (lowerLevel R G L) δ := by
    ext v
    exact forall_congr' fun P => by rw [hCσ, σ.map_eq_zero_iff]
  have hran : LinearMap.range (levelDifferential C L) = LinearMap.range δ := by
    ext w
    simp only [LinearMap.mem_range, hCσ]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨-σ v, by rw [map_neg, hanti, neg_neg]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨-σ.symm v, by rw [map_neg, map_neg, ← hanti, σ.apply_symm_apply]⟩
  have key : levelHomology C L = levelHomology c L := by
    unfold levelHomology polynomialHomology
    rw [hran, hcyc]
  exact ⟨key ▸ LinearEquiv.refl R[X] _⟩

end FloerTheory

end
