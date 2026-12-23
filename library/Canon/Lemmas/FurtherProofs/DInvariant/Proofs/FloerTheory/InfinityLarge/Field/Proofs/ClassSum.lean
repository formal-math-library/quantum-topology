import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Count

/-!
# The excess of all generators from that of some classes

When no count joins two classes of generators and the folded differential squares to zero, every
class has at least as large a kernel as image, so the excess of all generators is at least that of
some classes.  On a diagram of a rational homology sphere the signed counts between all generators
are, at generic paths, sums of the signs of the discs, and their folded differential squares to
zero modulo every prime, as no class of discs leaves a structure.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.card_mul_excess_le`: the bound by some
  classes.
*
  `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.holdsForGenericPath_integralCoefficients_univ`:
  the counts and squares.
-/

open scoped Manifold ContDiff Polynomial ENNReal

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.Degeneration

open FloerAnalysis.AnalyticBridge (data pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory

/-- **The excess of all generators is at least that of some classes.** -/
theorem card_mul_excess_le {k G L : Type*} [Field k] [Finite G] [Fintype L] (lab : G → L)
    (c : G → G → ℤ → k) (hzero : ∀ x y n, lab x ≠ lab y → c x y n = 0)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (T : Finset L) {e : ℤ}
    (he : ∀ l ∈ T,
      (finrank k (LinearMap.ker (foldedDifferential
          fun x y : {x // lab x ∈ ({l} : Set L)} => c x.1 y.1)) : ℤ) =
        finrank k (LinearMap.range (foldedDifferential
          fun x y : {x // lab x ∈ ({l} : Set L)} => c x.1 y.1)) + e) :
    (T.card : ℤ) * e ≤ (finrank k (LinearMap.ker (foldedDifferential c)) : ℤ) -
      finrank k (LinearMap.range (foldedDifferential c)) := by
  classical
  let E : (Σ l, {x // lab x ∈ ({l} : Set L)}) ≃ G :=
    { toFun := fun p => p.2.1
      invFun := fun x => ⟨lab x, x, rfl⟩
      left_inv := by
        rintro ⟨l, x, hx⟩
        obtain rfl : lab x = l := hx
        rfl
      right_inv := fun _ => rfl }
  have hc : ∀ l (x y : {x // lab x ∈ ({l} : Set L)}) n,
      c (E ⟨l, x⟩) (E ⟨l, y⟩) n = c x.1 y.1 n := fun _ _ _ _ => rfl
  have hne : ∀ l l' (x : {x // lab x ∈ ({l} : Set L)}) (y : {x // lab x ∈ ({l'} : Set L)}) n,
      l ≠ l' → c (E ⟨l, x⟩) (E ⟨l', y⟩) n = 0 := fun l l' x y n h => hzero _ _ n fun he' =>
    h ((show lab x.1 = l from x.2).symm.trans (he'.trans (show lab y.1 = l' from y.2)))
  obtain ⟨hk, hr⟩ := LargeSurgery.finrank_folded_sigma E hc hne
  have hle : ∀ l, (finrank k (LinearMap.range (foldedDifferential
      fun x y : {x // lab x ∈ ({l} : Set L)} => c x.1 y.1)) : ℤ) ≤
      finrank k (LinearMap.ker (foldedDifferential
        fun x y : {x // lab x ∈ ({l} : Set L)} => c x.1 y.1)) := fun l => by
    exact_mod_cast Submodule.finrank_mono
      (LinearMap.range_le_ker_iff.2 (LinearMap.ext (LargeSurgery.folded_sigma_sq E hc hne hsq l)))
  rw [hk, hr, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    fun l _ _ => sub_nonneg.2 (hle l))
  rw [Finset.sum_congr rfl fun l hl => sub_eq_iff_eq_add'.2 (he l hl), Finset.sum_const,
    nsmul_eq_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The signed counts between all generators** at generic paths of a rational homology sphere:
sums of signs of discs, with a folded differential of square zero modulo every prime. -/
theorem holdsForGenericPath_integralCoefficients_univ
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (or : D.Orientations) :
    D.HoldsForGenericPath fun J =>
      (∀ x y : (univ : Set D.Generator), integralCoefficients or J univ x y =
        DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
          (fun a b (t : Disc D.lower D.upper J a b) =>
            CoherentOrientation.diskSign or (x := a) (y := b) J t.1.1 t.2.1)
          D.basepoint x.1 y.1) ∧
      ∀ q : ℕ, q.Prime → ∀ v,
        foldedDifferential (fun (x y : (univ : Set D.Generator)) n =>
            (integralCoefficients or J univ x y n : ZMod q))
          (foldedDifferential (fun (x y : (univ : Set D.Generator)) n =>
            (integralCoefficients or J univ x y n : ZMod q)) v) = 0 := by
  classical
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := (NegativeDefinite.finite_and_natCard_vectorFieldClass o hY).1
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  refine AnalyticDiagram.holdsForGenericPath_mono (InfinityPrime.holdsForGenericPath_forall_mem
    Finset.univ (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun t _ =>
      AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_isRegular D hd)
        (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t)) fun J hJ => ?_
  choose σ hσ using fun x : D.Generator =>
    (SpinClass.existsUnique_mem_spinGenerators D x).exists
  constructor
  · intro x y
    have hreg := (hJ (σ x.1) (Finset.mem_univ _)).1
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
    have hnn : ∀ (a b : D.Generator) (s : Disc D.lower D.upper J a b) n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n → 0 ≤ n := by
      rintro a b ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
      exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hreg.1 hu
        ((pointed D hd).w_notMem (0 : Fin 1)) hn
    refine funext fun n => integralHomology_count_eq_weightCount or J hnn
      ((pointed D hd).w_notMem (0 : Fin 1)) (x := x.1) (y := y.1) ?_
    by_cases hc : Nonempty (Cls D.lower D.upper x.1 y.1)
    · have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators (σ x.1)) := by
        refine AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible
          ((RationalGrading.isAdmissibleFor hY D .plus (σ x.1)).2 fun h => ?_)
          (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators (σ x.1))))
        exact absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
      exact (data D hd).finite_levelDisc hp hp' hreg.1 hreg.2 rfl (0 : Fin 1) hw hanti (hσ x.1)
        ((SpinClass.mem_spinGenerators_iff_joined D (hσ x.1)).2 hc) n
    · have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 n) :=
        ⟨fun s => hc ⟨s.1.1.1⟩⟩
      infer_instance
  · intro q hq
    have : Fact q.Prime := ⟨hq⟩
    let E : (Σ t, D.spinGenerators t) ≃ (univ : Set D.Generator) :=
      { toFun := fun p => ⟨p.2.1, mem_univ _⟩
        invFun := fun y => ⟨σ y.1, y.1, hσ y.1⟩
        left_inv := by
          rintro ⟨t, y, hy⟩
          obtain rfl := (SpinClass.existsUnique_mem_spinGenerators D y).unique (hσ y) hy
          rfl
        right_inv := fun _ => rfl }
    obtain ⟨Φ, hΦ⟩ := LargeSurgery.exists_folded_sigma_equiv (K := ZMod q)
      (c := fun (x y : (univ : Set D.Generator)) n =>
        (integralCoefficients or J univ x y n : ZMod q))
      (cc := fun t (x y : D.spinGenerators t) n =>
        (integralCoefficients or J (D.spinGenerators t) x y n : ZMod q))
      E (fun _ _ _ _ => rfl) fun i j x y n hne => by
        rw [InfinityPrime.integralCoefficients_eq_zero_of_isEmpty or J n
          ⟨fun φ => hne (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D x.2 y.2 φ)⟩,
          Int.cast_zero]
    refine fun v => Φ.injective (funext fun t => ?_)
    have H := isGradedBy_integralCoefficients or J (hM _)
      (RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t))
    obtain ⟨w, hw⟩ := reduceModulo_surjective q (Φ v t)
    rw [hΦ, hΦ, map_zero, ← hw, foldedDifferential_reduceModulo H,
      foldedDifferential_reduceModulo H,
      foldedDifferential_foldedDifferential H ((hJ t (Finset.mem_univ t)).2 or).1, map_zero]
    rfl

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
