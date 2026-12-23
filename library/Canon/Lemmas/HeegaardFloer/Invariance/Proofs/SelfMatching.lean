/-
A diagram matched with itself by continuation.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PathIndependence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StronglyAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.ClassPartition
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.Matching
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.WeightedCount

/-!
# Independence of the path on one diagram

For a `Spin^c` structure for which a diagram is admissible, as the flavour requires, generic
paths have isomorphic homology over the field with two elements.  Over the integers the same map,
with each solution of the continuation equation weighted by a sign, gives the isomorphism for one
system of orientations as soon as the signed broken pairs over each class balance.  So the diagram
is matched with itself by the identity (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 4.1, p.52 and p.40).

## Main definitions

* `HeegaardFloer.HasBalancedContinuationSigns D hd or G`: the signs of the solutions.

## Main results

* `HeegaardFloer.holdsForGenericPath_homology_equiv_self`: independence of the path modulo two.
* `HeegaardFloer.haveMatchedHomologies_self`: the matching of the diagram with itself.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Continuation
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)

/-- Signs for the solutions of index zero of the families that join two regular paths: a constant
solution is a unit and, over each class out of `G`, the signed pairs of a disc and a solution
have the sum of the signed pairs of a solution and a disc. -/
def HasBalancedContinuationSigns (or : D.Orientations) (G : Set D.Generator) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (J J' : D.StructurePath), IsRegular D hd J → IsRegular D hd J' →
    ∀ K, IsPathJoining K J J' 1 → (∀ t, (data D hd).IsPath (K t)) →
    (∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ familyPoints (D := pointed D hd) K a b φ, (∃ z z', u z ≠ u z') →
        IsRegularMember 3 K (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd))
          a.1 b.1 u) →
    ∃ ε : ∀ x y : D.Generator, Point (familyPoints (D := pointed D hd) K) x y → ℤ,
      (∀ x ∈ G, ∀ t : Point (familyPoints (D := pointed D hd) K) x x,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 0 →
          IsUnit (ε x x t)) ∧
      ∀ x ∈ G, ∀ (v : D.Generator) (χ : Cls D.lower D.upper x v),
        ∑ᶠ t : {t : Σ y, Disc D.lower D.upper J x y ×
            Point (familyPoints (D := pointed D hd) K) y v //
              juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
          CoherentOrientation.diskSign or J t.1.2.1.1.1 t.1.2.1.2.1 * ε t.1.1 v t.1.2.2 =
        ∑ᶠ t : {t : Σ y, Point (familyPoints (D := pointed D hd) K) x y ×
            Disc D.lower D.upper J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
          ε x t.1.1 t.1.2.1 * CoherentOrientation.diskSign or J' t.1.2.2.1.1 t.1.2.2.2.1

variable {D}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The levels of hat and `+` are bounded below. -/
theorem bddBelow_levels_of_neg_one_notMem {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    BddBelow f.levels := by
  rcases f.levels_eq with h | h | h | h
  · exact h ▸ bddBelow_singleton
  · exact h ▸ bddBelow_Ici
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; exact mem_Iio.2 (by norm_num)) hf
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; trivial) hf

variable {s : Manifold.VectorFieldClass (𝓡 3) Y} {f : Flavour}

include hd in
/-- **Generic paths have isomorphic homology modulo two** on the generators of a structure for
which the diagram is admissible. -/
theorem holdsForGenericPath_homology_equiv_self (hf : D.IsAdmissibleFor f s) :
    D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J' =>
      Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        D.homology J' f (D.spinGenerators s)) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hS := isClassClosed_spinGenerators hd (D := D) s
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    fun J hJ => AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J' hJ' => ?_
  by_cases h : (-1 : ℤ) ∈ f.levels
  · exact (data D hd).nonempty_levelHomology_equiv_of_strongAntichain (by norm_num)
      ENNReal.ofNat_ne_top rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2
      (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hf.1 h) hμ) hS f
  · exact (data D hd).nonempty_levelHomology_equiv_of_antichain (by norm_num)
      ENNReal.ofNat_ne_top rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2
      (AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hf.2 h) hμ) hS
      (bddBelow_levels_of_neg_one_notMem h)

include hd in
/-- **A diagram is matched with itself**, systems of orientations unchanged, once the solutions of
continuation have balanced signs. -/
theorem haveMatchedHomologies_self (hf : D.IsAdmissibleFor f s)
    (hsigns : ∀ or : D.Orientations, HasBalancedContinuationSigns D hd or (D.spinGenerators s)) :
    HaveMatchedHomologies D D f s := by
  classical
  refine ⟨id, fun _ _ _ _ _ h => h, ?_⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hS := isClassClosed_spinGenerators hd (D := D) s
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    (holdsForGenericPath_homology_equiv_self hd hf)) fun J ⟨hJ, hmod⟩ => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D hd) hmod) fun J' ⟨hJ', hmod'⟩ =>
      ⟨hmod', fun or => ?_⟩
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s) := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
        (hf.1 h) hμ).hasDomainAntichain
    · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hf.2 h) hμ
  obtain ⟨K, hjoin, hK, hreg⟩ :=
    Continuation.exists_genericFamily (data D hd) hp hp' hJ.1 hJ'.1
  obtain ⟨ε, hunit, hends⟩ := hsigns or J J' hJ hJ' K hjoin hK hreg
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have := (pointed D hd).finite_generator
  have : Finite (D.spinGenerators s) := Subtype.finite
  have hclosed : ∀ x y : D.Generator, x ∈ D.spinGenerators s →
      Nonempty (Cls D.lower D.upper x y) → y ∈ D.spinGenerators s :=
    fun x y hx hc => (hS x y hc).1 hx
  have hN := (data D hd).mapInputs hp hp' rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2 hjoin hK hreg hanti
  have hnn : ∀ {J : D.StructurePath}, (data D hd).IsPath J → ∀ (x y : D.Generator)
      (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n := by
    rintro J hJ x y ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ hu
      ((pointed D hd).w_notMem (0 : Fin 1)) hn
  have hfin : ∀ {J : D.StructurePath}, IsRegular D hd J → ∀ x ∈ D.spinGenerators s,
      ∀ y ∈ D.spinGenerators s, ∀ n,
        Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n) :=
    fun hJ x hx y hy n =>
      (data D hd).finite_levelDisc hp hp' hJ.1 hJ.2 rfl (0 : Fin 1) hw hanti hx hy n
  let cD : D.StructurePath → ↥(D.spinGenerators s) → ↥(D.spinGenerators s) → ℤ → ℤ :=
    fun J a b => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun a b (t : Disc D.lower D.upper J a b) => CoherentOrientation.diskSign or J t.1.1 t.2.1)
      D.basepoint a.1 b.1
  let F : ↥(D.spinGenerators s) → ↥(D.spinGenerators s) → ℤ → ℤ :=
    fun a b => DiscLevels.weightCount (fun _ _ t : _ => t.1.1) ε D.basepoint a.1 b.1
  have heq : ∀ {J : D.StructurePath}, IsRegular D hd J →
      D.integralHomology or J f (D.spinGenerators s) = levelHomology (cD J) f.levels := by
    intro J hJ
    refine congrArg (fun c => levelHomology c f.levels) (funext fun a => funext fun b => funext
      fun n => ?_)
    exact integralHomology_count_eq_weightCount or J (hnn hJ.1) hz (hfin hJ a.1 a.2 b.1 b.2 n)
  rw [id_eq, heq hJ, heq hJ']
  have hnnN : ∀ x y (t : Point (familyPoints (D := pointed D hd) K) x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n :=
    fun x y t => hN.nonneg x y _ ⟨_, t.2.2⟩
  have hc : ∀ {J : D.StructurePath}, IsRegular D hd J → ∀ a b n, n < 0 → cD J a b n = 0 :=
    fun hJ a b n hn => DiscLevels.weightCount_of_neg (hnn hJ.1) a.1 b.1 hn
  have hF : ∀ a b n, n < 0 → F a b n = 0 :=
    fun a b n hn => DiscLevels.weightCount_of_neg hnnN a.1 b.1 hn
  have hcomm : FlavourLevels.convolve F (cD J') = FlavourLevels.convolve (cD J) F :=
    funext fun x => funext fun v => funext fun n => (DiscLevels.convolve_weightCount_comm
      (wA := fun a b (t : Disc D.lower D.upper J a b) =>
        CoherentOrientation.diskSign or J t.1.1 t.2.1)
      (wB := ε) (wA' := ε)
      (wB' := fun a b (t : Disc D.lower D.upper J' a b) =>
        CoherentOrientation.diskSign or J' t.1.1 t.2.1) hz
      (hnn hJ.1) hnnN hclosed (hfin hJ) hN.finite hnnN (hnn hJ'.1) hN.finite (hfin hJ')
      fun χ _ => hends x.1 x.2 v.1 χ).symm
  have hdiag : ∀ x : ↥(D.spinGenerators s), IsUnit (F x x 0) := fun x => by
    have hcard := (data D hd).natCard_counted_self_zero hp hp' rfl (0 : Fin 1) hJ.1 hJ.2 hjoin hK
      hanti x.2
    obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
    show IsUnit (DiscLevels.weightCount _ _ _ _ _ _)
    rw [DiscLevels.weightCount, finsum_eq_single _ t fun b hb => absurd (hsub.elim b t) hb]
    exact hunit x.1 x.2 t.1 t.2
  by_cases h : (-1 : ℤ) ∈ f.levels
  · have hstrong := AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
      (hf.1 h) hμ
    obtain ⟨wt, hwt⟩ := (data D hd).exists_weight_lt_of_nonempty rfl (0 : Fin 1) hjoin hK
      (S := D.spinGenerators s) ⊤ hstrong.eq_zero
    have hsupp : ∀ {A : D.Generator → D.Generator → Type}
        {g : ∀ x y, A x y → Cls D.lower D.upper x y} (w : ∀ x y, A x y → ℤ) (a b : D.Generator),
        Finite (A a b) → {n | DiscLevels.weightCount g w D.basepoint a b n ≠ 0}.Finite :=
      fun {A g} w a b _ => (DiscLevels.finite_setOf_exists_isClassMultiplicity (g a b) hz).subset
        fun n hn => (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩
    have hs : ∀ {J : D.StructurePath}, IsRegular D hd J →
        FlavourLevels.HasFiniteSupport (cD J) := fun hJ => ⟨hc hJ, fun a b => hsupp _ a.1 b.1
      ((data D hd).finite_disc_of_strong hp hp' rfl hstrong hJ.1 hJ.2 a.2 b.2)⟩
    exact FlavourLevels.nonempty_linearEquiv_of_triangular (hs hJ) (hs hJ')
      ⟨hF, fun a b => hsupp ε a.1 b.1 ((data D hd).finite_point_of_strong hp hp' rfl
        hstrong hJ.1 hJ.2 hJ'.1 hJ'.2 hjoin hK hreg a.2 b.2)⟩ hcomm (e := Equiv.refl _) (E := wt)
      ⟨hdiag, fun x y n hne => hwt x y n (AddSubmonoid.mem_top n)
        (DiscLevels.nonempty_of_weightCount_ne_zero hne)⟩ f
  · obtain ⟨wt, hwt⟩ := (data D hd).exists_weight_lt_of_nonempty rfl (0 : Fin 1) hjoin hK ⊥
      hanti.eq_zero
    exact FlavourLevels.nonempty_linearEquiv_of_triangular_zero (e := Equiv.refl _) (E := wt)
      (hc hJ) (hc hJ') hF hcomm hdiag
      (fun x y hne =>
        (hwt x y 0 (zero_mem _) (DiscLevels.nonempty_of_weightCount_ne_zero hne)).imp_left
          And.left) (bddBelow_levels_of_neg_one_notMem h)

end HeegaardFloer
