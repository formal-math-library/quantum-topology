/-
The kernels of the powers of the variable of a class do not depend on the path or on the data.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.RegularContinuation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaTransfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DiagramCriterion
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Pieces

/-!
# Change of the path of the surgery

Each level of a twisted triangle chooses a path and data of the diagram of the surgery of its own.
On a `Spin^c` class of an admissible diagram continuation gives, between regular paths of any two
data, equivalences up to every multiplicity whose coefficients come from classes of index zero
(Ozsváth and Szabó, Theorem 4.1), so keep a relative grading without indeterminacy.  So the
graded homology of the kernel of each power of `U` is the same at all these paths.

## Main results

* `KnotFloer.SurgeryFormula.levelDifferential_sq_of_isPlusRegular`: the squares vanish.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece_of_paths`: the kernels agree.
* `KnotFloer.SurgeryFormula.exists_piece_of_levels`: the piece of a class from such levels.
-/

noncomputable section

open Set Finsupp HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels FloerAnalysis.ConeTails
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower FloerAnalysis.AnalyticBridge
  FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticBridge
open scoped Manifold ContDiff ENNReal Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} [Finite D.Generator]
  {hd : 0 < D.genus + 1 - 1}
  (hadm : D.IsAdmissible) {s : Manifold.VectorFieldClass (𝓡 3) Y} {S : Set D.Generator}
  (hS : S = D.spinGenerators s)

include hadm hS in
omit [Finite D.Generator] in
/-- At a regular path of any data the counts on a class square to zero. -/
theorem levelDifferential_sq_of_isPlusRegular {A : AnalyticData (pointed D hd)}
    {J : D.StructurePath} (hJ : IsPlusRegular A J)
    (v : S × Flavour.plus.levels →₀ ZMod 2) :
    levelDifferential (count D J S) Flavour.plus.levels
      (levelDifferential (count D J S) Flavour.plus.levels v) = 0 := by
  subst hS
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have h : DiscLevels.Inputs D.lower D.upper D.basepoint J (D.spinGenerators s) :=
    A.levelInputs (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1) hw
      (hasDomainAntichain_of_isAdmissible (AnalyticBridge.isAdmissible_pointed D hd hadm) _)
      (fun x y hx hc => ((HeegaardFloer.isClassClosed_spinGenerators hd s) x y hc).1 hx)
      fun x _ => MinusParity.parity_eq_zero MinusParity.systemInputs _ rfl A hJ.1 hJ.2 x
  exact levelMap_sq_eq_zero h Flavour.plus
    (isSummable_hat_plus fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn).2 v

include hadm hS in
/-- **The kernels at two paths**: at regular paths of any two data the graded homologies of the
kernels of the powers of `U` on a class are isomorphic. -/
theorem hasRelativelyGradedEquiv_deltaPiece_of_paths {M : D.Generator → ℤ}
    (hM : D.IsRelativeGrading S M)
    (h0 : D.gradingIndeterminacy S = 0)
    {A A' : AnalyticData (pointed D hd)} {J J' : D.StructurePath} (hJ : IsPlusRegular A J)
    (hJ' : IsPlusRegular A' J')
    (hsq : ∀ v, levelDifferential (count D J S) Flavour.plus.levels
      (levelDifferential (count D J S) Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelDifferential (count D J' S) Flavour.plus.levels
      (levelDifferential (count D J' S) Flavour.plus.levels v) = 0) (n : ℕ) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (deltaPiece (isPlusComplex_levels (isGradedBy_levelCount J hM h0) hsq).commute
        (levelDegree fun x : S => M x.1) n)
      (deltaPiece (isPlusComplex_levels (isGradedBy_levelCount J' hM h0) hsq').commute
        (levelDegree fun x : S => M x.1) n) := by
  subst hS
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  let P := pointed D hd
  let S : Set P.Generator := D.spinGenerators s
  have := P.finite_generator
  have : Finite S := Subtype.finite
  have hS : IsClassClosed P S := HeegaardFloer.isClassClosed_spinGenerators hd s
  have hanti := hasDomainAntichain_of_isAdmissible (AnalyticBridge.isAdmissible_pointed D hd hadm) S
  have hdeg : ∀ (x y : S) (φ : Cls D.lower D.upper x.1 y.1) (k : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ k →
      M y.1 = M x.1 + 2 * k := fun x y φ k hμ hk => by
    have h := hM x.1 x.2 y.1 y.2 φ 0 k hμ hk
    rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (D.spinGenerators s) = 0 from h0] at h
    simp only [Nat.cast_zero, Int.modEq_zero_iff] at h
    omega
  let R : PlusPath P → PlusPath P → Prop := fun K K' =>
    ∃ f, IsEquivUpTo n (setCount P (0 : Fin 1) K S) (setCount P (0 : Fin 1) K' S) f ∧
      ∀ (x y : S) (k : ℤ), f x y k ≠ 0 → M y.1 = M x.1 + 2 * k
  have hone : ∀ (B : AnalyticData P) (K K' : PlusPath P), IsPlusRegular B K →
      IsPlusRegular B K' → R K K' := fun B K K' hK hK' => by
    obtain ⟨f, hf, hcls⟩ := B.exists_isEquivUpTo_setCount_classes hp ENNReal.ofNat_ne_top rfl
      (0 : Fin 1) hK.1 hK.2 hK'.1 hK'.2 hanti hS n
    exact ⟨f, hf, fun x y k hne => by
      obtain ⟨φ, hμ, hk⟩ := hcls x y k hne
      exact hdeg x y φ k hμ hk⟩
  obtain ⟨f, hf, hfd⟩ : R J J' := A.rel_of_two_data A' (fun K => P.IsMinusRegular 3 K) (R := R)
    (fun K L Q ⟨f, hf, hfd⟩ ⟨g, hg, hgd⟩ => ⟨convolve f g, hf.comp hg
      (setCount_of_neg _ K S) (setCount_of_neg _ L S) (setCount_of_neg _ Q S), fun x y k hne => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h => hne (finsum_eq_zero_of_forall_eq_zero h)
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have := hfd x z i (left_ne_zero_of_mul hi)
      have := hgd z y (k - i) (right_ne_zero_of_mul hi)
      omega⟩)
    (fun K K' h h' hr hr' => hone A K K' ⟨h, hr⟩ ⟨h', hr'⟩)
    (fun K K' h h' hr hr' => hone A' K K' ⟨h, hr⟩ ⟨h', hr'⟩)
    (fun B _ => by
      obtain ⟨G, hG, hGd, hGP⟩ := B.holdsForGenericPath_isMinusRegular hp ENNReal.ofNat_ne_top
      exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩)
    hJ.1 hJ.2 hJ'.1 hJ'.2
  exact hf.hasRelativelyGradedEquiv_deltaPiece hfd (isGradedBy_levelCount J hM h0)
    (isGradedBy_levelCount J' hM h0) hsq hsq' (Nat.le_succ n)

include hadm hS in
/-- **The piece of a class from levels with paths and complexes of their own**: at a regular path
a class has the homology of the cone of `C₁` when, for arbitrarily large levels, regular paths of
some data compare it with cones of complexes equivalent to `C₁`. -/
theorem exists_piece_of_levels
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0) {A : AnalyticData (pointed D hd)}
    {J : D.StructurePath} (hJ : IsPlusRegular A J) {G : Type} {C₁ : KnotComplex G}
    (hC₁ : HasFlipEquivalence C₁) {l : ℤ → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hl : (∀ r, ∃ N, ∀ k ≥ N, r ≤ l (σ * k)) ∧ ∀ r, ∃ M, ∀ k ≤ M, l (σ * k) ≤ r)
    (h : ∃ M₁ : {M : D.Generator → ℤ // D.IsRelativeGrading S M}, ∀ N₁ : ℕ, ∃ N ≥ N₁,
      ∃ (C : KnotComplex G) (hC : HasFlipEquivalence C), Nonempty (KnotEquivalence C C₁) ∧
        ∃ (A' : AnalyticData (pointed D hd)) (J' : D.StructurePath), IsPlusRegular A' J' ∧
          Nonempty (SurgeryComparisonData hC (fun k => l (σ * k)) σ
            (fun k => coneShift l 1 (σ * k)) (count D J' S) (fun x : S => M₁.1 x) N)) :
    ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M},
      HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C₁ hC₁ l 1)
        (D.homologyDegree J .plus (D.spinGenerators s) M) := by
  subst hS
  obtain ⟨M₁, hdata⟩ := h
  have hsq := levelDifferential_sq_of_isPlusRegular hadm (rfl : D.spinGenerators s = _) hJ
  refine ⟨M₁, ?_⟩
  have key : ∀ N₁ : ℕ, ∃ N ≥ N₁, ∀ (l' sh : ℤ → ℤ), (fun k => l (σ * k)) = l' →
      (fun k => coneShift l 1 (σ * k)) = sh → (∀ k, sh (k + σ) = sh k + 2 * l' k) →
      ∃ a b, IsWindow C₁ l' σ a b ∧
        ∃ PW : IsPlusComplex (windowEnd (coneU C₁ l') (window C₁ l' σ a b))
          (windowEnd (coneDifferential C₁ hC₁ l' σ) (window C₁ l' σ a b))
          (fun x : window C₁ l' σ a b => shiftGrading C₁ l' sh x),
          HasRelativelyGradedEquiv (R := ZMod 2)
            (deltaPiece (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq).commute
              (levelDegree fun x : D.spinGenerators s => M₁.1 x) N)
            (deltaPiece PW.commute
              (fun x : window C₁ l' σ a b => shiftGrading C₁ l' sh x) N) := fun N₁ => by
    obtain ⟨N, hN, C, hC, ⟨e⟩, A', J', hreg, ⟨E⟩⟩ := hdata (max N₁ 1)
    refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
    rintro _ _ rfl rfl hstep
    have hsq' := levelDifferential_sq_of_isPlusRegular hadm (rfl : D.spinGenerators s = _) hreg
    obtain ⟨a, b, hwin, PW, he⟩ := E.exists_window_equiv (isGradedBy_levelCount J' M₁.2 h0) hsq'
      (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)) hstep
    exact e.exists_window_equiv hC hC₁ hstep hl.1 hl.2
      (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq) ⟨a, b, hwin, PW,
      hasRelativelyGradedEquiv_trans (hasRelativelyGradedEquiv_deltaPiece_of_paths hadm rfl M₁.2 h0
        hJ hreg hsq hsq' N) he⟩
  rcases hσ with rfl | rfl
  · refine hasRelativelyGradedEquiv_homologyDegree_of_delta M₁ h0 hsq hC₁ fun N₁ => ?_
    obtain ⟨N, hN, hwin⟩ := key N₁
    exact ⟨N, hN, hwin _ _ (by simp) (by simp) fun k => coneShift_succ l k⟩
  · refine hasRelativelyGradedEquiv_homologyDegree_of_delta_neg M₁ h0 hsq hC₁ fun N₁ => ?_
    obtain ⟨N, hN, hwin⟩ := key N₁
    exact ⟨N, hN, hwin _ (reverseShift l) (by simp) (by funext k; simp [reverseShift])
      fun k => reverseShift_add k⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
