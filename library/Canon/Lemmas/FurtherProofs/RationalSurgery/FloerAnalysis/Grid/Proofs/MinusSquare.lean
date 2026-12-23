/-
The square of the minus differential of a doubly pointed diagram is a multiple of U on the
diagonal.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.Grid.MinusTopClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.KnotGradings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# The square of the minus differential up to boundary degenerations

On a doubly pointed diagram of a knot in the three-sphere the number `μ - 2 n_w` of a class is
the difference of a function `M` of its ends.  For a generic path every non-constant disc is
regular; then discs of index two between distinct generators do not bubble, so their broken pairs
are even.  So the square of the minus differential maps every generator to a multiple of itself,
and by its degree the multiple is a constant times `U`.  No count of boundary degenerations is
used.

## Main results

* `FloerAnalysis.Grid.exists_relativeMaslov`: the function `M`.
* `FloerAnalysis.Grid.exists_sq_single_eq`: the square at a regular path.
* `FloerAnalysis.Grid.holdsForGenericPath_sq_single_eq`: the square at a generic path.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {z : Fin D.k → D.Surface}

/-- **The relative Maslov grading** of a doubly pointed diagram of a knot in the three-sphere. -/
theorem exists_relativeMaslov (hk : D.k = 1) (hD : D.IsKnotDiagramOf o z K) (i₀ : Fin D.k) :
    ∃ M : D.Generator → ℤ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) → M x - M y = maslovDifference μ nw := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hnull : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) g →
        ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, g p = 0 := fun g hg => by
    obtain ⟨H₁, H₂, ι, hι, -⟩ := hD
    exact PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull ⟨H₁, H₂, ι, hι⟩ hk
      Diag.isNull_sphere_three hg
  have hw := D.w_notMem i₀
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  obtain ⟨M, -, hM, -⟩ := MinusLaws.exists_potentials (z := D.w i₀) D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hw hw
    (fun x y => (PointedDiagram.exists_class_of_isKnotDiagramOf hD x y).elim fun φ _ => ⟨φ⟩)
    fun x y φ φ' μ μ' n n' m m' hμ hμ' hn hn' hm hm' => by
      obtain rfl := DiagramClasses.hasClassMultiplicity_unique hwa hwb hn hm
      obtain rfl := DiagramClasses.hasClassMultiplicity_unique hwa hwb hn' hm'
      refine ⟨?_, by ring⟩
      obtain ⟨f, hf⟩ := exists_isDomain φ
      obtain ⟨f', hf'⟩ := exists_isDomain φ'
      obtain rfl := (hf _ hw n).1 hn
      obtain rfl := (hf' _ hw n').1 hn'
      set c := f' (D.w i₀) - f (D.w i₀) with hc
      have hper : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
          (Manifold3.circleSet D.upper) (range D.w) fun p => (f' - f) p - c := by
        obtain ⟨h1, -, h3⟩ := hf.isPeriodicDomain_sub (B := ∅)
          (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hf' (by simp)
        refine ⟨fun p hp q hq => ?_, ?_, fun p hp C hC q hq => ?_⟩
        · show (f' - f) q - c = (f' - f) p - c
          rw [h1 p hp q hq]
        · rintro _ ⟨i, rfl⟩
          simp [Subsingleton.elim i i₀, hc]
        · have h' := h3 p hp C hC q hq
          simp only [Manifold3.sum_neg_one_pow_mul_quarter fun j => (f' - f) (q j)] at h'
          rw [Manifold3.sum_neg_one_pow_mul_quarter fun j => (f' - f) (q j) - c]
          linarith
      have := D.isMaslovIndex_eq_add hμ hμ' hf hf' (n := c) fun p hp => by
        have h := hnull _ hper p hp
        simp only [Pi.sub_apply] at h
        linarith
      rw [hk] at this
      push_cast at this
      linarith
  exact ⟨M, hM⟩

variable [Subsingleton (Fin D.k)] (i₀ : Fin D.k) (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The square at a regular path** is a multiple of `U` on the diagonal. -/
theorem exists_sq_single_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    (hdiag : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f →
        ∀ q ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f q = 0)
    {J : A.PathsOf} (hreg : D.IsMinusRegular p J.1) {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) → M x - M y = maslovDifference μ nw)
    (x : D.Generator) :
    ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J.1
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J.1
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0) := by
  classical
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hreg' : ∀ x y u, TR.IsDisc A J x y u → (∃ c c', u c ≠ u c') →
      TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u :=
    fun a b u hu hne => A.isRegularDisc_of_isMinusRegular J.2 hreg hu hne
  have hTR := fun x y φ => TR.moduli_of_regular hp hp' hindex (TR.hasSmoothDiscs A) hreg' x y φ
  have hM' : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
          μ - 2 * n = M x - M y := fun x y φ μ n hμ hn => by
    simpa [maslovDifference] using (hM x y φ μ (fun _ => n) hμ fun _ => hn).symm
  have hfin := A.finite_indexOneDiscs_of_isMinusRegular hp hp' J.2 hreg i₀ hM' hdiag
  have h1 : ∀ a ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ b ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b,
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a b ψ, (∃ c c', v c ≠ v c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun _ ha _ hb _ _ hv hne _ hν => GLUA.one_le_index_of_transversality hTR ha hb hv hne hν
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  set δ := minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J.1
  -- the entries off the diagonal
  have hoff : ∀ z, x ≠ z → δ (δ (Finsupp.single x 1)) z = 0 := fun z hxz => by
    refine MvPolynomial.ext _ _ fun k => ?_
    rw [MvPolynomial.coeff_zero]
    refine MinusDifferential.coeff_comp_self_eq_zero_of_brokenPairs (fun _ => D.w_notMem i₀) hfin
      (fun a b φ hne i n hn => ?_) x z k fun φ h2 _ => ?_
    · obtain ⟨-, u, hu, rfl⟩ := hne
      exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2 hu (D.w_notMem i₀) hn
    obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le J.2 T.contMDiff x z φ
    refine MinusDifferential.natCard_brokenPair_eq_zero_of_chains hfin h1
      T.isClosedEmbedding.isEmbedding h2 (fun u => ?_) ?_
      fun y φ₁ φ₂ hφ₁ hφ₂ hj u₁ hu₁ u₂ hu₂ => ?_
    · exact A.hasChainSubseq_of_index J.2 T i₀ hM' (fun a b => h1 a.1 a.2 b.1 b.2)
        (fun n => (u n).2) (fun _ => h2) (fun n => hB _ (u n).2) (Or.inr ⟨rfl, hxz⟩)
    · refine GLUB.exists_chart_of_index_two hp hp' hindex (TR.hasSmoothDiscs A x z J) h2
        fun u hu => ?_
      obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
      exact hreg' x z u hd (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses x.2 h2 (by norm_num) hd.1 hc)
    · have hreg₁ : ∀ {a b : D.Generator}
          {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1},
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) a.1 b.1 ψ,
          TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u :=
        fun {a b ψ} hψ u hu => by
          obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
          exact hreg' a b u hd (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
            D.isCurveFamily_upper D.crosses a.2 hψ one_ne_zero hd.1 hc)
      exact GLUA.isGluable_of_isRegularDisc A hp hp' hindex
        (fun a b v hv => TR.hasSmoothDiscs A a b J v hv) T.isClosedEmbedding.isEmbedding
        hφ₁ hφ₂ hj hu₁ hu₂ (hreg₁ hφ₁ u₁ hu₁) (hreg₁ hφ₂ u₂ hu₂)
  -- the degree leaves the multiples of `U` on the diagonal
  have hdeg : ∀ y, δ (Finsupp.single y 1) ∈ maslovPiece M (M y - 1) :=
    fun y => minusDifferential_single_mem hM y
  have hsq : δ (δ (Finsupp.single x 1)) ∈ maslovPiece M (M x - 1 - 1) :=
    map_mem_maslovPiece (G := D.Generator) hdeg (hdeg x)
  refine ⟨MvPolynomial.coeff (Finsupp.single 0 1) (δ (δ (Finsupp.single x 1)) x),
    Finsupp.ext fun z => ?_⟩
  by_cases hxz : x = z
  · subst hxz
    rw [Finsupp.single_eq_same]
    refine MvPolynomial.ext _ _ fun k => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
    split_ifs with hk
    · rw [mul_one, hk]
    · rw [mul_zero]
      by_contra h
      refine hk (Finsupp.ext fun i => ?_)
      have h' := mem_maslovPiece_one_iff.1 hsq x k (MvPolynomial.mem_support_iff.2 h)
      rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
      omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hxz), hoff z hxz]

omit [Subsingleton (Fin D.k)] in
/-- **The square at a generic path.**  On a doubly pointed diagram of a knot in the three-sphere
the square of the minus differential of a generic path is a multiple of `U` on the diagonal. -/
theorem holdsForGenericPath_sq_single_eq (hk : D.k = 1) (hD : D.IsKnotDiagramOf o z K) :
    A.HoldsForGenericPath fun J => ∀ x : D.Generator, ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0) := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M, hM⟩ := exists_relativeMaslov hk hD i₀
  obtain ⟨H₁, H₂, ι, hι, -⟩ := id hD
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine TR.holdsForGenericPath_regularDiscs A (p := 3) (by norm_num) (by norm_num)
    (TR.hasDiscIndex_of_smooth (by norm_num) (by norm_num) (TR.hasSmoothDiscs A))
    fun J hreg x => ?_
  refine exists_sq_single_eq i₀ A (p := 3) (by norm_num) (by norm_num)
    (fun f hf => PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull ⟨H₁, H₂, ι, hι⟩ hk
      Diag.isNull_sphere_three hf) (fun a b φ u hu => ?_) hM x
  rintro ⟨c, hc⟩
  obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  exact hreg a b u hd ⟨c, StripPath.bottomPoint, by rwa [hd.1.1 StripPath.bottomPoint rfl]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
