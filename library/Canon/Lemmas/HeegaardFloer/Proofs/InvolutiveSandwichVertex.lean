/-
The sandwich of involutive correction terms at a vertex of the system of a based manifold.
-/
import Canon.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.Involutive.InfinityMap
import Canon.Lemmas.HeegaardFloer.Involutive.Invariance
import Canon.Lemmas.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.Proofs.InvolutiveSandwich

/-!
# The sandwich at a vertex

At a vertex over a rational homology sphere the minus complex is a graded complex once `∂ ∂ = 0`
on `CF^∞`, and if moreover `HF^∞` is a copy of the Laurent polynomials every conjugation map of
degree zero that squares to the identity up to homotopy has the sandwich `d̲ ≤ d ≤ d̄`.  The two
hypotheses, a transitive system with an equivariant conjugation and a conjugation map of degree
zero are all that the theorem on the sandwich needs at a vertex.

## Main results

* `FloerAnalysis.RationalGrading.gradingIndeterminacy_eq_zero'`: no indeterminacy in any genus.
* `FloerAnalysis.FloerVertex.sandwich`: the clauses of the theorem at a vertex.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Set HeegaardFloer
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerAnalysis

namespace RationalGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- The relative grading of a diagram of a rational homology sphere is by the integers, also in
genus zero, where the only class is that of the constant disk. -/
theorem gradingIndeterminacy_eq_zero' (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (G : Set D.Generator) : D.gradingIndeterminacy G = 0 := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  swap
  · exact gradingIndeterminacy_eq_zero hY D hg G
  have hsub : Subsingleton (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) := by
    rw [show D.genus + 1 - 1 = 0 by omega]
    exact inferInstanceAs (Subsingleton (Sym D.Surface 0))
  obtain ⟨ha, hb, hab⟩ := crossing_families D
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have hcl : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) x, φ = ψ := by
    intro φ
    induction φ using Quot.ind with
    | _ u => induction ψ using Quot.ind with
      | _ v => exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hsub.elim _ _))
  obtain ⟨r, hr, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab ψ
  have h₁ := (isMaslovIndex_juxtapose ha hb hab x.2 x.2 x.2 hμ hμ _).2 rfl
  rw [hcl (juxtapose ψ ψ)] at h₁
  have hw := basepoint_mem_offCurves D
  have h₂ := isClassMultiplicity_juxtapose hw x.2 x.2 x.2 hn hn
  rw [hcl (juxtapose ψ ψ)] at h₂
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  have hμ0 : μ + μ = μ := (huniq _ h₁).trans (huniq _ hμ).symm
  have hn0 := DiagramClasses.hasClassMultiplicity_unique hwa hwb h₂ hn
  simp only [SetLike.mem_coe, Submodule.mem_bot]
  omega

end RationalGrading

namespace FloerVertex

variable {X : BasedThreeManifold} {s : X.SpinClass}

private abbrev Λ := Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))

/-- The counts at the vertex between the generators of the `Spin^c` structure, as in
`FloerAnalysis.FloerVertex.chainDifferential`. -/
abbrev vertexCounts {f : Flavour} (n : FloerVertex X f s) :
    n.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ZMod 2 :=
  fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
    (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1

/-- **The sandwich at a vertex.**  For a conjugation system, `∂ ∂ = 0` on `CF^∞`,
`HF^∞ = F[U, U⁻¹]` and a conjugation map of degree zero, the minus complex is graded and every
conjugation map of degree zero squares to the identity and has `d̲ ≤ d ≤ d̄`. -/
theorem sandwich (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (S : IsConjugationSystem Flavour.minus s)
    {deg : DegreeFamily} (n : FloerVertex X Flavour.minus s)
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    (hsq : levelDifferential (vertexCounts n) Flavour.infinity.levels ∘ₗ
      levelDifferential (vertexCounts n) Flavour.infinity.levels = 0)
    (he : Nonempty (levelHomology (vertexCounts n) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
      (ZMod 2)[T;T⁻¹])) :
    n.chainDifferential * n.chainDifferential = 0 ∧
      n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
      n.HasDegree deg n (-1) n.chainDifferential ∧
      ∀ ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2),
        n.IsConjugationMap ι → n.HasDegree deg n 0 ι →
        n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id ∧
        (Module.Free Λ (Involutive.Localized n.chainU n.chainDifferential ι) ∧
          Module.finrank Λ (Involutive.Localized n.chainU n.chainDifferential ι) = 2 ∧
          Module.Free Λ ↥(Involutive.qLocalized n.chainU n.chainDifferential ι) ∧
          Module.finrank Λ ↥(Involutive.qLocalized n.chainU n.chainDifferential ι) = 1 ∧
          Module.Free Λ (Involutive.Localized n.chainU n.chainDifferential ι ⧸
            Involutive.qLocalized n.chainU n.chainDifferential ι) ∧
          Module.finrank Λ (Involutive.Localized n.chainU n.chainDifferential ι ⧸
            Involutive.qLocalized n.chainU n.chainDifferential ι) = 1) ∧
        ∃ dl d du : ℚ,
          Involutive.IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) dl ∧
          HeegaardFloer.IsCorrectionTerm n.chainU n.chainDifferential gr (c + 2) d ∧
          Involutive.IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) du ∧
          dl ≤ d ∧ d ≤ du := by
  obtain ⟨M, hM, rfl⟩ := h.exists_isLiftedGrading
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have H := GradedTower.isGradedBy_levelCount n.path hM.1
    (RationalGrading.gradingIndeterminacy_eq_zero' hY n.diagram _)
  have hdeg : ∀ (φ : n.Chains →ₗ[ZMod 2] n.Chains) (k : ℤ), n.HasDegree deg n k φ ↔
      IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
        (levelDegree fun x : n.diagram.spinGenerators s => M x) k φ := fun φ k =>
    forall_congr' fun p => forall_congr' fun q => forall_congr' fun _ => by
      rw [hM.2 _ p.1.2, hM.2 _ q.1.2]
      simp only [levelDegree]
      constructor <;> intro e
      · exact_mod_cast (by push_cast; linarith : (((M q.1 : ℤ) + 2 * (q.2 : ℤ) : ℤ) : ℚ) =
          (((M p.1 : ℤ) + 2 * (p.2 : ℤ) + k : ℤ) : ℚ))
      · have : (((M q.1 : ℤ) + 2 * (q.2 : ℤ) : ℤ) : ℚ) =
            (((M p.1 : ℤ) + 2 * (p.2 : ℤ) + k : ℤ) : ℚ) := by exact_mod_cast e
        push_cast at this
        linarith
  have hδgr : IsHomogeneous (levelDegree fun x : n.diagram.spinGenerators s => M x)
      (levelDegree fun x : n.diagram.spinGenerators s => M x) (-1) n.chainDifferential :=
    fun p q hq => by
      have := H.lowersByOne Flavour.minus.levels p q (Finsupp.mem_support_iff.1 hq)
      omega
  have hcomm := H.commute Flavour.minus
  have hδ : levelDifferential (vertexCounts n) Flavour.minus.levels ∘ₗ
      levelDifferential (vertexCounts n) Flavour.minus.levels = 0 :=
    LinearMap.ext fun v => Involutive.LocalMap.levelShift_injective <| by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
        Involutive.LocalMap.levelShift_differential H.finite H.eq_zero_of_neg,
        Involutive.LocalMap.levelShift_differential H.finite H.eq_zero_of_neg]
      exact LinearMap.congr_fun hsq _
  refine ⟨hδ, hcomm.eq, ?_, fun ι hι hι0 => ?_⟩
  · exact_mod_cast (hdeg n.chainDifferential (-1)).2 hδgr
  have hι' := (hdeg ι 0).1 (by exact_mod_cast hι0)
  have hh := S.homotopic_sq hι
  obtain ⟨hιU, hιδ⟩ := (S.homotopic_of_isConjugationMap hι hι).1
  obtain ⟨-, -, K, hKU, hK⟩ := id hh
  have hU := InvolutiveCone.isHomogeneous_U (G := n.diagram.spinGenerators s) fun x => M x
  have hinv : Involutive.IsHomotopyInvolution (lowerLevel (ZMod 2) _ Flavour.minus.levels)
      n.chainDifferential (levelDegree fun x : n.diagram.spinGenerators s => M x) ι :=
    Involutive.LocalMap.isHomotopyInvolution_of_homotopy hU hδgr hιU hιδ hι' hKU <|
      LinearMap.ext fun v => (ZModModule.sub_eq_add ((ι * ι) v) v).symm.trans
        (LinearMap.congr_fun hK v)
  obtain ⟨e⟩ := he
  obtain ⟨e'⟩ := InvolutiveCone.nonempty_equiv_localization
  rw [← InvolutiveCone.levelResidue_zero] at hinv ⊢
  exact ⟨hh, InvolutiveCone.sandwich_levels hsq H ⟨e.trans e'⟩ hinv (c + 2)⟩

end FloerVertex

end FloerAnalysis
