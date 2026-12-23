/-
Complex framings of operators on classes of sections over the cylinder, by smooth sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ComplexFraming
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison

/-!
# Complex framings by smooth sections

An operator on classes of sections over the cylinder is framed by classes of smooth sections with
compact support and by forms which integrate against such sections.  If the framing is complex, then
it comes from a complex border of sections.  This border is a complex framing for all weights for
which it is a framing.

## Main definition

* `SingularInstanton.SobolevData.testClasses S`: the classes of smooth sections with compact
  support.

## Main result

* `SingularInstanton.SobolevData.exists_isComplexFraming_of_classes`: complex framings by smooth
  sections.
-/

open FarTopology.InstantonClosed.Cylinder Set MeasureTheory

noncomputable section

namespace SingularInstanton

namespace Border

variable {U T : Type*} {J : T → T} {k l : ℕ} {ψ : Fin k → T} {Q Q' : U → Fin l → ℂ}
  {M : Matrix (Fin l) (Fin k) ℂ}

private theorem ofComplex_ψ_mem {A : Set T} (h : ∀ d, ψ d ∈ A ∧ J (ψ d) ∈ A) (j : Fin (k * 2)) :
    (ofComplex J k l ψ Q M).ψ j ∈ A := by
  dsimp only [ofComplex, Border.ψ]
  split_ifs
  exacts [(h _).1, (h _).2]

private theorem ofComplex_Q_mem {A : Set (U → ℝ)}
    (h : ∀ i, (fun u => (Q u i).re) ∈ A ∧ (fun u => (Q u i).im) ∈ A) (i : Fin (l * 2)) :
    (fun u => (ofComplex J k l ψ Q M).Q u i) ∈ A := by
  dsimp only [ofComplex, Border.Q]
  split_ifs
  exacts [(h _).1, (h _).2]

/-- The functions of a complex framing matter on the unknowns. -/
private theorem isFraming_ofComplex [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : U → T} {U₀ : Submodule ℝ U} {T₀ : Submodule ℝ T} {Q₀ : Set (U → ℝ)}
    (h : (ofComplex J k l ψ Q M).IsFraming D U₀ T₀ Q₀) (hQ : ∀ u ∈ U₀, ∀ i, Q' u i = Q u i)
    (hQ' : ∀ i, (fun u => (Q' u i).re) ∈ Q₀ ∧ (fun u => (Q' u i).im) ∈ Q₀) :
    (ofComplex J k l ψ Q' M).IsFraming D U₀ T₀ Q₀ := by
  have h0 : ∀ u ∈ U₀, (ofComplex J k l ψ Q' M).Q u = (ofComplex J k l ψ Q M).Q u := fun u hu =>
    funext fun i => by simp only [ofComplex, Border.Q, hQ u hu]
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  refine ⟨h1, ofComplex_Q_mem hQ', fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · exact (h0 _ (add_mem hu hv)).trans ((h3 u hu v hv).trans (congrArg₂ _ (h0 u hu) (h0 v hv)).symm)
  · exact (h0 _ (U₀.smul_mem c hu)).trans ((h4 c u hu).trans (congrArg _ (h0 u hu)).symm)
  · refine (existsUnique_congr fun x => and_congr_right fun hx => ?_).1 (h5 f hf y)
    exact Eq.congr_left (Prod.ext rfl (congrArg (· + _) (h0 x.1 hx).symm))

end Border

/-- The border of classes of a complex border. -/
private theorem classBorder_ofComplex {J : PairPath → PairPath} {k l : ℕ} {φ : Fin k → PairPath}
    (hφ : ∀ d, toClass (J (φ d)) = mapClass J (toClass (φ d))) (Q : PairPath → Fin l → ℂ)
    (M : Matrix (Fin l) (Fin k) ℂ) : classBorder (.ofComplex J k l φ Q M) =
      .ofComplex (mapClass J) k l (fun d => toClass (φ d)) (fun u => Q (ofClass u)) M := by
  refine congrArg (fun ψ => (⟨k * 2, l * 2, ψ, _, _⟩ : Border SectionClass SectionClass))
    (funext fun j => ?_)
  change toClass (if _ then _ else _) = _
  split_ifs
  exacts [rfl, hφ _]

namespace SobolevData

variable {S : SobolevData}

/-- The classes of smooth sections with compact support. -/
def testClasses (S : SobolevData) : Submodule ℝ SectionClass where
  carrier := toClass '' S.testSections
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    refine ⟨φ + ψ, ?_, toClass_add (aestronglyMeasurable_of_test hφ)
      (aestronglyMeasurable_of_test hψ)⟩
    simpa using add_smul_mem_testSections hφ hψ 1
  zero_mem' := ⟨0, zero_mem_testSections, toClass_zero⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    refine ⟨c • φ, ?_, toClass_smul (aestronglyMeasurable_of_test hφ) c⟩
    simpa using add_smul_mem_testSections zero_mem_testSections hφ c

private theorem forms_neg {q : SectionClass → ℝ} (hq : q ∈ S.forms) (u : SectionClass) :
    q (-u) = -q u := by
  obtain ⟨_, ⟨η, -, rfl⟩, rfl⟩ := hq
  unfold integralAgainst
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [AEEqFun.coeFn_neg u] with p hp
  rw [valueAt_ofClass, valueAt_ofClass, hp]
  simp [neg_add_rev, add_comm]

/-- **Complex framings by smooth sections**.  Let a complex structure of sections act on classes of
sections and keep the forms.  Then a complex framing by classes of smooth sections comes from a
border of sections, which gives complex framings wherever it gives framings. -/
theorem exists_isComplexFraming_of_classes {J : PairPath → PairPath}
    (hJ : ∀ φ ∈ S.testSections, J φ ∈ S.testSections ∧ toClass (J φ) = mapClass J (toClass φ))
    {I : SectionClass → SectionClass} (hI : ∀ q ∈ S.forms, (fun u => -q (I u)) ∈ S.forms)
    {b₁ : Border SectionClass SectionClass} {D : SectionClass → SectionClass}
    {U₀ T₀ : Submodule ℝ SectionClass} (hb : b₁.IsComplexFraming D I (mapClass J) U₀ T₀ S.forms)
    (hψ : ∀ j, b₁.ψ j ∈ S.testClasses) : ∃ b, S.IsTestBorder b ∧
      (classBorder b).IsFraming D U₀ T₀ S.forms ∧ ∀ (D' I' : SectionClass → SectionClass)
        (U₁ T₁ : Set SectionClass), (∀ u ∈ U₁, I u = I' u ∧ I (I' u) = -u) →
          (classBorder b).IsFraming D' U₁ T₁ S.forms →
            (classBorder b).IsComplexFraming D' I' (mapClass J) U₁ T₁ S.forms := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hb⟩ := hb
  have h1 (d : Fin k) : ψ d ∈ S.testClasses := by
    have h2 := hψ (finProdFinEquiv (d, 0))
    simpa [Border.ofComplex, Border.ψ, divNat_finProdFinEquiv] using! h2
  have h2 (i : Fin l) : (fun u => (Q u i).re) ∈ S.forms := by
    have h3 := hb.2.1 (finProdFinEquiv (i, 0))
    simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using! h3
  choose φ hφ hφψ using h1
  choose q hq hqQ using h2
  choose q' hq' hqq' using fun i => hI _ ⟨q i, hq i, rfl⟩
  have h3 (i : Fin l) (u : SectionClass) : -q i (ofClass (I u)) = q' i (ofClass u) :=
    congrFun (hqq' i) u
  have h4 := classBorder_ofComplex (fun d => (hJ _ (hφ d)).2) (fun u i => ⟨q i u, q' i u⟩) M
  refine ⟨.ofComplex J k l φ (fun u i => ⟨q i u, q' i u⟩) M, ⟨Border.ofComplex_ψ_mem fun d =>
    ⟨hφ d, (hJ _ (hφ d)).1⟩, Border.ofComplex_Q_mem fun i => ⟨hq i, hq' i⟩⟩, ?_,
      fun D' I' U₁ T₁ h5 h6 => ⟨k, l, _, _, M, h4, fun u hu i => ?_, h6⟩⟩
  · rw [h4, funext hφψ]
    refine Border.isFraming_ofComplex hb (fun u hu i => ?_) fun i => ⟨⟨_, hq i, rfl⟩, _, hq' i, rfl⟩
    have h5 := congrArg Complex.re (hQ u hu i)
    rw [congrFun (hqQ i) (I u)] at h5
    exact Complex.ext (congrFun (hqQ i) u).symm (by simpa [← h3, neg_eq_iff_eq_neg] using h5)
  · have h7 := forms_neg ⟨q i, hq i, rfl⟩ u
    refine Complex.ext ?_ ?_
    · simp [← h3, (h5 u hu).1]
    · simp [← h3, (h5 u hu).2, h7]

end SobolevData

end SingularInstanton
