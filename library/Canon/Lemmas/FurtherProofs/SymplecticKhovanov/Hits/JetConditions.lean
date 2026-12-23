/-
Conditions on the derivatives of functions along discs at a moving point.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetMeans

/-!
# Conditions on the derivatives along discs

Finitely many holomorphic functions have derivatives along the discs at a point that moves with a
parameter.  They are smooth functions of the parameter and the section that gives the disc.

## Main definitions

* `SeidelSmith.jetValue`: the derivatives at the moving point.
* `SeidelSmith.jetDomain`: the pairs of a parameter and a section at which they are smooth.

## Main results

* `SeidelSmith.contDiffOn_jetValue`: smoothness, and the derivative in the section.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis Filter SymplecticKhovanov
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.GLUB (fibreDeriv)
open scoped Manifold ContDiff ENNReal BoundedContinuousFunction Topology Real

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The sections with values in an open set over a compact part of the strip form an open set. -/
theorem isOpen_setOf_forall_rep_mem (hp : 2 < p) (hp' : p ≠ ⊤) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ HeegaardFloer.strip) {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hO : IsOpen O) :
    IsOpen {ξ : StripSections d p | ∀ q ∈ K, (q, CR.rep ξ q) ∈ O} := by
  have hc : Continuous fun z : StripSections d p × ℝ × ℝ => (z.2, TR.stripEval hp hp' z.1 z.2) :=
    continuous_snd.prodMk (continuous_eval.comp
      (((TR.stripEval hp hp').continuous.comp continuous_fst).prodMk continuous_snd))
  have heq : ∀ ξ : StripSections d p, ∀ q ∈ K, TR.stripEval hp hp' ξ q = CR.rep ξ q :=
    fun ξ q hq => by rw [TR.stripEval_apply, TR.stripClamp_of_mem (hKs hq)]
  refine isOpen_iff_eventually.2 fun ξ hξ => ?_
  filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun ξ q => (q, TR.stripEval hp hp' ξ q) ∈ O) fun q hq => hc.continuousAt.eventually_mem
      (hO.mem_nhds (by simpa only [heq ξ q hq] using hξ q hq))] with η hη q hq
  simpa only [heq η q hq] using hη q hq

variable {κ : Type*} [Fintype κ]

/-- The derivatives of order `o i` of the functions `f i` along a section at the point `q`, by
integrals over a circle. -/
def jetValue (f : κ → X → ℂ) (o : κ → ℕ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (a : ℂ) (r : ℝ)
    (q : P → ℂ) (z : P × StripSections d p) : κ → ℂ :=
  fun i => jetMean (f i) Φ a r (o i) q z

/-- The pairs of a parameter and a section that, over the disc of radius `r` about `a`, lies in the
set `R` of pairs of a coordinate of the strip and a point. -/
def jetDomain (R : Set (ℝ × X)) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (a : ℂ) (r : ℝ) (q : P → ℂ) : Set (P × StripSections d p) :=
  {z | q z.1 ∈ ball a r ∧ ∀ b ∈ Complex.equivRealProdCLM '' closedBall a r,
    (b, CR.rep z.2 b) ∈ V ∩ (fun b => (b.1.1, Φ b)) ⁻¹' R}

variable {f : κ → X → ℂ} {o : κ → ℕ} {a : ℂ} {r : ℝ} {q : P → ℂ} {N : Set X} {R : Set (ℝ × X)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}

/-- **The derivatives are smooth**, and their derivatives in the section are given by those of the
functions. -/
theorem contDiffOn_jetValue [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤) (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V) (hN : IsOpen N)
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (f i) N) (hR : IsOpen R)
    (hRN : ∀ b ∈ R, b.2 ∈ N) (hq : ContDiff ℝ ∞ q)
    (ha : ∀ b ∈ closedBall a r, b.re ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    IsOpen (jetDomain (p := p) R Φ V a r q) ∧
      ContDiffOn ℝ ∞ (jetValue (p := p) f o Φ a r q) (jetDomain R Φ V a r q) ∧
      ∀ z ∈ jetDomain (p := p) R Φ V a r q, ∀ ζ, fderiv ℝ (jetValue f o Φ a r q) z (0, ζ) =
        fun i => cauchyJet a r (o i) (q z.1) fun b => derivAt (E := Fin d → ℂ) (f i)
          (Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b)))
          (fibreDeriv Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b))
            (CR.rep ζ (Complex.equivRealProdCLM b))) := by
  have hs := fun b (hb : b ∈ sphere a r) => Ioo_subset_Icc_self (ha b (sphere_subset_closedBall hb))
  have h1 := fun i => contDiffOn_jetMean (p := p) hp hp' hV hΦ hN (hf i) hq hr hs (o i)
  have hK : Complex.equivRealProdCLM '' closedBall a r ⊆ HeegaardFloer.strip := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨Ioo_subset_Icc_self (ha b hb), mem_univ _⟩
  have h5 := isOpen_setOf_forall_rep_mem (d := d) (p := p) hp hp'
    ((isCompact_closedBall a r).image Complex.equivRealProdCLM.continuous) hK
      (((continuous_fst.comp continuous_fst).continuousOn.prodMk hΦ.continuousOn
        ).isOpen_inter_preimage hV hR)
  have h6 : IsOpen (jetDomain (p := p) R Φ V a r q) :=
    ((isOpen_ball.preimage hq.continuous).preimage continuous_fst).inter
      (h5.preimage continuous_snd)
  have h7 : ∀ z ∈ jetDomain (p := p) R Φ V a r q, ∀ b ∈ sphere a r, b ≠ q z.1 ∧
      (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b)) ∈ V ∧
        Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b)) ∈ N :=
    fun z hz b hb => ⟨fun h => (mem_ball.1 hz.1).ne (h ▸ hb),
      have h := hz.2 _ (mem_image_of_mem _ (sphere_subset_closedBall hb))
      ⟨h.1, hRN _ h.2⟩⟩
  have h9 : ∀ i, ContDiffOn ℝ ∞ (jetMean (p := p) (f i) Φ a r (o i) q) (jetDomain R Φ V a r q) :=
    fun i => (h1 i).2.1.mono h7
  refine ⟨h6, contDiffOn_pi.2 h9, fun z hz ζ => funext fun i => ?_⟩
  have h10 := fun i => (((h9 i).contDiffAt (h6.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h11 : HasFDerivAt (jetValue f o Φ a r q) _ z := hasFDerivAt_pi.2 h10
  rw [h11.fderiv]
  exact (h1 i).2.2 z (h7 z hz) ζ

end SeidelSmith
