/-
The gradient of the discs of low index of nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Setting
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPersistence

/-!
# No bubbles in low index

On a diagram with one basepoint let every non-constant disc of index at most one of a path of the
data, between generators in a set that is closed under classes of discs, be regular.  Then such
discs have index at least one.  For nearby paths the discs of index at most one with given
multiplicities at the marked points have a bounded gradient: a bubble would leave a chain of discs
of the limit path whose index is at most minus one.

## Main definition

* `FurtherTheory.FloerNaturality.IsLowRegular p S J`: the discs of index at most one of `J` between
  generators in `S` are regular.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegular.one_le`: the index is at least one.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.exists_eventually_gradient_le`: the bound.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram}

/-- Every non-constant disc of the path `J` between generators in `S` whose class has index at most
one is regular. -/
def IsLowRegular (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set D.Generator)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u

variable {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The index is at least one** at the non-constant discs of a path of the data whose discs of
low index are regular. -/
theorem IsLowRegular.one_le (hreg : IsLowRegular p S J₀) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ₀ : A.IsPath J₀) {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (hne : ∃ z z', u z ≠ u z') : 1 ≤ μ := by
  by_contra hlt
  obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h⟩ := Persistence.exists_regular_chart A
    (J₀ := ⟨J₀, hJ₀⟩) hp hp' (A.hasDiscIndex hp hp')
    (fun a b v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hv.1 hv.2) hu hne
    (hreg x hx y hy φ μ hμ (by omega) u hu hne) hμ
  exact hlt h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀) {m : ℕ} {w : Fin m → D.Surface} (hw : range w = A.marked)

include H hF hWV hJ₀ hk hp hp' hS hreg hw

/-- **The gradient is bounded.**  For nearby paths the discs of index at most one from a generator
of `S` with one exponent at the marked points have, eventually, one bound on their gradient. -/
theorem IsNearbyPaths.exists_eventually_gradient_le {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x : D.Generator} (hx : x ∈ S) (y : D.Generator) (k : Fin m →₀ ℕ) :
    ∃ G : ℝ, ∀ᶠ i in l, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      exponent D.lower D.upper w φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    infer_instance
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  by_contra! hcon
  have hcon' := fun n : ℕ => ((hcon n).and_eventually ((eventually_of_mem (hb.mem n)
    fun _ hq => hq).and (hC.and (H.isSmooth.and ((H.eventually_nonneg_domain hF hWV).and
      H.eq_pullback))))).exists
  choose i hi hib hiC his hin hiV using hcon'
  choose φ μ hμ hμ1 hexp u hu P hP hbig using hi
  have hit : Tendsto i atTop l := hb.tendsto hib
  have hoff := A.mem_offCurves_of_range_eq hw
  have hnn : ∀ n j a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w j) (φ n) a →
      0 ≤ a := fun n j a ha => by
    obtain ⟨f, hf, hf0⟩ := hin n x y (φ n) (u n) (hu n)
    exact (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
  have hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a := fun n =>
    A.multiplicity_congr_of_exponent hw (hnn n) (hnn 0) ((hexp n).trans (hexp 0).symm)
  obtain ⟨V, V', hV, hV'⟩ := D.exists_dual_circleMaps ⟨0, by omega⟩
  obtain ⟨r, v, χ, ψ, c, hp0, hp1, hv, hc, hsum⟩ := A.exists_bubbled_chain_domain_of_pullbacks hF
    hWV hJ₀ T ⟨0, by omega⟩ hV hV' (H.tendsto_param.comp hit) (H.tendsto_path.comp hit)
    hiV hu (fun n => (his n x y _ _ (hu n)).1) hdom (B := C * ((∑ j, k j : ℕ) : ℝ≥0))
    (fun n => by
      refine (hiC n x y (φ n) (u n) (hu n) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := exponent_apply hoff (φ := φ n) ha
      rw [hexp n] at h1
      have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have h3 := hnn n j a ha
      omega)
    hP (tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop)
  have hmem : ∀ j, v j ∈ S := fun j => by
    induction j using Fin.induction with
    | zero => exact hp0 ▸ hx
    | succ j hj => exact hS _ hj _ ⟨ψ j⟩
  choose ν hν _ using fun j => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ j)
  have hnu : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ => zero_le_one.trans
    (hreg.one_le hp hp' hJ₀ (hmem _) (hmem _) (hν j) (hv j).1 (hv j).2)
  have he := D.index_eq_sum_add_of_chain (hμ 0) hp0 hp1 hν hsum
  rw [hk, Nat.cast_one, mul_one] at he
  have := hμ1 0
  omega

end FurtherTheory.FloerNaturality
