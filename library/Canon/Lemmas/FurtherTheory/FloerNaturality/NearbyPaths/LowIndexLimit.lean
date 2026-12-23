/-
Limits of discs of index at most one.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# Limits in low index

Let the non-constant discs of a path, between generators in a set that is closed under classes of
discs, have index at least one.  If discs of one class of index at most one have a subsequence that
converges to a chain of discs of the path, then the chain has at most one member.  So translates of
a subsequence converge to a non-constant disc, or the class is that of a constant disc and has no
multiplicities.

## Main result

* `FurtherTheory.FloerNaturality.exists_tendsto_translate_of_low`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Limits in low index.**  Whitney discs of a class of index at most one with a subsequence that
converges to a chain of discs of `J₀` have translates of a subsequence converging to one
non-constant disc of `J₀`, unless their class has multiplicity zero everywhere. -/
theorem exists_tendsto_translate_of_low
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1) → y ∈ S)
    (hlow : ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∃ z z', u z ≠ u z') → 1 ≤ μ)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J₀) {x y : D.Generator} (hx : x ∈ S)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (u n))
    (hφ : ∀ n, (Quot.mk _ ⟨u n, hW n⟩ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1) = φ)
    (h : HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J₀ u) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0) ∨
    ∃ (σ : ℕ → ℕ) (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧ (∀ n, IsTranslate (u (σ n)) (v n)) ∧
      Tendsto v atTop (𝓝 v₀) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨σ, hσ, m, p, v, c, hp, rfl, rfl, hv, hlim⟩ := h.exists_discs he hJ₀ hW
  choose ψ hψ using fun i => (hv i).1
  choose hWv hclass hholv using fun i => (hψ i).2
  match m with
  | 0 =>
    left
    intro q hq
    obtain ⟨n, hn⟩ := (hlim.eventually_classEquiv_eq P he.continuous he.injective hp
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    rw [hφ, Path.concat_zero, Path.Homotopic.Quotient.mk_refl] at hn
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h1 := (hf q hq _).2 rfl
    have h2 := isClassMultiplicity_juxtapose hq (hp 0) (hp 0) (hp 0) h1 h1
    obtain rfl := (Equiv.eq_symm_apply _).2 hn
    rw [(juxtapose_refl (hp 0) (hp 0) _).1] at h2
    have h3 := (hf q hq _).1 h2
    rwa [show f q = 0 by omega] at h1
  | m + 1 =>
    right
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P he.continuous he.injective hp
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    have hchain : φ = GLUA.juxtaposeChain p ψ := (hφ (σ n)).symm.trans (hn.trans
      (congrArg (GLUA.juxtaposeChain p) (funext hclass)))
    have hmem : ∀ j, (⟨p j, hp j⟩ : D.Generator) ∈ S := fun j => by
      induction j using Fin.induction with
      | zero => exact hx
      | succ j hj => exact hS _ hj _ ⟨ψ j⟩
    -- every member has index at least one, so there is only one
    choose ν hν _ using fun i => TR.existsUnique_isMaslovIndex (x := ⟨p i.castSucc, hp _⟩)
      (y := ⟨p i.succ, hp _⟩) (ψ i)
    have hsum : ∑ i, ν i = μ := (TR.existsUnique_isMaslovIndex (x := ⟨p 0, hp _⟩)
      (y := ⟨p (Fin.last _), hp _⟩) φ).unique (hchain ▸ GLUA.isMaslovIndex_juxtaposeChain
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp hν) hμ
    have hle : ((Fintype.card (Fin (m + 1)) : ℕ) : ℤ) ≤ ∑ i, ν i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        hlow _ (hmem i.castSucc) _ (hmem i.succ) (ψ i) (ν i) (hν i) (v i) (hψ i) (hv i).2
    obtain rfl : m = 0 := by
      rw [Fintype.card_fin, hsum] at hle
      omega
    exact ⟨σ, fun n => translate (c n 0) (u (σ n)), v 0, hσ, hchain ▸ hψ 0, (hv 0).2,
      fun n => isTranslate_comp_diskTranslation _ (abs_shiftParam_lt _),
      hlim.tendsto_translate he.isInducing⟩

end FurtherTheory.FloerNaturality
