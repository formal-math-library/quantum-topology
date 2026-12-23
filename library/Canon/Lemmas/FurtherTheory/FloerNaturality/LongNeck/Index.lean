/-
The index of the discs in the windows at a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Windows
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Deficit
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# The index at a long neck

The discs in the windows at a neck are discs of the two paths at its ends or, moved in time, of the
family between them.  When those of the paths have positive index and those of the family have index
at least zero, the discs form a chain of non-negative index.

## Main definitions

* `FloerAnalysis.MultiDiagram.HasNeckIndex`: lower bounds for the discs of the translates.
* `FloerAnalysis.MultiAnalyticData.NeckWindows.vertexBreaking`: the windows as a breaking.

## Main results

* `FloerAnalysis.IsStripSolution.mem_moduliSpace`,
  `FloerAnalysis.IsStripSolution.translate_mem_discs`: solutions as discs.
* `FloerAnalysis.MultiAnalyticData.NeckWindows.exists_isIndexChain`: the chain.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Continuation (IsPathJoining translates discs)

section Discs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {x y : X}
  {w : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk T₁ T₀ x y w)

/-- A disc that solves the equation of a path is holomorphic. -/
theorem IsStripSolution.mem_moduliSpace {P : EndomorphismPath 𝓘(ℝ, E) X}
    (h : IsStripSolution T₀ T₁ (fun z => P z.1) univ (stripForm w))
    (hP : IsAlmostComplexPath 𝓘(ℝ, E) P) :
    w ∈ moduliSpace 𝓘(ℝ, E) P T₁ T₀ x y (Quot.mk _ ⟨w, hw⟩) :=
  ⟨hP, hw, rfl, isHolomorphicDisk_of_strip hP.1 (fun _ _ => rfl)
    (h.contMDiffOn.mono fun z hz => ⟨mem_univ z, Ioo_subset_Icc_self hz.1, mem_univ z.2⟩)
    fun z hz => h.equation z ⟨mem_univ _, hz⟩⟩

/-- A disc that solves the equation of a translate is, moved back, a disc of the family. -/
theorem IsStripSolution.translate_mem_discs {S : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
    {J J' : EndomorphismPath 𝓘(ℝ, E) X} {T τ : ℝ}
    (h : IsStripSolution T₀ T₁ (translates S J J' (τ : EReal)) univ (stripForm w))
    (hS : IsPathJoining S J J' T) :
    translate (-τ) w ∈ discs S T₁ T₀ x y (Quot.mk _ ⟨w, hw⟩) := by
  have h' : IsStripSolution T₀ T₁ (fun z => S z.2 z.1) univ (stripForm (translate (-τ) w)) := by
    refine ((h.translate_preimage (-τ)).congr_strip fun z hz => ?_).congr_structure fun z _ => ?_
    · have := GLUB.translate_stripPointIn (-τ) w ⟨z.1, hz.2.1⟩ z.2
      rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn] at this
      exact this.trans (congrArg (stripForm w) (Prod.ext (add_zero _).symm rfl))
    · simp [translates]
  refine (Continuation.mem_discs_iff hS).2 ⟨hw.comp_diskTranslation (abs_shiftParam_lt _),
    hw.whitneyClass_mk_comp_diskTranslation (abs_shiftParam_lt _), h'.contMDiffOn.mono fun z hz =>
      ⟨mem_univ z, Ioo_subset_Icc_self hz.1, mem_univ z.2⟩, fun z hz => ?_⟩
  exact h'.equation z ⟨mem_univ _, hz, mem_univ _⟩

end Discs

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- Non-constant discs between generators in `G` that solve the equation of the translate of `S` by
`k` have index at least `ν k`. -/
def MultiDiagram.HasNeckIndex (G : Set (D.Generator a b))
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (ν : EReal → ℤ) : Prop :=
  ∀ k, ∀ p ∈ G, ∀ q ∈ G, ∀ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hw : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p.1 q.1 w),
    IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (translates S J J' k) univ (stripForm w) → (∃ z, w z ≠ q.1) → ∀ μ,
    IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) (Quot.mk _ ⟨w, hw⟩ : D.DiscClass p q) μ →
      ν k ≤ μ

section NeckIndex

open FurtherTheory.FloerNaturality (HasPositiveIndexOn)

variable {G : Set (D.Generator a b)}

/-- Non-constant solutions of the equation of a path have positive index where its discs have. -/
theorem one_le_of_isStripSolution (h : HasPositiveIndexOn D J G)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J) {p q : D.Generator a b} (hp : p ∈ G)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p.1 q.1 w)
    (hsol : IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun z => J z.1) univ (stripForm w)) (hne : ∃ z, w z ≠ q.1) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b)
      (Quot.mk _ ⟨w, hw⟩ : D.DiscClass p q) μ) : 1 ≤ μ := by
  obtain ⟨z, hz⟩ := hne
  exact h.one_le hp _ w (hsol.mem_moduliSpace hw hJ)
    ⟨z, StripPath.topPoint, fun h => hz (h.trans (hw.2.1 _ rfl))⟩ μ hμ

/-- The constant neck at a path whose non-constant discs have positive index. -/
theorem MultiDiagram.hasNeckIndex_const (h : HasPositiveIndexOn D J G)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J) : D.HasNeckIndex G (fun _ => J) J J 1 := by
  intro k p hp q _ w hw hsol hne μ hμ
  refine one_le_of_isStripSolution h hJ hp hw ?_ hne hμ
  induction k using EReal.rec with
  | bot => exact hsol
  | coe τ => exact hsol
  | top => exact hsol

open scoped Classical in
/-- The neck of a family between two paths whose non-constant discs have positive index, when its
own discs have no negative one. -/
theorem MultiDiagram.hasNeckIndex_of_isPathJoining (h : HasPositiveIndexOn D J G)
    (h' : HasPositiveIndexOn D J' G) {T : ℝ} (hS : IsPathJoining S J J' T)
    (h0 : ∀ p ∈ G, ∀ q ∈ G, ∀ φ : D.DiscClass p q,
      (discs S (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p.1 q.1 φ).Nonempty → ∀ μ,
      IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ → 0 ≤ μ) :
    D.HasNeckIndex G S J J' fun k => if k = ⊥ ∨ k = ⊤ then 1 else 0 := by
  intro k p hp q hq w hw hsol hne μ hμ
  induction k using EReal.rec with
  | bot =>
    simpa using one_le_of_isStripSolution h (hS.eq_bot _ le_rfl ▸ hS.isPath (-T)) hp hw hsol hne hμ
  | coe τ => simpa using h0 p hp q hq _ ⟨_, hsol.translate_mem_discs hw hS⟩ μ hμ
  | top =>
    simpa using one_le_of_isStripSolution h' (hS.eq_top _ le_rfl ▸ hS.isPath T) hp hw hsol hne hμ

end NeckIndex

namespace MultiAnalyticData.NeckWindows

variable {Δ : MultiAnalyticData D} {κ : Type*}
  {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W} {r : ℂ} {σ : ℝ} {ρ : ℕ → EReal}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x₀ x₁ : D.Generator a b} {δ : ℝ} (L : Δ.NeckWindows h e r σ S J J' ρ u x₀ x₁ δ)

/-- The non-constant discs join the generators of the chain. -/
theorem isWhitneyDisk (k : Fin L.length) :
    IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) (L.corner k.castSucc).1
      (L.corner k.succ).1 (L.disc (L.place k)) := by
  obtain ⟨h₀, h₁, -⟩ := L.moves k
  exact h₀ ▸ h₁ ▸ L.windows.whitney (L.place k)

/-- The generators of the chain lie in every set closed under classes that one end lies in. -/
theorem corner_mem {G : Set (D.Generator a b)}
    (hG : ∀ p q : D.Generator a b, Nonempty (D.DiscClass p q) → (p ∈ G ↔ q ∈ G))
    (hx : x₀ ∈ G ∨ x₁ ∈ G) (k : Fin (L.length + 1)) : L.corner k ∈ G := by
  have h0 : ∀ k, L.corner k ∈ G ↔ x₀ ∈ G := fun k => by
    induction k using Fin.induction with
    | zero => rw [L.first]
    | succ k ih => exact (hG _ _ ⟨Quot.mk _ ⟨_, L.isWhitneyDisk k⟩⟩).symm.trans ih
  have h1 := h0 (Fin.last _)
  rw [L.last] at h1
  exact (h0 k).2 (hx.elim id h1.1)

/-- **The chain of the non-constant discs** with their indices. -/
theorem exists_isIndexChain (hab : a ≠ b) {G : Set (D.Generator a b)} {ν : EReal → ℤ}
    (hν : D.HasNeckIndex G S J J' ν) (hG : ∀ k, L.corner k ∈ G) :
    ∃ μ : Fin L.length → ℤ,
      FurtherTheory.FloerNaturality.IsIndexChain x₀ x₁ L.disc L.place L.corner μ ∧
      ∀ k, ν (L.param (L.place k)) ≤ μ k ∧ IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b)
        (Quot.mk _ ⟨_, L.isWhitneyDisk k⟩ : D.DiscClass (L.corner k.castSucc) (L.corner k.succ))
        (μ k) := by
  choose μ hμ _ using fun k => DiagramClasses.existsUnique_hasClassMaslovIndex
    (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) (D.transverse a b hab)
    (Quot.mk _ ⟨_, L.isWhitneyDisk k⟩ : D.DiscClass (L.corner k.castSucc) (L.corner k.succ))
  exact ⟨μ, ⟨L.strictMono.injective, L.first, L.last, fun k => ⟨L.isWhitneyDisk k, μ k, hμ k,
    le_rfl⟩⟩, fun k => ⟨hν _ _ (hG _) _ (hG _) _ (L.isWhitneyDisk k) (L.sol _) (L.moves k).2.2 _
      (hμ k), hμ k⟩⟩

/-- Windows with a chain of non-negative index are a breaking at the vertex. -/
def vertexBreaking
    (h0 : FurtherTheory.FloerNaturality.IsNonnegChain x₀ x₁ L.disc L.place L.corner) :
    FurtherTheory.FloerNaturality.VertexBreaking Δ h e r σ u x₀ x₁ :=
  { L with
    source := fun i => L.node i.castSucc
    target := fun i => L.node i.succ
    chain := h0 }

end MultiAnalyticData.NeckWindows

end FloerAnalysis
