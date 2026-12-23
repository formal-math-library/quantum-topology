/-
The multiplicities of a limit of triangles with windows at the vertices.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Index

/-!
# Multiplicities of a limit

Multiplicities at a marked point are not negative for the limit triangle and for the discs in the
windows at the vertices, and they sum to at most the multiplicity of the maps.  So none of them is
larger.

## Main results

* `FloerAnalysis.MultiAnalyticData.multiplicity_le_of_neckWindows`: the bounds.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

/-- Of non-negative numbers none is larger than a bound for their sum. -/
theorem le_of_add_sum_le {m₁ m₂ m₃ : ℕ} {n₀ s₀ M : ℤ} {n₁ s₁ : Fin m₁ → ℤ} {n₂ s₂ : Fin m₂ → ℤ}
    {n₃ s₃ : Fin m₃ → ℤ}
    (h : n₀ + s₀ + ∑ k, (n₁ k + s₁ k) + ∑ k, (n₂ k + s₂ k) + ∑ k, (n₃ k + s₃ k) ≤ M)
    (hs₀ : 0 ≤ s₀) (hs₁ : ∀ k, 0 ≤ s₁ k) (hs₂ : ∀ k, 0 ≤ s₂ k) (hs₃ : ∀ k, 0 ≤ s₃ k) (h₀ : 0 ≤ n₀)
    (h₁ : ∀ k, 0 ≤ n₁ k) (h₂ : ∀ k, 0 ≤ n₂ k) (h₃ : ∀ k, 0 ≤ n₃ k) :
    n₀ ≤ M ∧ ∀ k, n₃ k ≤ M := by
  have e₁ := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => add_nonneg (h₁ k) (hs₁ k)
  have e₂ := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => add_nonneg (h₂ k) (hs₂ k)
  have e₃ := fun k (_ : k ∈ Finset.univ) => add_nonneg (h₃ k) (hs₃ k)
  have e₃' := Finset.sum_nonneg e₃
  refine ⟨by linarith, fun k => ?_⟩
  linarith [Finset.single_le_sum e₃ (Finset.mem_univ k), hs₃ k]

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}

/-- The discs in windows have no negative multiplicity at marked points. -/
theorem IsEndWindows.multiplicity_nonneg {Q : Set D.Surface} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {m : ℕ}
    {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
    {x y : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : Δ.IsEndWindows Q e i j r σ u c B x y w) {z : D.Surface} (hz : z ∈ Δ.marked) (k : Fin m)
    {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) z (Quot.mk _ ⟨w k, h.whitney k⟩) n) : 0 ≤ n := by
  obtain ⟨G, -, hzG, hGoff, -, hGV, -⟩ := Δ.exists_nhds_marked hz
  have hoff := fun a k => D.notMem_circle (hGoff z hzG) a k
  exact (Nat.cast_nonneg _).trans (Bubble.finite_and_ncard_preimage_le Δ.data_conditions.1 (hoff i)
    (hoff j) (hGV z hzG) hn (h.whitney k) rfl (h.holo k)).2

variable {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {F : FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
  {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}
  {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {c₀ : D.TriClass x' y' v'} {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {B₀ : Set (ℝ × ℝ)} {κ : Type*} {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
  {S₁ S₂ S₃ : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₁ J₁' J₂ J₂' J₃ J₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ρ₁ ρ₂ ρ₃ : ℕ → EReal} {δ : ℝ}

/-- **The multiplicities of a limit** at a marked point are at most those of the triangles. -/
theorem multiplicity_le_of_neckWindows
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T F) (he : Topology.IsInducing e)
    (hu : ∀ n, FurtherTheory.FloerNaturality.IsPositiveTriangle Δ (ψ n) (u n))
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c₀) (hcore : Δ.IsBubbledCore (range D.w) e u U B₀)
    (L₁ : Δ.NeckWindows h e 1 (-1) S₁ J₁ J₁' ρ₁ u x x' δ)
    (L₂ : Δ.NeckWindows h e (-I) (-1) S₂ J₂ J₂' ρ₂ u y y' δ)
    (L₃ : Δ.NeckWindows h e 1 1 S₃ J₃ J₃' ρ₃ u v' v δ) {z : D.Surface} (hz : z ∈ Δ.marked) {M : ℕ}
    (hM : ∀ n m, IsTriangleMultiplicity z (ψ n) m → m ≤ (M : ℤ)) :
    (∀ n, IsTriangleMultiplicity z c₀ n → n ≤ (M : ℤ)) ∧
      ∀ k n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
        (range ∘ D.curve l) z (Quot.mk _ ⟨_, L₃.isWhitneyDisk k⟩ :
          D.DiscClass (L₃.corner k.castSucc) (L₃.corner k.succ)) n → n ≤ (M : ℤ) := by
  have hoff : ∀ a k, z ∉ (range ∘ D.curve a) k := fun a k =>
    D.notMem_circle (Δ.marked_finite_and_off.2 z hz) a k
  obtain ⟨n₀, hn₀, hn₀'⟩ := existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) c₀
  choose n₁ hn₁ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff j)
    (Quot.mk _ ⟨L₁.disc k, L₁.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (L₁.node k.castSucc) (L₁.node k.succ))
  choose n₂ hn₂ _ using fun k => CLS.existsUnique_hasClassMultiplicity (hoff j) (hoff l)
    (Quot.mk _ ⟨L₂.disc k, L₂.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (L₂.node k.castSucc) (L₂.node k.succ))
  choose n₃ hn₃ hn₃' using fun k => CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l)
    (Quot.mk _ ⟨L₃.disc k, L₃.windows.whitney k⟩ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (L₃.node k.castSucc) (L₃.node k.succ))
  have hsum := FurtherTheory.FloerNaturality.add_sum_le_of_positive Δ hF he hz hu (b := M)
    (fun k => (existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) (ψ k)).exists.imp
      fun a ha => ⟨hM k a ha, ha⟩) hU hn₀ hcore.finite hcore.subset hcore.tendsto L₁.windows
    L₂.windows L₃.windows hn₁ hn₂ hn₃
  have h0 := (Δ.multiplicity_nonneg_of_triangle hF hU (Δ.marked_finite_and_off.2 z hz) hn₀).1
  obtain ⟨hle₀, hle₃⟩ := le_of_add_sum_le hsum (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) h0
    (fun k => L₁.windows.multiplicity_nonneg hz k (hn₁ k))
    (fun k => L₂.windows.multiplicity_nonneg hz k (hn₂ k))
    fun k => L₃.windows.multiplicity_nonneg hz k (hn₃ k)
  refine ⟨fun n hn => hn₀' n hn ▸ hle₀, fun k n hn => ?_⟩
  rw [hn₃' (L₃.place k) n
    (FurtherTheory.FloerNaturality.hasClassMultiplicity_of_isWhitneyDisk _ _ hn)]
  exact hle₃ _

end FloerAnalysis.MultiAnalyticData
