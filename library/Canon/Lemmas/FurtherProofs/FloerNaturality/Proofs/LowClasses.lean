/-
Triangles of small multiplicity at the basepoint of converging families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.ConvergingCharts
import Canon.Lemmas.FurtherProofs.FloerNaturality.RegularHomotopy

/-!
# Classes of bounded multiplicity

Some families over the triangle are only known to be regular in the classes whose multiplicities
at the basepoints are at most a bound `b`.  This is enough for everything that happens in these
classes: a holomorphic disc has no negative multiplicity, so what is left when discs split off
from a triangle of such a class is of the same kind.

## Main results

* `FurtherProofs.FloerNaturality.exists_subseq_tendsto_of_index_le`: triangles of converging
  families whose index is the least possible one have a convergent subsequence.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} (Δ : MultiAnalyticData D)
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {b : ℤ}

include Δ in
/-- What is left when a disc splits off at the first vertex has no larger multiplicity. -/
theorem MultiplicityLE.of_spliceFirst {x x' : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {d : D.DiscClass x x'} {c : D.TriClass x' y v} (hij : i ≠ j)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (h : MultiplicityLE b (spliceFirst d c : D.TriClass x y v))
    (hd : (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 x'.1 d).Nonempty) : MultiplicityLE b c := by
  intro m k hk
  obtain ⟨w, hw⟩ := hd
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) d
  have := h m _ (isTriangleMultiplicity_spliceFirst (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hn hk)
  have := Δ.disc_multiplicity_nonneg hij hab hw hn
  omega

include Δ in
/-- What is left when a disc splits off at the second vertex has no larger multiplicity. -/
theorem MultiplicityLE.of_spliceSecond {x : D.Generator i j} {y y' : D.Generator j l}
    {v : D.Generator i l} {d : D.DiscClass y y'} {c : D.TriClass x y' v} (hjl : j ≠ l)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (h : MultiplicityLE b (spliceSecond d c : D.TriClass x y v))
    (hd : (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y.1 y'.1 d).Nonempty) : MultiplicityLE b c := by
  intro m k hk
  obtain ⟨w, hw⟩ := hd
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m j)
    (D.w_notMem_circle' m l) d
  have := h m _ (isTriangleMultiplicity_spliceSecond (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hn hk)
  have := Δ.disc_multiplicity_nonneg hjl hbc hw hn
  omega

include Δ in
/-- What is left when a disc splits off at the third vertex has no larger multiplicity. -/
theorem MultiplicityLE.of_spliceThird {x : D.Generator i j} {y : D.Generator j l}
    {v v' : D.Generator i l} {d : D.DiscClass v' v} {c : D.TriClass x y v'} (hil : i ≠ l)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (h : MultiplicityLE b (spliceThird c d : D.TriClass x y v))
    (hd : (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) v'.1 v.1 d).Nonempty) : MultiplicityLE b c := by
  intro m k hk
  obtain ⟨w, hw⟩ := hd
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m l) d
  have := h m _ (isTriangleMultiplicity_spliceThird (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hk hn)
  have := Δ.disc_multiplicity_nonneg hil hac hw hn
  omega

variable {T : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K n))
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  (hKJ : Tendsto K atTop (𝓝 J))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
  (h1ac : D.HasPositiveIndex i l Jac) {μ₀ : ℤ} {b₀ : ℕ}
  (h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
    MultiplicityLE b₀ ψ →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ₀ ≤ μ)

include hij hjl hil hab hbc hac hK hfam hKJ he h1ab h1bc h1ac h0 in
/-- **Compactness in the least index.**  Triangles of converging families, of bounded energy, with
multiplicities at most `b₀` at the basepoint and of index at most the bound `μ₀` for such triangles
of the limit family, have a uniformly convergent subsequence of one class. -/
theorem exists_subseq_tendsto_of_index_le [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))
    (hμ : ∀ n, ∃ μ ≤ μ₀,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    (hb : ∀ n, MultiplicityLE b₀ (ψ n)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (c : D.TriClass x y v),
      ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c, StrictMono φ ∧ (∀ᶠ n in atTop, ψ (φ n) = c) ∧
        Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
  obtain ⟨T', A', h₁, h₂, h₃⟩ := exists_isBoundedChart_of_tendsto Δ hij hjl hil hab hbc hac hK hfam
    hKJ he h1ab h1bc h1ac h0 m₀ G hu (fun n => (hμ n).imp fun _ h => ⟨by omega, h.2⟩) hb hA
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil
    hu (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩) hab.1 hbc.1 hac.1 he h₁ h₂ h₃
  have huniq : ∀ {q : D.Generator i j} {q' : D.Generator j l} {m : D.Generator i l}
      (c : D.TriClass q q' m), ∃! μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ :=
    fun c => Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) c
  obtain ⟨ν₀, hν₀, -⟩ := huniq c₀
  obtain ⟨b', c, ⟨hcB, hcU⟩, hev, huni⟩ := hR
    (fun b p q m c => (MultiplicityLE b₀ c → D.IndexAtLeast c (μ₀ + if b then 1 else 0)) ∧
      (b = false → ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p.1 q.1 m.1 U, c = Quot.mk _ ⟨U, h⟩))
    ⟨fun hle => ⟨ν₀, hν₀, by simpa using h0 _ _ _ _ _ ⟨U, hU⟩ hle hν₀⟩,
      fun _ => ⟨hU.1, hU.2.1.symm⟩⟩
    (fun b p p' q m d c hd ⟨hc, _⟩ => ⟨fun hle => by
      obtain ⟨ν, hν, hle'⟩ := (hc (hle.of_spliceFirst Δ hij hab
        (hd.imp fun _ h => h.1))).spliceFirst hij hjl hil h1ab hd
      exact ⟨ν, hν, by cases b <;> simp at hle' ⊢ <;> omega⟩, by simp⟩)
    (fun b p q q' m d c hd ⟨hc, _⟩ => ⟨fun hle => by
      obtain ⟨ν, hν, hle'⟩ := (hc (hle.of_spliceSecond Δ hjl hbc
        (hd.imp fun _ h => h.1))).spliceSecond hij hjl hil h1bc hd
      exact ⟨ν, hν, by cases b <;> simp at hle' ⊢ <;> omega⟩, by simp⟩)
    (fun b p q m m' d c hd ⟨hc, _⟩ => ⟨fun hle => by
      obtain ⟨ν, hν, hle'⟩ := (hc (hle.of_spliceThird Δ hil hac
        (hd.imp fun _ h => h.1))).spliceThird hij hjl hil h1ac hd
      exact ⟨ν, hν, by cases b <;> simp at hle' ⊢ <;> omega⟩, by simp⟩)
  obtain ⟨n, rfl⟩ := hev.exists
  obtain ⟨ν, hν, hle⟩ := hcB (hb _)
  obtain ⟨μ, hμle, hμn⟩ := hμ (φ n)
  obtain rfl := (huniq _).unique hν hμn
  cases b' with
  | true => simp at hle; omega
  | false =>
    obtain ⟨h, hψU⟩ := hcU rfl
    exact ⟨φ, ψ (φ n), U, ⟨h, hψU.symm, hU.2.2⟩, hφ, hev, huni rfl⟩

end FurtherProofs.FloerNaturality
