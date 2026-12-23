/-
Triangles of small index with bounded charts converge to a triangle of their class.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Chains
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking

/-!
# Convergence of triangles of small index

Triangles with bounded charts converge, along a subsequence, up to discs that break off at the
vertices.  When these discs have positive index and the triangles of the limit family have index at
least `μ₀`, for triangles of index at most `μ₀` no disc breaks off.  Only discs between generators
that Whitney discs join to the corners matter, and triangles of the limit family whose
multiplicities at the marked points are no larger than those of the sequence.

## Main results

* `FurtherTheory.FloerNaturality.exists_subseq_tendsto_of_charts`: the convergence.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- A holomorphic disc has no negative multiplicity at a marked point. -/
theorem disc_multiplicity_nonneg {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {p q : D.Generator a b} {φ : D.DiscClass p q}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) p.1 q.1 φ) {z : D.Surface} (hz : z ∈ Δ.marked) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      z φ n) : 0 ≤ n := by
  have hhol := Bubble.IsHolomorphicIn.of_mem_moduliSpace hP.2.1 hw
  obtain ⟨-, hW, rfl, -⟩ := hw
  exact Δ.multiplicity_nonneg_of_holomorphicIn hz hW hhol hn

variable {P₁ P₂ P₃ : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **Convergence.**  Triangles of index at most `μ₀` with bounded charts have a subsequence of one
class that converges to a triangle of this class, when non-constant discs of the paths at the
vertices have positive index on sets that contain the corners and triangles of the limit family have
index at least `μ₀`, if their corners lie in these sets and their multiplicities at the marked
points are at most a bound for those of the sequence. -/
theorem exists_subseq_tendsto_of_charts (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₁)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₂)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₃)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D P₁ A) (hB : HasPositiveIndexOn D P₂ B)
    (hC : HasPositiveIndexOn D P₃ C)
    {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J z p (J z p w) = -w) {M : ℕ} {μ₀ : ℤ}
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ).Nonempty →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) → ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ₀ ≤ μ)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ A) (hy : y ∈ B)
    (hv : v ∈ C) {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))
    (hμ : ∀ n, ∃ μ ≤ μ₀,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    (hM : ∀ n, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z (ψ n) k → k ≤ (M : ℤ))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {T' A' : ℝ}
    (h₁ : IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1)
      lowerDomain T' A' K J P₁ u)
    (h₂ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
      cornerDomain T' A' K J P₂ u)
    (h₃ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1
      upperDomain T' A' K J P₃ u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : D.TriClass x y v, (∀ᶠ n in atTop, ψ (φ n) = c) ∧
      ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c, Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  by_contra hG
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu hJ
    hab.1 hbc.1 hac.1 he h₁ h₂ h₃
  have hoff := fun {z} (hz : z ∈ Δ.marked) => D.notMem_circle (Δ.marked_finite_and_off.2 z hz)
  -- the corners and the multiplicities of the limit
  obtain ⟨-, c, ⟨hxA, hyB, hvC, hle⟩, hev, -⟩ := hR
    (fun _ p q m c => (p ∈ A → x' ∈ A) ∧ (q ∈ B → y' ∈ B) ∧ (m ∈ C → v' ∈ C) ∧
      ∀ z ∈ Δ.marked, ∀ n₀ n, IsTriangleMultiplicity z c₀ n₀ → IsTriangleMultiplicity z c n →
        n₀ ≤ n)
    ⟨id, id, id, fun z hz n₀ n h₀ hn => ((existsUnique_isTriangleMultiplicity (hoff hz i)
      (hoff hz j) (hoff hz l) c₀).unique h₀ hn).le⟩
    (fun _ p p' q m d c ⟨w, hw, _⟩ ⟨hA', hB', hC', hle⟩ => ⟨fun hp => hA' ((hA.mem_iff d).1 hp),
      hB', hC', fun z hz n₀ n h₀ hn => by
        obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (hoff hz i) (hoff hz j) d
        obtain ⟨r, hr⟩ := exists_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) c
        rw [(existsUnique_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) _).unique hn
          (isTriangleMultiplicity_spliceFirst (hoff hz i) (hoff hz j) (hoff hz l) hk hr)]
        linarith [hle z hz n₀ r h₀ hr, disc_multiplicity_nonneg Δ hab hw hz hk]⟩)
    (fun _ p q q' m d c ⟨w, hw, _⟩ ⟨hA', hB', hC', hle⟩ => ⟨hA',
      fun hq => hB' ((hB.mem_iff d).1 hq), hC', fun z hz n₀ n h₀ hn => by
        obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (hoff hz j) (hoff hz l) d
        obtain ⟨r, hr⟩ := exists_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) c
        rw [(existsUnique_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) _).unique hn
          (isTriangleMultiplicity_spliceSecond (hoff hz i) (hoff hz j) (hoff hz l) hk hr)]
        linarith [hle z hz n₀ r h₀ hr, disc_multiplicity_nonneg Δ hbc hw hz hk]⟩)
    (fun _ p q m m' d c ⟨w, hw, _⟩ ⟨hA', hB', hC', hle⟩ => ⟨hA', hB',
      fun hm => hC' ((hC.mem_iff d).2 hm), fun z hz n₀ n h₀ hn => by
        obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (hoff hz i) (hoff hz l) d
        obtain ⟨r, hr⟩ := exists_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) c
        rw [(existsUnique_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) _).unique hn
          (isTriangleMultiplicity_spliceThird (hoff hz i) (hoff hz j) (hoff hz l) hr hk)]
        linarith [hle z hz n₀ r h₀ hr, disc_multiplicity_nonneg Δ hac hw hz hk]⟩)
  have hx' := hxA hx
  have hy' := hyB hy
  have hv' := hvC hv
  obtain ⟨n, rfl⟩ := hev.exists
  obtain ⟨ν₀, hν₀, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  have hle₀ := h0 x' hx' y' hy' v' hv' c₀ ⟨U, hU⟩ (fun z hz k hk => by
    obtain ⟨r, hr⟩ := exists_isTriangleMultiplicity (hoff hz i) (hoff hz j) (hoff hz l) (ψ (φ n))
    exact (hle z hz k r hk hr).trans (hM _ z hz r hr)) ν₀ hν₀
  -- the index of the classes
  obtain ⟨b, c, ⟨⟨ν, hν, hνle⟩, -, -, -, hcU⟩, hev', huni⟩ := hR
    (fun b p q m c => D.IndexAtLeast c (μ₀ + if b then 1 else 0) ∧ p ∈ A ∧ q ∈ B ∧ m ∈ C ∧
      (b = false → ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p.1 q.1 m.1 U, c = Quot.mk _ ⟨U, h⟩))
    ⟨⟨ν₀, hν₀, by simpa using hle₀⟩, hx', hy', hv', fun _ => ⟨hU.1, hU.2.1.symm⟩⟩
    (fun b p p' q m d c ⟨w, hw, hne⟩ ⟨⟨ν, hν, hle⟩, hp, hq, hm, _⟩ => by
      obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb
        (D.transverse i j hij) d
      have hp' := (hA.mem_iff d).2 hp
      have hρ1 := hA.one_le hp' d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) ρ hρ
      exact ⟨⟨ρ + ν, Polygon.isTriangleIndex_spliceFirst ha hb hc (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by
          cases b <;> simp at hle ⊢ <;> omega⟩, hp', hq, hm, by simp⟩)
    (fun b p q q' m d c ⟨w, hw, hne⟩ ⟨⟨ν, hν, hle⟩, hp, hq, hm, _⟩ => by
      obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc
        (D.transverse j l hjl) d
      have hq' := (hB.mem_iff d).2 hq
      have hρ1 := hB.one_le hq' d w hw (exists_apply_ne_apply (Or.inr hw.2.choose.2.1) hne) ρ hρ
      exact ⟨⟨ρ + ν, Polygon.isTriangleIndex_spliceSecond ha hb hc (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) hρ hν, by
          cases b <;> simp at hle ⊢ <;> omega⟩, hp, hq', hm, by simp⟩)
    (fun b p q m m' d c ⟨w, hw, hne⟩ ⟨⟨ν, hν, hle⟩, hp, hq, hm, _⟩ => by
      obtain ⟨ρ, hρ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hc
        (D.transverse i l hil) d
      have hρ1 := hC.one_le hm d w hw (exists_apply_ne_apply (Or.inl hw.2.choose.1) hne) ρ hρ
      exact ⟨⟨ν + ρ, Polygon.isTriangleIndex_spliceThird ha hb hc (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) hν hρ, by
          cases b <;> simp at hle ⊢ <;> omega⟩, hp, hq, (hC.mem_iff d).1 hm, by simp⟩)
  obtain ⟨k, rfl⟩ := hev'.exists
  obtain ⟨μ, hμle, hμk⟩ := hμ (φ k)
  obtain rfl := (Polygon.existsUnique_isTriangleIndex ha hb hc (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) _).unique hν hμk
  refine hG ?_
  cases b with
  | true => exact absurd (hνle.trans hμle) (by simp)
  | false =>
    obtain ⟨h, hclass⟩ := hcU rfl
    exact ⟨φ, hφ, ψ (φ k), hev', U, ⟨h, hclass.symm, hU.2.2⟩, huni rfl⟩

end FurtherTheory.FloerNaturality
