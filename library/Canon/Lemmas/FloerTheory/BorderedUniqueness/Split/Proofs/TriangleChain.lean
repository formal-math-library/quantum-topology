/-
Triangles of negative index for a regular family scaled inside small squares do not exist.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleChainLimit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleStability

/-!
# No scaled triangles of negative index

Let a family over the triangle be regular for the classes of index at most zero that avoid given
points from the starts in a given set, as for the stability of their counts, and let triangles of
such classes of index at most `-1` solve the equations of the family scaled towards the complex
structure, the scaling differing from the identity only inside boundedly many squares of the ends
whose sides tend to zero.  They move little on small squares, so a subsequence converges to a
triangle of the family with chains of discs at the vertices, and the index would be at least zero
when no such disc has negative index.

## Main results

* `FloerTheory.BorderedUniqueness.false_of_isScaledTriangle_offSquares`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {w : Fin m → D.Surface}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ν)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ ν)
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hstart₁ : ∀ (g g' : D.Generator i j) (h : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : D.Generator i j) (h h' : D.Generator j l) (φ : D.DiscClass h h'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle w c →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg in
/-- **No scaled triangles of negative index.**  There is no sequence of triangles of classes of
index at most `-1` avoiding the points, from a start in the set, that solve the regular family
scaled only inside boundedly many squares of sides tending to zero. -/
theorem false_of_isScaledTriangle_offSquares {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hs : Start x y) {φ : ℕ → D.TriClass x y v}
    (hfree : ∀ n, IsWFreeTriangle w (φ n))
    (hμ : ∀ n μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (φ n) μ → μ ≤ -1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hcls : ∀ n, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) n,
      energy G (ball 0 1) (diskExtension (u n)) ≠ ⊤)
    {c : ℕ → ℂ → ℝ} (hscaled : ∀ n, IsScaledTriangle F₀ (c n) (u n))
    {ι : Type*} [Finite ι] {Z₁ Z₂ : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hone : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, c n z ≠ 1 →
      (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * Complex.I) ∧
          ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ δ n) ∨
        ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          z = discChart (-Complex.I) (q.1 + q.2 * Complex.I) ∧
            q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ δ n) :
    False := by
  have hoff : ∀ (o : Fin m) (a : Fin N), ∀ k, w o ∉ range (D.curve a k) :=
    fun o a => D.notMem_circle (hw o) a
  have hfreeD : ∀ n, IsWFreeTriangle D.w (φ n) := fun n =>
    D.isWFreeTriangle_of_zero fun o => by
      obtain ⟨o', ho'⟩ := hbase (mem_range_self o)
      exact ho' ▸ (hfree n o' 0).2 rfl
  obtain ⟨σ, x', y', v', c₀, U, -, hU, hR⟩ := exists_subseq_breaking_offSquares Δ hij hjl hil hadm
    hP₀ hF₀ hfreeD hcls hfin hscaled hδ hε₀ hone
  have hex := fun {a b d} (e : D.TriClass (i := i) (j := j) (l := l) a b d) (o : Fin m) =>
    existsUnique_isTriangleMultiplicity (hoff o i) (hoff o j) (hoff o l) e
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  let R : ∀ (g : D.Generator i j) (g' : D.Generator j l) (g'' : D.Generator i l),
      D.TriClass g g' g'' → Prop := fun g g' _ e =>
    (∀ o a, IsTriangleMultiplicity (w o) e a → 0 ≤ a) ∧
      (IsWFreeTriangle w e → Start g g' → IsWFreeTriangle w c₀ ∧ Start x' y' ∧
        ∃ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) e ν ∧
          μ₀ ≤ ν)
  -- a splice adds non-negative multiplicities and a non-negative number to the index
  have hstep : ∀ {g g' g''} {e : D.TriClass (i := i) (j := j) (l := l) g g' g''} {h h' h''}
      {e' : D.TriClass (i := i) (j := j) (l := l) h h' h''} (k : Fin m → ℤ), (∀ o, 0 ≤ k o) →
      (∀ o a, IsTriangleMultiplicity (w o) e' a → IsTriangleMultiplicity (w o) e (k o + a)) →
      ((∀ o, k o = 0) → ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j)
          (range ∘ D.curve l) e' ν → ∃ ρ, 0 ≤ ρ ∧ IsTriangleIndex (range ∘ D.curve i)
          (range ∘ D.curve j) (range ∘ D.curve l) e (ρ + ν)) →
      ((∀ o, k o = 0) → Start g g' → Start h h') →
      R h h' h'' e' → R g g' g'' e := by
    intro g g' g'' e h h' h'' e' k hk0 hmul hind hst hR'
    refine ⟨fun o a ha => ?_, fun hf hsg => ?_⟩
    · obtain ⟨a', ha', -⟩ := hex e' o
      rw [(hex e o).unique ha (hmul o a' ha')]
      linarith [hR'.1 o a' ha', hk0 o]
    have hz : ∀ o, k o = 0 ∧ IsTriangleMultiplicity (w o) e' 0 := fun o => by
      obtain ⟨a', ha', -⟩ := hex e' o
      have h0 := (hf o _).1 (hmul o a' ha')
      have h1 := hR'.1 o a' ha'
      have h2 := hk0 o
      exact ⟨by omega, (show a' = 0 by omega) ▸ ha'⟩
    obtain ⟨hfree₀, hs₀, ν, hν, hle⟩ := hR'.2 (fun o n =>
      ⟨fun hn => (hex e' o).unique hn (hz o).2, fun hn => hn ▸ (hz o).2⟩)
      (hst (fun o => (hz o).1) hsg)
    obtain ⟨ρ, hρ1, hρ⟩ := hind (fun o => (hz o).1) ν hν
    exact ⟨hfree₀, hs₀, ρ + ν, hρ, by omega⟩
  obtain ⟨e₁, he₁, hev⟩ := hR R
    ⟨fun o a ha => (Δ.multiplicity_nonneg_of_triangle hF₀ hU (hw o) ha).1,
      fun hf hsg => ⟨hf, hsg, μ₀, hμ₀, le_rfl⟩⟩
    (fun g g' h h' d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hij (hP₀ 0) hw hu'
      exact hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceFirst (hoff o i) (hoff o j) (hoff o l) (hk o) ha)
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ1, hρ⟩ := hd₁ _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne)
          exact ⟨ρ, hρ1, Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hρ hν⟩)
        (fun hk' hsg => hstart₁ _ _ _ d (hkf hk') u' hu'
          (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne) hsg) hR')
    (fun g g' g'' h d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hjl (hP₀ 1) hw hu'
      exact hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceSecond (hoff o i) (hoff o j) (hoff o l) (hk o) ha)
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ1, hρ⟩ := hd₂ _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne)
          exact ⟨ρ, hρ1, Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hρ hν⟩)
        (fun hk' hsg => hstart₂ _ _ _ d (hkf hk') u' hu'
          (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne) hsg) hR')
    (fun g g' g'' h d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hil (hP₀ 2) hw hu'
      exact hstep k hk0 (fun o a ha => add_comm a (k o) ▸
          isTriangleMultiplicity_spliceThird (hoff o i) (hoff o j) (hoff o l) ha (hk o))
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ1, hρ⟩ := hd₃ _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inl hu'.2.choose.1) hne)
          exact ⟨ρ, hρ1, add_comm ν ρ ▸
            Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hν hρ⟩) (fun _ hsg => hsg) hR')
  obtain ⟨n₀, hn₀⟩ := hev.exists
  obtain ⟨hfree₀, hs₀, ν, hν, hle⟩ := he₁.2 (hn₀ ▸ hfree (σ n₀)) hs
  have := hμ (σ n₀) ν (hn₀.symm ▸ hν)
  have := zero_le_triangleIndex Δ hij hjl hil hp hp' hP₀ hF₀ hreg hs₀ hfree₀ hμ₀ hU
  omega

end FloerTheory.BorderedUniqueness

end
