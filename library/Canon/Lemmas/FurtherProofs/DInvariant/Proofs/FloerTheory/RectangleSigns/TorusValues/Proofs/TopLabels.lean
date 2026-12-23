import Canon.Lemmas.FloerTheory.SignedRectangles.Cancellation
import Canon.Lemmas.FloerTheory.SignedRectangles.LabelledLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.TopTriangle

/-!
# The value at a base label

Over any commutative ring, and with any values of the triangles, a labelled count at a label that
only one triangle carries is the value of that triangle in its multiplicity and zero in the
others.  At the first two upper tops this is the sign of the triangle of a corner, a unit, at the
third top in multiplicity zero at the basepoint.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.levelCount_label_eq_ite`: one triangle of a
  label.
* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.exists_coeff_topProduct`: the signed product
  of the tops at `0`, `1`.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Degeneration (Gen)

open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerTheory.SignedRectangles (coeff_levelCount_single)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory

open scoped Classical in
/-- **One triangle of a label.**  Where `t₀` alone has the property `P`, over all ends, and has
the one multiplicity `n₀`, the count of `P` is its value at that end and multiplicity. -/
theorem levelCount_label_eq_ite {R Z : Type*} [CommRing R] {T : Z → Type*}
    (M : ∀ z, T z → ℤ → Prop) (P : ∀ z, T z → Prop) (w : ∀ z, T z → R) {z₀ : Z} (t₀ : T z₀)
    {n₀ : ℤ} (hM : ∀ n, M z₀ t₀ n ↔ n = n₀)
    (hP : ∀ z (s : T z), P z s ↔ (⟨z, s⟩ : Σ z, T z) = ⟨z₀, t₀⟩) (z : Z) (n : ℤ) :
    SignedRectangles.levelCount (w z) (fun s m => M z s m ∧ P z s) n =
      if z = z₀ ∧ n = n₀ then w z₀ t₀ else 0 := by
  rw [SignedRectangles.levelCount]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have huniq : ∀ s : {s // M z s n ∧ P z s}, s = ⟨t₀, (hM n).2 rfl, (hP z t₀).2 rfl⟩ := fun s =>
      Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 ((hP z s.1).1 s.2.2)).2)
    exact finsum_eq_single (fun s : {s // M z s n ∧ P z s} => w z s.1)
      ⟨t₀, (hM n).2 rfl, (hP z t₀).2 rfl⟩ fun s hs => absurd (huniq s) hs
  · have : IsEmpty {s // M z s n ∧ P z s} := ⟨fun ⟨s, hm, hp⟩ => by
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 ((hP z s).1 hp)
      obtain rfl := eq_of_heq e
      exact h ⟨rfl, (hM n).1 hm⟩⟩
    exact finsum_of_isEmpty _

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

open scoped Classical in
/-- **The signed product of the tops at the labels zero and one.**  When each corner has one
triangle, the coefficient is the value of one triangle times the third top in multiplicity zero
at the basepoint, for every commutative ring and all values of the triangles. -/
theorem exists_coeff_topProduct (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
    (hεr : ε ≤ F.radius / 2) {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L)
    {T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10)}
    {T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)}
    (hone₁ : Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k}, IsTriangleMultiplicity p s.1.1 0} = 1)
    (hone₂ : Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}, IsTriangleMultiplicity p s.1.1 0} = 1)
    {D : Gen F.meridianSystem (F.longitudeSystem ε) → ℕ}
    (hD : ∀ z (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) F.topThird z.1) μ n,
      IsMaslovIndex (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ μ →
        IsClassMultiplicity (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) F.base φ n →
          μ = D z + 2 * n)
    (hD0 : ∀ z, D z = 0 → z = ⟨F.topThird, F.topThird_mem ε⟩)
    {R : Type*} [CommRing R]
    (sg : ∀ z, Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
      ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z → R)
    (hfin : ∀ z n, Finite {s : Triangle F.meridianSystem (F.middleSystem hε hε')
      (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
      ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z // IsTriangleMultiplicity F.base s.1.1 n})
    {k : ℤ} (hk : k = 0 ∨ k = 1) :
    ∃ t₀ : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
        ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
        ⟨F.topThird, F.topThird_mem ε⟩,
      ∀ z n, (SignedRectangles.levelCount (fun s => AddMonoidAlgebra.single
          (∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
            (F.auxPoints ε) s.1.1 i • auxSteps t i) (sg z s))
          (fun s m => IsTriangleMultiplicity F.base s.1.1 m) n).coeff (k, 0) =
        if z = ⟨F.topThird, F.topThird_mem ε⟩ ∧ n = 0 then sg _ t₀ else 0 := by
  obtain ⟨t₀, h0, hiff⟩ := exists_top_triangle h hε16 hεr Δ hfam hone₁ hone₂ hD hD0 hk
  refine ⟨t₀, fun z n => ?_⟩
  have := hfin z n
  rw [coeff_levelCount_single]
  refine (levelCount_label_eq_ite (T := fun z => Triangle F.meridianSystem
      (F.middleSystem hε hε') (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
      ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z)
    (fun z s m => IsTriangleMultiplicity F.base s.1.1 m)
    (fun z s => (∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε')
      (F.longitudeSystem ε) (F.auxPoints ε) s.1.1 i • auxSteps t i) = (k, 0))
    sg t₀ (fun m => ⟨fun hm => ?_, fun e => e ▸ h0⟩) hiff z n).trans (by congr 1)
  exact (existsUnique_isTriangleMultiplicity (fun c e => h.base_notMem.2.1 (mem_iUnion.2 ⟨c, e⟩))
    (fun c e => h.base_notMem.2.2.1 (mem_iUnion.2 ⟨c, e⟩))
    (fun c e => h.base_notMem.2.2.2 (mem_iUnion.2 ⟨c, e⟩)) t₀.1.1).unique hm h0

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
