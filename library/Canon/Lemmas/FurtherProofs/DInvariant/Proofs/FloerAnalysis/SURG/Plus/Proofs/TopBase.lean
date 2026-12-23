import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopMiddle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTopProduct

/-!
# The product of the tops at the labels zero and one

The label of a triangle of the three upper families is `(k, 0)`, `k` its increase across the
middle line, so it fixes the jump there.  At `k = 0, 1` a triangle of index zero at the tops
therefore misses the basepoint and ends at the third top, where its domain is that of one of the
two corners, told apart by `k`.  Counted oddly there, the labelled product is the third top.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.HS.exists_hasJump_second_pair`: multiplicities of one
  class jump alike.
*
  `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsSmall.coeff_labelledTriangles_topThird`:
  the product. -/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

open FloerAnalysis.Degeneration (Gen)

open FloerAnalysis.Weighted

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- Two functions that give the multiplicities of one class of triangles jump alike across the
second family. -/
theorem HS.exists_hasJump_second_pair {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    {x y v : SymmetricProductSpace S d} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f g : S → ℤ} (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hg : HS.IsTriangleMultiplicities a b c ψ g) {k : Fin d} {θ : ℝ}
    (hθa : ∀ j, b k (Circle.exp θ) ∉ range (a j)) (hθc : ∀ j, b k (Circle.exp θ) ∉ range (c j)) :
    ∃ n, HasJump f (b k) θ n ∧ HasJump g (b k) θ n := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨V, hV⟩ := exists_isBoundaryLift hb fun s hs => HS.mem_torus_second u.2 hs
    exact ⟨_, HS.hasJump_second ha hb hc u.2 hV hf.hasWindingAt hθa hθc,
      HS.hasJump_second ha hb hc u.2 hV hg.hasWindingAt hθa hθc⟩

namespace Surgery.TriangleFrame.IsSmall

open _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include h hε16 hεr hS hc

/-- **The product of the tops at the labels zero and one** is the third top. -/
theorem coeff_labelledTriangles_topThird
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
    (hodd₁ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k}, IsTriangleMultiplicity p s.1.1 0}))
    (hodd₂ : Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
        ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
      ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}, IsTriangleMultiplicity p s.1.1 0}))
    {D : Gen F.meridianSystem (F.longitudeSystem ε) → ℕ}
    (hD : ∀ z (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) F.topThird z.1) μ n,
      IsMaslovIndex (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ μ →
        IsClassMultiplicity (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) F.base φ n →
          μ = D z + 2 * n)
    (hD0 : ∀ z, D z = 0 → z = ⟨F.topThird, F.topThird_mem ε⟩)
    {Λ : Type*} [CommRing Λ] [Algebra (ZMod 2) Λ] (U : Λ)
    (hfin : ∀ z, (support (triangleWeight (auxValues t U) F.meridianSystem
      (F.middleSystem hε hε') (F.longitudeSystem ε) (F.auxPoints ε) L
      (x := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩) (y := ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩)
      (v := z))).Finite)
    {k : ℤ} (hk : k = 0 ∨ k = 1) (z : Gen F.meridianSystem (F.longitudeSystem ε))
    [Decidable (z = ⟨F.topThird, F.topThird_mem ε⟩)] :
    (labelledTriangles (auxValues t U) F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) (F.auxPoints ε) L (auxSteps t)
        ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z).coeff
        (k, 0) =
      if z = ⟨F.topThird, F.topThird_mem ε⟩ then 1 else 0 := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  have hr' := h.le_radius
  have hε2 : ε < 1 / 2 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hfam' := F.isCurveFamily_auxFamilies hε hε' hε2 hr'
  have hcross : ∀ {i j : Fin 4}, i ≠ j →
      Crosses (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) := fun hij =>
    F.crosses_auxFamilies hε hε2 hr' hij
  -- points off the families
  have hoff : ∀ {p}, (∀ k, p ∉ range (F.meridianSystem k)) →
      (∀ k, p ∉ range (F.middleSystem hε hε' k)) → (∀ k, p ∉ range (F.longitudeSystem ε k)) →
      p ∉ F.upperSet hε hε' := fun {p} h₁ h₂ h₃ e => by
    rcases e with (e | e) | e
    exacts [(mem_iUnion.1 e).elim h₁, (mem_iUnion.1 e).elim h₂, (mem_iUnion.1 e).elim h₃]
  have hon : ∀ {p}, p ∉ F.upperSet hε hε' → p ∉ circleSet F.meridianSystem ∧
      p ∉ circleSet (F.middleSystem hε hε') ∧ p ∉ circleSet (F.longitudeSystem ε) := fun hp =>
    ⟨fun e => hp (Or.inl (Or.inl e)), fun e => hp (Or.inl (Or.inr e)), fun e => hp (Or.inr e)⟩
  have hbase : F.base ∉ F.upperSet hε hε' := fun e => by
    obtain ⟨-, n₁, n₂, n₃⟩ := h.base_notMem
    rcases e with (e | e) | e
    exacts [n₁ e, n₂ e, n₃ e]
  have hlab : ∀ j, F.labelPoint ε j ∉ F.upperSet hε hε' := fun j =>
    hoff (fun k e => F.labelPoint_notMem hε hε' hε2 hr' j
        (mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨k, e⟩⟩))
      (fun k e => F.labelPoint_notMem hε hε' hε2 hr' j
        (mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨k, e⟩⟩))
      fun k e => F.labelPoint_notMem hε hε' hε2 hr' j
        (mem_iUnion.2 ⟨3, mem_iUnion.2 ⟨k, e⟩⟩)
  -- the domains of the two corners
  obtain ⟨ψ₁, f₁, -, hμ₁, hf₁, hp₁⟩ := T₁.exists_class h hε4 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨ψ₂, f₂, -, hμ₂, hf₂, hp₂⟩ := T₂.exists_class h hε4 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hp₁' := fun p hp => hp₁ p (hon hp).1 (hon hp).2.1 (hon hp).2.2
  have hp₂' := fun p hp => hp₂ p (hon hp).1 (hon hp).2.1 (hon hp).2.2
  have hb₁ : f₁ F.base = 0 := (hp₁' _ hbase).2.1 fun k =>
    T₁.base_notMem hε4 hr' (Or.inl ⟨rfl, rfl, rfl⟩) k
  have hb₂ : f₂ F.base = 0 := (hp₂' _ hbase).2.1 fun k =>
    T₂.base_notMem hε4 hr' (Or.inr ⟨rfl, rfl, rfl⟩) k
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  obtain ⟨-, hA₁, hB₂, -⟩ := h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂'
    (F.topThird_mem ε) hμ₁ hf₁ hb₁ (fun p hp => (hp₁' p hp).1)
    fun p hp => ((hp₁' p hp).2.2 _).2 rfl
  have hA₂ : f₂ (F.squeezedTorus ε (1 / 10, 1 / 10)) = 0 := (hp₂' _ hs₁).2.1 (hsT₂ T₂)
  have hB₁ : f₁ (F.squeezedTorus ε (7 / 10, 7 / 10)) = 0 := (hp₁' _ hs₂).2.1 (hsT₁ T₁)
  -- labels of domains that vanish at the basepoint
  have hlabel : ∀ {z' : SymmetricProductSpace S (t + 1)} {g : S → ℤ},
      HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) z' g → g F.base = 0 →
      F.label ε g = (g (F.squeezedTorus ε (1 / 10, 1 / 10)), 0) := fun {z' g} hg hg0 => by
    refine Prod.ext ?_ (F.label_of_triangle_upper hε hε' hε2 hr' hg)
    have hv := fun p : ℝ × ℝ => eq_of_isTriangleDomain_torus (p := p) hr' hε8 hg
    rw [(F.label_fst_snd g).1]
    simp only [labelPoint, labelCoord_values]
    rw [(hv (3 / 20, 7 / 50)).1 (by norm_num) (by norm_num) (by norm_num),
      (hv (3 / 20, 4 / 25)).2.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), hg0, sub_zero]
  -- the corner of the label
  obtain ⟨T, hT, hcorner, hbT, ψ₀, f₀, hμ₀, hf₀, hp₀, hb₀, hlab₀⟩ : ∃ (T : Fin (t + 1) → Set S),
      (Odd (Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε')
          (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
          ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ ⟨F.topThird, F.topThird_mem ε⟩ //
        ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T k}, IsTriangleMultiplicity p s.1.1 0})) ∧
      (∀ g : S → ℤ, (∀ p ∉ F.upperSet hε hε', g p = f₁ p) ∨
          (∀ p ∉ F.upperSet hε hε', g p = f₂ p) →
        ((g (F.squeezedTorus ε (1 / 10, 1 / 10)) = k ∧ g F.base = 0) ↔
          ∀ p ∉ F.upperSet hε hε', (∀ i, p ∉ T i) → g p = 0)) ∧
      (∀ i, F.base ∉ T i) ∧
      ∃ (ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
        (F.topFirst ε) (F.topSecond ε) F.topThird) (f₀ : S → ℤ),
        IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
          (range ∘ F.longitudeSystem ε) ψ₀ 0 ∧
        HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
          (F.topFirst ε) (F.topSecond ε) F.topThird f₀ ∧
        HS.IsTriangleMultiplicities F.meridianSystem (F.middleSystem hε hε')
          (F.longitudeSystem ε) ψ₀ f₀ ∧
        f₀ F.base = 0 ∧ F.label ε f₀ = (k, 0) := by
    rcases hk with rfl | rfl
    · refine ⟨T₂.K, hodd₂, fun g hg => ⟨fun e p hp hpT => ?_, fun e => ?_⟩,
        T₂.base_notMem hε4 hr' (Or.inr ⟨rfl, rfl, rfl⟩), ψ₂, f₂, hμ₂, hf₂,
        fun p q₁ q₂ q₃ => ((hp₂' p (hoff q₁ q₂ q₃)).2.2 _).2 rfl, hb₂,
        by rw [hlabel hf₂ hb₂, hA₂]⟩
      · rcases hg with hg | hg
        · rw [hg _ hs₁, hA₁] at e; exact absurd e.1 one_ne_zero
        · rw [hg p hp]; exact (hp₂' p hp).2.1 hpT
      · exact ⟨e _ hs₁ (hsT₂ T₂), e _ hbase
          fun i => T₂.base_notMem hε4 hr' (Or.inr ⟨rfl, rfl, rfl⟩) i⟩
    · refine ⟨T₁.K, hodd₁, fun g hg => ⟨fun e p hp hpT => ?_, fun e => ?_⟩,
        T₁.base_notMem hε4 hr' (Or.inl ⟨rfl, rfl, rfl⟩), ψ₁, f₁, hμ₁, hf₁,
        fun p q₁ q₂ q₃ => ((hp₁' p (hoff q₁ q₂ q₃)).2.2 _).2 rfl, hb₁,
        by rw [hlabel hf₁ hb₁, hA₁]⟩
      · rcases hg with hg | hg
        · rw [hg p hp]; exact (hp₁' p hp).2.1 hpT
        · rw [hg _ hs₁, hA₂] at e; exact absurd e.1 zero_ne_one
      · refine ⟨?_, e _ hbase fun i => T₁.base_notMem hε4 hr' (Or.inl ⟨rfl, rfl, rfl⟩) i⟩
        rcases hg with hg | hg
        · rw [hg _ hs₁, hA₁]
        · have := e _ hs₂ (hsT₁ T₁)
          rw [hg _ hs₂, hB₂] at this
          exact absurd this one_ne_zero
  -- the domain of a triangle
  have hdom : ∀ (z' : Gen F.meridianSystem (F.longitudeSystem ε))
      (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
        ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z'),
      ∃ g : S → ℤ, HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε')
          (F.longitudeSystem ε) (F.topFirst ε) (F.topSecond ε) z'.1 g ∧
        (∀ p ∉ F.upperSet hε hε', 0 ≤ g p) ∧
        (∀ p ∉ F.upperSet hε hε', ∀ n, IsTriangleMultiplicity p s.1.1 n ↔ n = g p) ∧
        ∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
          (F.auxPoints ε) s.1.1 i • auxSteps t i = F.label ε g := fun z' s => by
    obtain ⟨g, hg, hnn, hmult⟩ :=
      HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
    refine ⟨g, hg, fun p hp => hnn p ⟨⟨trivial, fun e => e.elim (hon hp).1 (hon hp).2.1⟩,
      (hon hp).2.2⟩, fun p hp => hmult p (hon hp).1 (hon hp).2.1 (hon hp).2.2, ?_⟩
    have hw := F.auxPoints_notMem hε hε' hε8 hr'
    refine (Plus.sum_exponentOf_smul (fun i => hmult _ (hw i 1) (hw i 2) (hw i 3))
      (fun i n hn => ?_) (auxSteps t)).trans (F.sum_auxSteps ε g)
    rw [(hmult _ (hw i 1) (hw i 2) (hw i 3) n).1 hn]
    exact hnn _ ⟨⟨trivial, fun e => e.elim (hw i 1) (hw i 2)⟩, hw i 3⟩
  have hmid : ∀ {z' : SymmetricProductSpace S (t + 1)} {g : S → ℤ} {n : ℤ},
      HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) z' g →
      HasJump g (F.middleSystem hε hε' (Fin.last t)) (middleAngle ε) n →
      n = -(F.label ε g).1 := fun {z' g n} hg hn => by
    rw [(F.label_fst_snd g).1, neg_sub]
    refine (F.sub_eq_of_hasJump_middle hε hε' hε2 hr' (Plus.constant_of_isTriangleDomain hg) ?_
      (F.union_subset_biUnion hε hε' (a := 1) (b := 2) (c := 3) (by simp) (by simp) (by simp))
      hn).symm
    exact ((isClosed_iUnion_of_finite fun i => (isCompact_range ((hfam' 1).continuous i)).isClosed).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range ((hfam' 2).continuous i)).isClosed)).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range ((hfam' 3).continuous i)).isClosed)
  have hθ : ∀ a : Fin 4, a = 1 ∨ a = 3 → ∀ i, F.middleSystem hε hε' (Fin.last t)
      (Circle.exp (middleAngle ε)) ∉ range (F.auxFamilies hε hε' a i) := fun a ha i hi => by
    rw [F.middleSystem_last_middleAngle hε hε'] at hi
    refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr' (A := {a})
      (mem_bands_of_coord (Or.inl rfl)) (fun b hb m => ?_)
      (mem_iUnion₂.2 ⟨a, rfl, mem_iUnion.2 ⟨i, hi⟩⟩)
    rw [mem_singleton_iff.1 hb]
    rcases ha with rfl | rfl <;>
      exact ne_add_intCast_of_mem_Ioo 0
        (by simp [auxAlong, auxAcross, auxOffset]; norm_num) m
  have hw := F.auxPoints_notMem hε hε' hε8 hr'
  have hi₀ := (F.auxPoints_base ε 1 1).1
  refine Plus.coeff_labelledTriangles_eq_single (a := F.meridianSystem)
    (b := F.middleSystem hε hε') (c := F.longitudeSystem ε)
    (x := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩) (y := ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩)
    (i₀ := auxBaseIndex t) (k₀ := Fin.last t)
    (hfam' 1) (hfam' 2) (hfam' 3) (hcross (i := 1) (j := 2) (by decide))
    (hcross (i := 2) (j := 3) (by decide)) (hcross (i := 1) (j := 3) (by decide))
    (hcross (i := 2) (j := 1) (by decide)) (fun i j e => hw i 1 (mem_iUnion.2 ⟨j, e⟩))
    (fun i j e => hw i 2 (mem_iUnion.2 ⟨j, e⟩)) (fun i j e => hw i 3 (mem_iUnion.2 ⟨j, e⟩))
    (by rw [hi₀]; exact h.hasMiddleJumps_topFirst hε16 hεr hS hc) (D := D)
    (by rw [hi₀]; exact hD) hD0 (ψ₀ := ψ₀) hμ₀ hp₀ (by rw [hi₀, hb₀])
    (auxValues_apply t U).2 hfin (fun z' s n hn => ?_) (hθ 1 (Or.inl rfl)) (hθ 3 (Or.inr rfl))
    (fun z' s f hf hs => ?_) (E := {p | p ∉ F.upperSet hε hε' ∧ ∀ i, p ∉ T i}) (fun s => ?_)
    hT z
  · obtain ⟨g, -, hnn, hmult, -⟩ := hdom z' s
    rw [hi₀] at hn
    rw [(hmult _ hbase n).1 hn]
    exact hnn _ hbase
  · obtain ⟨g, hg, -, hmult, hsum⟩ := hdom z' s
    obtain ⟨n, hfn, hgn⟩ := HS.exists_hasJump_second_pair (hfam' 1) (hfam' 2) (hfam' 3) hf
      (fun p q₁ q₂ q₃ => (hmult p (hoff q₁ q₂ q₃) _).2 rfl) (hθ 1 (Or.inl rfl))
      (hθ 3 (Or.inr rfl))
    obtain ⟨n₀, hn₀⟩ := HS.exists_hasJump_second (hfam' 1) (hfam' 2) (hfam' 3) hp₀
      (hθ 1 (Or.inl rfl)) (hθ 3 (Or.inr rfl))
    refine ⟨n, hfn, ?_⟩
    rwa [hmid hg hgn, show (F.label ε g).1 = (F.label ε f₀).1 by rw [hlab₀, ← hsum, hs],
      ← hmid hf₀ hn₀]
  · obtain ⟨g, hg, hnn, hmult, hsum⟩ := hdom _ s
    rw [hsum, hi₀]
    have hone : g F.base = 0 → (∀ p ∉ F.upperSet hε hε', g p = f₁ p) ∨
        ∀ p ∉ F.upperSet hε hε', g p = f₂ p := fun hg0 =>
      (h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂' (F.topThird_mem ε)
        s.1.2 hg hg0 hnn fun p hp => (hmult p hp _).2 rfl).2.2.2
    constructor
    · rintro ⟨hk', h0⟩ p ⟨hp, hpT⟩
      have hg0 := ((hmult _ hbase _).1 h0).symm
      rw [hlabel hg hg0] at hk'
      exact (hmult p hp 0).2
        (((hcorner g (hone hg0)).1 ⟨congrArg Prod.fst hk', hg0⟩ p hp hpT).symm)
    · intro e
      have hg0 : g F.base = 0 :=
        ((hmult _ hbase _).1 (e _ ⟨hbase, fun i hi => ?_⟩)).symm
      · obtain ⟨hA, -⟩ := (hcorner g (hone hg0)).2 fun p hp hpT =>
          ((hmult p hp _).1 (e p ⟨hp, hpT⟩)).symm
        exact ⟨by rw [hlabel hg hg0, hA], (hmult _ hbase 0).2 hg0.symm⟩
      · exact hbT i hi

end Surgery.TriangleFrame.IsSmall

end FurtherProofs.DInvariant.FloerAnalysis

end
