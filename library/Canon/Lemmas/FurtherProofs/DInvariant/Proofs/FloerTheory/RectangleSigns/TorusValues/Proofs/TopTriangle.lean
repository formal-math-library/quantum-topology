import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopMiddle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTopProduct

/-!
# The triangle of a base label

A triangle of index zero at the first two upper tops with label `(k, 0)`, `k = 0, 1`, has the jump
of a corner across the middle line, so it misses the basepoint, ends at the third top and vanishes
off the regions of that corner.  When the triangles there are one, it is that one.  Hence over any
ring and with any signs the labelled product at these labels is the sign of one triangle times
the top, a unit (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.triangle_domain_and_label`: a triangle has
  the label of its domain.
* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.exists_top_triangle`: the triangle of the
  label.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Degeneration (Gen)

open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

omit [RiemannSurface S] [Nonempty S] in
/-- Off the three upper families a point is off each of them. -/
theorem notMem_upperSet_iff {p : S} : p ∉ F.upperSet hε hε' ↔ p ∉ circleSet F.meridianSystem ∧
    p ∉ circleSet (F.middleSystem hε hε') ∧ p ∉ circleSet (F.longitudeSystem ε) :=
  ⟨fun h => ⟨fun e => h (Or.inl (Or.inl e)), fun e => h (Or.inl (Or.inr e)),
    fun e => h (Or.inr e)⟩, fun h e => e.elim (fun e => e.elim h.1 h.2.1) h.2.2⟩

/-- **A triangle of the upper families has the label of its domain.** -/
theorem triangle_domain_and_label [CompactSpace S] {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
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
    {x : Gen F.meridianSystem (F.middleSystem hε hε')}
    {y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε)}
    {z : Gen F.meridianSystem (F.longitudeSystem ε)}
    (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L x y z) :
    ∃ g : S → ℤ, HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) x.1 y.1 z.1 g ∧
      (∀ p ∉ F.upperSet hε hε', 0 ≤ g p) ∧
      (∀ p ∉ F.upperSet hε hε', ∀ n, IsTriangleMultiplicity p s.1.1 n ↔ n = g p) ∧
      ∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.auxPoints ε) s.1.1 i • auxSteps t i = F.label ε g := by
  obtain ⟨g, hg, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
  have hnn' : ∀ p ∉ F.upperSet hε hε', 0 ≤ g p := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_upperSet_iff.1 hp
    exact hnn p ⟨⟨trivial, fun e => e.elim h₁ h₂⟩, h₃⟩
  refine ⟨g, hg, hnn', fun p hp => ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := notMem_upperSet_iff.1 hp
    exact hmult p h₁ h₂ h₃
  have hw := F.auxPoints_notMem hε hε' hε8 hr
  refine (Plus.sum_exponentOf_smul (fun i => hmult _ (hw i 1) (hw i 2) (hw i 3))
    (fun i n hn => ?_) (auxSteps t)).trans (F.sum_auxSteps ε g)
  rw [(hmult _ (hw i 1) (hw i 2) (hw i 3) n).1 hn]
  exact hnn _ ⟨⟨trivial, fun e => e.elim (hw i 1) (hw i 2)⟩, hw i 3⟩

omit [RiemannSurface S] [Nonempty S] in
/-- A domain that vanishes at the basepoint has its value in the triangle next to the origin as
its label. -/
theorem label_eq_of_base_eq_zero (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    {x y z : SymmetricProductSpace S (t + 1)} {g : S → ℤ}
    (hg : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      x y z g) (hg0 : g F.base = 0) :
    F.label ε g = (g (F.squeezedTorus ε (1 / 10, 1 / 10)), 0) := by
  refine Prod.ext ?_ (F.label_of_triangle_upper hε hε' (by linarith) hr hg)
  have hv := fun p : ℝ × ℝ => eq_of_isTriangleDomain_torus (p := p) hr hε8 hg
  rw [(F.label_fst_snd g).1]
  simp only [labelPoint, labelCoord_values]
  rw [(hv (3 / 20, 7 / 50)).1 (by norm_num) (by norm_num) (by norm_num),
    (hv (3 / 20, 4 / 25)).2.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hg0, sub_zero]

variable {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- **One triangle at a base label.**  When each corner has one triangle, at the labels `(0, 0)`
and `(1, 0)` the first two tops have one triangle, at the third top and off the basepoint. -/
theorem exists_top_triangle [CompactSpace S] (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε16 : ε < 1 / 16)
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
    {k : ℤ} (hk : k = 0 ∨ k = 1) :
    ∃ t₀ : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
        ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
        ⟨F.topThird, F.topThird_mem ε⟩,
      IsTriangleMultiplicity F.base t₀.1.1 0 ∧
      ∀ (z : Gen F.meridianSystem (F.longitudeSystem ε))
        (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
          ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z),
        (∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
          (F.auxPoints ε) s.1.1 i • auxSteps t i) = (k, 0) ↔
          (⟨z, s⟩ : Σ z, Triangle F.meridianSystem (F.middleSystem hε hε')
            (F.longitudeSystem ε) L ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
            ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z) = ⟨_, t₀⟩ := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  have hε2 : ε < 1 / 2 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  have hfam' := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hbase : F.base ∉ F.upperSet hε hε' := fun e => by
    obtain ⟨-, n₁, n₂, n₃⟩ := h.base_notMem
    rcases e with (e | e) | e
    exacts [n₁ e, n₂ e, n₃ e]
  have hbT₁ := fun i => T₁.base_notMem hε4 hr (Or.inl ⟨rfl, rfl, rfl⟩) i
  have hbT₂ := fun i => T₂.base_notMem hε4 hr (Or.inr ⟨rfl, rfl, rfl⟩) i
  -- the two corners
  obtain ⟨ψ₁, f₁, -, hμ₁, hf₁, hp₁⟩ := T₁.exists_class h hε4 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨ψ₂, f₂, -, hμ₂, hf₂, hp₂⟩ := T₂.exists_class h hε4 (Or.inr ⟨rfl, rfl, rfl⟩)
  have hp₁' := fun p hp => hp₁ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  have hp₂' := fun p hp => hp₂ p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
    (notMem_upperSet_iff.1 hp).2.2
  have hb₁ : f₁ F.base = 0 := (hp₁' _ hbase).2.1 hbT₁
  have hb₂ : f₂ F.base = 0 := (hp₂' _ hbase).2.1 hbT₂
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  obtain ⟨-, hA₁, hB₂, -⟩ := h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂'
    (F.topThird_mem ε) hμ₁ hf₁ hb₁ (fun p hp => (hp₁' p hp).1)
    fun p hp => ((hp₁' p hp).2.2 _).2 rfl
  have hA₂ : f₂ (F.squeezedTorus ε (1 / 10, 1 / 10)) = 0 := (hp₂' _ hs₁).2.1 (hsT₂ T₂)
  have hB₁ : f₁ (F.squeezedTorus ε (7 / 10, 7 / 10)) = 0 := (hp₁' _ hs₂).2.1 (hsT₁ T₁)
  -- the corner of the label
  obtain ⟨E, hone, hbE, hcorner, ψ₀, f₀, hμ₀, hf₀, hp₀, hb₀, hlab₀⟩ :
      ∃ (E : Fin (t + 1) → Set S),
        Nat.card {s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
            ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
            ⟨F.topThird, F.topThird_mem ε⟩ //
          ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ i, p ∉ E i},
            IsTriangleMultiplicity p s.1.1 0} = 1 ∧
        (∀ i, F.base ∉ E i) ∧
        (∀ g : S → ℤ, (∀ p ∉ F.upperSet hε hε', g p = f₁ p) ∨
            (∀ p ∉ F.upperSet hε hε', g p = f₂ p) →
          (g (F.squeezedTorus ε (1 / 10, 1 / 10)) = k ↔
            ∀ p ∉ F.upperSet hε hε', (∀ i, p ∉ E i) → g p = 0)) ∧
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
    · refine ⟨T₂.K, hone₂, hbT₂, fun g hg => ⟨fun e p hp hpT => ?_, fun e => e _ hs₁ (hsT₂ T₂)⟩,
        ψ₂, f₂, hμ₂, hf₂, fun p q₁ q₂ q₃ => ((hp₂' p (notMem_upperSet_iff.2
          ⟨fun e => (mem_iUnion.1 e).elim q₁, fun e => (mem_iUnion.1 e).elim q₂,
            fun e => (mem_iUnion.1 e).elim q₃⟩)).2.2 _).2 rfl, hb₂,
        by rw [label_eq_of_base_eq_zero hε8 hr hf₂ hb₂, hA₂]⟩
      rcases hg with hg | hg
      · rw [hg _ hs₁, hA₁] at e; exact absurd e one_ne_zero
      · rw [hg p hp]; exact (hp₂' p hp).2.1 hpT
    · refine ⟨T₁.K, hone₁, hbT₁, fun g hg => ⟨fun e p hp hpT => ?_, fun e => ?_⟩,
        ψ₁, f₁, hμ₁, hf₁, fun p q₁ q₂ q₃ => ((hp₁' p (notMem_upperSet_iff.2
          ⟨fun e => (mem_iUnion.1 e).elim q₁, fun e => (mem_iUnion.1 e).elim q₂,
            fun e => (mem_iUnion.1 e).elim q₃⟩)).2.2 _).2 rfl, hb₁,
        by rw [label_eq_of_base_eq_zero hε8 hr hf₁ hb₁, hA₁]⟩
      · rcases hg with hg | hg
        · rw [hg p hp]; exact (hp₁' p hp).2.1 hpT
        · rw [hg _ hs₁, hA₂] at e; exact absurd e zero_ne_one
      · rcases hg with hg | hg
        · rw [hg _ hs₁, hA₁]
        · have := e _ hs₂ (hsT₁ T₁)
          rw [hg _ hs₂, hB₂] at this
          exact absurd this one_ne_zero
  -- the jump across the middle line
  have hθ : ∀ a : Fin 4, a = 1 ∨ a = 3 → ∀ i, F.middleSystem hε hε' (Fin.last t)
      (Circle.exp (middleAngle ε)) ∉ range (F.auxFamilies hε hε' a i) := fun a ha i hi => by
    rw [F.middleSystem_last_middleAngle hε hε'] at hi
    refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {a})
      (mem_bands_of_coord (Or.inl rfl)) (fun b hb => ?_)
      (mem_iUnion₂.2 ⟨a, rfl, mem_iUnion.2 ⟨i, hi⟩⟩)
    rw [mem_singleton_iff.1 hb]
    rcases ha with rfl | rfl <;>
      exact ne_add_intCast_of_mem_Ioo 0
        (by simp [auxAlong, auxAcross, auxOffset]; norm_num)
  have hmid : ∀ {z : SymmetricProductSpace S (t + 1)} {g : S → ℤ} {n : ℤ},
      HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) z g →
      HasJump g (F.middleSystem hε hε' (Fin.last t)) (middleAngle ε) n →
      n = -(F.label ε g).1 := fun {z g n} hg hn => by
    rw [(F.label_fst_snd g).1, neg_sub]
    have hcl : ∀ a, IsClosed (circleSet (F.auxFamilies hε hε' a)) := fun a =>
      isClosed_iUnion_of_finite fun i => (isCompact_range ((hfam' a).continuous i)).isClosed
    exact (F.sub_eq_of_hasJump_middle hε hε' hε2 hr (Plus.constant_of_isTriangleDomain hg)
      (((hcl 1).union (hcl 2)).union (hcl 3))
      (F.union_subset_biUnion hε hε' (a := 1) (b := 2) (c := 3) (by simp) (by simp) (by simp))
      hn).symm
  have hcross : ∀ {i j : Fin 4}, i ≠ j →
      Crosses (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) := fun hij =>
    F.crosses_auxFamilies hε hε2 hr hij
  -- a triangle of the label ends at the top and misses the regions
  have htop : ∀ (z : Gen F.meridianSystem (F.longitudeSystem ε))
      (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L
        ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩ z),
      (∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.auxPoints ε) s.1.1 i • auxSteps t i) = (k, 0) →
      z = ⟨F.topThird, F.topThird_mem ε⟩ ∧
        ∀ p ∈ {p | p ∉ F.upperSet hε hε' ∧ ∀ i, p ∉ E i}, IsTriangleMultiplicity p s.1.1 0 := by
    intro z s hs
    obtain ⟨g, hg, hnn, hmult, hsum⟩ := triangle_domain_and_label Δ hfam s
    have hmult' : HS.IsTriangleMultiplicities F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) s.1.1 g := fun p q₁ q₂ q₃ => (hmult p (notMem_upperSet_iff.2
      ⟨fun e => (mem_iUnion.1 e).elim q₁, fun e => (mem_iUnion.1 e).elim q₂,
        fun e => (mem_iUnion.1 e).elim q₃⟩) _).2 rfl
    obtain ⟨n, hn⟩ := HS.exists_hasJump_second (hfam' 1) (hfam' 2) (hfam' 3) hmult'
      (hθ 1 (Or.inl rfl)) (hθ 3 (Or.inr rfl))
    obtain ⟨n₀, hn₀⟩ := HS.exists_hasJump_second (hfam' 1) (hfam' 2) (hfam' 3) hp₀
      (hθ 1 (Or.inl rfl)) (hθ 3 (Or.inr rfl))
    have hnn₀ : n = n₀ := by
      rw [hmid hg hn, hmid hf₀ hn₀, hlab₀, ← hsum, hs]
    obtain ⟨hg0, hz⟩ := Plus.multiplicity_eq_zero_of_jump (a := F.meridianSystem)
      (b := F.middleSystem hε hε') (c := F.longitudeSystem ε)
      (z₀ := ⟨F.topThird, F.topThird_mem ε⟩) (hfam' 1) (hfam' 2) (hfam' 3)
      (hcross (i := 1) (j := 2) (by decide)) (hcross (i := 2) (j := 3) (by decide))
      (hcross (i := 1) (j := 3) (by decide)) (hcross (i := 2) (j := 1) (by decide))
      (fun i e => h.base_notMem.2.1 (mem_iUnion.2 ⟨i, e⟩))
      (fun i e => h.base_notMem.2.2.1 (mem_iUnion.2 ⟨i, e⟩))
      (fun i e => h.base_notMem.2.2.2 (mem_iUnion.2 ⟨i, e⟩))
      (h.hasMiddleJumps_topFirst hε16 hεr hS hc) hD hD0 hμ₀ hp₀ hb₀ s.1.2 hmult'
      (hnn _ hbase) (hθ 1 (Or.inl rfl)) (hθ 3 (Or.inr rfl)) hn (hnn₀ ▸ hn₀)
    refine ⟨hz, fun p hp => ?_⟩
    subst hz
    have hgk : g (F.squeezedTorus ε (1 / 10, 1 / 10)) = k := by
      have := congrArg Prod.fst (hsum.symm.trans hs)
      rwa [label_eq_of_base_eq_zero hε8 hr hg hg0] at this
    exact (hmult p hp.1 0).2 (((hcorner g (h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂
      hp₁' hp₂' (F.topThird_mem ε) s.1.2 hg hg0 hnn
      fun q hq => (hmult q hq _).2 rfl).2.2.2).1 hgk p hp.1 hp.2).symm)
  -- the only one
  obtain ⟨hsub, ⟨⟨t₀, ht₀⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 hone
  refine ⟨t₀, ht₀ _ ⟨hbase, hbE⟩, fun z s => ⟨fun hs => ?_, fun e => ?_⟩⟩
  · obtain ⟨rfl, hvan⟩ := htop z s hs
    exact congrArg (Sigma.mk _) (congrArg Subtype.val (hsub.elim ⟨s, hvan⟩ ⟨t₀, ht₀⟩))
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    obtain ⟨g, hg, hnn, hmult, hsum⟩ := triangle_domain_and_label Δ hfam s
    have hg0 : g F.base = 0 := ((hmult _ hbase _).1 (ht₀ _ ⟨hbase, hbE⟩)).symm
    rw [hsum, label_eq_of_base_eq_zero hε8 hr hg hg0,
      (hcorner g (h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂'
        (F.topThird_mem ε) s.1.2 hg hg0 hnn fun q hq => (hmult q hq _).2 rfl).2.2.2).2
        fun p hp hpE => ((hmult p hp 0).1 (ht₀ p ⟨hp, hpE⟩)).symm]

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
