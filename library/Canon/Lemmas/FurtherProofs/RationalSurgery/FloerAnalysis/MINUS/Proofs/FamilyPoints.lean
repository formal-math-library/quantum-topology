/-
The points of index zero of a generic family that joins two regular paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Continuation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DomainCompactness

/-!
# The points of index zero of a generic family

Let a family of paths of the data join two regular paths of a diagram with one basepoint, and let
its non-constant solutions be regular.  Neither admissibility nor gradings are asked.  The
solutions of index zero are points over the classes, non-negative off the circles and finitely
many of each exponent at the marked points; the broken pairs over a class of index one bound a
compact one-manifold, and the only point of exponent zero from a generator to itself is the
constant.

## Main definitions

* `FloerAnalysis.Degeneration.familyPoints K`: the solutions over the classes.

## Main results

* `FloerAnalysis.Degeneration.finite_familyPoints`: finitely many of each exponent.
* `FloerAnalysis.Degeneration.exists_isEndSystem_familyPoints`: one end for each broken pair.
* `FloerAnalysis.Degeneration.natCard_familyEnds_eq_zero`: the broken pairs are even.
* `FloerAnalysis.Degeneration.natCard_familyPoints_zero`: the constant.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration

open _root_.FloerAnalysis _root_.FloerAnalysis.Degeneration
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Continuation (IsPathJoining discs IsRegularMember)

variable {D : PointedDiagram}

/-- The solutions of a family over the classes between two generators. -/
@[reducible] def familyPoints
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (a b : Gen D.lower D.upper) (φ : Degeneration.Cls D.lower D.upper a b) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1 φ

variable (hk : D.k = 1) (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (a b : D.Generator) (φ : Degeneration.Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)
  {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)

include hK in
omit [Fact (1 ≤ p)] in
/-- Solutions are non-negative at the points off the circles. -/
theorem nonneg_familyPoints {a b : Gen D.lower D.upper} {φ : Degeneration.Cls D.lower D.upper a b}
    (hne : (familyPoints K a b φ).Nonempty) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n) : 0 ≤ n := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A hK hu
  exact (hf _ hq n).1 hn ▸ hf0 _ hq

include hp hp' hjoin hK hreg in
/-- Solutions have non-negative index. -/
theorem index_nonneg_of_familyPoints (a b : D.Generator) (φ : Degeneration.Cls D.lower D.upper a
    b) :
    ∀ v ∈ familyPoints K a b φ,
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 0 ≤ μ :=
  fun _ hv _ hμ => MinusContinuation.zero_le_index_of_members (A := A)
    hp hp' hjoin hK hreg hv hμ

include hk hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw in
/-- **Finitely many points of each exponent.** -/
theorem finite_familyPoints (a b : Gen D.lower D.upper) (k : Fin l →₀ ℕ) :
    Finite {t : Point (familyPoints K) a b // exponent D.lower D.upper w t.1.1 = k} :=
  Continuation.finite_points_of_exponent A hk (A.one_le_index_of_isMinusRegular hp hp' hJ₀ hr₀)
    (A.one_le_index_of_isMinusRegular hp hp' hJ₁ hr₁)
    (index_nonneg_of_familyPoints A hp hp' hjoin hK hreg) hjoin hK hw a b
    (fun _ hχ => MinusContinuation.exists_chart_of_members
      (A := A) hp hp' hjoin hK hreg (n := 0) hχ) k

include hk hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg in
/-- **The half lines over a class of index one.**  The solutions of the class form a one-manifold
with one end for each broken pair, and far out the half line of a pair is spliced from the
solution and a representative of the disc at growing necks. -/
theorem exists_isEndSystem_familyPoints {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (a v : Gen D.lower D.upper) (χ : Degeneration.Cls D.lower D.upper a v)
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    (∀ u : familyPoints K a v χ,
      ∃ Φ : OpenPartialHomeomorph (familyPoints K a v χ) ℝ, u ∈ Φ.source) ∧
    ∃ l : ({t : Σ y, Disc D.lower D.upper J₀ a y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ⊕
      {t : Σ y, Point (familyPoints K) a y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ}) → ℝ → familyPoints K a v χ,
      Finite ({t : Σ y, Disc D.lower D.upper J₀ a y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ⊕
        {t : Σ y, Point (familyPoints K) a y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ}) ∧ GLUB.IsEndSystem l ∧
      (∀ t, ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) a.1 t.1.1.1 t.1.2.1.1.1,
        t.1.2.1.2.1 = {w | IsTranslate r w} ∧ ∃ T₀ : ℝ, ∀ ε > 0, ∀ᶠ s in atTop,
          GLUB.IsSplicedAt (GLUB.stripCurve e r) (GLUB.stripCurve e t.1.2.2.2.1) ε (-(T₀ + s)) 0
            (GLUB.stripCurve e (l (Sum.inl t) s).1)) ∧
      ∀ t, ∃ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) t.1.1.1 v.1 t.1.2.2.1.1,
        t.1.2.2.2.1 = {w | IsTranslate r w} ∧ ∃ T₀ : ℝ, ∀ ε > 0, ∀ᶠ s in atTop,
          GLUB.IsSplicedAt (GLUB.stripCurve e t.1.2.1.2.1) (GLUB.stripCurve e r) ε 0 (T₀ + s)
            (GLUB.stripCurve e (l (Sum.inr t) s).1) := by
  classical
  have := D.finite_generator
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have h₀ := A.one_le_index_of_isMinusRegular hp hp' hJ₀ hr₀
  have h₁ := A.one_le_index_of_isMinusRegular hp hp' hJ₁ hr₁
  have hK₀ := index_nonneg_of_familyPoints A hp hp' hjoin hK hreg
  have hS₀ := A.squareInputs hp hp' hJ₀ hr₀ hk hw
  have hS₁ := A.squareInputs hp hp' hJ₁ hr₁ hk hw
  have hoff := hS₀.off
  have hindex := A.hasDiscIndex hp hp'
  let M := familyPoints K
  have hfin := finite_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw
  have hpos : ∀ a b (φ : Degeneration.Cls D.lower D.upper a b), (M a b φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n :=
    fun a b φ hne i n hn => nonneg_familyPoints A hK hne (hoff i) hn
  set k := exponent D.lower D.upper w χ
  have hline : ∀ u : M a v χ, ∃ Φ : OpenPartialHomeomorph (M a v χ) ℝ, u ∈ Φ.source := fun u => by
    obtain ⟨Φ, hΦ⟩ := MinusContinuation.exists_chart_of_members (A := A) hp hp' hjoin
      hK hreg (n := 1) hχ u
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique
      (Fin 1) ℝ ℝ)).toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩
  have hfin₀ : Finite (Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
        True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
      (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        Degeneration.Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1) := by
    have := fun y k => hS₀.finite a y k
    have := fun y k => hfin y v k
    refine Finite.of_injective (β := Σ y : D.Generator,
      Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
        {t : Disc D.lower D.upper J₀ a y // exponent D.lower D.upper w t.1.1 = q.1.1} ×
          {t : Point M y v // exponent D.lower D.upper w t.1.1 = q.1.2})
      (fun t => ⟨t.1, ⟨(exponent D.lower D.upper w t.2.1.1,
          exponent D.lower D.upper w t.2.2.1.1), Finset.HasAntidiagonal.mem_antidiagonal.2
          ((exponent_juxtapose hoff (hS₀.nonneg a t.1 t.2.1.1 ⟨_, t.2.2.2.1.2⟩)
            (hpos t.1 v t.2.2.1.1 ⟨_, t.2.2.2.2.2⟩)).symm.trans
              (congrArg (exponent D.lower D.upper w) t.2.2.1.2.2))⟩,
        ⟨⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩, rfl⟩,
        ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩, rfl⟩⟩) ?_
    rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂⟩, O, q⟩ ⟨y', ⟨φ', h₁'⟩, ⟨ψ', h₂'⟩, O', q'⟩ h
    have h' := congrArg (fun s => (⟨s.1, s.2.2.1.1, s.2.2.2.1⟩ :
      Σ y : D.Generator, Disc D.lower D.upper J₀ a y × Point M y v)) h
    dsimp only at h'
    clear h
    cases h'
    rfl
  have hfin₁ : Finite (Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
        True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
      (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        M a y φ.1 × Degeneration.Orbits D.lower D.upper J₁ ψ.1) := by
    have := fun y k => hfin a y k
    have := fun y k => hS₁.finite y v k
    refine Finite.of_injective (β := Σ y : D.Generator,
      Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
        {t : Point M a y // exponent D.lower D.upper w t.1.1 = q.1.1} ×
          {t : Disc D.lower D.upper J₁ y v // exponent D.lower D.upper w t.1.1 = q.1.2})
      (fun t => ⟨t.1, ⟨(exponent D.lower D.upper w t.2.1.1,
          exponent D.lower D.upper w t.2.2.1.1), Finset.HasAntidiagonal.mem_antidiagonal.2
          ((exponent_juxtapose hoff (hpos a t.1 t.2.1.1 ⟨_, t.2.2.2.1.2⟩)
            (hS₁.nonneg t.1 v t.2.2.1.1 ⟨_, t.2.2.2.2.2⟩)).symm.trans
              (congrArg (exponent D.lower D.upper w) t.2.2.1.2.2))⟩,
        ⟨⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩, rfl⟩,
        ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩, rfl⟩⟩) ?_
    rintro ⟨y, ⟨φ, h₁⟩, ⟨ψ, h₂⟩, q, O⟩ ⟨y', ⟨φ', h₁'⟩, ⟨ψ', h₂'⟩, q', O'⟩ h
    have h' := congrArg (fun s => (⟨s.1, s.2.2.1.1, s.2.2.2.1⟩ :
      Σ y : D.Generator, Point M a y × Disc D.lower D.upper J₁ y v)) h
    dsimp only at h'
    clear h
    cases h'
    rfl
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ (a b : D.Generator) (φ : Degeneration.Cls D.lower D.upper a b),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          a.1 b.1 φ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ) →
      ∀ (q q' : SymmetricProductSpace D.Surface D.d)
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q q'), True →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          q q' ψ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ q q' ψ _ u hu hn => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact hJ ⟨q, hq⟩ ⟨q', hq'⟩ ψ u hu hn
  -- representatives of the orbits and the centres of the glued solutions
  choose r₀ hr₀' hO₀ using fun i : (Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a
      y //
        True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
      (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        Degeneration.Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1) => i.2.2.2.1.2
  choose r₁ hr₁' hO₁ using fun i : (Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a
      y //
        True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
      (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
        (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        M a y φ.1 × Degeneration.Orbits D.lower D.upper J₁ ψ.1) => i.2.2.2.2.2
  have hglue₀ := fun (y : D.Generator) (φ : Degeneration.Cls D.lower D.upper a y) (ψ :
      Degeneration.Cls D.lower D.upper y v)
      (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0) (hj : juxtapose φ ψ = χ) r
      (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 y.1 φ) q (hq : q ∈ M y v ψ) =>
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩)).1 hr
    have hs := TR.hasSmoothDiscs A a y ⟨J₀, hJ₀⟩ r hd.1
    Continuation.exists_gluing_disc_member hjoin hK hp hp' hindex Tg.isClosedEmbedding.isEmbedding
      hφ hj hr hs.1 hs.2 (A.isRegularDisc_of_isMinusRegular hJ₀ hr₀ hd.1
        (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2
          hφ one_ne_zero hd.1.1 hd.2))
      hq (MinusContinuation.isRegularMember_of_mem (A := A) hp hp' hjoin hK hreg hq) hψ
  have hglue₁ := fun (y : D.Generator) (φ : Degeneration.Cls D.lower D.upper a y) (ψ :
      Degeneration.Cls D.lower D.upper y v)
      (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) (hj : juxtapose φ ψ = χ) q
      (hq : q ∈ M a y φ) r (hr : r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ) =>
    have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₁, hJ₁⟩)).1 hr
    have hs := TR.hasSmoothDiscs A y v ⟨J₁, hJ₁⟩ r hd.1
    Continuation.exists_gluing_member_disc hjoin hK hp hp' hindex Tg.isClosedEmbedding.isEmbedding
      hψ hj hq (MinusContinuation.isRegularMember_of_mem (A := A) hp hp' hjoin hK hreg hq)
      hφ hr hs.1 hs.2 (A.isRegularDisc_of_isMinusRegular hJ₁ hr₁ hd.1
        (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses y.2
          hψ one_ne_zero hd.1.1 hd.2))
  choose Φ₀ hΦ₀c hΦ₀ hex₀ hu₀ using fun i => hglue₀ i.1 i.2.1.1 i.2.2.1.1 i.2.1.2.2
    i.2.2.1.2.1.2 i.2.2.1.2.2 (r₀ i) (hr₀' i) i.2.2.2.2.1 i.2.2.2.2.2
  choose Φ₁ hΦ₁c hΦ₁ hex₁ hu₁ using fun i => hglue₁ i.1 i.2.1.1 i.2.2.1.1 i.2.1.2.2
    i.2.2.1.2.1.2 i.2.2.1.2.2 i.2.2.2.1.1 i.2.2.2.1.2 (r₁ i) (hr₁' i)
  obtain ⟨l, T₀, hl, hl₀, hl₁⟩ := Continuation.exists_isEndSystem_of_class
    (Q := fun _ _ _ => True) (fun _ _ _ _ => trivial) (hge h₀) (hge h₁)
    (fun q q' ψ _ u hu => by
      obtain ⟨hq, hq'⟩ := ends_mem_tori hu.2.choose
      exact hK₀ ⟨q, hq⟩ ⟨q', hq'⟩ ψ u hu)
    Tg.isClosedEmbedding.isEmbedding χ ⟨trivial, hχ⟩ hline hfin₀ hfin₁
    (fun u => by
      obtain ⟨B, C, hB, hC⟩ := Continuation.exists_isBoundedSolution_of_domain A hk h₀ h₁ hK₀
        hjoin hK Tg (φ := fun _ : ℕ => χ) 0 (fun _ _ _ _ => Iff.rfl)
        (fun _ => ⟨1, le_rfl, hχ⟩) fun n => (u n).2
      obtain ⟨σ, m, i, q, v', ψ, c, hσ, hq0, hql, hci, hvi, hlo, hhi, hlim, -⟩ :=
        Continuation.exists_subseq_chain_of_bounded A hjoin hK Tg hB (φ := fun _ => χ)
          (fun n => (u n).2) hC
      exact ⟨σ, hσ, m + 1, fun j => (q j).1, v', c, i, fun j => (q j).2,
        congrArg Subtype.val hq0, congrArg Subtype.val hql, hci,
        fun j hj => ⟨⟨_, (hlo j hj).1⟩, (hlo j hj).2⟩, ⟨_, hvi⟩,
        fun j hj => ⟨⟨_, (hhi j hj).1⟩, (hhi j hj).2⟩, hlim⟩)
    hr₀' hO₀ hr₁' hO₁ hΦ₀c hΦ₀ hex₀ hu₀ hΦ₁c hΦ₁ hex₁ hu₁
  let E₀ : {t : Σ y, Disc D.lower D.upper J₀ a y × Point (familyPoints K) y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃ _ :=
    { toFun := fun t => (⟨t.1.1, ⟨t.1.2.1.1.1, trivial, t.1.2.1.1.2⟩,
        ⟨t.1.2.2.1.1, ⟨trivial, t.1.2.2.1.2⟩, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩ :
          Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
            True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
          (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 0) ∧ juxtapose φ.1 ψ = χ}),
            Degeneration.Orbits D.lower D.upper J₀ φ.1 × M y v ψ.1)
      invFun := fun i => ⟨⟨i.1, ⟨⟨i.2.1.1, i.2.1.2.2⟩, i.2.2.2.1⟩,
        ⟨⟨i.2.2.1.1, i.2.2.1.2.1.2⟩, i.2.2.2.2⟩⟩, i.2.2.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E₁ : {t : Σ y, Point (familyPoints K) a y × Disc D.lower D.upper J₁ y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃ _ :=
    { toFun := fun t => (⟨t.1.1, ⟨t.1.2.1.1.1, trivial, t.1.2.1.1.2⟩,
        ⟨t.1.2.2.1.1, ⟨trivial, t.1.2.2.1.2⟩, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩ :
          Σ (y : D.Generator) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
            True ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
          (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // (True ∧ IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 1) ∧ juxtapose φ.1 ψ = χ}),
            M a y φ.1 × Degeneration.Orbits D.lower D.upper J₁ ψ.1)
      invFun := fun i => ⟨⟨i.1, ⟨⟨i.2.1.1, i.2.1.2.2⟩, i.2.2.2.1⟩,
        ⟨⟨i.2.2.1.1, i.2.2.1.2.1.2⟩, i.2.2.2.2⟩⟩, i.2.2.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨hline, fun i => l (Equiv.sumCongr E₀ E₁ i),
    Finite.of_equiv _ (Equiv.sumCongr E₀ E₁).symm, hl.comp_equiv _,
    fun t => ⟨r₀ (E₀ t), hr₀' (E₀ t), hO₀ (E₀ t), T₀,
      fun ε hε => (hl₀ (E₀ t) ε hε).mono fun _ h => h.1⟩,
    fun t => ⟨r₁ (E₁ t), hr₁' (E₁ t), hO₁ (E₁ t), T₀,
      fun ε hε => (hl₁ (E₁ t) ε hε).mono fun _ h => h.1⟩⟩

include hk hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg in
/-- **The broken pairs over a class of index one are even in number.** -/
theorem natCard_familyEnds_eq_zero (a v : Gen D.lower D.upper) (χ : Degeneration.Cls D.lower D.upper
    a v)
    (hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1) :
    (Nat.card ((Σ (y : Gen D.lower D.upper) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1})
        (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 0 ∧
          juxtapose φ.1 ψ = χ}), ↥(Degeneration.Orbits D.lower D.upper J₀ φ.1) ×
            ↥(familyPoints K y v ψ.1)) ⊕
      (Σ (y : Gen D.lower D.upper) (φ : {φ : Degeneration.Cls D.lower D.upper a y //
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0})
        (ψ : {ψ : Degeneration.Cls D.lower D.upper y v // IsMaslovIndex (range ∘ D.lower)
            (range ∘ D.upper) ψ 1 ∧
          juxtapose φ.1 ψ = χ}), ↥(familyPoints K a y φ.1) × ↥(Degeneration.Orbits D.lower
            D.upper J₁ ψ.1))) :
      ZMod 2) = 0 := by
  classical
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  obtain ⟨hline, l, hfin, hl, -⟩ := exists_isEndSystem_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁
    hjoin hK hreg Tg a v χ hχ
  have := secondCountableTopology_symmetricProduct D
  obtain ⟨_, _, _, _, _, -, ⟨φ⟩⟩ := hl.exists_chartedSpace hline
  refine (OneManifold.natCast_card_eq_zero_of_boundary_equiv
    (φ.trans (Equiv.sumCongr ?_ ?_))).2
  · exact
      { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩,
          t.1.2.1.2, t.1.2.2.2⟩
        invFun := fun i => ⟨⟨i.1, ⟨i.2.1, i.2.2.2.1⟩, ⟨i.2.2.1.1, i.2.2.1.2.1⟩, i.2.2.2.2⟩,
          i.2.2.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩,
          t.1.2.1.2, t.1.2.2.2⟩
        invFun := fun i => ⟨⟨i.1, ⟨i.2.1, i.2.2.2.1⟩, ⟨i.2.2.1.1, i.2.2.1.2.1⟩, i.2.2.2.2⟩,
          i.2.2.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

include hk hp hp' hJ₀ hr₀ hjoin hK hw in
/-- **The constant is the only point of exponent zero** from a generator to itself. -/
theorem natCard_familyPoints_zero (x : Gen D.lower D.upper) :
    Nat.card {t : Point (familyPoints K) x x // exponent D.lower D.upper w t.1.1 = 0} = 1 := by
  have hoff := (A.squareInputs hp hp' hJ₀ hr₀ hk hw).off
  let M := familyPoints K
  have hpos : ∀ a b (φ : Degeneration.Cls D.lower D.upper a b), (M a b φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n :=
    fun a b φ hne i n hn => nonneg_familyPoints A hK hne (hoff i) hn
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ContinuousMap.const _ x.1
  have hc : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  set ι : Degeneration.Cls D.lower D.upper x x := Quot.mk _ ⟨c, hc⟩
  have hι : (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) = ι :=
    (Equiv.symm_apply_eq _).2 rfl
  have hι0 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ι 0 :=
    hι ▸ MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
  have hιm : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q ι 0 := fun q hq =>
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
      (notMem_of_mem_offCurves hq).1 x.2 rfl
  have hιe : exponent D.lower D.upper w ι = 0 := Finsupp.ext fun i => by
    rw [exponent_apply hoff (hιm _ (hoff i))]
    rfl
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = x.1 := fun z hz => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
  have hcmem : c ∈ M x x ι := by
    refine ⟨hjoin.isAlmostComplexFamily, hc, rfl, contMDiffOn_const.congr hev, fun z hz => ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero (K (stripTime z) (stripCoordinate z) (diskExtension c z))).symm
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨⟨ι, hι0⟩, c, hcmem⟩, hιe⟩, ?_⟩
  rintro ⟨⟨⟨φ, hφ⟩, u, hu⟩, he⟩
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain A hK hu
  have hzero : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 := fun q hq =>
    ((hf q hq 0).1 ((A.multiplicity_congr_of_exponent hw (hpos x x φ ⟨u, hu⟩)
      (hpos x x ι ⟨c, hcmem⟩) (he.trans hιe.symm) q hq 0).2 (hιm q hq))).symm
  have hreg' := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A hjoin hK hu
  obtain rfl : u = c := ContinuousMap.ext (eq_const_of_continuation A.toNearlySymmetricData G
    (J := fun s t => K t s) hK
    (fun s t => congrFun (hjoin.apply_clamp le_rfl zero_le_one t).symm s) hu
    (EN.energy_ball_ne_top hreg'.1 hreg'.2) hf hzero).1
  obtain ⟨-, _, hφ', -⟩ := id hu
  obtain rfl : φ = ι := hφ'.symm
  rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Degeneration
