/-
Classes of triangles with the same vertices and equal Chern values.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.NegativeDefiniteFilling.BasepointPotential
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Classes of triangles with equal Chern values differ by discs

Two classes of triangles with the same vertices differ by a triply periodic domain, as their
edges differ by whole turns.  When every domain that pairs to zero with a fixed one vanishes at a
second point, classes whose Chern values on the fixed domain agree after splicing discs to common
vertices therefore differ by discs at the two points: a multiple of the surface goes into the
first disc (Ozsváth and Szabó, Section 8.1.5 and Lemma 2.19).

## Main results

* `FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices`: the difference is periodic.
* `FloerTheory.NegativeDefinite.differByDiscs_of_pairing`: classes of equal values differ by discs.
-/

open scoped Manifold Topology Real
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z z' : S}

omit [RiemannSurface S] in
/-- The angles of a point of the torus of a family are unique up to whole turns. -/
theorem exists_turns_of_mk_eq (ha : IsCurveFamily a) {s s' : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) =
      SymmetricProductSpace.mk fun k => a k (Circle.exp (s' k))) (k : Fin d) :
    ∃ m : ℤ, s' k = s k + m * (2 * π) := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  have hk := congrFun hσ k
  have hσk : σ k = k := by
    by_contra hne
    exact Set.disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, hk⟩
  simp only [Function.comp_apply, hσk] at hk
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective k hk)
  exact ⟨m, hm⟩

/-- Two functions with the jumps of edges between the same points differ by a function with one
jump along each circle. -/
theorem exists_hasCircleJump_sub (ha : IsCurveFamily a) {f f' : S → ℤ} {T : Set S}
    (h : HS.HasEdgeJumps f a T x y) (h' : HS.HasEdgeJumps f' a T x y) (m : ℤ) :
    ∃ j : Fin d → ℤ, ∀ k,
      HasCircleJump (fun p => f' p - f p - m) (otherCircles a T k) (a k) (j k) := by
  obtain ⟨s, t, hs, ht, hj⟩ := h
  obtain ⟨s', t', hs', ht', hj'⟩ := h'
  choose ms hms using exists_turns_of_mk_eq ha (hs.trans hs'.symm)
  choose mt hmt using exists_turns_of_mk_eq ha (ht.trans ht'.symm)
  refine ⟨fun k => mt k - ms k, fun k u hu => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hT : a k (Circle.exp θ) ∉ T := fun h => hu (Or.inl h)
  have e : crossCount θ (s' k) (t' k) - crossCount θ (s k) (t k) = mt k - ms k := by
    have h₁ := crossCount_add θ (s k) (t k) (t' k)
    have h₂ := crossCount_add θ (s k) (s' k) (t' k)
    rw [hmt k, DomainDetermines.crossCount_add_int_mul, ← hmt k] at h₁
    rw [hms k, DomainDetermines.crossCount_add_int_mul, ← hms k] at h₂
    linarith
  filter_upwards [hj' k θ hT, hj k θ hT] with r h₁ h₂
  simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h₁ h₂
  omega

variable [Nonempty S]

/-- **Classes of triangles with the same vertices differ by a triply periodic domain.** -/
theorem exists_isTranslatedBy_of_vertices (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (z : S)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ R, IsTriplyPeriodicDomain a b c z R ∧ IsTranslatedBy ψ ψ' R := by
  induction ψ using Quot.ind with
  | mk u =>
  induction ψ' using Quot.ind with
  | mk u' =>
  obtain ⟨f, hf, hfc, h₁, h₂, h₃⟩ := HS.exists_isTriangleDomain ha hb hc u.2
  obtain ⟨f', hf', hfc', h₁', h₂', h₃'⟩ := HS.exists_isTriangleDomain ha hb hc u'.2
  obtain ⟨ja, hja⟩ := exists_hasCircleJump_sub ha h₁ h₁' (f' z - f z)
  obtain ⟨jb, hjb⟩ := exists_hasCircleJump_sub hb h₂ h₂' (f' z - f z)
  obtain ⟨jc, hjc⟩ := exists_hasCircleJump_sub hc h₃ h₃' (f' z - f z)
  have hoff : offTriple a b c = (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    rw [sdiff_sdiff, ← compl_eq_univ_sdiff]; rfl
  refine ⟨fun p => f' p - f p - (f' z - f z), ⟨ja, jb, jc, fun p hp q hq => ?_, sub_self _,
    hja, hjb, hjc⟩, f' z - f z, fun p hp => ⟨f p, ?_⟩⟩
  · simp only [hfc p (hoff ▸ hp) q (hoff ▸ hq), hfc' p (hoff ▸ hp) q (hoff ▸ hq)]
  · simp only [offTriple, circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    have hw : p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c := by
      simp only [circleSet, mem_iUnion, not_exists]
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    refine ⟨(isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      hp.1.1 hp.1.2 hp.2 u.2).2 (hf p hw.1 hw.2.1 hw.2.2), ?_⟩
    rw [show f p + (f' p - f p - (f' z - f z)) + (f' z - f z) = f' p by ring]
    exact (isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      hp.1.1 hp.1.2 hp.2 u'.2).2 (hf' p hw.1 hw.2.1 hw.2.2)

/-- **Classes of equal Chern values differ by discs** at the basepoint and at a point where every
domain of pairing zero with `P` vanishes. -/
theorem differByDiscs_of_pairing [CompactSpace S] [ConnectedSpace S] (hd : 2 ≤ d)
    (hT : IsPointedTriple a b c z) (hz' : z' ∈ offTriple a b c)
    {θ x₀ v₀ : SymmetricProductSpace S d}
    (hQ : HasQuadraticIndex a b c z x θ v) {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P)
    (hzero : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∀ q q', HasIntersectionPairing a b c z P R q → HasIntersectionPairing a b c z R P q' →
        q + q' = 0 → R z' = 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hx₀ : x₀ ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (φ₁ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x₀)
    (φ₂ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
    (φ₃ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v₀ v)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x₀ θ v₀}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v} {l : ℤ}
    (hl₁ : HasTriangleChernPairing z (spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ₀)) φ₃) P l)
    (hl : HasTriangleChernPairing z ψ P l) :
    DifferByDiscs (range ∘ a) (range ∘ b) (range ∘ c) z z' ψ₀ ψ := by
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc : IsCurveFamily c :=
    Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hab : Crosses a b := fun i j s t e h0 =>
    hT.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  simp only [offTriple, circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hz hz'
  set ψ₁ := spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ₀)) φ₃
  obtain ⟨R, hR, k, hk⟩ := exists_isTranslatedBy_of_vertices ha hb hc z ψ₁ ψ
  obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hR
  obtain ⟨q', hq'⟩ := hR.exists_intersectionPairing hP
  have e := hQ.pairing_translate (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT)
    (show IsTranslatedBy ψ₁ ψ R from ⟨k, hk⟩) hR hP hq hq' hl₁ hl
  have hRz' := hzero R hR q q' hq hq' (by linarith)
  obtain ⟨_, _, _, hb₀⟩ := id hR
  obtain ⟨f, hf⟩ := exists_isDomain (a := range ∘ a) (b := range ∘ b) φ₁
  obtain ⟨φ₁', hφ₁'⟩ := exists_isDomain_add_const ha hb hab hd hx hx₀ hf k
  refine ⟨φ₁', φ₂, φ₃, fun p hp n₀ n₁ n₂ n₃ h₀ h₁ h₂ h₃ => ?_⟩
  have hp' : ((∀ i, p ∉ (range ∘ a) i) ∧ ∀ i, p ∉ (range ∘ b) i) ∧ ∀ i, p ∉ (range ∘ c) i := by
    rcases hp with rfl | rfl
    exacts [hz, hz']
  have hRp : R p = 0 := by
    rcases hp with rfl | rfl
    exacts [hb₀.2.1, hRz']
  have hpab : p ∈ offCurves (range ∘ a) (range ∘ b) := by
    simpa [offCurves, curveUnion] using hp'.1
  have hpoff : p ∈ offTriple a b c := by
    simpa [offTriple, circleSet] using hp'
  obtain rfl : n₁ = f p + k := ((hφ₁' p hpab _).1 h₁)
  obtain ⟨n, hn, hn'⟩ := hk p hpoff
  have hspl := isTriangleMultiplicity_spliceThird (φ := φ₃) hp'.1.1 hp'.1.2 hp'.2
    (isTriangleMultiplicity_spliceFirst hp'.1.1 hp'.1.2 hp'.2 ((hf p hpab _).2 rfl)
      (isTriangleMultiplicity_spliceSecond hp'.1.1 hp'.1.2 hp'.2 h₂ h₀)) h₃
  obtain rfl := (existsUnique_isTriangleMultiplicity hp'.1.1 hp'.1.2 hp'.2 ψ₁).unique hn hspl
  rw [hRp] at hn'
  convert hn' using 1
  ring

end FloerTheory.NegativeDefinite

end
