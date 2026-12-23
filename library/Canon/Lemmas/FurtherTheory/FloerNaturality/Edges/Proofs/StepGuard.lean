/-
Lemmas only: the guards of an admissible triangle step.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.BlockGuard
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.LoopIndex
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer
import Canon.Lemmas.FloerAnalysis.Naturality.StepPairings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame

/-!
# Guards of triangle steps

Admissibility of a triple with two equivalent families is a guard of the generators of its
structure on both pairs with the third family (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Definition 8.8 and Theorem 9.5).

## Main results

* `FurtherTheory.FloerNaturality.hasBlockGuard_upper`,
  `FurtherTheory.FloerNaturality.hasBlockGuard_lower`: the guards.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory (mem_offCurves_of_notMem)
open FloerTheory.TriangleEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

section Loops

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- Sums of periodic domains of a pair of families are periodic domains of the pair. -/
theorem isPeriodicDomain_of_blockDomains {P : D.Surface → ℤ} (hP : P ∈ blockDomains D {j, l}) :
    IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w) P := by
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨a, ha, b, hb, hab, hP⟩ := hP
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, hP, isPeriodicDomain_swap hP, absurd rfl hab]
  | zero => exact SpinAdmissible.isPeriodicDomain_zero
  | add P P' _ _ h h' => exact SpinAdmissible.isPeriodicDomain_add h h'
  | neg P _ h => exact h.neg

/-- A domain with one jump across each curve of a family that is a constant less a periodic domain
of two other families, one of which bounds it, is constant. -/
theorem eq_of_add_eq_const (hk : D.k = 1) (hij : i ≠ j) (hil : i ≠ l) {g P : D.Surface → ℤ} {c : ℤ}
    (hg : ∀ p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j), ∀ᶠ q in 𝓝 p, g q = g p)
    (hjump : ∀ k, ∃ n, ∀ θ, (∀ m, D.curve i k (Circle.exp θ) ∉ range (D.curve j m)) →
      HasJump g (D.curve i k) θ n)
    (hP : IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w) P)
    (h : ∀ w, (∀ k, w ∉ range (D.curve i k)) → (∀ k, w ∉ range (D.curve j k)) →
      (∀ k, w ∉ range (D.curve l k)) → g w + P w = c) {p q : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j))
    (hq : q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j)) : g p = g q := by
  have : Subsingleton (Fin (D.pair i j hij).k) := by
    show Subsingleton (Fin D.k)
    rw [hk]
    infer_instance
  refine (D.pair i j hij).eq_of_forall_hasJump_zero_lower hg (fun k θ hθ => ?_) hp hq
  obtain ⟨n, hn⟩ := hjump k
  obtain ⟨t, htj, htl⟩ := HS.exists_angle_notMem_two (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
    (D.pair i l hil).crosses k
  have h0 : HasJump (fun w => -P w) (D.curve i k) t 0 := Surgery.hasJump_zero
    ((isClosed_iUnion_of_finite (D.isCurveFamily_curve j).isClosed_range).union
      (isClosed_iUnion_of_finite (D.isCurveFamily_curve l).isClosed_range))
    (fun u hu w hw => by
      rw [compl_eq_univ_sdiff] at hu hw
      exact congrArg Neg.neg (hP.1 u hu w hw))
    fun h => h.elim (fun h => let ⟨m, hm⟩ := mem_iUnion.1 h; htj m hm)
      fun h => let ⟨m, hm⟩ := mem_iUnion.1 h; htl m hm
  have := (hasJump_congr_const (D.isCurveFamily_curve j) (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) (f := g) (m := c) (fun w h₁ h₂ h₃ => by
      have := h w h₂ h₁ h₃
      omega) htj htl h0).unique (hn t htj)
  exact this ▸ hn θ hθ

/-- A loop with a constant domain has twice its value as index. -/
theorem index_eq_of_const (hk : D.k = 1) (m₀ : Fin D.k) (hij : i ≠ j) {x : D.Generator i j}
    {φ : D.DiscClass x x} {μ : ℤ} {g : D.Surface → ℤ}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ)
    (hg : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g)
    (h : ∀ p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j), g p = g (D.w m₀)) :
    μ = 2 * g (D.w m₀) := by
  obtain ⟨φ₀, h₀, hm₀⟩ := exists_trivial_loop (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.pair i j hij).crosses x.2
  obtain ⟨g₀, hg₀⟩ := exists_isDomain φ₀
  have := (D.pair i j hij).isMaslovIndex_eq_add h₀ hμ hg₀ hg (n := g (D.w m₀)) fun q hq => by
    have hq' : (∀ k, q ∉ range (D.curve i k)) ∧ ∀ k, q ∉ range (D.curve j k) := by
      simpa [offCurves, curveUnion] using hq
    rw [h q hq, ← (hg₀ q hq 0).1 (hm₀ q hq'.1 hq'.2), zero_add]
  rw [this]
  show 0 + 2 * g (D.w m₀) * (D.k : ℤ) = _
  rw [hk]
  push_cast
  ring

/-- The domain of a loop has one jump across each curve of both families. -/
theorem exists_jumps_of_loop {x : D.Generator i j} {φ : D.DiscClass x x} {g : D.Surface → ℤ}
    (hg : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g) :
    (∀ k, ∃ n, ∀ θ, (∀ m, D.curve i k (Circle.exp θ) ∉ range (D.curve j m)) →
      HasJump g (D.curve i k) θ n) ∧
    ∀ k, ∃ n, ∀ θ, (∀ m, D.curve j k (Circle.exp θ) ∉ range (D.curve i m)) →
      HasJump g (D.curve j k) θ n := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', h₁, h₂⟩ :=
    exists_boundary_jumps (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) hg
  have key : ∀ {c : Fin D.d → Circle → D.Surface} (_ : IsCurveFamily c) {s t : Fin D.d → ℝ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) =
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) →
      ∀ k, ∃ n : ℤ, ∀ θ, crossCount θ (s k) (t k) = n := fun hc s t h k => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      (congrFun ((isClosedEmbedding_mk_curves hc).injective h.symm) k)
    exact ⟨n, fun θ => by rw [hn, DomainDetermines.crossCount_add_int_mul]⟩
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, hn⟩ := key (D.isCurveFamily_curve i) (hs.trans ht.symm) k
    exact ⟨n, fun θ hθ => hn θ ▸ h₁ k θ hθ⟩
  · obtain ⟨n, hn⟩ := key (D.isCurveFamily_curve j) (hs'.trans ht'.symm) k
    exact ⟨n, fun θ hθ => hn θ ▸ h₂ k θ hθ⟩

/-- **Loops that a pair cancels.**  A loop of a family and one of a pair whose domain is a constant
less a periodic domain of the pair has twice its value at the basepoint as index. -/
theorem index_eq_of_add_eq_const (hk : D.k = 1) (m₀ : Fin D.k) (hij : i ≠ j) (hil : i ≠ l)
    {μ : ℤ} {g P : D.Surface → ℤ} {c : ℤ}
    (hP : IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w) P)
    (h : ∀ w, (∀ k, w ∉ range (D.curve i k)) → (∀ k, w ∉ range (D.curve j k)) →
      (∀ k, w ∉ range (D.curve l k)) → g w + P w = c)
    (hφ : (∃ (x : D.Generator i j) (φ : D.DiscClass x x),
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g) ∨
      ∃ (x : D.Generator j i) (φ : D.DiscClass x x),
        IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve i) φ μ ∧
        IsDomain (range ∘ D.curve j) (range ∘ D.curve i) φ g) : μ = 2 * g (D.w m₀) := by
  have hcomm : offCurves (range ∘ D.curve j) (range ∘ D.curve i) =
      offCurves (range ∘ D.curve i) (range ∘ D.curve j) := congrArg compl (union_comm _ _)
  have hw : D.w m₀ ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) :=
    mem_offCurves_of_notMem (D.w_notMem_circle' m₀ i) (D.w_notMem_circle' m₀ j)
  rcases hφ with ⟨x, φ, hμ, hg⟩ | ⟨x, φ, hμ, hg⟩
  · exact index_eq_of_const hk m₀ hij hμ hg fun p hp => eq_of_add_eq_const hk hij hil
      (fun p hp => hg.eventually_eq (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) hp)
      (exists_jumps_of_loop hg).1 hP h hp hw
  · exact index_eq_of_const hk m₀ hij.symm hμ hg fun p hp => eq_of_add_eq_const hk hij hil
      (fun p hp => hg.eventually_eq (D.isCurveFamily_curve j) (D.isCurveFamily_curve i)
        (hcomm ▸ hp)) (exists_jumps_of_loop hg).2 hP h (hcomm ▸ hp) hw

end Loops

/-- A point off the curves of three families is off their circles. -/
theorem notMem_circles {S : Type*} {d : ℕ} {a b c : Fin d → Circle → S} {w : S}
    (ha : ∀ k, w ∉ range (a k)) (hb : ∀ k, w ∉ range (b k)) (hc : ∀ k, w ∉ range (c k)) :
    w ∉ circleSet a ∪ circleSet b ∪ circleSet c := by
  rintro ((h | h) | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  exacts [ha k hk, hb k hk, hc k hk]

variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The zero domain of a diagram pairs to zero. -/
theorem hasChernPairing_zero (E : AnalyticDiagram X.orientation)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) :
    HasChernPairing X.orientation E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
      (fun i => E.inclusion ∘ E.upper i) (extend E.inclusion (fun _ => 0) 0) s 0 := by
  rw [show extend E.inclusion (fun _ => 0) (0 : X.carrier → ℤ) = fun _ => 0 from
    Function.extend_zero E.inclusion]
  have hD := E.isDiagram.isPointed
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame
    X.orientation
  obtain ⟨θ, hθ⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain
      X.orientation hD (b := ∅)
    SpinAdmissible.isPeriodicDomain_zero
  obtain ⟨k, hk⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_hasChernPairing
    X.orientation he ho
    (continuous_subtype_val.comp θ.continuous) (fun y => Circle.norm_coe _) hθ s
  have := SpinAdmissible.hasChernPairing_unique hD hk (by simpa using hk.neg)
  rwa [show k = 0 by omega] at hk

/-- The domain of a loop at a generator of the structure `s`, reversed and less its value at the
basepoint, and its pairing. -/
theorem hasChernPairing_reversed (E : AnalyticDiagram X.orientation) (hd : 0 < E.genus + 1 - 1)
    {x : E.Generator} (hx : x ∈ E.spinGenerators s)
    {φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 x.1} {μ : ℤ}
    {g : E.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ μ)
    (hg : IsDomain (range ∘ E.lower) (range ∘ E.upper) φ g) :
    IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) {E.basepoint}
        (fun p => -(g p - g E.basepoint)) ∧
      HasChernPairing X.orientation E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
        (fun i => E.inclusion ∘ E.upper i)
        (extend E.inclusion (fun p => -(g p - g E.basepoint)) 0) s (2 * g E.basepoint - μ) := by
  have := SmoothEmbedding.isManifold_real E.Surface
  have hC := E.isDiagram.complexStructure
  let P := AnalyticBridge.pointed E hd
  have hsmooth : ∀ {c : Circle → E.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : E.Surface → E.Surface)) Topology.IsEmbedding.id contMDiff_id
      (fun p => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) hc).1
  obtain ⟨hP, hk⟩ := hasChernPairing_loop E.isDiagram.isPointed X.orientation hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq P.isCurveFamily_lower P.isCurveFamily_upper
    P.crosses (fun i => hsmooth (P.lower_isSmoothEmbedding i))
    (fun i => hsmooth (P.upper_isSmoothEmbedding i)) x.2 hx hμ hg
  refine ⟨hP.neg, ?_⟩
  have h := hk.neg
  rw [neg_sub] at h
  convert h using 1
  have := Function.extend_neg E.inclusion (fun p => g p - g E.basepoint) 0
  rw [neg_zero] at this
  exact this

variable {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath} {hd : 0 < D.genus + 1 - 1}

/-- Points off the three families of triangle data, in any order. -/
theorem notMem_triple_iff (τ : TripleData D) {q : D.Surface} :
    (q ∉ ⋃ a, familySet (triple τ hd).curve a ↔
      q ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet τ.third) ∧
    (q ∉ ⋃ a, familySet (triple τ hd).curve a ↔
      q ∉ circleSet τ.third ∪ circleSet D.lower ∪ circleSet D.upper) := by
  constructor <;>
  · simp [familySet, circleSet, Fin.forall_fin_succ]
    tauto

section Upper

variable (σ : UpperTriangleStep fl s D J D' J') {W : Set D.Surface}
  (hW : D.basepoint ∈ W ∨ (-1 : ℤ) ∈ fl.levels)

include hW

/-- **The guard of a change of the upper circles**, for the generators of the first diagram. -/
theorem hasBlockGuard_upper :
    HasBlockGuard (i := 0) (j := 1) (triple σ.toTripleData hd) {1, 2} W (D.spinGenerators s) := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hC := D.isDiagram.complexStructure
  have hP₂ := isPeriodicDomain_of_blockDomains hP
  have hPz : P D.basepoint = 0 := hP₂.2.1 _ ⟨0, rfl⟩
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).1
  obtain ⟨hP₁, hk₁⟩ := hasChernPairing_reversed D hd hx hμ hg
  have key := eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0)) hP₁
    (hw ▸ hP₂.neg) SpinAdmissible.isPeriodicDomain_zero hk₁ rfl
    (hasChernPairing_zero (upperOutput hd σ) s) (f := fun _ => m) (f₀ := fun p => g p + P p)
    (by simp only [hPz]; ring) (fun w _ => by simp only [hPz]; ring)
    (fun w hw => hle w (hset.2 hw)) (hW.imp_left fun h => (hgW _ h).symm) fun hall => ?_
  · exact fun p hp => (key p (hset.1 hp)).symm
  · have : 2 * m = 2 * g D.basepoint := index_eq_of_add_eq_const
      (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) rfl 0 (by decide) (by decide)
      hP₂ (c := g D.basepoint + P D.basepoint) (fun w h₁ h₂ h₃ => by
        have := hall w (notMem_circles h₁ h₂ h₃)
        omega) (Or.inl ⟨x, φ, hμ, hg⟩)
    omega

/-- **The guard of a change of the upper circles**, for the generators of the second diagram. -/
theorem hasBlockGuard_upperOutput :
    HasBlockGuard (i := 0) (j := 2) (triple σ.toTripleData hd) {1, 2} W
      ((upperOutput hd σ).spinGenerators s) := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hC := D.isDiagram.complexStructure
  have hP₂ := isPeriodicDomain_of_blockDomains hP
  have hPz : P D.basepoint = 0 := hP₂.2.1 _ ⟨0, rfl⟩
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).1
  obtain ⟨hP₃, hk₃⟩ := hasChernPairing_reversed (upperOutput hd σ) hd hx hμ hg
  have key := eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    SpinAdmissible.isPeriodicDomain_zero (hw ▸ hP₂.neg) hP₃
    (hasChernPairing_zero D s) rfl hk₃ (f := fun _ => m) (f₀ := fun p => g p + P p)
    (by simp only [hPz]; ring) (fun w _ => by simp only [hPz]; ring)
    (fun w hw => hle w (hset.2 hw)) (hW.imp_left fun h => (hgW _ h).symm) fun hall => ?_
  · exact fun p hp => (key p (hset.1 hp)).symm
  · have : 2 * m = 2 * g D.basepoint := index_eq_of_add_eq_const
      (D := triple σ.toTripleData hd) (i := 0) (j := 2) (l := 1) rfl 0 (by decide) (by decide)
      (isPeriodicDomain_swap hP₂) (c := g D.basepoint + P D.basepoint) (fun w h₁ h₂ h₃ => by
        have := hall w (notMem_circles h₁ h₃ h₂)
        omega) (Or.inl ⟨x, φ, hμ, hg⟩)
    omega

end Upper

section Lower

variable (σ : LowerTriangleStep fl s D J D' J') {W : Set D.Surface}
  (hW : D.basepoint ∈ W ∨ (-1 : ℤ) ∈ fl.levels)

include hW

/-- **The guard of a change of the lower circles**, for the generators of the first diagram. -/
theorem hasBlockGuard_lower :
    HasBlockGuard (i := 0) (j := 1) (triple σ.toTripleData hd) {2, 0} W (D.spinGenerators s) := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hC := D.isDiagram.complexStructure
  have hP₁ := isPeriodicDomain_of_blockDomains hP
  have hPz : P D.basepoint = 0 := hP₁.2.1 _ ⟨0, rfl⟩
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).2
  obtain ⟨hP₂, hk₂⟩ := hasChernPairing_reversed D hd hx hμ hg
  have key := eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    (hw ▸ hP₁.neg) hP₂ SpinAdmissible.isPeriodicDomain_zero rfl hk₂
    (hasChernPairing_zero (lowerOutput hd σ) s) (f := fun _ => m) (f₀ := fun p => g p + P p)
    (by simp only [hPz]; ring) (fun w _ => by simp only [hPz]; ring)
    (fun w hw => hle w (hset.2 hw)) (hW.imp_left fun h => (hgW _ h).symm) fun hall => ?_
  · exact fun p hp => (key p (hset.1 hp)).symm
  · have : 2 * m = 2 * g D.basepoint := index_eq_of_add_eq_const
      (D := triple σ.toTripleData hd) (i := 1) (j := 0) (l := 2) rfl 0 (by decide) (by decide)
      (isPeriodicDomain_swap hP₁) (c := g D.basepoint + P D.basepoint) (fun w h₁ h₂ h₃ => by
        have := hall w (notMem_circles h₃ h₂ h₁)
        omega) (Or.inr ⟨x, φ, hμ, hg⟩)
    omega

/-- **The guard of a change of the lower circles**, for the generators of the second diagram. -/
theorem hasBlockGuard_lowerOutput :
    HasBlockGuard (i := 2) (j := 1) (triple σ.toTripleData hd) {2, 0} W
      ((lowerOutput hd σ).spinGenerators s) := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hC := D.isDiagram.complexStructure
  have hP₁ := isPeriodicDomain_of_blockDomains hP
  have hPz : P D.basepoint = 0 := hP₁.2.1 _ ⟨0, rfl⟩
  have hw : range (triple σ.toTripleData hd).w = {D.basepoint} := range_const
  have hset := fun {q} => (notMem_triple_iff (hd := hd) σ.toTripleData (q := q)).2
  obtain ⟨hP₃, hk₃⟩ := hasChernPairing_reversed (lowerOutput hd σ) hd hx hμ hg
  have key := eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings (hset.1 ((triple σ.toTripleData hd).w_notMem_familySet 0))
    (hw ▸ hP₁.neg) SpinAdmissible.isPeriodicDomain_zero hP₃ rfl
    (hasChernPairing_zero D s) hk₃ (f := fun _ => m) (f₀ := fun p => g p + P p)
    (by simp only [hPz]; ring) (fun w _ => by simp only [hPz]; ring)
    (fun w hw => hle w (hset.2 hw)) (hW.imp_left fun h => (hgW _ h).symm) fun hall => ?_
  · exact fun p hp => (key p (hset.1 hp)).symm
  · have : 2 * m = 2 * g D.basepoint := index_eq_of_add_eq_const
      (D := triple σ.toTripleData hd) (i := 1) (j := 2) (l := 0) rfl 0 (by decide) (by decide)
      hP₁ (c := g D.basepoint + P D.basepoint) (fun w h₁ h₂ h₃ => by
        have := hall w (notMem_circles h₂ h₃ h₁)
        omega) (Or.inr ⟨x, φ, hμ, hg⟩)
    omega

end Lower

end FurtherTheory.FloerNaturality

end
