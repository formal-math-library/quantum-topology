/-
Good paths of one valid diagram joined by a family with regular solutions.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberGlue
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Compactness
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Continuation.Relative
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# Continuation between two good paths

On an admissible diagram with a grading, such as a valid doubly pointed one, let a family of paths
of the data, all whose non-constant solutions are regular, join two paths with finitely many discs
of index one whose non-constant discs of index at most one are regular, such as good paths.
Constant solutions are regular too, so no solution has negative index, those of index one have
charts on the line and those of index zero are isolated; with compactness they are finitely many
and give chains, and gluing gives the rest. So the family is a regular joining family, and the two
minus complexes are equivalent up to shifts when their squares vanish.

## Main definitions

* `FloerAnalysis.MinusContinuation.HasRegularLowDiscs`: what is needed of the paths at the ends.

## Main results

* `FloerAnalysis.MinusContinuation.isRegularJoining_of_members`: the regular joining family.
* `FloerAnalysis.MinusContinuation.hasRegularLowDiscs_of_isMinusRegular`: good paths qualify.
* `FloerAnalysis.MinusContinuation.areRelativelyEquivalent_of_members`: the equivalence.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The one basepoint carries the whole sum in the change of a relative grading. -/
theorem DoublyPointed.IsRelativeGrading.maslovDifference_eq {P : DoublyPointed}
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin 1 → ℚ} (hM : P.IsRelativeGrading M L)
    (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin P.D.k → ℤ) (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (hn : ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w i) φ (nw i)) :
    M x - M y = maslovDifference μ nw := by
  have : Subsingleton (Fin P.D.k) := by
    rw [P.k_eq_one]
    infer_instance
  have h := hM.1 x y φ μ (fun _ => nw P.m) hμ fun _ => hn P.m
  simp only [maslovDifference, Fintype.sum_subsingleton _ (0 : Fin 1)] at h
  rw [maslovDifference, Fintype.sum_subsingleton _ P.m, h]

namespace MinusContinuation

open _root_.FloerAnalysis.MinusContinuation
open FloerAnalysis.Continuation (IsPathJoining discs IsRegularMember)
open FloerAnalysis.TR (lowerTorus upperTorus)

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → DiagramPath D} {J₀ J₁ : DiagramPath D}

/-- What the continuation uses of a path at its end: finitely many discs of index one, and every
non-constant disc of index at most one regular. -/
structure HasRegularLowDiscs (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : DiagramPath D) :
    Prop where
  /-- The discs of index one are finitely many. -/
  finite : ∀ x y : D.Generator, Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1)
  /-- The non-constant discs of index at most one are regular. -/
  regular : ∀ (x y : D.Generator) (φ : DiagramClass x y) (μ : ℤ), DiagramIndex φ μ → μ ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
      TR.IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 y.1 u

/-- Such a path has no non-constant disc of index less than one. -/
theorem HasRegularLowDiscs.one_le_index {J : DiagramPath D} (hr : HasRegularLowDiscs p J)
    (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJ : A.IsPath J) {x y : D.Generator} {φ : DiagramClass x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hn : ∃ c c', u c ≠ u c') {μ : ℤ} (hμ : DiagramIndex φ μ) : 1 ≤ μ := by
  by_contra hlt
  have h := (TR.regular_moduli hp hp' (A.hasDiscIndex hp hp') (TR.hasSmoothDiscs A x y)
    (J := ⟨J, hJ⟩) (fun v hv => hr.regular x y φ μ hμ (by omega) v hv.1 hv.2) hμ).1 (by omega)
  exact eq_empty_iff_forall_notMem.1 h u ⟨hu, hn⟩

/-- The line as the Euclidean space of dimension one. -/
private def lineEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Every solution of a family regular at its non-constant solutions is regular. -/
theorem isRegularMember_of_mem (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ 1)
    (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : D.Generator) (φ : DiagramClass x y), ∀ u ∈ Members K x y φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {x y : D.Generator} {φ : DiagramClass x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ Members K x y φ) :
    IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u :=
  Continuation.isRegularMember_of_nonconstant (Continuation.isRegularMember_const
      A.toNearlySymmetricData hp hp' h hK x)
    hu (hreg x y φ u hu)

/-- The solutions of a class of index `n` have charts in dimension `n`. -/
theorem exists_chart_of_members (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ 1)
    (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : D.Generator) (φ : DiagramClass x y), ∀ u ∈ Members K x y φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {x y : D.Generator} {φ : DiagramClass x y} {n : ℕ} (hn : DiagramIndex φ n)
    (u : Members K x y φ) :
    ∃ e : OpenPartialHomeomorph (Members K x y φ) (EuclideanSpace ℝ (Fin n)), u ∈ e.source :=
  Continuation.exists_chart_of_isRegularMember h hK hp hp' u
    (isRegularMember_of_mem hp hp' h hK hreg u.2) fun _ _ _ _ _ _ hc _ hξ hs =>
      (Continuation.finrank_ker_of_surjective h hK hp hp' u.2 hc hξ hs hn).imp_right
        Nat.cast_inj.1

/-- No solution of a family with regular solutions has negative index. -/
theorem zero_le_index_of_members (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ 1)
    (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : D.Generator) (φ : DiagramClass x y), ∀ u ∈ Members K x y φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {x y : D.Generator} {φ : DiagramClass x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ Members K x y φ) {μ : ℤ} (hμ : DiagramIndex φ μ) : 0 ≤ μ := by
  have hr := isRegularMember_of_mem hp hp' h hK hreg hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hr
  have hs := Continuation.surjective_fderiv_equation_of_isRegularMember h hK hp hp' hu hr hc hξ
  exact (Continuation.finrank_ker_of_surjective h hK hp hp' hu hc hξ hs hμ).2 ▸
    Int.natCast_nonneg _

/-- **The regular joining family.**  A family regular at its non-constant solutions that joins two
paths with finitely many discs of index one, all regular up to that index, on an admissible
diagram with a grading is a regular joining family. -/
theorem isRegularJoining_of_members (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hr₀ : HasRegularLowDiscs p J₀) (hr₁ : HasRegularLowDiscs p J₁)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator) (φ : DiagramClass x y) (μ : ℤ) (nw : Fin D.k → ℤ),
      DiagramIndex φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : D.Generator) (φ : DiagramClass x y), ∀ u ∈ Members K x y φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper))
      (torus (range ∘ D.lower)) e) :
    IsRegularJoining A K J₀ J₁ e := by
  have hindex := A.hasDiscIndex hp hp'
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-1) le_rfl ▸ hK (-1)
  have hJ₁ : A.IsPath J₁ := h.eq_top 1 le_rfl ▸ hK 1
  have hge : ∀ {J : DiagramPath D}, A.IsPath J → HasRegularLowDiscs p J →
      ∀ (x y : D.Generator) (φ : DiagramClass x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') → ∀ μ, DiagramIndex φ μ → 1 ≤ μ :=
    fun hJ hr x y φ u hu hn μ hμ => hr.one_le_index hp hp' hJ hu hn hμ
  have hgeK : ∀ (x y : D.Generator) (φ : DiagramClass x y), ∀ u ∈ Members K x y φ,
      ∀ μ, DiagramIndex φ μ → 0 ≤ μ :=
    fun x y φ u hu μ hμ => zero_le_index_of_members hp hp' h hK hreg hu hμ
  exact
    { joins := h
      isPath := hK
      finite_bot := hr₀.finite
      finite_top := hr₁.finite
      index_bot := hge hJ₀ hr₀
      index_top := hge hJ₁ hr₁
      index_mem := hgeK
      finite_mem := fun x y => Continuation.finite_points_of_index_zero A hM (hge hJ₀ hr₀)
        (hge hJ₁ hr₁) hgeK hadm h hK x y fun χ hχ =>
          exists_chart_of_members hp hp' h hK hreg (n := 0) hχ
      line := fun x v χ hχ u => by
        obtain ⟨Φ, hΦ⟩ := exists_chart_of_members hp hp' h hK hreg (n := 1) hχ u
        exact ⟨Φ.trans lineEquiv.toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩
      chain := fun x v χ hχ u => by
        obtain ⟨σ, m, k, p, w, ψ, c, hσ, hp0, hpl, hck, hwk, hlo, hhi, hlim, -⟩ :=
          Continuation.exists_subseq_chain_of_index A hM (hge hJ₀ hr₀) (hge hJ₁ hr₁) hgeK
            hadm h hK Tg (φ := fun _ => χ) (fun _ => ⟨1, le_rfl, hχ⟩) (fun n => (u n).2)
        exact ⟨σ, hσ, m + 1, fun i => (p i).1, w, c, k, fun i => (p i).2,
          congrArg Subtype.val hp0, congrArg Subtype.val hpl, hck,
          fun i hi => ⟨⟨_, (hlo i hi).1⟩, (hlo i hi).2⟩, ⟨_, hwk⟩,
          fun i hi => ⟨⟨_, (hhi i hi).1⟩, (hhi i hi).2⟩, hlim⟩
      glue_bot := fun x y v χ φ ψ hφ hψ hj r hr q hq => by
        obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩).1 hr
        obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ r hd
        exact Continuation.exists_gluing_disc_member h hK hp hp' hindex
          Tg.isClosedEmbedding.isEmbedding hφ hj hr hsm hends
          (hr₀.regular x y φ 1 hφ le_rfl r hr (GLUA.exists_ne_of_isMaslovIndex
            D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 hφ one_ne_zero hd.1 hc))
          hq (isRegularMember_of_mem hp hp' h hK hreg hq) hψ
      glue_top := fun x y v χ φ ψ hφ hψ hj q hq r hr => by
        obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₁, hJ₁⟩).1 hr
        obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A y v ⟨J₁, hJ₁⟩ r hd
        exact Continuation.exists_gluing_member_disc h hK hp hp' hindex
          Tg.isClosedEmbedding.isEmbedding hψ hj hq (isRegularMember_of_mem hp hp' h hK hreg hq)
          hφ hr hsm hends
          (hr₁.regular y v ψ 1 hψ le_rfl r hr (GLUA.exists_ne_of_isMaslovIndex
            D.isCurveFamily_lower D.isCurveFamily_upper D.crosses y.2 hψ one_ne_zero hd.1
            hc)) }

section DoublyPointed

variable {P : DoublyPointed} {A : AnalyticData P.D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ → P.Path}
  {J₀ J₁ : P.Path}

/-- Good paths of a valid diagram with a relative grading are such paths. -/
theorem hasRegularLowDiscs_of_isMinusRegular (hp : 2 < p) (hp' : p ≠ ⊤) (hP : P.IsValid)
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin 1 → ℚ} (hM : P.IsRelativeGrading M L)
    {J : P.Path} (hJ : A.IsPath J) (hr : P.D.IsMinusRegular p J) : HasRegularLowDiscs p J := by
  have : Subsingleton (Fin P.D.k) := by
    rw [P.k_eq_one]
    infer_instance
  refine ⟨A.finite_indexOneDiscs_of_isMinusRegular hp hp' hJ hr P.m (M := M)
    (fun x y φ μ n hμ hn => ?_) hP.periodic_null, fun x y φ μ _ _ u hu hn => ?_⟩
  · simpa [maslovDifference] using (hM.1 x y φ μ (fun _ => n) hμ fun _ => hn).symm
  · obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩).1 hu
    exact A.isRegularDisc_of_isMinusRegular hJ hr hd hn

/-- **Continuation between good paths.**  The minus complexes of two good paths of a valid
diagram joined by a family regular at its non-constant solutions are equivalent up to shifts when
their squares vanish. -/
theorem areRelativelyEquivalent_of_members (hp : 2 < p) (hp' : p ≠ ⊤) (hP : P.IsValid)
    (hr₀ : HasRegularLowDiscs p J₀) (hr₁ : HasRegularLowDiscs p J₁)
    (hsq₀ : P.differential J₀ ∘ₗ P.differential J₀ = 0)
    (hsq₁ : P.differential J₁ ∘ₗ P.differential J₁ = 0)
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
    (hreg : ∀ (x y : P.D.Generator) (φ : Cls x y), ∀ u ∈ Members K x y φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (lowerTorus P.D) (upperTorus P.D) x.1 y.1 u) :
    P.AreRelativelyEquivalent J₀ P J₁ := fun M L hM => by
  obtain ⟨N, e, Tg⟩ := A.exists_isStripTarget
  exact (isRegularJoining_of_members hp hp' hP.isRigid.isAdmissible hr₀ hr₁
    (hM.maslovDifference_eq) h hK hreg Tg).areRelativelyEquivalent
    Tg.isClosedEmbedding.isEmbedding hP hsq₀ hsq₁ M L hM

end DoublyPointed

end MinusContinuation

end FurtherProofs.RationalSurgery.FloerAnalysis

end
