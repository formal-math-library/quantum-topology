import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.FoldedMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.WindingHooks
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.MinusSquareLevels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.WindingDegree

/-!
# The middle classes at `U = 1`

On a middle class of a winding diagram the selected triangles give a map over `F₂[U]` to the
diagram of the knot's manifold that has one degree, bounded level and bijective part onto the hook.
At `U = 1` it is a bijection between the folded complexes: a middle class has the folded homology
of that manifold (Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Theorem 4.4).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.isGradedBy_levelCount_of_forall`: gradings of
  counts.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_bijective_folded_middle_class`: the
  bijection.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.nonempty_equiv_folded_middle_class`: the
  folded homologies. -/

noncomputable section

open scoped Manifold ContDiff Real

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer Manifold3 FloerAnalysis
  FloerAnalysis.GradedTower

open FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.WindingFrame FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open FurtherProofs.DInvariant

/-- Counts at one point are graded by a function that grades all classes of discs. -/
theorem isGradedBy_levelCount_of_forall {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Set S} {w : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {G : Type*} {ι : G → SymmetricProductSpace S d} {M : G → ℤ}
    (hM : ∀ (x y : G) (φ : WhitneyClass (torus α) (torus β) (ι x) (ι y)) (μ n : ℤ),
      IsMaslovIndex α β φ μ → IsClassMultiplicity α β w φ n → μ - 2 * n = M x - M y) :
    IsGradedBy (fun x y => levelCount SymmetricProductSpace.mk α β w J (ι x) (ι y)) M := by
  refine ⟨fun _ _ _ hn => if_pos hn, fun x y n hne => ?_⟩
  simp only [levelCount] at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hμ, ⟨-, hk⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  have := hM x y φ 1 n hμ ((hk n).2 rfl)
  omega

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ} {t : ℤ}
  (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (hcnt : F.HasMinusCounts a b (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) K
    (F.thetaGenerator a b))
  (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
      ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
  (hoddW : F.HasOddDiagTriangles a b (r := -(1 / 4)) (by norm_num) (by norm_num) K)
  (hoddZ : F.HasOddDiagTriangles a b (r := 1 / 4) (by norm_num) (by norm_num) K)
  {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
  (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
  (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
  {L : Type*} {lab : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) → L} {l : L}
  (hlab : ∀ x y, minusDifferential (range ∘ F.lower) (range ∘ F.winding a b)
    (fun _ : Fin 1 => F.wPoint) (J 0 1) (Finsupp.single x 1) y ≠ 0 → lab y = lab x)
  (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
    v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
    t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
    (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
  {M : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
  (hM : ∀ (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v.1 v'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ n →
        μ - 2 * n = M v - M v')

include Δ hz hfam hW hcnt hnull hoddW hoddZ hfar hHK hwQ hzQ hadm hlab E hE hM

/-- **A middle class at `U = 1`**: a bijection that carries its folded differential to that of
the diagram of the knot's manifold. -/
theorem exists_bijective_folded_middle_class :
    ∃ g : ({x // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2]
        (↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ ZMod 2), Bijective g ∧
      g ∘ₗ foldedDifferential (fun x y : {x // lab x ∈ ({l} : Set L)} =>
          levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
            (J 0 1) x.1.1 y.1.1) =
        foldedDifferential (fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
          levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
            (J 0 2) v.1 v'.1) ∘ₗ g := by
  classical
  obtain ⟨hdiag, hoff, hacyc⟩ := middle_class_triangular Δ hz hfam hW hnull hoddW hoddZ hfar hHK
    hwQ hzQ hadm (lab := lab) (l := l) E hE
  obtain ⟨f, hlev, hbij, hcoeff, hfd⟩ := exists_classMap hcnt hlab E.symm hdiag hoff hacyc
  have hsel : ∀ x v (k : ℕ), (f (Finsupp.single x 1) v).coeff (Finsupp.single 0 k) ≠ 0 →
      ∃ ψ, F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ ∧
        IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ 0 ∧
        IsTriangleMultiplicity F.wPoint ψ (k : ℤ) := fun x v k h => by
    rw [hcoeff] at h
    obtain ⟨u⟩ : Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K (F.levelSelection a b (F.coreGrading Hb) t)
        x.1.1 (F.theta a b) v.1 // IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)} := by
      by_contra he
      rw [not_nonempty_iff] at he
      exact h ((congrArg Nat.cast (Nat.card_of_isEmpty (α := {u : MinusTriangle.SelectedTriangles
        (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) K
        (F.levelSelection a b (F.coreGrading Hb) t) x.1.1 (F.theta a b) v.1 //
        IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)}))).trans Nat.cast_zero)
    exact ⟨_, u.1.2, u.1.1.1.2, u.2⟩
  have hex : ∀ x : {x // lab x ∈ ({l} : Set L)},
      ∃ (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) (ψ : _),
        F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ := fun x => by
    obtain ⟨v, hv⟩ : ∃ v, KnotFloer.SurgeryFormula.hookPart f
        (fun v => F.coreGrading Hb v.1) t (Finsupp.single x 1) v ≠ 0 := by
      by_contra hn
      push Not at hn
      exact one_ne_zero (Finsupp.single_eq_zero.1
        (hbij.1 ((Finsupp.ext fun v => hn v).trans (map_zero _).symm)))
    rw [KnotFloer.SurgeryFormula.hookPart_single] at hv
    obtain ⟨ψ, hψ, -⟩ := hsel x v _ hv
    exact ⟨v, ψ, hψ⟩
  obtain ⟨Mx, hdeg, hrel⟩ := exists_classDegree hW E hE hM hex
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  have : Finite {x // lab x ∈ ({l} : Set L)} := Finite.of_equiv _ E
  have hgr : IsGradedBy (fun x y : {x // lab x ∈ ({l} : Set L)} =>
      levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
        (J 0 1) x.1.1 y.1.1) Mx := isGradedBy_levelCount_of_forall hrel
  have hgrG : IsGradedBy (fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
      levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
        (J 0 2) v.1 v'.1) M := isGradedBy_levelCount_of_forall hM
  refine ⟨atOne f, bijective_atOne (e := 0) hlev hbij (M := M) (Mx := Mx) fun x v k h => ?_, ?_⟩
  · obtain ⟨ψ, hψ, hμ, hk⟩ := hsel x v k h
    have := hdeg x v ψ 0 _ hψ hμ hk
    omega
  rw [← atOne_eq_foldedDifferential (δ := classPart lab l (minusDifferential (range ∘ F.lower)
      (range ∘ F.winding a b) (fun _ : Fin 1 => F.wPoint) (J 0 1))) (fun x y k => ?_)
      hgr.eq_zero_of_neg,
    ← atOne_eq_foldedDifferential (δ := minusDifferential (range ∘ F.lower) (range ∘ F.core)
      (fun _ : Fin 1 => F.wPoint) (J 0 2)) (fun x y k => ?_) hgrG.eq_zero_of_neg,
    atOne_comp, atOne_comp, hfd]
  · exact (MinusSquare.coeff_eq_levelCount (hgrG.finite x y) _).trans
      (by rw [Finsupp.single_eq_same])
  · rw [classPart_single]
    exact (MinusSquare.coeff_eq_levelCount (hgr.finite x y) _).trans
      (by rw [Finsupp.single_eq_same])

/-- **The folded homology of a middle class** is that of the diagram of the knot's manifold. -/
theorem nonempty_equiv_folded_middle_class :
    Nonempty (differentialHomology (foldedDifferential fun x y : {x // lab x ∈ ({l} : Set L)} =>
        levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
          (J 0 1) x.1.1 y.1.1) ≃ₗ[ZMod 2]
      differentialHomology (foldedDifferential
        fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
          levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
            (J 0 2) v.1 v'.1)) := by
  obtain ⟨g, hg, hgd⟩ := exists_bijective_folded_middle_class Δ hz hfam hW hcnt hnull hoddW hoddZ
    hfar hHK hwQ hzQ hadm hlab E hE hM
  exact ComplexTransport.nonempty_differentialHomology_equiv (LinearEquiv.ofBijective g hg)
    fun c => (LinearMap.congr_fun hgd c).symm

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
