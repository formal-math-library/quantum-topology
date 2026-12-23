/-
The plus complex of a middle class of a winding diagram is `A⁺ₛ` of the knot, given the counts.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingHooks
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.HeegaardFloer.MinusSquareLevels
import Canon.Lemmas.KnotFloer.SurgeryFormula.WindingLargeMap

/-!
# The large surgery theorem for the plus flavour

Let the counts of a winding triple have their formal properties.  On a middle class the selected
triangles give a map over `F₂[U]` to the knot complex whose part onto the hook is triangular,
hence bijective.  So the plus complex of the class, with the counts of discs of each multiplicity
at `w`, is the quotient complex `A⁺ₛ` of the knot complex at the label of the class.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.surgeryLabel_eq_of_minusDifferential_ne_zero`: the label
  is kept by the differential over `F₂[U]`.
* `FloerAnalysis.Surgery.WindingFrame.exists_middle_classMap`: the map on a middle class.
* `FloerAnalysis.Surgery.WindingFrame.hasRelativelyGradedEquiv_middle_class`: the plus homology of
  the class.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer Manifold3 KnotFloer KnotFloer.SurgeryFormula

namespace FloerAnalysis.Surgery.WindingFrame

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ} {t : ℤ}

/-- **The label is kept over `F₂[U]`**: every class of discs keeps it. -/
theorem surgeryLabel_eq_of_minusDifferential_ne_zero
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    {Mb : Fin d → ℝ × ℝ → ℝ} {Hw : Fin d → ℝ → ℝ} (hHw : F.IsWindingLifts a b Mb Hw)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)))
    (h : minusDifferential (range ∘ F.lower) (range ∘ F.winding a b) (fun _ : Fin 1 => F.wPoint) J
      (Finsupp.single x 1) y ≠ 0) :
    surgeryLabel (a + b + 1) (F.winding a b) Hw y.1 =
      surgeryLabel (a + b + 1) (F.winding a b) Hw x.1 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  obtain ⟨k, hk⟩ : ∃ k : Fin 1 →₀ ℕ, (diskCount SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) J x.1 y.1 fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ F.lower)
          (range ∘ F.winding a b) φ μ → μ = 1) ∧
          ∀ (_ : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower)
            (range ∘ F.winding a b) F.wPoint φ n ↔ n = k 0) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine h ((MinusDifferential.single_apply x y).trans
      (finsum_eq_zero_of_forall_eq_zero fun k => ?_))
    simp only [Fin.forall_fin_one] at hall ⊢
    rw [hall k, map_zero]
  obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk
  refine surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
    hW.apply_one hHw.isLift hHw.add_two_pi (fun j => ?_) φ
  simp only [windingDegree]
  split_ifs
  · rw [Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  · exact Int.cast_zero

variable (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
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
  (C : KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
  (hC : C.differential = minusDifferential (range ∘ F.lower) (range ∘ F.core)
    (fun _ : Fin 1 => F.wPoint) (J 0 2))
  {κ : ℤ} (hA : ∀ v, C.alexander v = F.coreGrading Hb v.1 + κ)

include Δ hz hfam hW hcnt hnull hoddW hoddZ hfar hHK hwQ hzQ hadm hlab E hE hC hA

/-- **The map on a middle class**: a chain map over `F₂[U]` of level at most the label, bijective
onto the hook, that counts the selected triangles. -/
theorem exists_middle_classMap :
    ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
        (↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ FU),
      HasLevelLE f C.alexander (t + κ) ∧ Bijective (hookPart f C.alexander (t + κ)) ∧
      (∀ x v (k : ℕ), (f (Finsupp.single x 1) v).coeff (Finsupp.single 0 k) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
            (range ∘ F.core) K (F.levelSelection a b (F.coreGrading Hb) t) x.1.1 (F.theta a b)
            v.1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)} : ZMod 2)) ∧
      f ∘ₗ classPart lab l (minusDifferential (range ∘ F.lower) (range ∘ F.winding a b)
        (fun _ : Fin 1 => F.wPoint) (J 0 1)) = C.differential ∘ₗ f := by
  obtain ⟨hdiag, hoff, hacyc⟩ := middle_class_triangular Δ hz hfam hW hnull hoddW hoddZ hfar hHK
    hwQ hzQ hadm (lab := lab) (l := l) E hE
  obtain ⟨f, hlev, hbij, hcoeff, hfd⟩ :=
    exists_classMap hcnt hlab E.symm hdiag hoff hacyc
  have hsub : ∀ v, C.alexander v - (t + κ) = F.coreGrading Hb v.1 - t := fun v => by
    rw [hA]
    ring
  refine ⟨f, fun x v m hm => ?_, ?_, hcoeff, hfd.trans (by rw [hC])⟩
  · have := hlev x v m hm
    simp only [hA] at this ⊢
    omega
  · have : hookPart f C.alexander (t + κ) = hookPart f (fun v => F.coreGrading Hb v.1) t :=
      Counts.ext_entries fun x v => by simp only [hookPart_single, hsub]
    rwa [this]

/-- **The large surgery theorem for the plus flavour.**  If the counted triangles have one degree
and the differential of the class lowers degrees by one, the plus homology of the class is that
of `A⁺ₛ` at `s = t + κ` as relatively graded modules. -/
theorem hasRelativelyGradedEquiv_middle_class {M : {x // lab x ∈ ({l} : Set L)} → ℤ} {e : ℤ}
    (hM : ∀ x v (k : ℕ), Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K (F.levelSelection a b (F.coreGrading Hb) t)
        x.1.1 (F.theta a b) v.1 // IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)} →
      C.maslov v - 2 * (k : ℤ) = M x + e)
    (hgr : GradedTower.IsGradedBy (fun x y : {x // lab x ∈ ({l} : Set L)} =>
      levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
        (J 0 1) x.1.1 y.1.1) M)
    (hfin : ∀ x y : {x // lab x ∈ ({l} : Set L)}, {n | levelCount SymmetricProductSpace.mk
      (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint (J 0 1) x.1.1 y.1.1 n ≠ 0}.Finite) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) {x // lab x ∈ ({l} : Set L)} plusLevels)
        (levelDifferential (fun x y : {x // lab x ∈ ({l} : Set L)} =>
          levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
            (J 0 1) x.1.1 y.1.1) plusLevels)
        (fun p : {x // lab x ∈ ({l} : Set L)} × plusLevels => levelDegree M p))
      (homologyPiece (aComplex C (t + κ)).U (aComplex C (t + κ)).differential
        (aComplex C (t + κ)).grading) := by
  obtain ⟨f, hlev, hbij, hcoeff, hfd⟩ := exists_middle_classMap Δ hz hfam hW hcnt hnull hoddW
    hoddZ hfar hHK hwQ hzQ hadm hlab E hE C hC hA
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) := C.finite_generator
  have : Finite {x // lab x ∈ ({l} : Set L)} := Finite.of_equiv _ E
  have hcount : ∀ (x y : {x // lab x ∈ ({l} : Set L)}) (k : Fin 1 →₀ ℕ),
      (classPart lab l (minusDifferential (range ∘ F.lower) (range ∘ F.winding a b)
        (fun _ : Fin 1 => F.wPoint) (J 0 1)) (Finsupp.single x 1) y).coeff k =
      levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint
        (J 0 1) x.1.1 y.1.1 (k 0 : ℤ) := fun x y k => by
    rw [classPart_single]
    exact MinusSquare.coeff_eq_levelCount (hfin x y) k
  refine hasRelativelyGradedEquiv_aComplex (e := e) hlev (fun x y k => ?_)
    hgr.eq_zero_of_neg hfd hbij (fun x v m hm => ?_) fun x y m hm => ?_
  · exact ((hcount x y _).trans (by rw [Finsupp.single_eq_same])).symm
  · refine hM x v (m 0) ?_
    rw [MvPolynomial.mem_support_iff,
      show m = Finsupp.single 0 (m 0) from Finsupp.unique_ext Finsupp.single_eq_same.symm,
      hcoeff] at hm
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hm (by rw [Nat.card_of_isEmpty, Nat.cast_zero])
  · rw [MvPolynomial.mem_support_iff, hcount] at hm
    have := hgr.degree_eq x y _ hm
    omega

end FloerAnalysis.Surgery.WindingFrame
