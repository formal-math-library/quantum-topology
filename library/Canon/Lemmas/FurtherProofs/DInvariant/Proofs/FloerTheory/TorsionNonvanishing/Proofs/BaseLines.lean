import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PointedParts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RealisedPointed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram

/-!
# Two classes without wound circles

The windings of no circle have no periodic domain, so their intersection numbers with the lower
circles have non-zero determinant and they present a rational homology sphere.  There the folded
homology of each part has dimension one, which is the twisted statement with no units (Ozsváth and
Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isNullCombination`: a kernel
  vector gives a null combination.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.det_intersectionMatrix_ne_zero`:
  the determinant of the windings of no circle.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.hasTwistedLines_zero`: the
  start of the induction. -/

open scoped Manifold ContDiff Topology Real Matrix

open Set Function Filter Module HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.GenusDetection FurtherProofs.DInvariant.FloerAnalysis.GenusDetection
  FloerAnalysis.GradedTower FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement FloerTheory.InfinityTriangle

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {a b : Fin g → Circle → S} {z : S}

/-- **A combination of `b` that meets each circle of `a` zero times** is completed by one of `a` to
a null combination. -/
theorem exists_isNullCombination (hS : _root_.Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {v : Fin g → ℤ} (hv : intersectionMatrix a b *ᵥ v = 0) :
    ∃ x, IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous x v := by
  classical
  obtain ⟨e, he, hae⟩ := GradingAgreement.exists_dual_system hS ha
  have hinj : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z → ∀ i, Injective (c i) :=
    fun hc i => (hc.1 i).isEmbedding.injective
  choose n m hnm using fun j => hae.exists_degree_eq_sum hS ha he
    ⟨b j, (hb.1 j).isEmbedding.continuous⟩
  choose ua hua using fun i => exists_isDualMap (ha.1 i)
  have hM : ∀ j l, intersectionMatrix a b l j = m j l * algebraicIntersection (a l) (e l) :=
    fun j l => by
    have e' := hnm j (ua l)
    rw [degree_eq_algebraicIntersection (ha.1 l) (hb.1 j) (hab l j) (hua l)] at e'
    rw [intersectionMatrix_apply, e', Finset.sum_eq_zero fun i _ => by
      rw [degree_eq_zero_of_isAttachingFamily ha (hua l), mul_zero], zero_add,
      Finset.sum_eq_single l (fun i _ hi => by
        rw [degree_eq_algebraicIntersection (ha.1 l) (he.1 i) (hae.transverse l i) (hua l),
          algebraicIntersection_of_disjoint (hae.disjoint l i (Ne.symm hi)), mul_zero])
        (by simp), degree_eq_algebraicIntersection (ha.1 l) (he.1 l) (hae.transverse l l) (hua l)]
  have hm : ∀ l, ∑ j, v j * m j l = 0 := fun l => by
    have h0 : ∑ j, intersectionMatrix a b l j * v j = 0 := congrFun hv l
    simp only [hM] at h0
    have h1 := hae.algebraicIntersection_mul_self (hinj ha) (hinj he) l
    calc ∑ j, v j * m j l = algebraicIntersection (a l) (e l) *
          ∑ j, m j l * algebraicIntersection (a l) (e l) * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by linear_combination -(v j * m j l) * h1
      _ = 0 := by rw [h0, mul_zero]
  refine ⟨fun l => -∑ j, v j * n j l, fun u => ?_⟩
  simp only [hnm _ u, mul_add, Finset.sum_add_distrib, Finset.mul_sum, neg_mul, Finset.sum_mul,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j l => v j * (n j l * _)),
    Finset.sum_comm (f := fun j l => v j * (m j l * _))]
  simp only [← mul_assoc, ← Finset.sum_mul, hm, zero_mul, Finset.sum_const_zero, add_zero,
    neg_add_cancel]

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k}

/-- **The windings of no circle have a non-singular matrix of intersection numbers.** -/
theorem IsWinding.det_intersectionMatrix_ne_zero {n : ℤ} {h : Fin d → ℝ → ℝ}
    (hw : F.IsWinding n h) : (intersectionMatrix F.lower (F.family ∅ n h)).det ≠ 0 := by
  have := F.isOfType.compactSpace
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hh := hw.isSmallTranslate
  have ha : IsAttachingFamily F.lower F.z := F.isAttachingFamily_lower F.z_notMem_lower
  have hb : IsAttachingFamily (F.family ∅ n h) F.z :=
    F.isAttachingFamily_family ∅ n hh.contDiff hh.periodic hh.abs_lt fun hc =>
      hw.z_notMem ∅ (.inr hc)
  have hab := isTransversePair_of_crosses (hh.crosses_lower_family ∅)
  obtain ⟨x, hx⟩ := exists_isNullCombination F.isOfType ha hb hab hv
  obtain ⟨f, hf, -, hj⟩ := exists_periodic_of_null F.isOfType ha hb hx
  obtain ⟨P, -, -, -, -, hP, -⟩ := hw.exists_periodicBasis ∅
  refine hv0 (funext fun j => ?_)
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  obtain ⟨θ, hθ⟩ : ∃ θ, F.family ∅ n h j (Circle.exp θ) ∉ circleSet F.lower := by
    by_contra! hall
    have hfin := finite_iUnion fun l : Fin d =>
      (finite_crossings fb fa (isTransversePair_comm hab).crosses j l).image Prod.fst
    refine ((Set.Ioc_infinite Real.two_pi_pos).image
      (Circle.exp_injOn_Ioc (a := (0 : ℝ)) (sub_zero (2 * π)).le))
        (hfin.subset fun s hs => ?_)
    obtain ⟨r, -, rfl⟩ := hs
    obtain ⟨l, w, hw'⟩ := mem_iUnion.1 (hall r)
    exact mem_iUnion.2 ⟨l, ⟨(Circle.exp r, w), hw'.symm, rfl⟩⟩
  refine (hj j θ hθ).unique ?_
  filter_upwards [Stab.eventually_sidePoint_mem_offCurves fb fa
    fun l h' => hθ (mem_iUnion.2 ⟨l, h'⟩)] with ε hε
  have hoff : ∀ {p}, p ∉ circleSet (F.family ∅ n h) ∪ circleSet F.lower → f p = 0 :=
    fun hp => (hP f hf _ (fun hm => hp hm.symm)).trans Finset.sum_empty
  rw [hoff hε.1, hoff hε.2, sub_zero]
  rfl

variable (F) in
/-- **Without wound circles each torsion part has two twisted classes.** -/
theorem hasTwistedLines_zero [Nonempty X] (hd : 0 < d) :
    F.HasTwistedLines hd (Nat.zero_le k) := by
  refine ⟨0, fun N _ => ?_⟩
  obtain ⟨δ, hδ, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  refine ⟨δ, hδ, fun h hf hh hA hz Δ => holdsNearComplexStructure_of_generic ?_⟩
  have hdet :
      (intersectionMatrix F.lower (F.family (firstIndices k 0) (-(N : ℤ)) h)).det ≠ 0 := by
    rw [firstIndices_zero]
    exact (hwind h hf).det_intersectionMatrix_ne_zero
  obtain ⟨Y, _, _, _, _, _, _, o, E, hE, hq⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower)
    (F.isAttachingFamily_family (firstIndices k 0) _ hh.contDiff hh.periodic hh.abs_lt
      fun hc => hz (.inr hc))
    (isTransversePair_of_crosses (hh.crosses_lower_family (firstIndices k 0))) (ε := 1) (.inl rfl)
  let P := hh.diagram hd (firstIndices k 0) hA F.z hz
  have hY := hq.2 hdet
  have hP : P.IsDiagramOf o := hh.isDiagramOf_diagram hd hA hz hE
  have hk : P.k = 1 := rfl
  let i : Fin P.k := ⟨0, Nat.one_pos⟩
  obtain ⟨U, hU, hUd, hUP⟩ := Δ.holdsForGenericPath_forall (ι := Bool)
    (P := fun c => cond c
      (fun J => ∀ x, IsTorsionAt P x → ∀ (l : ℕ) (q : Fin l → P.Surface),
        (∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) →
          TwistedInputs P.lower P.upper q J (part P x))
      (fun J => ∀ x : P.Generator,
        let c := fun p q : ↥(part P x) => DiscLevels.count P.lower P.upper (P.w i) J p.1 q.1
        (∀ v, foldedDifferential c (foldedDifferential c v) = 0) ∧
          finrank (ZMod 2) (LinearMap.ker (foldedDifferential c)) =
            finrank (ZMod 2) (LinearMap.range (foldedDifferential c)) + 1))
    (Bool.forall_bool.2 ⟨holdsForGenericPath_folded_eq_one_pointed hY hk hP Δ i,
      holdsForGenericPath_twistedInputs_part Δ hk
        (hP.isAdmissible_of_isRationalHomologySphere hk hY)⟩)
  refine ⟨U, hU, hUd, fun J hJ x hx => ?_⟩
  intro G hG
  let : Fintype (part P x) := hG
  let q : Fin (0 + 0) → P.Surface := F.twistPoints (Nat.zero_le k)
  have hin : TwistedInputs P.lower P.upper q J.1 (part P x) :=
    hUP J hJ true x hx _ q fun j => absurd j.isLt (by simp)
  obtain ⟨-, hrank⟩ := hUP J hJ false x
  have hz' := P.w_notMem i
  have hpos : ∀ (a b : P.Generator) (φ : Degeneration.Cls P.lower P.upper a b),
      (Degeneration.Orbits P.lower P.upper J.1 φ).Nonempty → ∀ n,
        IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w i) φ n → 0 ≤ n :=
    fun a b φ hφ => (hUP J hJ true x hx 1 (fun _ => P.w i) fun _ => hz').nonneg a b φ hφ 0
  let c : part P x → part P x → ℤ → ZMod 2 := fun a b =>
    DiscLevels.count P.lower P.upper (P.w i) J.1 a.1 b.1
  have hmat : twistedMatrix (S := P.Surface) P.lower P.upper q J.1 (turnUnits 0) (part P x) =
      foldedMatrix c := by
    rw [show turnUnits 0 = fun _ => (1 : Tower 0) from funext fun q => absurd q.isLt (by simp),
      hin.twistedMatrix_one P.isCurveFamily_lower P.isCurveFamily_upper P.crosses hz' hpos]
    exact Matrix.ext fun a b => RingHom.congr_fun
      (RingHom.ext_zmod (ZMod.castHom (dvd_refl 2) (ZMod 2)) (RingHom.id _)) _
  have hmul := hin.twistedMatrix_mul_self P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
    (turnUnits 0)
  suffices h : HasTwoClasses (twistedMatrix (S := P.Surface) P.lower P.upper q J.1 (turnUnits 0)
      (part P x)) from h
  rw [hmat] at hmul ⊢
  refine hasTwoClasses_of_rank hmul ?_
  rw [rank_foldedMatrix]
  have hsum := LargeSurgery.finrank_folded_add c
  change finrank (ZMod 2) (LinearMap.ker (foldedDifferential c)) =
    finrank (ZMod 2) (LinearMap.range (foldedDifferential c)) + 1 at hrank
  omega

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
