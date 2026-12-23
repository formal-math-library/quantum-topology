/-
The hat differential of fewer curves in a nice pair counts the polygons of a code of the pair.
-/
import Canon.Lemmas.FloerApplications.Based.HatComplex
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerApplications.Based.TR.DiscIndex
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.DartNumbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.SubfamilyDomain
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts

/-!
# The counts of fewer curves in a nice pair

Let the circles of a based diagram be some of the curves of a nice pair, and let a code number the
darts of the pair.  Let a domain of the diagram that is zero at the basepoints vanish at the
marks, and let the two ends be completed to tuples of the pair in an open set of marked points.
At the complex structure the classes of index one with discs that avoid the basepoints are then
those of the non-negative domains of index one of the code, one orbit each, so the coefficient of
the hat differential is the count of the empty bigons and squares of the code.

## Main results

* `FloerTheory.BorderedUniqueness.Subfamily.hatDifferential_eq_polygonCount`: the count.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.Cells FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Subfamily

variable {D' : BasedDiagram} [Nonempty D'.Surface] {e : ℕ}
  {P : FloerAnalysis.Cells.CurvePair D'.Surface e} {ιc : Bool → Fin D'.d → Fin e}
  (hιc : ∀ c k, (FarFloer.Based.Cells.cellPair D').curve c k = P.curve c (ιc c k))
  (hsmooth : ∀ c k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c k (Circle.exp θ))
  {M : Set D'.Surface} (hn : P.IsNice M) (hM : M ⊆ P.off)
  (hcomp : ∀ c, ∀ q ∉ P.union c, ∃ w ∈ M, w ∈ connectedComponentIn (P.union c)ᶜ q)
  (hwM : ∀ i, D'.w i ∈ M)
  (hzeroM : ∀ f, (FarFloer.Based.Cells.cellPair D').IsRegionConstant f →
    (∀ i, f (D'.w i) = 0) → ∀ q ∈ M, f q = 0)
  {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin e}
  {B : Finset (Fin n × ZMod 4)} {σ : Fin n × ZMod 4 ≃ P.Dart}
  (hnum : IsDartNumbering P M edge circ B σ)

include hιc hsmooth hn hM hcomp hwM hzeroM hnum

open Classical in
/-- **The hat differential of fewer curves in a nice pair counts polygons**, at the complex
structure. -/
theorem hatDifferential_eq_polygonCount (hd : 2 ≤ D'.d) (z z' : D'.Generator)
    {x y : SymmetricProductSpace D'.Surface e}
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true)) {r : Multiset D'.Surface}
    (hxr : SymmetricProductSpace.points x = r + SymmetricProductSpace.points z.1)
    (hyr : SymmetricProductSpace.points y = r + SymmetricProductSpace.points z'.1)
    (hr0 : ∀ f, (FarFloer.Based.Cells.cellPair D').IsRegionConstant f →
      (∀ i, f (D'.w i) = 0) → ∀ p ∈ r, pointMeasureAt (P.circles false) (P.circles true) f p = 0)
    {U : Set D'.Surface} (hU : IsOpen U) (hr : ∀ p ∈ r, p ∈ U) (hUM : U ∩ P.off ⊆ M)
    (hcross : ∀ p ∈ P.crossings, p ∈ (FarFloer.Based.Cells.cellPair D').off → p ∈ U) :
    D'.hatDifferential (complexStructurePath (SymmetricProductSpace D'.Surface D'.d))
        (Finsupp.single z 1) z' =
      (polygonCount edge B (crossingsOf σ x) (crossingsOf σ y) : ZMod 2) := by
  set Q := FarFloer.Based.Cells.cellPair D'
  have : Fintype P.Dart := Fintype.ofFinite _
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hbs := hnum.hasBigonSquareFaces hn
  have hadm := hnum.isAdmissibleCode hn hM hcomp
  have hjump := hnum.eq_zero_of_no_jump hn hM hcomp
  have hgx := hnum.isGenerator_crossingsOf hx
  have hgy := hnum.isGenerator_crossingsOf hy
  -- facts on domains of the diagram
  have hclass : ∀ φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1,
      ∃! μ : ℤ, IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ μ := fun φ =>
    DiagramClasses.existsUnique_hasClassMaslovIndex D'.isCurveFamily_lower D'.isCurveFamily_upper
      D'.crosses φ
  have hsum : ∀ {φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1}
      {f : D'.Surface → ℤ}, IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ f →
      (∀ i, f (D'.w i) = 0) → ∀ {μ : ℤ},
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ μ →
      DartMap.indexSum (CodeDarts.codeMap hnum.isDartCode) (fun d => d.1 ∈ crossingsOf σ x)
        (fun d => d.1 ∈ crossingsOf σ y) (P.dartValue f ∘ σ) = 4 * μ := by
    intro φ f hf hw μ hμ
    rw [hnum.indexSum_code]
    have hQf := CurvePair.isRegionConstant_of_isDomain (P := Q) hf
    exact Subfamily.indexSum_eq hιc hf hsmooth hn
      (hzeroM f hQf hw) z.2 z'.2 hx hy hxr hyr (hr0 f hQf hw) hμ
  have hdom : ∀ {φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1}
      {f : D'.Surface → ℤ}, IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ f →
      (∀ i, f (D'.w i) = 0) →
      HeegaardFloer.IsDomain edge B (P.dartValue f ∘ σ) (crossingsOf σ x) (crossingsOf σ y) := by
    intro φ f hf hw
    have hQf := CurvePair.isRegionConstant_of_isDomain (P := Q) hf
    have hPf := Subfamily.isRegionConstant hιc hQf
    refine ⟨fun d => ?_, fun d hd' => ?_, fun q => ?_⟩
    · show P.dartValue f (σ (faceNext edge d)) = P.dartValue f (σ d)
      rw [hnum.apply_next]
      exact hPf.isFaceConstant _
    · obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.1 ((hnum.base d).1 hd')
      exact (hPf _ (P.cornerPoint_mem_off _) _ hv).symm.trans
        (hzeroM f hQf hw v hvM)
    · simp only [comp_apply]
      rw [hnum.defect_eq, Subfamily.dartValue_defect_eq hιc hsmooth hf z.2 z'.2]
      rw [← hnum.count_points_eq hx (q, 0), ← hnum.count_points_eq hy (q, 0), hxr, hyr,
        Multiset.count_add, Multiset.count_add]
      push_cast
      ring
  have hdense : ∀ {f : D'.Surface → ℤ}, Q.IsRegionConstant f → ∀ q ∈ Q.off,
      ∃ q' ∈ P.off, f q' = f q := fun hf q hq => by
    have := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
    obtain ⟨q', hq'⟩ := P.dense_off.inter_open_nonempty _ Q.isOpen_off.connectedComponentIn
      ⟨q, mem_connectedComponentIn hq⟩
    exact ⟨q', hq'.2, hf q hq _ hq'.1⟩
  have heqP : ∀ {f f' : D'.Surface → ℤ}, P.IsRegionConstant f → P.IsRegionConstant f' →
      (∀ q ∈ M, f q = f' q) → P.dartValue f ∘ σ = P.dartValue f' ∘ σ →
      EqOn f f' P.off := fun {f f'} hf hf' hMeq hF q hq => by
    by_cases hdis : Disjoint (P.regionOf q) (M)
    · obtain ⟨a, ha⟩ := hn.exists_corner hq hdis
      have hc : P.cornerPoint a ∈ P.regionOf q := P.cornerPoint_mem_regionOf_iff.2 ha
      rw [← hf q hq _ hc, ← hf' q hq _ hc]
      simpa [CurvePair.dartValue] using congrFun hF (σ.symm a)
    · obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.1 hdis
      rw [← hf q hq v hv, ← hf' q hq v hv, hMeq v hvM]
  -- the domains of the code
  set K : Set (Fin n × ZMod 4 → ℤ) := {F | HeegaardFloer.IsDomain edge B F (crossingsOf σ x)
    (crossingsOf σ y) ∧ (∀ d, 0 ≤ F d) ∧ DartMap.indexSum (CodeDarts.codeMap hnum.isDartCode)
      (fun d => d.1 ∈ crossingsOf σ x) (fun d => d.1 ∈ crossingsOf σ y) F = 4} with hK
  have hKfin : K.Finite := by
    refine (finite_range fun S : Finset (Fin n × ZMod 4) => CodeDarts.ind S).subset ?_
    rintro F ⟨h1, h2, h3⟩
    obtain ⟨S, rfl, -⟩ := CodeDarts.exists_polygon hnum.isDartCode hbs hgx hgy hjump h1 h2 h3
    exact mem_range_self S
  have hne : ∀ F ∈ K, ∀ {f : D'.Surface → ℤ}, P.dartValue f ∘ σ = F →
      ¬∀ q ∈ Q.off, f q = 0 := fun F hF f hfF h0 => by
    have : F = 0 := hfF ▸ funext fun d =>
      h0 _ (Subfamily.off_subset hιc (P.cornerPoint_mem_off _))
    have h4 := hF.2.2
    subst this
    simp [DartMap.indexSum] at h4
  obtain ⟨A⟩ := nonempty_analyticData D'
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le D'
  -- one orbit for each
  have hone : ∀ F ∈ K, ∀ {φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
      z.1 z'.1} {f : D'.Surface → ℤ}, IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ f →
      (∀ q ∈ Q.off, 0 ≤ f q) → (∀ i, f (D'.w i) = 0) → P.dartValue f ∘ σ = F →
      (⋃ (ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1)
        (_ : IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D'.d → ℂ)
          (complexStructurePath (SymmetricProductSpace D'.Surface D'.d))
          (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1 ψ).ncard = 1 := by
    intro F hF φ f hf hpos hw hfF
    obtain ⟨μ, hμ, -⟩ := hclass φ
    have h4 := hsum hf hw hμ
    rw [hfF, hF.2.2] at h4
    rcases eq_zero_or_polygon hιc hf hsmooth hn hM hcomp z.2 z'.2 hx hy hxr hyr
      (hr0 f (CurvePair.isRegionConstant_of_isDomain (P := Q) hf) hw) hpos
      (hzeroM f (CurvePair.isRegionConstant_of_isDomain (P := Q) hf) hw) hμ
      (by omega : μ ≤ 1) with h0 | ⟨-, hpoly⟩
    · exact absurd (fun q hq => h0 q hq) (hne F hF hfF)
    · exact (FarFloer.Based.NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp'
        (FarFloer.Based.TR.hasDiscIndex_of_smooth hp hp' (FarFloer.Based.TR.hasSmoothDiscs A))
        hpoly).1
  -- the classes with discs
  let G' := Σ φ : {φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1 //
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ 1 ∧
        ((∀ μ, IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ μ → μ = 1) ∧
          IsWFree (range ∘ D'.lower) (range ∘ D'.upper) D'.w φ)},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D'.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D'.Surface D'.d))
      (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) z.1 z'.1 φ.1)
  have hfwd : ∀ t : G', ∃ f : D'.Surface → ℤ,
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) t.1.1 f ∧ (∀ q ∈ Q.off, 0 ≤ f q) ∧
        (∀ i, f (D'.w i) = 0) ∧ P.dartValue f ∘ σ ∈ K := by
    rintro ⟨⟨φ, hμ, -, hfree⟩, O, u, hu, -⟩
    obtain ⟨f, hf, hpos, -⟩ := (hG A _ A.isPath_complexStructurePath z z' φ).1 u hu
    have hw : ∀ i, f (D'.w i) = 0 := (hf.isWFree_iff fun m => D'.w_notMem m).1 hfree
    refine ⟨f, hf, fun q hq => hpos q hq, hw, hdom hf hw, fun d => ?_, ?_⟩
    · exact hpos _ (Subfamily.off_subset hιc (P.cornerPoint_mem_off _))
    · rw [hsum hf hw hμ, mul_one]
  choose f hf hfpos hfw hfK using hfwd
  let Φ : G' → K := fun t => ⟨_, hfK t⟩
  have hΦi : Injective Φ := by
    intro t t' he
    have he' : P.dartValue (f t) ∘ σ = P.dartValue (f t') ∘ σ := congrArg Subtype.val he
    have hQ := CurvePair.isRegionConstant_of_isDomain (P := Q) (hf t)
    have hQ' := CurvePair.isRegionConstant_of_isDomain (P := Q) (hf t')
    have hP := heqP (Subfamily.isRegionConstant hιc hQ) (Subfamily.isRegionConstant hιc hQ')
      (fun q hq => (hzeroM _ hQ (hfw t) q hq).trans
        (hzeroM _ hQ' (hfw t') q hq).symm) he'
    have hEq : EqOn (f t') (f t) Q.off := fun q hq => by
      have := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
      obtain ⟨q', hq'⟩ := P.dense_off.inter_open_nonempty _ Q.isOpen_off.connectedComponentIn
        ⟨q, mem_connectedComponentIn hq⟩
      rw [← hQ q hq _ hq'.1, ← hQ' q hq _ hq'.1, hP hq'.2]
    obtain ⟨O, hO'⟩ := Set.ncard_eq_one.1
      (hone _ (hfK t) (hf t) (hfpos t) (hfw t) rfl)
    have h1 : t.2.1 = O := hO'.subset (mem_iUnion₂.2 ⟨t.1.1, hf t, t.2.2⟩)
    have h2 : t'.2.1 = O := hO'.subset (mem_iUnion₂.2 ⟨t'.1.1, (hf t').congr hEq, t'.2.2⟩)
    obtain ⟨⟨φ, hφ⟩, O₁, hO₁⟩ := t
    obtain ⟨⟨φ', hφ'⟩, O₂, hO₂⟩ := t'
    obtain rfl : O₁ = O₂ := h1.trans h2.symm
    obtain rfl := eq_of_mem_unparametrizedModuli hO₁ hO₂
    rfl
  have hΦs : Surjective Φ := by
    rintro ⟨F, hF⟩
    set f₀ : D'.Surface → ℤ :=
      fun q => P.regionVal (M) (F ∘ σ.symm) (P.regionOf q)
    have hF1 : P.dartMap.IsFaceConstant (F ∘ σ.symm) := fun a => by
      obtain ⟨d, rfl⟩ := σ.surjective a
      simp [← hnum.apply_next, hF.1.1]
    have hF2 : ∀ a, P.IsMarked (M) a → (F ∘ σ.symm) a = 0 := fun a ha => by
      obtain ⟨d, rfl⟩ := σ.surjective a
      simpa using hF.1.2.1 d ((hnum.base d).2 ha)
    have hrc : P.IsRegionConstant f₀ := fun q hq v hv => by
      show P.regionVal _ _ (P.regionOf v) = P.regionVal _ _ (P.regionOf q)
      rw [show P.regionOf v = P.regionOf q from (connectedComponentIn_eq hv).symm]
    have hval : P.dartValue f₀ ∘ σ = F := funext fun d => by
      show P.regionVal _ _ _ = F d
      rw [hn.regionVal_eq hF1 hF2 (a := σ d) rfl]
      simp
    have hzero : ∀ q, (q ∉ P.off ∨ q ∈ M) → f₀ q = 0 := by
      intro q hq
      show P.regionVal _ _ _ = 0
      rw [FloerAnalysis.Cells.CurvePair.regionVal, dif_neg]
      rintro ⟨a, ha, hm⟩
      rcases hq with hq | hq
      · have := P.cornerPoint_mem_regionOf_iff.2 ha
        exact hq (connectedComponentIn_nonempty_iff.1 ⟨_, this⟩)
      · exact hm (not_disjoint_iff.2 ⟨q, ha ▸ mem_connectedComponentIn (hM hq), hq⟩)
    have hpos₀ : ∀ q, 0 ≤ f₀ q := fun q => by
      show 0 ≤ P.regionVal _ _ _
      rw [FloerAnalysis.Cells.CurvePair.regionVal]
      split_ifs
      exacts [hF.2.1 _, le_rfl]
    have hK₀ := hnum.hasCorners (x := x) (y := y) hx hy
      (fun c k => (hsmooth c k).of_le (WithTop.coe_le_coe.2 le_top)) hrc fun q => by
      have := hF.1.2.2 q
      rw [← hval] at this
      exact this
    obtain ⟨g, hg, hgeq, hgK⟩ := Subfamily.exists_extension hιc hsmooth hrc z.2 z'.2 hx hy
      hxr hyr hK₀ hU hr (fun q hq => hzero q (by
        by_cases hq' : q ∈ P.off
        exacts [.inr (hUM ⟨hq, hq'⟩), .inl hq'])) hcross
    obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners D'.isCurveFamily_lower
      D'.isCurveFamily_upper D'.crosses hd hg hgK z.2 z'.2
    have hgpos : ∀ q ∈ Q.off, 0 ≤ g q := fun q hq => by
      obtain ⟨q', hq', he⟩ := hdense hg q hq
      rw [← he, hgeq hq']
      exact hpos₀ q'
    have hgw : ∀ i, g (D'.w i) = 0 := fun i =>
      (hgeq (hM (hwM i))).trans (hzero _ (.inr (hwM i)))
    have hgF : P.dartValue g ∘ σ = F :=
      (funext fun d => hgeq (P.cornerPoint_mem_off (σ d))).trans hval
    obtain ⟨O, hO'⟩ := Set.ncard_eq_one.1 (hone F hF hφ hgpos hgw hgF)
    obtain ⟨ψ, hψ, hψO⟩ := mem_iUnion₂.1 (hO'.symm.subset (mem_singleton O))
    obtain ⟨μ, hμ, huniq⟩ := hclass ψ
    have hμ4 := hsum hψ hgw hμ
    rw [hgF, hF.2.2] at hμ4
    obtain rfl : μ = 1 := by omega
    refine ⟨⟨⟨ψ, hμ, huniq, (hψ.isWFree_iff fun m => D'.w_notMem m).2 hgw⟩, O, hψO⟩,
      Subtype.ext ?_⟩
    show P.dartValue (f _) ∘ σ = F
    rw [← hgF]
    exact funext fun d => (hf _).eqOn hψ (Subfamily.off_subset hιc (P.cornerPoint_mem_off _))
  have := hKfin.to_subtype
  have hG' : Finite G' := Finite.of_injective Φ hΦi
  have := D'.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D'.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D'.upper)) := D'.finite_generator
  show hatFloerDifferential SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper)
    D'.w D'.w _ (Finsupp.single z 1) z' = _
  refine (HatDifferential.single_apply z z').trans
    ((HatDifferential.diskCount_eq_natCard hG').trans ?_)
  rw [CodeDarts.polygonCount_eq_ncard hnum.isDartCode hbs hadm hgx hgy hjump, ← hK,
    ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_eq_of_bijective Φ ⟨hΦi, hΦs⟩)

end FloerTheory.BorderedUniqueness.Subfamily

end
