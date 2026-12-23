/-
Rigid domains of a diagram with sphere boundary and the differential of the closed diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.RigidPairs
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.ClosedIndex

/-!
# Counts on the closed surface

For a diagram with sphere boundary that is nice with the puncture as basepoint the counted polygons
of the closed diagram are the rigid domains.  So a coefficient of the hat differential is their
number.

## Main results

* `FurtherProofs.BorderedSphere.exists_generator_equiv`: the generators are the same.
* `FurtherProofs.BorderedSphere.isPolygonClass_of_mem_rigidDomains`: rigid domains are polygons.
* `FurtherProofs.BorderedSphere.exists_equiv_hatDifferential`: the counts.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {H : AnalyticBorderedDiagram Z} (hd : 0 < H.genus)

/-- The sets with one point on each circle are the generators. -/
theorem isMatched_iff {x : Set H.Surface} :
    Gluing.IsMatched (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper) x ↔
      H.IsGenerator x := by
  have hc : (H.alphaSet \ {H.puncture}) ∩ H.betaSet = H.alphaSet ∩ H.betaSet :=
    Set.ext fun p => mem_crossings_iff
  have ha : (∀ i, ∃! p, p ∈ x ∧ p ∈ range (alphaCircle H i)) ↔
      ∀ i, ∃! p, p ∈ x ∧ p ∈ range (H.alpha i) :=
    ((finCongr (Nat.zero_add H.alphaCount)).surjective.forall
      (p := fun i => ∃! p, p ∈ x ∧ p ∈ range (H.alpha i))).symm
  unfold Gluing.IsMatched AnalyticBorderedDiagram.IsGenerator
  rw [hc, ← inter_circles_eq hd]
  exact and_congr Iff.rfl (and_comm.trans (and_congr Iff.rfl
    (ha.trans (and_iff_left fun i => i.elim0).symm)))

/-- **The generators** of the closed diagram are those of the diagram. -/
theorem exists_generator_equiv : ∃ g : (closedDiagram H hd).Generator ≃ H.Generator,
    ∀ z t, SymmetricProductSpace.mk t = z.1 → range t = (g z).1 := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv (a := range ∘ (closedDiagram H hd).lower)
    (b := range ∘ (closedDiagram H hd).upper) (closedDiagram H hd).lower_disjoint
    (closedDiagram H hd).upper_disjoint
  exact ⟨e.trans (Equiv.subtypeEquivRight fun x => isMatched_iff hd),
    fun z t ht => (he z t ht).symm⟩

variable {z w : (closedDiagram H hd).Generator} {x y : H.Generator}
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = x.1)
  (hw : ∀ t, SymmetricProductSpace.mk t = w.1 → range t = y.1)

/-- The points of a generator. -/
theorem mem_points_iff (hz : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = x.1)
    (p : H.Surface) : p ∈ SymmetricProductSpace.points z.1 ↔ p ∈ x.1 := by
  obtain ⟨t, ht, -, -⟩ := Cells.CurvePair.exists_lift_of_mem_torus
    (P := Cells.cellPair (closedDiagram H hd)) false z.2.1
  rw [← hz t ht, ← ht, SymmetricProductSpace.mem_points_mk]
  rfl

include hz hw

/-- **A polygon of the closed diagram is a rigid domain.** -/
theorem mem_rigidDomains_of_isPolygonClass {f : H.Surface → ℤ}
    (h0 : ∀ p ∈ H.alphaSet ∪ H.betaSet, f p = 0)
    (hf : BP.IsPolygonClass (closedDiagram H hd) z w f) : f ∈ rigidDomains H x y [] := by
  have hpos := hf.nonneg
  obtain ⟨⟨φ, hφ, hμ⟩, hfree, -⟩ := hf
  have hrc : (Cells.cellPair (closedDiagram H hd)).IsRegionConstant f :=
    Cells.CurvePair.isRegionConstant_of_isDomain hφ
  have hreg : ∀ p ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper,
      ∀ q ∈ connectedComponentIn (circleSet (closedDiagram H hd).lower ∪
        circleSet (closedDiagram H hd).upper)ᶜ p, f q = f p := fun p hp q hq => hrc p hp q hq
  have hK := hφ.hasCorners (closedDiagram H hd).isCurveFamily_lower
    (closedDiagram H hd).isCurveFamily_upper (closedDiagram H hd).crosses
  have hpd := pieceDomain_refl (eq_on_regions_of_closed hd hreg) h0
  have hbase : ∀ a ∈ H.baseRay, f a = 0 := fun a ha => by
    obtain ⟨hc, -, hoff⟩ := endChart_source_spec H
    have hsub : H.endChart.source ⊆ (circleSet (closedDiagram H hd).lower ∪
        circleSet (closedDiagram H hd).upper)ᶜ := by
      rwa [show circleSet (closedDiagram H hd).lower = _ from alphaUnion_system H H.beta]
    exact (hreg H.puncture (hsub H.endChart_spec.1) a (hc.subset_connectedComponentIn
      H.endChart_spec.1 hsub (DomainFiniteness.baseRay_subset H ha).1)).trans (hfree 0)
  have hP := (isPieceOf_refl hd).isPositiveDomain hreg (x := x) (y := y)
    (fun p _ => mem_points_iff hd hz p) (fun p _ => mem_points_iff hd hw p)
    (fun p hp => (hpos p hp).elim (fun h => h.ge) fun h => h ▸ zero_le_one)
    (hpd.symm ▸ hbase) hK
  rw [hpd] at hP
  refine ⟨h0, hP, fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    obtain ⟨b, hb⟩ : H.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (apply_baseRay H hP.eq_on_regions hb).symm.trans (hbase b hb)
  · rw [← index_closed hd hreg h0 hz hw]
    exact ((BP.hasIndexFormula _ z w φ).2 1 f hμ hφ).symm.trans Int.cast_one

/-- **A rigid domain is a polygon of the closed diagram**, if this is nice. -/
theorem isPolygonClass_of_mem_rigidDomains (hnice : (pointed H).IsNice) (hd₂ : 2 ≤ H.genus)
    {n : H.Surface → ℤ} (hn : n ∈ rigidDomains H x y []) :
    BP.IsPolygonClass (closedDiagram H hd) z w n := by
  classical
  obtain ⟨h0, hP, -, hI⟩ := hn
  have hp0 : n H.puncture = 0 := h0 _ (.inl (.inl (.inl rfl)))
  have hreg : ∀ p ∉ circleSet (closedDiagram H hd).lower ∪ circleSet (closedDiagram H hd).upper,
      ∀ q ∈ connectedComponentIn (circleSet (closedDiagram H hd).lower ∪
        circleSet (closedDiagram H hd).upper)ᶜ p, n q = n p := by
    have h := indicator_eq_on_closed_regions (n := n)
      (by rw [← compl_eq_univ_sdiff]; exact hP.eq_on_regions) hP.baseRay
    rw [indicator_eq_self.2 (show Function.support n ⊆ {H.puncture}ᶜ from
      fun p hp (e : p = H.puncture) => hp (e ▸ hp0)), ← compl_eq_univ_sdiff] at h
    rwa [show circleSet (closedDiagram H hd).lower = _ from alphaUnion_system H H.beta]
  have hpos : ∀ p ∈ offCurves (range ∘ (closedDiagram H hd).lower)
      (range ∘ (closedDiagram H hd).upper), 0 ≤ n p := fun p hp => by
    rcases eq_or_ne p H.puncture with rfl | hpp
    · exact hp0.ge
    · exact hP.nonneg p fun h => hp (h.imp_left (mem_lower_iff hd hpp).2)
  have hK : DomainBoundary.HasCorners (circleSet (closedDiagram H hd).lower)
      (circleSet (closedDiagram H hd).upper) n z.1 w.1 := by
    intro p hp
    have hp' : p ∈ H.alphaSet ∩ H.betaSet := (inter_circles_eq hd).subset hp
    obtain ⟨Ψ, hΨ, hax, halt⟩ := hP.corners p hp'
    obtain ⟨Φ, hΦ, hax', -⟩ := (isPieceOf_refl hd).exists_chart hp' hΨ hax hreg
    have h := (isPieceOf_refl hd).alternatingSum_eq hp' hΨ hax hΦ hax' hreg
    rw [pieceDomain_refl hP.eq_on_regions h0, halt, indicator_apply, indicator_apply] at h
    refine ⟨Φ, hΦ, hax', h.symm.trans (Eq.symm ?_)⟩
    rw [Cells.count_points, Cells.count_points]
    exact congrArg₂ (· - ·) (if_congr (mem_points_iff hd hz p) rfl rfl)
      (if_congr (mem_points_iff hd hw p) rfl rfl)
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners
    (D := closedDiagram H hd) hd₂ z w hreg hK
  obtain ⟨⟨μ, hμ, -⟩, hform⟩ := BP.hasIndexFormula _ z w φ
  obtain rfl : μ = 1 := by
    have h := (hform μ n hμ hφ).trans ((index_closed hd hreg h0 hz hw).trans hI)
    exact_mod_cast h
  exact ⟨⟨φ, hφ, hμ⟩, fun _ => hp0, Cells.isEmptyPolygon_of_index_one
    (isNiceDiagram_closedDiagram hd hnice) hφ hpos (fun _ => hp0) (hform 1 n hμ hφ)⟩

/-- A coefficient of the hat differential of the closed diagram is the number of rigid domains. -/
theorem hatDifferential_single_apply (hnice : (pointed H).IsNice) (hd₂ : 2 ≤ H.genus)
    {J : ℝ → ∀ p : SymmetricProductSpace (closedDiagram H hd).Surface (closedDiagram H hd).d,
      TangentSpace 𝓘(ℝ, Fin (closedDiagram H hd).d → ℂ) p →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (closedDiagram H hd).d → ℂ) p}
    (hJ : BP.CountsAsNice (closedDiagram H hd) J) :
    (closedDiagram H hd).hatDifferential J (Finsupp.single z 1) w =
      ((rigidDomains H x y []).ncard : ZMod 2) := by
  classical
  obtain ⟨m, dom, hdom⟩ := BP.exists_isPolygonList (isNiceDiagram_closedDiagram hd hnice) z w
  set O := offCurves (range ∘ (closedDiagram H hd).lower) (range ∘ (closedDiagram H hd).upper)
  have hsub : ∀ {p}, p ∉ O → p ∈ H.alphaSet ∪ H.betaSet := fun {p} hp => by
    have hpp : p ≠ H.puncture := fun e => hp (e ▸ (closedDiagram H hd).w_notMem 0)
    exact (not_not.1 hp).imp_left (mem_lower_iff hd hpp).1
  have heq : ∀ i, EqOn (dom i) (O.indicator (dom i)) O := fun i p hp =>
    (indicator_of_mem hp _).symm
  have hinj : Function.Injective fun i => O.indicator (dom i) := fun i j h =>
    hdom.injective i j fun p hp => by rw [heq i hp, heq j hp]; exact congrFun h p
  have hrange : rigidDomains H x y [] = range fun i => O.indicator (dom i) := by
    refine subset_antisymm (fun n hn => ?_) ?_
    · obtain ⟨i, hi⟩ := hdom.surjective n
        (isPolygonClass_of_mem_rigidDomains hd hz hw hnice hd₂ hn)
      refine ⟨i, funext fun p => ?_⟩
      by_cases hp : p ∈ O
      · exact (heq i hp).symm.trans (hi hp).symm
      · exact (indicator_of_notMem hp _).trans (hn.1 p (hsub hp)).symm
    · rintro _ ⟨i, rfl⟩
      have hi := (hdom.isPolygonClass i).congr (heq i)
      refine mem_rigidDomains_of_isPolygonClass hd hz hw (fun p hp => ?_) hi
      rcases eq_or_ne p H.puncture with rfl | hpp
      · exact hi.2.1 0
      · exact indicator_of_notMem
          (fun h : p ∈ O => h (hp.imp_left (mem_lower_iff hd hpp).2)) _
  rw [BP.hatDifferential_eq_card (BP.hasIndexFormula _) hJ hdom, hrange, ← image_univ,
    ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card]

omit hz hw in
/-- **The hat differential of the closed diagram counts rigid domains.** -/
theorem exists_equiv_hatDifferential (hnice : (pointed H).IsNice) (hd₂ : 2 ≤ H.genus) :
    ∃ g : (closedDiagram H hd).Generator ≃ H.Generator,
      ∀ J, BP.CountsAsNice (closedDiagram H hd) J → ∀ z w,
        (closedDiagram H hd).hatDifferential J (Finsupp.single z 1) w =
          ((rigidDomains H (g z) (g w) []).ncard : ZMod 2) := by
  obtain ⟨g, hg⟩ := exists_generator_equiv hd
  exact ⟨g, fun J hJ z w => hatDifferential_single_apply hd (hg z) (hg w) hnice hd₂ hJ⟩

end FurtherProofs.BorderedSphere

end
