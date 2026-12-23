/-
Nice bordered diagrams of genus one boundary are admissible.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.NiceJumps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Complements
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.LoopPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Proofs.Existence

/-!
# Nice bordered diagrams are admissible

The arcs of a diagram with boundary of genus one can be named as those of the torus circle.  On
the code of such a diagram a periodic domain is a function of the faces, and non-negative ones
vanish if the diagram is nice, as neither family of curves separates.  Every region off the base
point being a disc with a corner, the domain vanishes.

## Main results

* `FloerTheory.BorderedUniqueness.isAdmissible_of_isNiceBordered`: the admissibility.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.CodeGluing BorderedFloer.DomainFiniteness FloerAnalysis
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-! ### Naming the arcs -/

/-- Up to the names of the pairs there is one pointed matched circle of genus one. -/
theorem exists_matching_eq_torusCircle (Z : PointedMatchedCircle 1) :
    ∃ e : Fin (2 * 1) ≃ Fin (2 * 1), ∀ q, Z.matching q = e (torusCircle.matching q) := by
  have key : ∀ M : Fin 4 → Fin 2, (∀ i, (Finset.univ.filter fun q => M q = i).card = 2) →
      (∃ p, surgeryNext M p = p) ∨
        ∃ e : Fin 2 ≃ Fin 2, ∀ q, M q = e (![(0 : Fin 2), 1, 0, 1] q) := by decide
  rcases key Z.matching Z.card_fiber with ⟨p, hp⟩ | h
  · obtain ⟨j, hj⟩ := Z.connected p (p + 1)
    rw [Function.iterate_fixed hp] at hj
    exact absurd hj ((by decide : ∀ p : Fin (4 * 1), p ≠ p + 1) p)
  · exact h

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The diagram with its arcs renamed. -/
def relabelArcs (H : AnalyticBorderedDiagram Z) {Z' : PointedMatchedCircle k}
    (e : Fin (2 * k) ≃ Fin (2 * k)) (he : ∀ q, Z.matching q = e (Z'.matching q)) :
    AnalyticBorderedDiagram Z' :=
  { Surface := H.Surface
    alphaCount := H.alphaCount
    genus_spec := H.genus_spec
    puncture := H.puncture
    endChart := H.endChart
    endChart_spec := H.endChart_spec
    angle := H.angle
    angle_spec := H.angle_spec
    beta := H.beta
    alpha := H.alpha
    arc := fun i => H.arc (e i)
    circle_spec := H.circle_spec
    arc_spec := ⟨fun i => H.arc_spec.1 _, fun i i' h => H.arc_spec.2 _ _ (e.injective.ne h)⟩
    arc_rays := fun i z hz => (H.arc_rays _ z hz).trans (or_congr Iff.rfl
      (exists_congr fun q => and_congr (by rw [he q, e.apply_eq_iff_eq]) Iff.rfl))
    transverse := ⟨H.transverse.1, fun i => H.transverse.2 _⟩
    connected := ⟨by
      rw [e.surjective.iUnion_comp fun i => range (H.arc i)]
      exact H.connected.1, H.connected.2⟩ }

/-- Renaming keeps the points of the α-curves. -/
theorem alphaSet_relabelArcs (H : AnalyticBorderedDiagram Z) {Z' : PointedMatchedCircle k}
    (e : Fin (2 * k) ≃ Fin (2 * k)) (he : ∀ q, Z.matching q = e (Z'.matching q)) :
    (relabelArcs H e he).alphaSet = H.alphaSet :=
  congrArg ({H.puncture} ∪ (⋃ i, range (H.alpha i)) ∪ ·)
    (e.surjective.iUnion_comp fun i => range (H.arc i))

/-! ### A chart straightening one curve -/

variable (H : AnalyticBorderedDiagram Z)

/-- At a point of an embedded curve, regular there, a chart has the curve on the real axis, as
well as any set that is the curve nearby. -/
theorem exists_axisChart {T : Set H.Surface} {a : Circle → H.Surface} {s : Circle}
    (ha : Topology.IsEmbedding a) (has : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a s)
    (hv : velocity a s ≠ 0) (haT : range a ⊆ T) (hT : ∀ᶠ x in 𝓝 (a s), x ∈ T → x ∈ range a) :
    ∃ e : OpenPartialHomeomorph H.Surface ℂ, a s ∈ e.source ∧ e.target = ball 0 1 ∧
      ∀ y ∈ e.source, y ∈ T ↔ (e y).im = 0 := by
  set φ := chartAt ℂ (a s)
  set v := velocity a s
  set g : ℝ → H.Surface := fun u => φ.symm (φ (a s) + u * (Complex.I * v)) with hg
  have hline : Continuous fun u : ℝ => φ (a s) + u * (Complex.I * v) := by fun_prop
  have hev : ∀ᶠ u : ℝ in 𝓝 0, φ (a s) + u * (Complex.I * v) ∈ φ.target :=
    hline.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by simp [φ]))
  have hg₂ : ∀ᶠ u in 𝓝 (0 : ℝ), g u ∈ φ.source ∧ ContDiffAt ℝ (1 : ℕ∞) (φ ∘ g) u := by
    filter_upwards [hev.eventually_nhds] with u hu
    exact ⟨φ.map_target hu.self_of_nhds, (contDiffAt_const.add
      (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)).congr_of_eventuallyEq
        (hu.mono fun w hw => φ.right_inv hw)⟩
  have hd₂ : HasDerivAt (φ ∘ g) (Complex.I * v) 0 := by
    have h : HasDerivAt (fun u : ℝ => φ (a s) + u * (Complex.I * v)) (Complex.I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (Complex.I * v)).const_add (φ (a s))
    exact h.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  obtain ⟨r, ρ, -, -, -, Ψ, hΨ, hsub, hsa, -, haxis⟩ :=
    exists_straightening_pair (n := 1) one_ne_zero (p := a s)
      (γ₁ := fun u => a (s * Circle.exp (1 * u))) (γ₂ := g) (by simp)
      (by simp only [hg, Complex.ofReal_zero, zero_mul, add_zero]
          exact φ.left_inv (mem_chart_source ℂ _))
      (eventually_contDiffAt_turn has 1) hg₂ (v₁ := v)
      (by simpa [Function.comp_def, φ, v] using Gluing.hasDerivAt_velocity has) hd₂
      (by
        rw [show conj v * (Complex.I * v) = Complex.I * (conj v * v) by ring,
          ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
        exact Complex.normSq_pos.2 hv)
      (U := fun ρ => {x | x ∈ T → ∃ θ : ℝ, |θ| < ρ ∧ a (s * Circle.exp θ) = x})
      (fun ρ hρ => by
        filter_upwards [hT, eventually_exists_parameter ha s hρ] with x h1 h2 using
          fun hx => h2 (h1 hx)) one_pos
  refine ⟨Ψ, hΨ.mem_source, hΨ.target_eq, fun y hy => ⟨fun hyT => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨θ, hθ, hθy⟩ := hsub hy hyT
    exact (haxis y hy θ hθ).1 (by simpa using hθy)
  · have h := hsa (Ψ y).re ((Complex.abs_re_le_norm _).trans_lt
      (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)))
    rw [show ((Ψ y).re : ℂ) = Ψ y from Complex.ext rfl (by simp [h0]), Ψ.left_inv hy] at h
    exact h ▸ haT (mem_range_self _)

/-- Off the crossings and the puncture the curves are straight. -/
theorem exists_axisChart_curves {x : H.Surface} (hx : x ∈ H.alphaSet ∪ H.betaSet)
    (hne : x ≠ H.puncture) (hcross : x ∉ H.alphaSet ∩ H.betaSet) :
    ∃ e : OpenPartialHomeomorph H.Surface ℂ, x ∈ e.source ∧ e.target = ball 0 1 ∧
      ∀ y ∈ e.source, y ∈ H.alphaSet ∪ H.betaSet ↔ (e y).im = 0 := by
  rcases hx with hxA | hxB
  · obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hxA hne
    obtain ⟨ha, has⟩ := alphaCurve_spec H i
    refine exists_axisChart H ha (has s hne).1 (has s hne).2 ?_ ?_
    · refine subset_trans ?_ subset_union_left
      rcases i with i | i
      exacts [(subset_iUnion (fun i => range (H.alpha i)) i).trans
        (subset_union_right.trans subset_union_left),
        (subset_iUnion (fun i => range (H.arc i)) i).trans subset_union_right]
    · filter_upwards [eventually_mem_range_alphaCurve H hne (mem_range_self s),
        (isClosed_betaSet H).isOpen_compl.mem_nhds fun h => hcross ⟨hxA, h⟩] with y hy hy' hyT
      exact hy (hyT.resolve_right hy')
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxB
    obtain ⟨hb, -⟩ := H.circle_spec.1 j
    refine exists_axisChart H hb.isEmbedding (hb.contMDiff t) (velocity_ne_zero hb t)
      ((subset_iUnion (fun j => range (H.beta j)) j).trans subset_union_right) ?_
    filter_upwards [eventually_mem_range_beta H (mem_range_self t),
      (isClosed_alphaSet H).isOpen_compl.mem_nhds fun h => hcross ⟨h, hxB⟩] with y hy hy' hyT
    exact hy (hyT.resolve_left hy')

/-! ### The code of a diagram of the torus -/

namespace NiceCode

variable {H : AnalyticBorderedDiagram torusCircle} {d : ℕ} {P : Cells.CurvePair H.Surface d}
  (hP : IsAuxPair H P)

include hP in
/-- The edges of the code join ends of one family. -/
theorem isAlphaEnd_codeEdge {m : ℕ} (e : Fin m ≃ Option ↥(H.alphaSet ∩ H.betaSet))
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, (e.prodCongr (Equiv.refl _)) (edge d) =
      codeEdge hP (e.prodCongr (Equiv.refl _) d))
    {a : Fin m × ZMod 4} (ha : IsAlphaEnd (e.symm none) a) :
    IsAlphaEnd (e.symm none) (edge a) := by
  have key : ∀ a, P.family (codeDart hP (e.prodCongr (Equiv.refl _) a)) = false ↔
      IsAlphaEnd (e.symm none) a := by
    rintro ⟨p, j⟩
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, IsAlphaEnd,
      ← e.apply_eq_iff_eq (x := p), e.apply_symm_apply]
    rcases e p with _ | x
    · refine iff_of_true ?_ (Or.inl rfl)
      by_contra hf
      have hout := isOuter_codeDart hP (none, j) (1 / 2) ⟨by norm_num, by norm_num⟩
      have hmem := P.edgePath_mem_union (codeDart hP (none, j)) (1 / 2)
      rw [Bool.not_eq_false] at hf
      rw [hf, hP.union_true] at hmem
      rcases hmem with h | h
      · rw [edgePath_mem_of_family_true hP hf] at h
        exact disjoint_right.1 (disjoint_betaSet_rim H) (rimPoint_mem_rim H j) h
      · exact hout (rim_subset_disc H h)
    · refine Iff.trans (show _ ↔ Cells.endFamily j = false from Iff.rfl) ?_
      simp only [Cells.endFamily, decide_eq_false_iff_not, reduceCtorEq, false_or]
      exact (by decide : ∀ k : ZMod 4, ¬(k = 1 ∨ k = 3) ↔ (k = 0 ∨ k = 2)) j
  rw [← key, hedge, codeDart_codeEdge, (P.flipDart_spec _).1, key]
  exact ha

end NiceCode

open NiceCode in
/-- A nice diagram of the torus circle is admissible. -/
theorem isAdmissible_of_isNiceBordered_torus (H : AnalyticBorderedDiagram torusCircle)
    (hnice : Gluing.IsNiceBordered H) : H.IsAdmissible := by
  classical
  obtain ⟨γ, hγ⟩ := exists_isLoopPair H
  obtain ⟨P, hP⟩ := exists_auxPair H
  have := finite_alphaBeta hP
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  set edge := σ.symm ∘ codeEdge hP ∘ σ
  have hedge : ∀ a, σ (edge a) = codeEdge hP (σ a) := fun a => σ.apply_symm_apply _
  set w := H.endChart.symm (1 / 2 : ℝ)
  set P₀ := Finset.univ.filter fun a : Fin (Nat.card (Option ↥(H.alphaSet ∩ H.betaSet))) × ZMod 4 =>
    codeCorner hP (e a.1, a.2) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w with hP₀
  have hP₀' : ∀ a, a ∈ P₀ ↔ codeCorner hP (e a.1, a.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w := fun a => by simp [hP₀]
  have hcode := isBorderedCodeAt_codeChart hP hγ e hedge hP₀'
  have hA : CodeSquare.alphaCurves H.alpha γ = H.alphaSet := hγ.union_eq H
  have hB : CodeSquare.betaCurves (upperCircles H) = H.betaSet := iUnion_range_upperCircles H
  have hreg : ∀ y, region (univ : Set H.Surface) (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := fun y => by
    rw [region, ← compl_eq_univ_sdiff]
  have hregion : ∀ {y}, y ∉ H.alphaSet ∪ H.betaSet →
      w ∉ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y →
      Nonempty (↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) ≃ₜ ball (0 : ℂ) 1) ∧
        ∃ a, codeCorner hP (e (a : Fin _ × ZMod 4).1, a.2) ⊆
          connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := fun {y} hy hwy => by
    obtain ⟨hdisc, J, n, hn0, -, -, hn⟩ := region_corners hP hnice hy hwy
    obtain ⟨c, hc⟩ := encard_ne_zero.1 (by rw [hn]; exact_mod_cast hn0.ne')
    exact ⟨hdisc, (e.symm (some c.1), c.2), by rw [e.apply_symm_apply]; exact hc⟩
  -- the surface of the code is cut into cells
  have hI : CodeSquare.IsCellular (univ : Set H.Surface) H.alpha (upperCircles H) γ edge P₀
      (fun p => codePoint H (e p)) (fun p => CornerChart.onUniv (codeChart hP (e p))) w := by
    have := ChartedSpace.locallyConnectedSpace ℂ H.Surface
    refine ⟨isCompact_univ, isOpen_univ.isOpenEmbedding_subtypeVal.locallyConnectedSpace,
      hA ▸ isClosed_alphaSet H, hB ▸ isClosed_betaSet H, fun x hx hxQ => ?_, fun y hy hwy => ?_,
      fun a a' ha y hd hd' => ?_⟩
    · rw [hA, hB] at hx ⊢
      obtain ⟨f, hf, ht, haxis⟩ := exists_axisChart_curves H hx
        (fun h => hxQ ⟨e.symm none, by simp [codePoint, h]⟩)
        (fun h => hxQ ⟨e.symm (some ⟨x, h⟩), by simp [codePoint]⟩)
      refine ⟨(Homeomorph.Set.univ H.Surface).toOpenPartialHomeomorph.trans f, ?_, ?_,
        fun y hy => ?_⟩
      · simpa using hf
      · simp [ht]
      · exact haxis _ (by simpa using hy)
    · simp only [hA, hB, hreg, cornerSet_onUniv] at hy hwy ⊢
      obtain ⟨⟨φ⟩, h⟩ := hregion hy.2 hwy
      exact ⟨⟨(Homeomorph.setCongr (by rw [hA, hB, hreg])).trans φ⟩, h⟩
    · simp only [hA, hB, hreg, cornerSet_onUniv] at hd hd'
      obtain ⟨x, hx⟩ := nonempty_codeCorner hP (e a.1, a.2)
      have hwx : w ∉ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := fun h =>
        ha ((hP₀' a).2 (((isPreconnected_codeCorner hP _).subset_connectedComponentIn hx
          (codeCorner_subset hP _)).trans (connectedComponentIn_eq h).le))
      refine (mem_faceOf_iff hP e hedge ?_ hd a').2 hd'
      rw [connectedComponentIn_eq (hd hx)]
      exact (hregion (codeCorner_subset hP _ hx) hwx).1
  intro n hn hpos y hy
  obtain ⟨hconst, hbase, halt⟩ := hn
  rw [← compl_eq_univ_sdiff] at hconst
  choose q hq using fun a : Fin _ × ZMod 4 => nonempty_codeCorner hP (e a.1, a.2)
  have hval : ∀ a y, codeCorner hP (e (a : Fin _ × ZMod 4).1, a.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y → ∀ z,
      z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y → n z = n (q a) := fun a y ha z hz => by
    rw [connectedComponentIn_eq (ha (hq a))] at hz
    exact hconst _ (codeCorner_subset hP _ (hq a)) z hz
  have hw0 : n w = 0 := hbase w ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hnext : ∀ a, n (q (faceNext edge a)) = n (q a) := fun a => by
    obtain ⟨x, hx⟩ := nonempty_codeCorner hP (e a.1, a.2)
    have hcx : codeCorner hP (e a.1, a.2) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x :=
      (isPreconnected_codeCorner hP _).subset_connectedComponentIn hx (codeCorner_subset hP _)
    have h := codeCorner_codeNext_subset hP hcx
    have hfst : e (edge a).1 = (codeEdge hP (e a.1, a.2)).1 := congrArg Prod.fst (hedge a)
    have hsnd : (edge a).2 = (codeEdge hP (e a.1, a.2)).2 := congrArg Prod.snd (hedge a)
    have hc : codeNext hP (e a.1, a.2) = (e (faceNext edge a).1, (faceNext edge a).2) := by
      simp [codeNext, besideDart, faceNext, hfst, hsnd]
    rw [hc] at h
    exact hval a x hcx _ (h (hq (faceNext edge a)))
  have hedge' : ∀ a, edge (edge a) = a := fun a => (hcode.2.2.2.2.2.1 a).1
  have hf : (fun a => n (q a)) = 0 := by
    refine eq_zero_of_hasSmallFaces hedge' (fun a => isAlphaEnd_codeEdge hP e hedge)
      (fun a => faceNext_mem hcode a) (hasSmallFaces_codeEdge hP hnice e hedge hP₀')
      (fun g hg hg0 he => CodeSquare.alpha_complement_of_isPreconnected hcode hI ?_ hg hg0 he)
      (fun g hg hg0 he => CodeSquare.beta_complement_of_isPreconnected hcode hI ?_ hg hg0 he)
      hnext (fun a ha => ?_) (fun p hp => ?_) fun a => hpos _ (codeCorner_subset hP _ (hq a))
    · rw [← compl_eq_univ_sdiff, hA]
      exact H.connected.1.isPreconnected
    · rw [← compl_eq_univ_sdiff, hB]
      have hd : Dense ({H.puncture} : Set H.Surface)ᶜ :=
        dense_compl_singleton_iff_not_open.2 fun ho => not_isOpen_singleton (0 : ℂ) (by
          simpa [H.endChart_spec.2.1] using H.endChart.isOpen_image_of_subset_source ho
            (singleton_subset_iff.2 H.endChart_spec.1))
      refine H.connected.2.isPreconnected.subset_closure
        (compl_subset_compl.2 subset_union_right) ?_
      rw [compl_union, inter_comm]
      exact hd.open_subset_closure_inter (isClosed_betaSet H).isOpen_compl
    · exact (hval a w ((hP₀' a).1 ha) w ((mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.1 ⟨_, (hP₀' a).1 ha (hq a)⟩)))).symm.trans hw0
    · obtain ⟨x, hx⟩ : ∃ x, e p = some x := Option.ne_none_iff_exists'.1
        fun h => hp (e.injective (h.trans (e.apply_symm_apply none).symm))
      have h := halt x x.2 (CornerChart.onUniv (codeChart hP (some x)))
        (isCrossingChart_codeChart hP x) (fun j => q (p, j)) fun j => by
          rw [cornerSet_onUniv]
          simpa only [hx] using hq (p, j)
      rw [CodeDarts.sum_zmod_four] at h
      simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at h
      linarith
  by_cases hwy : w ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y
  · exact ((hconst y hy w hwy).symm.trans hw0)
  · obtain ⟨-, a, ha⟩ := hregion hy hwy
    exact (hval a y ha y (mem_connectedComponentIn hy)).trans (congrFun hf a)

/-- **A nice bordered diagram with boundary of genus one is admissible.** -/
theorem isAdmissible_of_isNiceBordered {Z : PointedMatchedCircle 1}
    (H : AnalyticBorderedDiagram Z) (hnice : Gluing.IsNiceBordered H) : H.IsAdmissible := by
  obtain ⟨e, he⟩ := exists_matching_eq_torusCircle Z
  have hA := alphaSet_relabelArcs H e he
  have hnice' : Gluing.IsNiceBordered (relabelArcs H e he) := by
    rw [Gluing.IsNiceBordered, hA]
    exact hnice
  intro n hn hpos
  have h := isAdmissible_of_isNiceBordered_torus _ hnice' n (by
    show Manifold3.IsPeriodicDomain univ (relabelArcs H e he).alphaSet H.betaSet H.baseRay n
    rw [hA]
    exact hn) (by rw [hA]; exact hpos)
  rw [hA] at h
  exact h

end FloerTheory.BorderedUniqueness

end
