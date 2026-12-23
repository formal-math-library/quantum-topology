/-
Moves of pointed diagrams keep the span of the circles.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.Topology.FinitePuncture

/-!
# Moves keep spanned diagrams spanned

A stabilisation comes with the map that collapses the two new circles to the point of the
connected sum.  A loop of the old surface is homotopic to one that avoids the point, so comes
from the new surface.  A class of the new surface without degree on the two new circles comes
from the old surface, and the two circles have dual classes, cut out by the chart of their
cross.  So the circles span before a stabilisation exactly when they span after it, and every
move keeps the span.

## Main results

* `FloerAnalysis.PointedDiagram.IsStabilisation.isSpanned_iff`: stabilisations.
* `FloerAnalysis.PointedDiagram.IsMove.isSpanned`: moves.
-/

open Set Function Topology Bruschlinsky HeegaardFloer Filter
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

section Collapse

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism from a compact space without a point extends backwards to the collapse of
what its target omits. -/
theorem exists_collapse [CompactSpace Y] [T2Space X] (f : OpenPartialHomeomorph Y X) {p : Y}
    (hs : f.source = {p}ᶜ) :
    ∃ κ : C(X, Y), (∀ x ∈ f.target, κ x = f.symm x) ∧ ∀ x ∉ f.target, κ x = p := by
  classical
  let g : X → Y := fun x => if x ∈ f.target then f.symm x else p
  have hin : ∀ x ∈ f.target, g x = f.symm x := fun x hx => if_pos hx
  have hout : ∀ x ∉ f.target, g x = p := fun x hx => if_neg hx
  refine ⟨⟨g, continuous_iff_continuousAt.2 fun x => ?_⟩, hin, hout⟩
  by_cases hx : x ∈ f.target
  · exact (f.continuousAt_symm hx).congr_of_eventuallyEq
      (eventually_of_mem (f.open_target.mem_nhds hx) hin)
  · rw [ContinuousAt, hout x hx]
    refine tendsto_nhds.2 fun N hN hpN => ?_
    have hsub : Nᶜ ⊆ f.source := fun y hy => hs ▸ fun h => hy (h ▸ hpN)
    refine mem_of_superset ((hN.isClosed_compl.isCompact.image_of_continuousOn
      (f.continuousOn.mono hsub)).isClosed.isOpen_compl.mem_nhds ?_) fun y hy => ?_
    · rintro ⟨y, hy, rfl⟩
      exact hx (f.map_source (hsub hy))
    · by_cases hyt : y ∈ f.target
      · by_contra h
        exact hy ⟨f.symm y, fun hN' => h (show g y ∈ N from (hin y hyt).symm ▸ hN'),
          f.right_inv hyt⟩
      · exact show g y ∈ N from (hout y hyt).symm ▸ hpN

/-- A class with a logarithm on a closed set comes from the space in which the set is collapsed
to a point. -/
theorem exists_pullback_eq [CompactSpace X] [T2Space Y] (κ : C(X, Y)) (hκ : Surjective κ)
    (A : Set X) (hinj : ∀ x x', κ x = κ x' → x = x' ∨ x ∈ A ∧ x' ∈ A) (u : C(X, Circle))
    (L : C(X, ℝ)) (hL : ∀ x ∈ A, u x = Circle.exp (L x)) : ∃ k, pullback κ k = cls u := by
  let u' : C(X, Circle) := ⟨fun x => u x / Circle.exp (L x),
    u.continuous.div' (Circle.exp.continuous.comp L.continuous)⟩
  have hfac : FactorsThrough u' κ := fun x x' h => by
    rcases hinj x x' h with rfl | ⟨h1, h2⟩
    · rfl
    · simp [u', hL x h1, hL x' h2]
  have hq : IsQuotientMap κ := κ.continuous.isClosedMap.isQuotientMap κ.continuous hκ
  refine ⟨cls (hq.lift u' hfac), ?_⟩
  rw [pullback_cls, hq.lift_comp u' hfac]
  exact (cls_eq_cls_iff.2 ⟨L, fun x => by simp [u']⟩).symm

/-- A map without degree on two circles that meet in one point has a logarithm on both. -/
theorem exists_log_union [T2Space X] [NormalSpace X] {a b : C(Circle, X)} (ha : Injective a)
    (hb : Injective b) {c : X} (hc : range a ∩ range b = {c}) {u : C(X, Circle)}
    (hua : Circle.degree (u.comp a) = 0) (hub : Circle.degree (u.comp b) = 0) :
    ∃ L : C(X, ℝ), ∀ x ∈ range a ∪ range b, u x = Circle.exp (L x) := by
  classical
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hua
  obtain ⟨ψ, hψ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hub
  obtain ⟨La, hLa⟩ := φ.exists_extension (a.continuous.isClosedEmbedding ha)
  obtain ⟨Lb, hLb⟩ := ψ.exists_extension (b.continuous.isClosedEmbedding hb)
  have hA : ∀ x ∈ range a, u x = Circle.exp (La x) := by
    rintro _ ⟨z, rfl⟩
    exact (hφ z).trans (congrArg Circle.exp (ContinuousMap.congr_fun hLa z).symm)
  have hB : ∀ x ∈ range b, u x = Circle.exp (Lb x) := by
    rintro _ ⟨z, rfl⟩
    exact (hψ z).trans (congrArg Circle.exp (ContinuousMap.congr_fun hLb z).symm)
  have hcab : c ∈ range a ∩ range b := hc.ge rfl
  have hexp : Circle.exp (La c - Lb c) = 1 := by
    rw [Circle.exp_sub, ← hA c hcab.1, ← hB c hcab.2, div_self']
  let g : X → ℝ := fun x => if x ∈ range a then La x else Lb x + (La c - Lb c)
  have hga : EqOn g La (range a) := fun x hx => if_pos hx
  have hgb : EqOn g (fun x => Lb x + (La c - Lb c)) (range b) := fun x hx => by
    by_cases h : x ∈ range a
    · obtain rfl : x = c := hc.le ⟨h, hx⟩
      show g x = _
      rw [hga h]
      ring
    · exact if_neg h
  have hca : IsClosed (range a) := (isCompact_range a.continuous).isClosed
  have hcb : IsClosed (range b) := (isCompact_range b.continuous).isClosed
  have hg : ContinuousOn g (range a ∪ range b) :=
    (La.continuous.continuousOn.congr hga).union_of_isClosed
      ((Lb.continuous.add continuous_const).continuousOn.congr hgb) hca hcb
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (hca.union hcb) ⟨_, hg.domRestrict⟩
  refine ⟨L, fun x hx => ?_⟩
  have hLx : L x = g x := ContinuousMap.congr_fun hL ⟨x, hx⟩
  rcases hx with hx | hx
  · rw [hLx, hga hx, hA x hx]
  · rw [hLx, hgb hx, hB x hx, Circle.exp_add, hexp, mul_one]

/-- The circle winds once about itself with all of it but a short arc about `1` at one point. -/
theorem exists_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(Circle, Circle), h 1 = 1 ∧ Circle.degree h = 1 ∧
      ∀ q : Circle, ε ≤ ‖(q : ℂ) - 1‖ → h q = Circle.exp π := by
  set η := min ε 1
  have hη : 0 < η := lt_min hε one_pos
  let k : ℝ → ℝ := fun t => π * max (-1) (min 1 (t / η))
  have hk : Continuous k := by fun_prop
  have hhi : ∀ t, η ≤ t → k t = π := fun t ht => by
    simp [k, min_eq_left ((one_le_div hη).2 ht)]
  have hlo : ∀ t, t ≤ -η → k t = -π := fun t ht => by
    have h1 : t / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
    simp only [k]
    rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1, mul_neg_one]
  have hneg : Circle.exp (-π) = Circle.exp π :=
    Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  let f : Circle → Circle := fun q => Circle.exp (k (q : ℂ).arg)
  have hfar : ∀ q : Circle, η ≤ |(q : ℂ).arg| → f q = Circle.exp π := fun q hq => by
    rcases le_abs'.1 hq with h | h
    · simp [f, hlo _ h, hneg]
    · simp [f, hhi _ h]
  have hleft : ∀ q : Circle, (q : ℂ).re < 0 → f q = Circle.exp π := fun q hq => hfar q <| by
    have h1 : π / 2 < |(q : ℂ).arg| :=
      not_le.1 fun h => hq.not_ge (Complex.abs_arg_le_pi_div_two_iff.1 h)
    linarith [min_le_right ε 1, Real.two_le_pi]
  have hf : Continuous f := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : (q : ℂ) ∈ Complex.slitPlane
    · exact (Circle.exp.continuous.comp hk).continuousAt.comp
        ((Complex.continuousAt_arg hq).comp continuous_subtype_val.continuousAt)
    · have hre : (q : ℂ).re < 0 := by
        simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hq
        refine lt_of_le_of_ne hq.1 fun h0 => Circle.coe_ne_zero q (Complex.ext h0 hq.2)
      refine continuousAt_const.congr_of_eventuallyEq
        (eventually_of_mem ?_ fun x hx => hleft x hx)
      exact (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val)
        continuous_const).mem_nhds hre
  refine ⟨⟨f, hf⟩, by simp [f, k], ?_, fun q hq => hfar q ((min_le_left _ _).trans ?_)⟩
  · obtain ⟨H, hH⟩ := Circle.exists_lift ⟨f, hf⟩
    have : PreconnectedSpace (Icc (-π) π) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have : Nonempty (Icc (-π) π) := ⟨⟨0, by simp [Real.pi_pos.le]⟩⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (-π) π)
      (F := fun t => H t) (G := fun t => k t) (by fun_prop) (by fun_prop) fun t => by
        rw [hH]
        show f (Circle.exp t) = _
        rcases t.2.1.lt_or_eq with h | h
        · simp only [f]
          rw [Circle.arg_exp h t.2.2]
        · have h1 : η ≤ π := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
          rw [← h, hneg, hlo _ (by linarith), hneg]
          simp only [f]
          rw [Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl, hhi _ h1]
    refine Circle.degree_eq_of_lift H.continuous hH (t := -π) ?_
    have h1 := hm ⟨π, by simp [Real.pi_pos.le]⟩
    have h2 := hm ⟨-π, by simp [Real.pi_pos.le]⟩
    have h3 : η ≤ π := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
    simp only [hhi _ h3, hlo _ (neg_le_neg h3)] at h1 h2
    rw [show -π + 2 * π = π by ring, h1, h2]
    push_cast
    ring
  · refine hq.trans ?_
    conv_lhs => rw [← Circle.exp_arg q, Circle.coe_exp, mul_comm]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

/-- A map to the circle near a circle, one exactly on it and injective along a second circle,
gives a class of degree zero along the first and one along the second, up to sign. -/
theorem exists_dual [CompactSpace X] [T2Space X] {U : Set X} (hU : IsOpen U) {G : X → Circle}
    (hG : ContinuousOn G U) (a b : C(Circle, X)) (haU : range a ⊆ U) (hbU : range b ⊆ U)
    (hone : ∀ x ∈ U, G x = 1 ↔ x ∈ range a) (hinj : Injective (G ∘ b)) :
    ∃ v : H1 X, degree a v = 0 ∧ degree b v = 1 := by
  classical
  obtain ⟨K, hK, haK, hKU⟩ := exists_compact_between (isCompact_range a.continuous) hU haU
  set C := frontier K ∪ (range b \ interior K)
  have hC : IsCompact C :=
    (isClosed_frontier.union ((isCompact_range b.continuous).isClosed.sdiff isOpen_interior))
      |>.isCompact
  have hCU : C ⊆ U := union_subset (hK.isClosed.frontier_subset.trans hKU) (sdiff_subset.trans hbU)
  have hCa : ∀ x ∈ C, x ∉ range a := fun x hx hxa =>
    hx.elim (fun h => h.2 (haK hxa)) fun h => h.2 (haK hxa)
  have hcont : ContinuousOn (fun x => ‖(G x : ℂ) - 1‖) C :=
    ((continuous_subtype_val.comp_continuousOn (hG.mono hCU)).sub continuousOn_const).norm
  obtain ⟨ε, hε, hεC⟩ := hC.exists_forall_le' hcont (a := 0) fun x hx => by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hCa x hx ((hone x (hCU hx)).1 ?_))
    exact Subtype.ext h
  obtain ⟨h, h1, hdeg, hfar⟩ := exists_squeeze hε
  have hu : Continuous (K.piecewise (h ∘ G) fun _ => Circle.exp π) :=
    continuous_piecewise (fun x hx => hfar _ (hεC x (Or.inl hx)))
      (h.continuous.comp_continuousOn (hG.mono (hK.isClosed.closure_eq.symm ▸ hKU)))
      continuousOn_const
  set u : C(X, Circle) := ⟨_, hu⟩
  have hua : u.comp a = ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => by
    show K.piecewise (h ∘ G) (fun _ => Circle.exp π) (a z) = 1
    rw [K.piecewise_eq_of_mem _ _ (interior_subset (haK (mem_range_self z)))]
    show h (G (a z)) = 1
    rw [(hone _ (haU (mem_range_self z))).2 (mem_range_self z), h1]
  let g : C(Circle, Circle) := ⟨G ∘ b, hG.comp_continuous b.continuous fun z => hbU ⟨z, rfl⟩⟩
  have hub : u.comp b = h.comp g := ContinuousMap.ext fun z => by
    show K.piecewise (h ∘ G) (fun _ => Circle.exp π) (b z) = h (G (b z))
    by_cases hz : b z ∈ interior K
    · exact piecewise_eq_of_mem _ _ _ (interior_subset hz)
    · rw [hfar _ (hεC _ (Or.inr ⟨mem_range_self z, hz⟩))]
      by_cases hzK : b z ∈ K
      · rw [piecewise_eq_of_mem _ _ _ hzK]
        exact hfar _ (hεC _ (Or.inr ⟨mem_range_self z, hz⟩))
      · exact piecewise_eq_of_notMem _ _ _ hzK
  refine ⟨Circle.degree g • cls u, ?_, ?_⟩
  · rw [map_zsmul, degree_cls, hua, Circle.degree_const, smul_zero]
  · rw [map_zsmul, degree_cls, hub, Circle.degree_comp, hdeg, one_mul, smul_eq_mul]
    rcases Circle.degree_eq_one_or_neg_one_of_injective g hinj with e | e <;> rw [e] <;> norm_num

/-- A loop of a surface winds like the image of a loop of a space that maps onto the surface with
a continuous inverse off one point. -/
theorem exists_degree_comp_eq [ChartedSpace ℂ Y] [RiemannSurface Y] [Nonempty X]
    (κ : C(X, Y)) {f : Y → X} {p : Y} (hf : ContinuousOn f {p}ᶜ) (hκ : ∀ y, y ≠ p → κ (f y) = y)
    (c : C(Circle, Y)) : ∃ c' : C(Circle, X), degree c = degree (κ.comp c') := by
  by_cases hcp : ∀ z, c z = p
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨ContinuousMap.const Circle x, LinearMap.ext fun a => ?_⟩
    obtain ⟨u, rfl⟩ := cls_surjective a
    rw [degree_cls, degree_cls,
      show u.comp c = ContinuousMap.const Circle (u p) from
        ContinuousMap.ext fun z => congrArg u (hcp z),
      show u.comp (κ.comp (ContinuousMap.const Circle x)) =
        ContinuousMap.const Circle (u (κ x)) from rfl,
      Circle.degree_const, Circle.degree_const]
  · push Not at hcp
    obtain ⟨z₀, hz₀⟩ := hcp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z₀
    let γ : Path (c (Circle.exp θ)) (c (Circle.exp θ)) :=
      ⟨⟨fun s => c (Circle.exp (θ + 2 * π * s)), by fun_prop⟩, by simp, by
        simp [Circle.exp_add, Circle.exp_two_pi]⟩
    obtain ⟨e, hes, he0, -, -, -, -, -⟩ :=
      Stab.exists_planeParametrisation (p := p) (W := univ) Filter.univ_mem
    have hemb : IsOpenEmbedding e := e.isOpenEmbedding hes
    obtain ⟨γ', hγ', hγp⟩ := γ.exists_homotopic_avoid (D := {p}) isClosed_singleton
      (V := fun _ => range e) (fun _ => hemb.isOpen_range) (fun d => ⟨0, he0.trans d.2.symm⟩)
      (fun d d' hne => absurd (Subtype.ext (d.2.trans d'.2.symm)) hne)
      (fun _ => by
        rw [← image_univ, hemb.isEmbedding.isSimplyConnected_image]
        have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
        exact SimplyConnectedSpace.ofContractible _)
      (fun d => by
        have : range e \ {(d : Y)} = e '' {0}ᶜ := by
          rw [compl_eq_univ_sdiff, image_sdiff hemb.injective, image_univ, image_singleton, he0,
            show (d : Y) = p from d.2]
        rw [this]
        exact (isPathConnected_compl_singleton_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num) 0).image hemb.continuous) hz₀ hz₀
    let γ'' : Path (f (c (Circle.exp θ))) (f (c (Circle.exp θ))) :=
      ⟨⟨fun s => f (γ' s), hf.comp_continuous γ'.continuous hγp⟩, by simp, by simp⟩
    obtain ⟨c', hc'⟩ := Joined.exists_circle_degree γ''
    refine ⟨c', LinearMap.ext fun a => ?_⟩
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨H, hH⟩ := Circle.exists_lift (u.comp c)
    obtain ⟨L, hL⟩ := Circle.exists_angle u γ'
    have h1 : Circle.displacement u γ = Circle.degree (u.comp c) := by
      rw [Circle.displacement_eq u γ ⟨fun s => H (θ + 2 * π * s), by fun_prop⟩ fun s => hH _]
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
        add_zero, Circle.lift_add_two_pi H.continuous hH]
      field_simp
      ring
    have h2 : Circle.displacement (u.comp κ) γ'' = Circle.displacement u γ' := by
      rw [Circle.displacement_eq u γ' L hL, Circle.displacement_eq (u.comp κ) γ'' L fun s => ?_]
      exact (hL s).trans (congrArg u (hκ _ (hγp s)).symm)
    rw [degree_cls, degree_cls, ← ContinuousMap.comp_assoc]
    have h3 := hc' (u.comp κ)
    rw [h2, Circle.displacement_homotopic u hγ', h1] at h3
    exact_mod_cast h3

end Collapse

namespace PointedDiagram

open _root_.FloerAnalysis.PointedDiagram

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- The circles span after a stabilisation exactly when they span before it. -/
theorem IsStabilisation.isSpanned_iff (h : IsStabilisation D z D' z') :
    D'.IsSpanned ↔ D.IsSpanned := by
  obtain ⟨p, a, b, c₀, f, hp, hc₀, hsrc, htgt, -, -, -, hlow, hup, -, -⟩ := h
  set 𝒞 := range (range ∘ D.lower) ∪ range (range ∘ D.upper)
  set 𝒞' := range (range ∘ D'.lower) ∪ range (range ∘ D'.upper)
  let ca : C(Circle, D'.Surface) := ⟨D'.lower a, D'.isCurveFamily_lower.continuous a⟩
  let cb : C(Circle, D'.Surface) := ⟨D'.upper b, D'.isCurveFamily_upper.continuous b⟩
  have hA : IsEmbedding ca := (D'.lower_isSmoothEmbedding a).isEmbedding
  have hB : IsEmbedding cb := (D'.upper_isSmoothEmbedding b).isEmbedding
  obtain ⟨κ, hκt, hκo⟩ := exists_collapse f hsrc
  have hκf : ∀ y, y ≠ p → κ (f y) = y := fun y hy =>
    (hκt _ (f.map_source (hsrc ▸ hy))).trans (f.left_inv (hsrc ▸ hy))
  have hmem : ∀ s ∈ 𝒞, p ∉ s ∧ f '' s ∈ 𝒞' := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨fun h => hp (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩)))), Or.inl ?_⟩
      rw [hlow]
      exact mem_insert_of_mem _ ⟨i, range_comp f (D.lower i)⟩
    · refine ⟨fun h => hp (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩)))), Or.inr ?_⟩
      rw [hup]
      exact mem_insert_of_mem _ ⟨i, range_comp f (D.upper i)⟩
  have hmem' : ∀ s ∈ 𝒞', s = range ca ∨ s = range cb ∨ ∃ t ∈ 𝒞, s = f '' t := by
    rintro s (hs | hs)
    · rw [hlow] at hs
      exact hs.imp_right fun ⟨i, hi⟩ => Or.inr ⟨_, Or.inl ⟨i, rfl⟩, hi.symm.trans (range_comp f _)⟩
    · rw [hup] at hs
      exact Or.inr (hs.imp_right fun ⟨i, hi⟩ =>
        ⟨_, Or.inr ⟨i, rfl⟩, hi.symm.trans (range_comp f _)⟩)
  have hfs : ∀ t ∈ 𝒞, t ⊆ f.source := fun t ht y hy => hsrc ▸ fun h => (hmem t ht).1 (h ▸ hy)
  constructor
  · intro hs c
    obtain ⟨c', hc'⟩ := exists_degree_comp_eq κ (hsrc ▸ f.continuousOn) hκf c
    rw [hc', ← degree_comp_pullback]
    refine comp_pullback_mem κ (fun γ hγ hr => ?_) (hs c')
    have hcase : (∀ z, κ (γ z) = p) ∨ ∃ t ∈ 𝒞, range γ = f '' t := by
      rcases hmem' _ hr with e | e | e
      · exact Or.inl fun z => hκo _ (htgt ▸ not_not_intro (Or.inl (e.le ⟨z, rfl⟩)))
      · exact Or.inl fun z => hκo _ (htgt ▸ not_not_intro (Or.inr (e.le ⟨z, rfl⟩)))
      · exact Or.inr e
    rcases hcase with hconst | ⟨t, ht, e⟩
    · convert zero_mem (windingSpan 𝒞)
      refine LinearMap.ext fun k => ?_
      obtain ⟨u, rfl⟩ := cls_surjective k
      rw [degree_cls, show u.comp (κ.comp γ) = ContinuousMap.const Circle (u p) from
        ContinuousMap.ext fun z => congrArg u (hconst z), Circle.degree_const]
      rfl
    · have hγt : ∀ z, γ z ∈ f.target := fun z => by
        obtain ⟨y, hy, he⟩ := e.subset (mem_range_self z)
        exact he ▸ f.map_source (hfs t ht hy)
      have hr' : range (κ.comp γ) = t := by
        rw [ContinuousMap.coe_comp, range_comp, e, image_image]
        exact (image_congr fun y hy => hκf y fun h => (hmem t ht).1 (h ▸ hy)).trans (image_id t)
      refine degree_mem_windingSpan ((κ.comp γ).continuous.isClosedEmbedding
        fun z w hzw => hγ.injective ?_).isEmbedding (hr' ▸ ht)
      simp only [ContinuousMap.comp_apply, hκt _ (hγt z), hκt _ (hγt w)] at hzw
      exact f.symm.injOn (hγt z) (hγt w) hzw
  · intro hs c
    -- a combination of the new family with the same windings on the classes from below
    obtain ⟨L, hL, hLc⟩ : ∃ L ∈ windingSpan 𝒞',
        L.comp (pullback κ) = degree (κ.comp c) := by
      refine Submodule.mem_map.1 ((?_ : windingSpan 𝒞 ≤ (windingSpan 𝒞').map
        (LinearMap.lcomp ℤ ℤ (pullback κ))) (hs (κ.comp c)))
      refine Submodule.span_le.2 ?_
      rintro _ ⟨γ, hγ, hr, rfl⟩
      have hγp : ∀ z, γ z ≠ p := fun z h => (hmem _ hr).1 ⟨z, h⟩
      let fγ : C(Circle, D'.Surface) :=
        ⟨f ∘ γ, f.continuousOn.comp_continuous γ.continuous fun z => hsrc ▸ hγp z⟩
      have he : IsEmbedding fγ := (fγ.continuous.isClosedEmbedding fun z w hzw =>
        hγ.injective (f.injOn (hsrc ▸ hγp z) (hsrc ▸ hγp w) hzw)).isEmbedding
      refine ⟨degree fγ, degree_mem_windingSpan he ?_, ?_⟩
      · exact range_comp f γ ▸ (hmem _ hr).2
      · show (degree fγ).comp (pullback κ) = _
        rw [degree_comp_pullback]
        exact congrArg degree (ContinuousMap.ext fun z => hκf _ (hγp z))
    -- the two dual classes
    have := SmoothEmbedding.isManifold_real D'.Surface
    obtain ⟨⟨sa, hsa⟩, tb, htb⟩ : c₀ ∈ range ca ∧ c₀ ∈ range cb := hc₀.ge rfl
    obtain ⟨Φ, hΦs, -, -, -, -, hΦa, hΦb⟩ := Stab.exists_crossChart (a := ca) (b := cb)
      ⟨fun _ => hA.injective, fun i j h => absurd (Subsingleton.elim i j) h,
        fun _ => D'.isCurveFamily_lower.contMDiff a,
        fun _ => D'.isCurveFamily_lower.velocity_ne_zero a⟩
      ⟨fun _ => hB.injective, fun i j h => absurd (Subsingleton.elim i j) h,
        fun _ => D'.isCurveFamily_upper.contMDiff b,
        fun _ => D'.isCurveFamily_upper.velocity_ne_zero b⟩
      ((D'.lower_isSmoothEmbedding a).contMDiff.comp contMDiff_circleExp)
      ((D'.upper_isSmoothEmbedding b).contMDiff.comp contMDiff_circleExp)
      (hsa.trans htb.symm) (hsa ▸ hc₀) (D'.transverse _ _ _ _ (hsa.trans htb.symm))
    have hsa' : range ca ⊆ Φ.source := subset_union_left.trans hΦs
    have hsb' : range cb ⊆ Φ.source := subset_union_right.trans hΦs
    have hone : ∀ (s : Set D'.Surface) (P : AngleTorus → Prop), s ⊆ Φ.source →
        Φ '' s = {q | P q} → ∀ x ∈ Φ.source, P (Φ x) ↔ x ∈ s := fun s P hs he x hx => by
      refine ⟨fun h => ?_, fun h => he.le (mem_image_of_mem Φ h)⟩
      obtain ⟨y, hy, hxy⟩ := he.ge h
      exact Φ.injOn (hs hy) hx hxy ▸ hy
    have hΦi : ∀ γ : C(Circle, D'.Surface), IsEmbedding γ → range γ ⊆ Φ.source →
        Injective (Φ ∘ γ) := fun γ hγ hs z w h =>
      hγ.injective (Φ.injOn (hs ⟨z, rfl⟩) (hs ⟨w, rfl⟩) h)
    obtain ⟨vb, hab, hbb⟩ := exists_dual Φ.open_source (G := fun x => (Φ x).2)
      (AngleTorus.continuous_snd.comp_continuousOn Φ.continuousOn) ca cb hsa' hsb'
      (hone _ (fun q => q.2 = 1) hsa' hΦa) fun z w h => hΦi cb hB hsb' (Prod.ext
        ((hΦb.le ⟨_, mem_range_self z, rfl⟩ : (Φ (cb z)).1 = 1).trans
          (hΦb.le ⟨_, mem_range_self w, rfl⟩ : (Φ (cb w)).1 = 1).symm) h)
    obtain ⟨va, hba, haa⟩ := exists_dual Φ.open_source (G := fun x => (Φ x).1)
      (AngleTorus.continuous_fst.comp_continuousOn Φ.continuousOn) cb ca hsb' hsa'
      (hone _ (fun q => q.1 = 1) hsb' hΦb) fun z w h => hΦi ca hA hsa' (Prod.ext h
        ((hΦa.le ⟨_, mem_range_self z, rfl⟩ : (Φ (ca z)).2 = 1).trans
          (hΦa.le ⟨_, mem_range_self w, rfl⟩ : (Φ (ca w)).2 = 1).symm))
    -- the difference sees only the degrees along the two new circles
    set M := degree c - L
    have hM : M = M va • degree ca + M vb • degree cb := by
      refine LinearMap.ext fun k => ?_
      obtain ⟨u, hu⟩ := cls_surjective (k - degree ca k • va - degree cb k • vb)
      have hua : Circle.degree (u.comp ca) = 0 := by
        rw [← degree_cls, hu]
        simp [haa, hab]
      have hub : Circle.degree (u.comp cb) = 0 := by
        rw [← degree_cls, hu]
        simp [hba, hbb]
      obtain ⟨L₀, hL₀⟩ := exists_log_union hA.injective hB.injective hc₀ hua hub
      have hsurj : Surjective κ := fun y => by
        by_cases hy : y = p
        · exact ⟨c₀, hy ▸ hκo _ (htgt ▸ not_not_intro (Or.inl (hc₀.ge rfl).1))⟩
        · exact ⟨f y, hκf y hy⟩
      obtain ⟨k₀, hk₀⟩ := exists_pullback_eq κ hsurj (range ca ∪ range cb) (fun x x' hxx => by
        have hne : ∀ x ∈ f.target, κ x ≠ p := fun x hx => hκt x hx ▸ by
          simpa [hsrc] using f.map_target hx
        have htgt' : ∀ x, x ∈ f.target ↔ x ∉ range ca ∪ range cb := fun x => by rw [htgt]; rfl
        by_cases hx : x ∈ f.target <;> by_cases hx' : x' ∈ f.target
        · rw [hκt x hx, hκt x' hx'] at hxx
          exact Or.inl (f.symm.injOn hx hx' hxx)
        · exact absurd (hxx.trans (hκo x' hx')) (hne x hx)
        · exact absurd (hxx.symm.trans (hκo x hx)) (hne x' hx')
        · exact Or.inr ⟨not_not.1 (mt (htgt' x).2 hx), not_not.1 (mt (htgt' x').2 hx')⟩) u L₀ hL₀
      have h0 : M (cls u) = 0 := by
        rw [← hk₀]
        show degree c (pullback κ k₀) - L (pullback κ k₀) = 0
        rw [degree_pullback, ← LinearMap.congr_fun hLc k₀]
        exact sub_self _
      rw [hu, map_sub, map_sub, map_zsmul, map_zsmul] at h0
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0 ⊢
      linarith [mul_comm (M va) (degree ca k), mul_comm (M vb) (degree cb k)]
    rw [show degree c = L + M from (add_sub_cancel L (degree c)).symm, hM]
    exact add_mem hL (add_mem
      (Submodule.smul_mem _ _ (degree_mem_windingSpan hA (Or.inl ⟨a, rfl⟩)))
      (Submodule.smul_mem _ _ (degree_mem_windingSpan hB (Or.inr ⟨b, rfl⟩))))

/-- **Moves keep the span.**  A move from a diagram whose circles span leads to one whose circles
span. -/
theorem IsMove.isSpanned (h : IsMove D z D' z') (hs : D.IsSpanned) : D'.IsSpanned := by
  have key : ∀ e : D.Surface ≃ₜ D'.Surface,
      (∀ γ : C(Circle, D'.Surface), IsEmbedding γ →
        range γ ∈ range (fun i => range (e ∘ D.lower i)) →
          degree γ ∈ windingSpan (range (range ∘ D'.lower))) →
      (∀ γ : C(Circle, D'.Surface), IsEmbedding γ →
        range γ ∈ range (fun i => range (e ∘ D.upper i)) →
          degree γ ∈ windingSpan (range (range ∘ D'.upper))) → D'.IsSpanned := by
    intro e hl hu
    refine hs.map e fun γ hγ hr => ?_
    have hr' : range ((e : C(D.Surface, D'.Surface)).comp γ) = e '' range γ := range_comp e γ
    have he : IsEmbedding ((e : C(D.Surface, D'.Surface)).comp γ) := e.isEmbedding.comp hγ
    rcases hr with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact windingSpan_mono subset_union_left
        (hl _ he ⟨i, by rw [hr', ← hi]; exact range_comp e _⟩)
    · exact windingSpan_mono subset_union_right
        (hu _ he ⟨i, by rw [hr', ← hi]; exact range_comp e _⟩)
  have same : ∀ {𝒞 𝒟 : Set (Set D'.Surface)}, 𝒞 = 𝒟 → ∀ γ : C(Circle, D'.Surface),
      IsEmbedding γ → range γ ∈ 𝒞 → degree γ ∈ windingSpan 𝒟 := fun h γ hγ hr =>
    degree_mem_windingSpan hγ (h ▸ hr)
  rcases h with ⟨e, he, -⟩ | ⟨e, -, -, hl, hu⟩ | ⟨e, -, -, hsl⟩ | h | h
  · exact key e.toHomeomorph (same he.2.1) (same he.2.2.1)
  · exact key e.toHomeomorph (fun γ hγ hr => hl.degree_mem_windingSpan hγ hr)
      fun γ hγ hr => hu.degree_mem_windingSpan hγ hr
  · rcases hsl with ⟨hl, hu⟩ | ⟨hu, hl⟩
    · exact key e.toHomeomorph (same hl) fun γ hγ hr => hu.degree_mem_windingSpan hγ hr
    · exact key e.toHomeomorph (fun γ hγ hr => hl.degree_mem_windingSpan hγ hr) (same hu)
  · exact h.isSpanned_iff.2 hs
  · exact h.isSpanned_iff.1 hs

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
