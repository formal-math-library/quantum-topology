import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.BlownUpMorse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.LowLevel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSphereOfCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Pieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.SpinCut

/-!
# The middle level of a blow-up at a saddle

On a blow-up the old singular value is regular, between the two new critical values.  Off the
exceptional sphere its level is the punctured singular level, and it meets the sphere in the
equator, so it is a filling of that level, with meridian `θ ↦ (θ/4, θ/4)` in the chart.  A
negative definite blow-up of a knot is cut there into two negative definite knots.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsBlowUp.exists_middleFilling`: the level
  as a filling.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsBlowUp.exists_middle`: the two knots and
  their common end. -/

open Set Function Filter Topology AlgebraicTopology

open scoped Manifold ContDiff

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite.Perturbation

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {S : Saddle W}
  {U : BordismB M N} {π : U.carrier → W.carrier} {c₁ c₂ : ℂ × ℂ → U.carrier}

namespace IsBlowUp

variable (h : IsBlowUp S U π c₁ c₂)

include h

/-- Off the exceptional sphere the new level is the old one. -/
theorem fn_eq_value_iff {τ : ℝ} (hτ : 0 < τ) {p : U.carrier} (hp : π p ≠ S.chart 0) :
    fn S π c₁ c₂ τ p = S.value ↔ S.fn.toFun (π p) = S.value := by
  by_cases hb : π p ∈ S.chart '' Metric.closedBall 0 1
  swap
  · rw [h.fn_of_notMem τ hb]
  obtain ⟨z, hz, hzp⟩ := hb
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [← hzp, S.fn_chart_eq_value_iff (hz.trans one_le_two)]
  rw [Prod.norm_def, max_le_iff] at hz
  have key : ∀ l u : ℂ, ∀ k : ℝ, k ≠ 0 → l ≠ 0 →
      (S.value + k * height τ (l, u) = S.value ↔ ‖l‖ = ‖l * u‖) := fun l u k hk hl => by
    rw [add_eq_left, mul_eq_zero, or_iff_right hk, height_eq_zero_iff hτ, norm_mul,
      left_eq_mul₀ (norm_ne_zero_iff.2 hl)]
  have : p ∈ range c₁ ∪ range c₂ := h.range_union.ge ⟨z, hzp⟩
  rcases this with ⟨⟨l, u⟩, rfl⟩ | ⟨⟨l, u⟩, rfl⟩
  · rw [h.map_left] at hzp hp
    obtain rfl := S.injective_chart hzp
    rw [h.fn_left_of_lt τ (x := (l, u)) (hz.1.trans one_le_two) (hz.2.trans one_le_two)]
    exact key l u _ S.scale_pos.ne' fun e => hp (by rw [e, zero_mul]; rfl)
  · rw [h.map_right] at hzp hp
    obtain rfl := S.injective_chart hzp
    rw [h.fn_right_of_lt τ (x := (l, u)) (hz.2.trans one_le_two) (hz.1.trans one_le_two)]
    exact (key l u _ (neg_ne_zero.2 S.scale_pos.ne') fun e => hp (by rw [e, zero_mul]; rfl)).trans
      eq_comm

/-- **The middle level is a filling** of the punctured singular level. -/
theorem exists_middleFilling {τ : ℝ} (hτ : 0 < τ) :
    ∃ F : TubeFilling {p : U.carrier // fn S π c₁ c₂ τ p = S.value} S.Punctured,
      ∀ θ : Circle, (F.meridian θ).1 =
        S.chart (((1 / 4 : ℝ) : ℂ) * θ, ((1 / 4 : ℝ) : ℂ) * θ) := by
  set A := {p : U.carrier // fn S π c₁ c₂ τ p = S.value}
  set Z := {x : W.carrier | S.fn.toFun x = S.value ∧ x ≠ S.chart 0}
  have hπc := h.contMDiff.continuous
  have hZ : IsHomeomorph (Z.restrictPreimage π) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hπc.restrictPreimage, hπc.isClosedMap.restrictPreimage Z, fun a b e => ?_, fun x => ?_⟩
    · exact Subtype.ext (h.injOn a.2.2 b.2.2 (congrArg Subtype.val e))
    · obtain ⟨p, hp⟩ := h.surjective x.1
      exact ⟨⟨p, show π p ∈ Z from hp.symm ▸ x.2⟩, Subtype.ext hp⟩
  let q : π ⁻¹' Z ≃ₜ S.Punctured := hZ.homeomorph _
  let j : π ⁻¹' Z → A := fun p => ⟨p.1, (h.fn_eq_value_iff hτ p.2.2).2 p.2.1⟩
  have hjr : range j = {a | π a.1 ≠ S.chart 0} := by
    refine Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨p, rfl⟩
      exact p.2.2
    · exact ⟨⟨a.1, (h.fn_eq_value_iff hτ ha).1 a.2, ha⟩, rfl⟩
  have hjc : Continuous j := continuous_subtype_val.subtype_mk _
  have hj : IsOpenEmbedding j :=
    ⟨IsEmbedding.of_comp (g := Subtype.val) hjc continuous_subtype_val IsEmbedding.subtypeVal, by
      rw [hjr]
      exact isClosed_singleton.isOpen_compl.preimage (hπc.comp continuous_subtype_val)⟩
  -- the tube
  set r : ℝ := Real.sqrt 2 / 4
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by norm_num)).2
    (by nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2])
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hσr : range σ = Metric.ball (0 : ℂ) r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) r,
      σ.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr]
  have hσ : IsOpenEmbedding σ :=
    σ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  set t : Circle × ℂ → ℂ × ℂ := fun p => (σ p.2, p.1)
  have hlvl : ∀ l u : ℂ, ‖l‖ < r → ‖u‖ < 2 →
      (fn S π c₁ c₂ τ (c₁ (l, u)) = S.value ↔ ‖u‖ = 1) := fun l u hl hu => by
    rw [h.fn_left_of_lt τ (show ‖l‖ ≤ 2 by linarith)
      (show ‖l * u‖ ≤ 2 by rw [norm_mul]; nlinarith [norm_nonneg l, norm_nonneg u]),
      add_eq_left, mul_eq_zero, or_iff_right S.scale_pos.ne', height_eq_zero_iff hτ]
  have hlt : ∀ w, ‖σ w‖ < r := fun w => mem_ball_zero_iff.1 (hσr.le (mem_range_self w))
  have ht : ∀ p, fn S π c₁ c₂ τ (c₁ (t p)) = S.value := fun p =>
    (hlvl _ _ (hlt _) (by rw [Circle.norm_coe]; norm_num)).2 (Circle.norm_coe _)
  let tube : C(Circle × ℂ, A) := ⟨fun p => ⟨c₁ (t p), ht p⟩,
    (h.isOpenEmbedding_left.continuous.comp ((hσ.continuous.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩
  have htube : IsOpenEmbedding tube := by
    refine ⟨IsEmbedding.of_comp (g := Subtype.val) tube.continuous continuous_subtype_val
      (h.isOpenEmbedding_left.isEmbedding.comp ((hσ.isEmbedding.prodMap
        IsEmbedding.subtypeVal).comp (Homeomorph.prodComm Circle ℂ).isEmbedding)), ?_⟩
    have hr' : range tube =
        Subtype.val ⁻¹' (c₁ '' {x : ℂ × ℂ | ‖x.1‖ < r ∧ ‖x.2‖ < 2}) := by
      refine Subset.antisymm ?_ fun a ha => ?_
      · rintro _ ⟨p, rfl⟩
        refine ⟨t p, ⟨hlt _, ?_⟩, rfl⟩
        show ‖((p.1 : Circle) : ℂ)‖ < 2
        rw [Circle.norm_coe]
        norm_num
      · obtain ⟨⟨l, u⟩, ⟨hl, hu⟩, hla⟩ := ha
        obtain ⟨w, hw⟩ := hσr.ge (mem_ball_zero_iff.2 hl)
        have hu1 : ‖u‖ = 1 := (hlvl l u hl hu).1 (by rw [hla]; exact a.2)
        refine ⟨(⟨u, mem_sphere_zero_iff_norm.2 hu1⟩, w), Subtype.ext ?_⟩
        show c₁ (σ w, u) = a.1
        rw [hw, hla]
    rw [hr']
    exact (h.isOpenEmbedding_left.isOpenMap _ ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))).preimage continuous_subtype_val
  set q₄ : ℂ := ((1 / 4 : ℝ) : ℂ)
  have hn : ∀ θ : Circle, ‖q₄ * θ‖ = 1 / 4 := fun θ => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hm : ∀ θ : Circle, S.chart (q₄ * θ, q₄ * θ) ∈ Z := fun θ => by
    refine ⟨(S.fn_chart_eq_value_iff ?_).2 rfl, fun e => ?_⟩
    · rw [Prod.norm_def]
      simp only [hn, max_self]
      norm_num
    · have h0 : ‖q₄ * θ‖ = ‖(0 : ℂ)‖ :=
        congrArg (fun z => ‖z.1‖) (S.injective_chart e)
      rw [hn, norm_zero] at h0
      norm_num at h0
  refine ⟨{
    tube := tube
    incl := ⟨j ∘ q.symm, hjc.comp q.symm.continuous⟩
    isOpenEmbedding_tube := htube
    isOpenEmbedding_incl := hj.comp q.symm.isOpenEmbedding
    range_incl := ?_
    meridian := ⟨fun θ => ⟨_, hm θ⟩,
      (S.isOpenEmbedding_chart.continuous.comp (by fun_prop)).subtype_mk _⟩
    incl_meridian := fun θ => ?_ }, fun θ => rfl⟩
  · show range (j ∘ q.symm) = _
    rw [q.symm.surjective.range_comp, hjr]
    ext a
    show π a.1 ≠ S.chart 0 ↔ a ∉ range fun z : Circle => tube (z, 0)
    refine not_congr ⟨fun ha => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := h.eq_of_map_eq_center ha
      obtain ⟨v, hv, hv'⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ a.1 = c₁ (0, v) := by
        have e := a.2
        rcases hu with hu | hu
        · rw [hu, h.fn_left_of_lt τ (by simp) (by simp), add_eq_left, mul_eq_zero,
            or_iff_right S.scale_pos.ne', height_eq_zero_iff hτ] at e
          exact ⟨u, e, hu⟩
        · rw [hu, h.fn_right_of_lt τ (by simp) (by simp), add_eq_left, mul_eq_zero,
            or_iff_right (neg_ne_zero.2 S.scale_pos.ne'), height_eq_zero_iff hτ] at e
          have h0 : u ≠ 0 := norm_ne_zero_iff.1 (e ▸ one_ne_zero)
          refine ⟨u⁻¹, by rw [norm_inv, e, inv_one], hu.trans ?_⟩
          rw [h.left_eq_right (x := (0, u⁻¹)) (inv_ne_zero h0), zero_mul, inv_inv]
      refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext ?_⟩
      show c₁ (σ 0, v) = a.1
      rw [show σ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _, hv']
    · rintro ⟨z, rfl⟩
      show π (c₁ (σ 0, z)) = _
      rw [show σ 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _, h.map_left, zero_mul]
      rfl
  · have hπ : π (c₁ (t (1, θ))) = S.chart (q₄ * θ, q₄ * θ) := by
      show π (c₁ (σ θ, ((1 : Circle) : ℂ))) = _
      rw [h.map_left, univBall_circle θ, Circle.coe_one, mul_one]
    refine Subtype.ext ?_
    show (q.symm ⟨_, hm θ⟩).1 = c₁ (t (1, θ))
    rw [show q.symm ⟨_, hm θ⟩ = ⟨c₁ (t (1, θ)), show π (c₁ (t (1, θ))) ∈ Z from hπ ▸ hm θ⟩ from
      q.symm_apply_eq.2 (Subtype.ext hπ.symm)]

/-- **The two knots of a blow-up.**  A negative definite blow-up at the saddle is cut along a
rational homology sphere that fills the punctured singular level into two negative definite
knots. -/
theorem exists_middle (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hU : IsNegativeDefinite U.orientation) :
    ∃ (L : BordismB.ClosedOrientedManifold 3) (U₁ : BordismB M L) (U₂ : BordismB L N),
      Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧
      ∃ F : TubeFilling L.carrier S.Punctured, ∀ θ : Circle, (F.meridian θ).1 =
        S.chart (((1 / 4 : ℝ) : ℂ) * θ, ((1 / 4 : ℝ) : ℂ) * θ) := by
  obtain ⟨τ₀, hτ₀, hsmall⟩ := exists_small
  obtain ⟨τ, hτ, hτlt, hτ'⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < τ₀ ∧ τ ≤ 1 / 6 :=
    ⟨min (τ₀ / 2) (1 / 6), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨G, hGf, hcrit, hidx, hv₁, hv₂⟩ := h.exists_morseFunction hτ hτ' (hsmall τ hτ hτlt)
  obtain ⟨hb₀, hb₁⟩ := S.value_bounds
  have hsτ : 0 < S.scale * τ := mul_pos S.scale_pos hτ
  have hreg : ∀ x, G.toFun x = S.value → ¬ Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) G.toFun x :=
    fun x e hx => by
      rcases hcrit.le hx with rfl | rfl
      · rw [hv₁] at e
        exact hsτ.ne' (by linarith)
      · rw [hv₂] at e
        exact hsτ.ne' (by linarith)
  obtain ⟨L, U₁, U₂, j₁, j₂, F₁, F₂, hglue, hr₁, hr₂, hC₁, hI₁, hC₂, hI₂⟩ :=
    G.exists_isGluing_of_regular (by linarith [S.scale_pos] : (0 : ℝ) < S.value)
      (by linarith [S.scale_pos]) hreg
  have hcrit' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) G.toFun x → x = c₁ 0 ∨ x = c₂ 0 :=
    fun x hx => hcrit.le hx
  have hF₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₁.toFun w →
      j₁ w = c₁ 0 ∧ Manifold.morseIndexB (𝓡∂ 4) F₁.toFun w = 2 := fun w hw => by
    obtain ⟨hc, -, hlt⟩ : j₁ w ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x} ∩
      {x | G.toFun x ∈ Ioo 0 S.value} := hC₁.le hw
    refine ⟨(hcrit' _ hc).resolve_right fun e => ?_, (hI₁ w hw).trans (hidx _ hc)⟩
    rw [e, hv₂] at hlt
    linarith
  have hF₂ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₂.toFun w →
      j₂ w = c₂ 0 ∧ Manifold.morseIndexB (𝓡∂ 4) F₂.toFun w = 2 := fun w hw => by
    obtain ⟨hc, hgt, -⟩ : j₂ w ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x} ∩
      {x | G.toFun x ∈ Ioo S.value 1} := hC₂.le hw
    refine ⟨(hcrit' _ hc).resolve_left fun e => ?_, (hI₂ w hw).trans (hidx _ hc)⟩
    rw [e, hv₁] at hgt
    linarith
  obtain ⟨w₁, hw₁⟩ : c₁ 0 ∈ range j₁ := by rw [hr₁]; show G.toFun _ ≤ _; rw [hv₁]; linarith
  obtain ⟨w₂, hw₂⟩ : c₂ 0 ∈ range j₂ := by rw [hr₂]; show _ ≤ G.toFun _; rw [hv₂]; linarith
  have h₁ : HasTwoHandles U₁ 1 := by
    refine ⟨F₁, fun w hw => (hF₁ w hw).2, ncard_eq_one.2 ⟨w₁, Subset.antisymm
      (fun w hw => hglue.injective_left ((hF₁ w hw).1.trans hw₁.symm))
      (singleton_subset_iff.2 (hC₁.ge ?_))⟩⟩
    rw [mem_preimage, hw₁]
    refine ⟨hcrit.ge (Or.inl rfl), ?_⟩
    show G.toFun _ ∈ Ioo _ _
    rw [hv₁]
    constructor <;> nlinarith [S.scale_pos]
  have h₂ : HasTwoHandles U₂ 1 := by
    refine ⟨F₂, fun w hw => (hF₂ w hw).2, ncard_eq_one.2 ⟨w₂, Subset.antisymm
      (fun w hw => hglue.injective_right ((hF₂ w hw).1.trans hw₂.symm))
      (singleton_subset_iff.2 (hC₂.ge ?_))⟩⟩
    rw [mem_preimage, hw₂]
    refine ⟨hcrit.ge (Or.inr rfl), ?_⟩
    show G.toFun _ ∈ Ioo _ _
    rw [hv₂]
    constructor <;> nlinarith [S.scale_pos]
  -- both pieces are connected to their ends and have no first cohomology
  have hu₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F₁.toFun w →
      2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F₁.toFun w := fun w hw => (hF₁ w hw).2.ge
  have down : ∀ {A B : BordismB.ClosedOrientedManifold 3} {V : BordismB A B}
      (F : BordismB.AdaptedMorseFunction V),
      (∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun w →
        Manifold.morseIndexB (𝓡∂ 4) F.toFun w = 2) →
      ∀ w : V.upsideDown.carrier,
        Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F.upsideDown.toFun w →
        2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F.upsideDown.toFun w := fun {A B V} F hF w hw => by
    have hw' := (Manifold.isCriticalPoint_const_sub_iff 1).1 hw
    have e : Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun w +
        Manifold.morseIndexB (𝓡∂ 4) F.toFun w = 4 := F.morseIndexB_upsideDown_add hw'
    have e' := hF w hw'
    show 2 ≤ Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun w
    omega
  have hd₁ := down F₁ fun w hw => (hF₁ w hw).2
  have := hM.subsingleton_singularCohomologyB_one
  have := hM.subsingleton_singularCohomologyB_two M.orientation
  have : Subsingleton (singularCohomologyB ℚ U₁.carrier ℚ 1) :=
    F₁.subsingleton_singularCohomologyB_one hu₁
  have : Subsingleton (singularCohomologyB ℚ N.reverse.carrier ℚ 1) :=
    hN.subsingleton_singularCohomologyB_one
  have : Subsingleton (singularCohomologyB ℚ U₂.carrier ℚ 1) :=
    F₂.upsideDown.subsingleton_singularCohomologyB_one (down F₂ fun w hw => (hF₂ w hw).2)
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hMp : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nonempty L.carrier := by
    obtain ⟨y₀⟩ := hMp.nonempty
    obtain ⟨y, -⟩ := F₁.upsideDown.exists_joined_inEnd hd₁ (U₁.inEnd y₀)
    exact ⟨y⟩
  have : PathConnectedSpace L.carrier := ⟨inferInstance, fun y y' => by
    obtain ⟨z, hz⟩ := F₁.exists_joined_inEnd hu₁ (U₁.outEnd y)
    obtain ⟨z', hz'⟩ := F₁.exists_joined_inEnd hu₁ (U₁.outEnd y')
    exact F₁.upsideDown.joined_of_joined_inEnd hd₁ (y := y) (y' := y')
      ((hz.symm.trans ((hMp.joined z z').map U₁.inEnd.continuous)).trans hz')⟩
  have : Subsingleton (singularCohomologyB ℚ L.carrier ℚ 1) :=
    subsingleton_singularCohomologyB_middle hglue hU
  have hL : Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier :=
    Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one
  obtain ⟨e⟩ := nonempty_homeomorph_level hglue hr₁ hr₂
  obtain ⟨F, hF⟩ := h.exists_middleFilling hτ
  exact ⟨L, U₁, U₂, hL, hasSpinCuts_of_isGluing hglue hM hL hN,
    isNegativeDefinite_left_of_subsingleton_one hglue hU hM hL, h₁,
    isNegativeDefinite_right_of_subsingleton_one hglue hU hL hN, h₂,
    F.map ((Homeomorph.setCongr (s := {p | fn S π c₁ c₂ τ p = S.value})
      (t := {p | G.toFun p = S.value}) (by rw [hGf])).trans e.symm) (Homeomorph.refl _), hF⟩

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
