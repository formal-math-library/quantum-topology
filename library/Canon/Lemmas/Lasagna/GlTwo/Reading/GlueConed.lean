/-
The coned surface of a glued reading, and sizes that serve.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Straighten
import Canon.Lemmas.Lasagna.GlTwo.Reading.Glue

/-!
# Glued readings give glued surfaces

The coned surface of a glued reading is that of the outer one with that of the inner one glued in,
co-orientation included, and over finite dimensional parameters all small sizes serve.

## Main results

* `Lasagna.GlTwo.exists_glueSize`: sizes exist.
* `Lasagna.GlTwo.exists_glueSize_bound`: over readings that stand still small constants serve.
* `Lasagna.GlTwo.GlueSize.isGlued`: the three coned surfaces are glued.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Finite ι₁]
  [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
  {D₁ : Lasagna.Diagram L₁ K} {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

/-- A size small enough for the cap and for the inner surface and cone points at a parameter. -/
def IsSmallSize (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) (p : P) (b : ℝ) : Prop :=
  b * 2 < Ψ₂.toConed.capOf p ∧
    (∀ z, (p, z) ∈ Ψ₁.dom → Ψ₁.toFun (p, z) ∈ D₁.surface.carrier → z.2 ≤ 1 →
      2 * b * max ‖z.1‖ 1 < Ψ₂.eta p / 4) ∧
    ∀ j, 2 * b * max ‖(Ψ₁.centre j p).1‖ 1 < Ψ₂.eta p / 4

/-- Near a parameter all sizes below some bound are small enough. -/
theorem exists_isSmallSize (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) (p₀ : P) :
    ∃ e > 0, ∀ᶠ p in 𝓝 p₀, ∀ b, 0 < b → b ≤ e → IsSmallSize Ψ₂ Ψ₁ p b := by
  have hcap := fun p => Ψ₂.toConed.capOf_pos p
  obtain ⟨U, hU, -, hR⟩ := Ψ₁.bounded' p₀
  obtain ⟨R, hR⟩ := hR 1
  obtain ⟨M, hM⟩ := Finite.exists_le fun j => ‖(Ψ₁.centre j p₀).1‖
  set m := max 1 (max R M) + 1 with hm'
  have hm : 0 < m := by positivity
  set e := min (Ψ₂.eta p₀ / (16 * m)) (Ψ₂.toConed.capOf p₀ / 4)
  have he : 0 < e :=
    lt_min (div_pos (Ψ₂.eta_pos' p₀) (by positivity)) (div_pos (hcap p₀) four_pos)
  refine ⟨e, he, ?_⟩
  have h1 : e * 16 * m ≤ Ψ₂.eta p₀ := by
    have := (le_div_iff₀ (show (0 : ℝ) < 16 * m by positivity)).1
      (min_le_left (Ψ₂.eta p₀ / (16 * m)) (Ψ₂.toConed.capOf p₀ / 4))
    linarith [mul_assoc e 16 m]
  have h2 : e * 4 ≤ Ψ₂.toConed.capOf p₀ := (le_div_iff₀ four_pos).1 (min_le_right _ _)
  have hE : ∀ᶠ p in 𝓝 p₀, e * 8 * m < Ψ₂.eta p :=
    Ψ₂.eta_continuous'.continuousAt.eventually_const_lt (by nlinarith [mul_pos he hm])
  have hC : ∀ᶠ p in 𝓝 p₀, e * 2 < Ψ₂.toConed.capOf p :=
    Ψ₂.toConed.continuous_capOf.continuousAt.eventually_const_lt (by linarith)
  have hc : ∀ᶠ p in 𝓝 p₀, ∀ j, ‖(Ψ₁.centre j p).1‖ < m := eventually_all.2 fun j =>
    (continuous_fst.comp
      (Ψ₁.centre_contDiff' j).continuous).norm.continuousAt.eventually_lt_const
      (((hM j).trans ((le_max_right R M).trans (le_max_right 1 _))).trans_lt
        (lt_add_one _))
  filter_upwards [hU, hE, hC, hc] with p hp hpE hpC hpc
  have key : ∀ a : ℝ, a ≤ m → 2 * e * max a 1 < Ψ₂.eta p / 4 := fun a ha => by
    nlinarith [max_le ha (show (1 : ℝ) ≤ m by linarith [le_max_left 1 (max R M)]),
      mul_le_mul_of_nonneg_left
        (max_le ha (show (1 : ℝ) ≤ m by linarith [le_max_left 1 (max R M)])) he.le]
  exact fun b _ hle => ⟨lt_of_le_of_lt (by linarith) hpC,
    fun z hz hS ht => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (key _ ((hR p hp z.2 ht z.1 hz hS).trans (by
        linarith [(le_max_left R M).trans (le_max_right 1 _)]))),
    fun j => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (key _ (hpc j).le)⟩

/-- The sizes of a ratio that keeps the inner surface above and of a size that is small enough. -/
def GlueSize.ofSmall (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) (b δ : P → ℝ)
    (hbs : ContDiff ℝ ∞ b) (hδs : ContDiff ℝ ∞ δ) (hb0 : ∀ p, 0 < b p)
    (hδ0 : ∀ p, 0 < δ p ∧ δ p ≤ 1)
    (habove : ∀ p z, (p, z) ∈ Ψ₁.dom → Ψ₁.toFun (p, z) ∈ D₁.surface.carrier → 0 < 1 + δ p * z.2)
    (hcentre : ∀ p j, 0 < 1 + δ p * (Ψ₁.centre j p).2)
    (hb : ∀ p, IsSmallSize Ψ₂ Ψ₁ p (b p)) : GlueSize Ψ₂ Ψ₁ where
  size := b
  ratio := δ
  size_contDiff' := hbs
  ratio_contDiff' := hδs
  size_pos' := hb0
  ratio_pos' := hδ0
  surface_above' := habove
  surface_near' p z hz hS ht :=
    (dist_glueMap_le (hb0 p) (hδ0 p).1 (hδ0 p).2 ht (habove p z hz hS)).trans_lt
      ((hb p).2.1 z hz hS ht)
  centre_near' p j :=
    (dist_glueMap_le (hb0 p) (hδ0 p).1 (hδ0 p).2
      (by linarith [Ψ₁.centre_add_neg' p j, Ψ₁.eta_pos' p]) (hcentre p j)).trans_lt ((hb p).2.2 j)
  size_lt' p := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith [(hδ0 p).2]) (hb0 p).le) (hb p).1

/-- **For readings that stand still and a given ratio all small constant sizes serve.** -/
theorem exists_glueSize_bound (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) (s₂ s₁ : P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (habove : ∀ z, (s₁, z) ∈ Ψ₁.dom → Ψ₁.toFun (s₁, z) ∈ D₁.surface.carrier → 0 < 1 + δ * z.2)
    (hcentre : ∀ j, 0 < 1 + δ * (Ψ₁.centre j s₁).2) :
    ∃ b₀ > 0, ∀ b, 0 < b → b ≤ b₀ →
      ∃ G : GlueSize (Ψ₂.comap (φ := fun _ : P => s₂) contDiff_const)
          (Ψ₁.comap (φ := fun _ : P => s₁) contDiff_const),
        G.size = (fun _ => b) ∧ G.ratio = fun _ => δ := by
  obtain ⟨e, he, h⟩ := exists_isSmallSize (Ψ₂.comap (φ := fun _ : P => s₂) contDiff_const)
    (Ψ₁.comap (φ := fun _ : P => s₁) contDiff_const) 0
  exact ⟨e, he, fun b hb hle => ⟨GlueSize.ofSmall _ _ _ _ contDiff_const contDiff_const
    (fun _ => hb) (fun _ => ⟨hδ, hδ1⟩) (fun _ => habove) (fun _ => hcentre)
    fun _ => h.self_of_nhds b hb hle, rfl, rfl⟩⟩

/-- **Sizes exist.** -/
theorem exists_glueSize [FiniteDimensional ℝ P] (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) :
    Nonempty (GlueSize Ψ₂ Ψ₁) := by
  obtain ⟨δ, hδs, hδ0, hδ⟩ := exists_contDiff_pos_below (P := P) (Q := fun p δ => δ ≤ 1 ∧
      (∀ z, (p, z) ∈ Ψ₁.dom → Ψ₁.toFun (p, z) ∈ D₁.surface.carrier → 0 < 1 + δ * z.2) ∧
      ∀ j, 0 < 1 + δ * (Ψ₁.centre j p).2)
    (fun p δ δ' h h0 hle => ⟨hle.trans h.1, fun z hz hS => by
        rcases le_or_gt 0 z.2 with ht | ht
        · positivity
        · nlinarith [h.2.1 z hz hS],
      fun j => by
        nlinarith [h.2.2 j, Ψ₁.centre_add_neg' p j, Ψ₁.eta_pos' p]⟩)
    (fun p₀ => by
      obtain ⟨U, hU, ⟨t₀, ht₀⟩, -⟩ := Ψ₁.bounded' p₀
      obtain ⟨M, hM⟩ := Finite.exists_le fun j => |(Ψ₁.centre j p₀).2|
      set m := max 0 (max |t₀| M) + 2
      have hm : 0 < m := by positivity
      refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
      have hc : ∀ᶠ p in 𝓝 p₀, ∀ j, -m < (Ψ₁.centre j p).2 := eventually_all.2 fun j =>
        (continuous_snd.comp (Ψ₁.centre_contDiff' j).continuous).continuousAt.eventually_const_lt
          (show -m < (Ψ₁.centre j p₀).2 by
            have hA : |(Ψ₁.centre j p₀).2| < m :=
              ((hM j).trans ((le_max_right |t₀| M).trans (le_max_right 0 _))).trans_lt
                (lt_add_of_pos_right _ two_pos)
            exact (abs_lt.1 hA).1)
      have key : ∀ t : ℝ, -m < t → 0 < 1 + m⁻¹ * t := fun t ht => by
        nlinarith [inv_mul_cancel₀ hm.ne', mul_lt_mul_of_pos_left ht (inv_pos.2 hm)]
      filter_upwards [hU, hc] with p hp hpc
      refine ⟨inv_le_one_of_one_le₀ (by linarith [le_max_left 0 (max |t₀| M)]),
        fun z hz hS => key _ ?_, fun j => key _ (hpc j)⟩
      by_contra h'
      exact ht₀ p hp z.2 (by linarith [neg_abs_le t₀,
        (le_max_left |t₀| M).trans (le_max_right 0 _)]) z.1 hz hS)
  obtain ⟨b, hbs, hb0, hb⟩ := exists_contDiff_pos_below (P := P) (Q := IsSmallSize Ψ₂ Ψ₁)
    (fun p b b' h h0 hle => ⟨lt_of_le_of_lt (by linarith) h.1,
      fun z hz hS ht => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (h.2.1 z hz hS ht),
      fun j => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (h.2.2 j)⟩)
    (fun p₀ => let ⟨e, he, h⟩ := exists_isSmallSize Ψ₂ Ψ₁ p₀
      ⟨e, he, h.mono fun _ hp => hp e he le_rfl⟩)
  exact ⟨GlueSize.ofSmall Ψ₂ Ψ₁ b δ hbs hδs hb0 (fun p => ⟨hδ0 p, (hδ p).1⟩)
    (fun p => (hδ p).2.1) (fun p => (hδ p).2.2) hb⟩

namespace GlueSize

variable {Ψ₂ : Reading P D₂} {Ψ₁ : Reading P D₁} (G : GlueSize Ψ₂ Ψ₁)
  (hio : ∀ p, Ψ₁.output p = Ψ₂.input none p)
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)

include hio in
theorem eventually_inner {q : P × (R3 × ℝ)} (hlt : G.fromCentre q < Ψ₂.eta q.1)
    (hq : G.OnInner q) : G.map =ᶠ[𝓝 q] G.innerMap := by
  rcases lt_or_ge (G.fromCentre q) (Ψ₂.eta q.1 / 2) with h' | h'
  · exact G.map_eventuallyEq_of_lt h'
  · have ht : 3 / 4 < (G.pull q).2.2 := by
      linarith [G.one_lt_of_onInner hq (by linarith [Ψ₂.eta_pos' q.1])]
    exact eventually_of_mem (isOpen_interior.mem_nhds (G.mem_interior_agreeSet hio hlt ht
      ((G.onInner_iff_onOuter hio hlt ht).1 hq)))
      fun _ h'' => (G.map_eq_of_mem_agreeSet (interior_subset h'')).1

/-- **The glued reading gives the glued surface.** -/
theorem isGlued :
    IsGlued (G.glue hio h).toConed Ψ₂.toConed Ψ₁.toConed G.size G.ratio where
  size_contDiff := G.size_contDiff'
  ratio_contDiff := G.ratio_contDiff'
  size_pos := G.size_pos'
  ratio_pos := G.ratio_pos'
  product p x s t hs ht :=
    (Ψ₁.mem_top' p (x, s) hs).trans (Ψ₁.mem_top' p (x, t) ht).symm
  centre_neg p j := Ψ₁.centre_add_neg' p j
  above q hq := G.surface_above' q.1.1 (q.2, q.1.2) hq.1 hq.2
  inner q hq ht := by
    have h' := G.surface_near' q.1.1 (q.2, q.1.2) hq.1 hq.2 ht
    show dist (glueMap (Ψ₂.centre none q.1.1) _ _ _) (Ψ₂.centre none q.1.1) < Ψ₂.eta q.1.1 / 2
    linarith [Ψ₂.eta_pos' q.1.1]
  centre_near p j := (G.centre_near' p j).trans (by linarith [Ψ₂.eta_pos' p] :
    Ψ₂.eta p / 4 < Ψ₂.eta p / 2)
  size_lt := G.size_lt'
  centre_inl _ _ := rfl
  centre_inr _ _ := rfl
  mem_inner p z hz := by
    change G.fromCentre (p, z) < Ψ₂.eta p at hz
    have hX : G.OnInner (p, z) ↔ ∃ w, timePoint p w ∈ Ψ₁.toConed.carrier ∧
        glueMap (Ψ₂.centre none p) (G.size p) (G.ratio p) w = z := by
      refine ⟨fun hi => ⟨(G.pull (p, z)).2, hi, congrArg Prod.snd (G.push_pull (p, z))⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      have e := G.pull_push (p, w)
      show G.pull (G.push (p, w)) ∈ _ ∧ Ψ₁.toFun (G.pull (G.push (p, w))) ∈ _
      rw [e]
      exact hw
    refine Iff.trans (G.mem_glue_iff hio h (p, z)) (Iff.trans ?_ hX)
    rcases lt_or_ge (G.fromCentre (p, z)) (Ψ₂.eta p / 2) with h' | h'
    · rw [or_iff_left fun hh => (not_lt.2 hh.1) h', and_iff_right h']
    · rw [or_iff_right fun hh => (not_lt.2 h') hh.1, and_iff_right h']
      have hη := Ψ₂.eta_pos' p
      exact ⟨fun ho => (G.onInner_iff_onOuter hio hz
          (by linarith [G.one_lt_of_onOuter ho (show Ψ₂.eta p / 4 ≤ _ by linarith) hz])).2 ho,
        fun hi => (G.onInner_iff_onOuter hio hz
          (by linarith [G.one_lt_of_onInner hi (show Ψ₂.eta p / 4 ≤ _ by linarith)])).1 hi⟩
  mem_outer p z hz := by
    change Ψ₂.eta p / 2 ≤ G.fromCentre (p, z) at hz
    refine Iff.trans (G.mem_glue_iff hio h (p, z)) ?_
    rw [or_iff_right fun hh => (not_lt.2 hz) hh.1, and_iff_right hz]
    exact Iff.rfl
  compatible_inner := by
    rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ q ⟨hd, hS⟩ ⟨-, hU'⟩ ⟨hdX, hU⟩
      hlt u v hu hv
    obtain ⟨U₀, hU₀, hU₀c, hs, -, hdet⟩ := det_fderiv_ball_pos (D₂.ball none)
    have hx : (G.pull (G.push (Reading.spacePoint q))) = Reading.spacePoint q := G.pull_push _
    have hi : G.OnInner (G.push (Reading.spacePoint q)) := by
      rw [OnInner, hx]
      exact ⟨hd, hS⟩
    have hev := G.eventually_inner hio (q := G.push (Reading.spacePoint q)) hlt hi
    have hy : Ψ₁.toFun (Reading.spacePoint q) ∈ U₀ := hU₀c (Ψ₁.mem_region' _ hd).1
    have hyU : (D₂.ball none).toFun (Ψ₁.toFun (Reading.spacePoint q)) ∈ U := by
      have h1 : G.map (G.push (Reading.spacePoint q)) ∈ U := hU
      rwa [hev.eq_of_nhds, innerMap, hx] at h1
    have hK := (((hg.contDiffOn.comp (hs.mono inter_subset_left) fun _ hy => hy.2).contDiffAt
      (hs.continuousOn.isOpen_inter_preimage hU₀ hg.isOpen |>.mem_nhds ⟨hy, hyU⟩)).differentiableAt
      (n := ∞) (by simp)).hasFDerivAt
    have hΨ := ((Ψ₁.contDiffOn'.contDiffAt (Ψ₁.isOpen_dom'.mem_nhds hd)).differentiableAt
      (n := ∞) (by simp)).hasFDerivAt
    have hF := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp
      (q.2, q.1.2) (hK.comp (q.2, q.1.2) (hΨ.comp (q.2, q.1.2)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 (q.2, q.1.2))))
    have heq : (fun w : R3 × ℝ => Reading.pulled (G.glue hio h) g (timePoint q.1.1
        (glueMap (Ψ₂.toConed.centre none q.1.1) (G.size q.1.1) (G.ratio q.1.1) w))) =ᶠ[
        𝓝 (q.2, q.1.2)] fun w =>
          ((g ∘ (D₂.ball none).toFun) (Ψ₁.toFun (q.1.1, w))).swap := by
      have hc : Continuous fun w : R3 × ℝ => G.push (q.1.1, w) :=
        G.contDiff_push.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [hc.continuousAt.eventually hev] with w hw
      show (g (G.map (G.push (q.1.1, w)))).swap = _
      rw [hw, innerMap, G.pull_push]
      rfl
    rw [heq.fderiv_eq, show fderiv ℝ (fun w : R3 × ℝ =>
      ((g ∘ (D₂.ball none).toFun) (Ψ₁.toFun (q.1.1, w))).swap) (q.2, q.1.2) = _ from hF.fderiv]
    rw [Ψ₁.fderiv_pulled hg' hd hU'] at hu hv
    have key := hg'.pairDet_pos (equation_inner h hg hU₀ hs hdet) hS hU' ⟨hy, hyU⟩
      (a := fderiv ℝ Ψ₁.toFun (Reading.spacePoint q) (0, v))
      (b := fderiv ℝ Ψ₁.toFun (Reading.spacePoint q) (0, u))
      (by rw [← Prod.swap_swap (fderiv ℝ g' _ _), show (0, v) =
        Reading.spacePoint (((0 : P), v.2), v.1) from rfl, hv]; rfl)
      (by rw [← Prod.swap_swap (fderiv ℝ g' _ _), show (0, u) =
        Reading.spacePoint (((0 : P), u.2), u.1) from rfl, hu]; rfl)
    simp only [pairDet] at key ⊢
    change 0 < _ * _ - _ * _
    simp only [Reading.spacePoint_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, ContinuousLinearMap.inr_apply] at key ⊢
    linarith
  compatible_outer := by
    rintro _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ q ⟨hd, hS⟩ ⟨hdX, hU⟩ ⟨-, hU'⟩
      hge u v hu hv
    have hev : G.map =ᶠ[𝓝 (Reading.spacePoint q)] Ψ₂.toFun := by
      by_cases hge' : Ψ₂.eta q.1.1 / 2 ≤ G.fromCentre (Reading.spacePoint q)
      · exact (G.eventually_outer hio ⟨hd, hS⟩ hge').2
      · have hlt := not_le.1 hge'
        have ha := G.mem_interior_agreeSet hio (q := Reading.spacePoint q)
          (hlt.trans (half_lt_self (Ψ₂.eta_pos' q.1.1)))
          ((lt_glueInv_snd (G.size_pos' _) (G.ratio_pos' _).1).2
            (lt_sub_iff_add_lt'.2 (hge.resolve_left (not_le.2 hlt)))) ⟨hd, hS⟩
        exact eventually_of_mem (isOpen_interior.mem_nhds ha) fun _ h' =>
          (G.map_eq_of_mem_agreeSet (interior_subset h')).2
    have hU2 : Ψ₂.toFun (Reading.spacePoint q) ∈ U := hev.eq_of_nhds ▸ hU
    have hd' : ∀ w, fderiv ℝ (Reading.pulled (G.glue hio h) g) q w =
        (fderiv ℝ g (Ψ₂.toFun (Reading.spacePoint q))
          (fderiv ℝ Ψ₂.toFun (Reading.spacePoint q) (Reading.spacePoint w))).swap := fun w => by
      rw [(G.glue hio h).fderiv_pulled hg hdX hU]
      show (fderiv ℝ g (G.map _) (fderiv ℝ G.map _ _)).swap = _
      rw [hev.fderiv_eq, hev.eq_of_nhds]
    rw [Ψ₂.fderiv_pulled hg' hd hU'] at hu hv
    have key := hg'.pairDet_pos (equation_outer h hg) hS hU' hU2
      (a := fderiv ℝ Ψ₂.toFun (Reading.spacePoint q) (Reading.spacePoint v))
      (b := fderiv ℝ Ψ₂.toFun (Reading.spacePoint q) (Reading.spacePoint u))
      (by rw [← Prod.swap_swap (fderiv ℝ g' _ _), hv]; rfl)
      (by rw [← Prod.swap_swap (fderiv ℝ g' _ _), hu]; rfl)
    rw [hd', hd']
    simp only [pairDet, Prod.fst_swap, Prod.snd_swap] at key ⊢
    linarith

end GlueSize

end Lasagna.GlTwo

end
