/-
The legs of a curve in a page of an open book, and the curve in which they end.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFlow
import Canon.Lemmas.FurtherProofs.ContactClass.PageCoord
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.TubeLinking

/-!
# The feet of the legs

A flow of legs carries the marked part of a page, within the page, into the solid tori about the
binding, where it contracts. So the points of a compact part arrive together. A curve that has
arrived lies in one solid torus, and there it has two smooth coordinates: the place `E` along the
binding and the distance `R` from it.

The curve of the feet moves along the binding, and its direction is known: `E` increases where the
Liouville form is positive on the given curve, and decreases where it is negative. Indeed, the
velocity of the flow and that of the curve which it carries span the tangent plane of the page at
all times, if they do so at the start. The area of their parallelogram then keeps its sign. At the
start it is the value of the Liouville form, up to a positive factor, and at the foot it is the
derivative of `E`, up to a positive factor, because the page is oriented near the binding by the
direction inward followed by that of the binding.

## Main results

* `FurtherProofs.ContactClass.IsLegFlow.exists_forall_mem_tube`: a compact part of the page
  arrives in the solid tori together.
* `FurtherProofs.ContactClass.IsLegFlow.exists_foot`: the curve of the feet and its direction.
-/

open Set Function Filter Topology Module ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {r c : ℝ}

/-- **The legs end together**: from some time on the flow has carried a compact part of the page
into the solid tori about the binding. -/
theorem IsLegFlow.exists_forall_mem_tube (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    {K : Set P} (hK : IsCompact K) (hj : Continuous j) (hKs : ∀ p ∈ K, φ p ∉ B.skeleton) :
    ∃ s₁, 0 ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ p ∈ K, ∃ k t w, ‖w‖ < r ∧ Φ s (j p) = T k (t, w) := by
  have hmono : ∀ {s s' : ℝ} {x : M}, s ≤ s' → (∃ k t w, ‖w‖ < r ∧ Φ s x = T k (t, w)) →
      ∃ k t w, ‖w‖ < r ∧ Φ s' x = T k (t, w) := by
    rintro s s' x hs ⟨k, t, w, hw, h⟩
    refine ⟨k, t, Real.exp (-(s' - s)) * w, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg w)
        (Real.exp_le_one_iff.2 (by linarith))).trans_lt hw
    · rw [← hΦ.tube _ (sub_nonneg.2 hs) k t w hw.le, ← h, ← hΦ.add, sub_add_cancel]
  have hloc : ∀ p ∈ K, ∃ s, 0 ≤ s ∧ ∀ᶠ q in 𝓝 p, ∃ k t w, ‖w‖ < r ∧ Φ s (j q) = T k (t, w) := by
    intro p hp
    obtain ⟨s, hs, i, t, w, hw, h⟩ := hΦ.exists_mem_tube p (hKs p hp)
    have h1 : Φ (1 + s) (j p) = T i (t, Real.exp (-1) * w) := by
      rw [hΦ.add, h, hΦ.tube 1 zero_le_one i t w hw]
    have h2 : ‖(Real.exp (-1) : ℂ) * w‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [norm_nonneg w, Real.exp_pos (-1), hΦ.radius_pos,
        Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]
    have hc : Continuous fun q => Φ (1 + s) (j q) :=
      (hΦ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).comp hj
    have hU : T i '' (univ ×ˢ Metric.ball (0 : ℂ) r) ∈ 𝓝 (Φ (1 + s) (j p)) := by
      rw [h1]
      exact (T.isOpenMap i _ (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
        ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 h2⟩, rfl⟩
    refine ⟨1 + s, by linarith, (hc.continuousAt.eventually hU).mono ?_⟩
    rintro q ⟨⟨t', w'⟩, ⟨-, hw'⟩, hq⟩
    exact ⟨i, t', w', mem_ball_zero_iff.1 hw', hq.symm⟩
  obtain ⟨s₁, h0, h1⟩ : ∃ s, 0 ≤ s ∧ ∀ p ∈ K, ∃ k t w, ‖w‖ < r ∧ Φ s (j p) = T k (t, w) := by
    refine hK.induction_on ⟨0, le_rfl, by simp⟩
      (fun K' K'' hs ⟨s, h0, h⟩ => ⟨s, h0, fun p hp => h p (hs hp)⟩)
      (fun K' K'' ⟨s, h0, h⟩ ⟨s', h0', h'⟩ => ⟨max s s', le_max_of_le_left h0, fun p hp =>
        hp.elim (fun hp => hmono (le_max_left _ _) (h p hp))
          fun hp => hmono (le_max_right _ _) (h' p hp)⟩)
      fun p hp => ?_
    obtain ⟨s, h0, h⟩ := hloc p hp
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, s, h0, fun q hq => hq⟩
  exact ⟨s₁, h0, fun s hs p hp => hmono hs (h1 p hp)⟩

/-- The marked part of the page lies off the binding. -/
theorem IsLegFlow.notMem_binding (hΦ : IsLegFlow π T j B lam φ V Φ S r c) {x : M} (hx : x ∈ S) :
    x ∉ ⋃ i, range (L i) := fun h => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
  have := hΦ.lt_norm i (t, 0) (by rwa [T.core])
  exact (norm_zero.symm.trans_gt this).not_gt hΦ.radius_pos

/-- A curve in the solid tori of a tube lies in one of them and has smooth coordinates there. -/
theorem exists_tube_coordinates (T : Knot.Tube L) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    {a b r : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Icc a b, ∃ k t w, ‖w‖ < r ∧ γ u = T k (t, w)) :
    ∃ (k : Fin n) (g : ℝ → ℝ × ℂ), ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ g u ∧
      ∀ᶠ x in 𝓝 u, ‖(g x).2‖ < r ∧ γ x = T k (g x) := by
  have hU : ∀ u ∈ Icc a b, ∀ᶠ x in 𝓝 u, ∃ k t w, ‖w‖ < r ∧ γ x = T k (t, w) := fun u hu => by
    obtain ⟨k, t, w, hw, he⟩ := h u hu
    filter_upwards [hγ.continuous.continuousAt.eventually ((T.isOpenMap k _
      (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds (he ▸ mem_image_of_mem (T k)
        (⟨mem_univ _, mem_ball_zero_iff.2 hw⟩ : (t, w) ∈ univ ×ˢ Metric.ball (0 : ℂ) r)))]
    rintro x ⟨⟨t', w'⟩, ⟨-, hw'⟩, hx⟩
    exact ⟨k, t', w', mem_ball_zero_iff.1 hw', hx.symm⟩
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hU a ⟨le_rfl, hab⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hU b ⟨hab, le_rfl⟩)
  let f : C(ℝ, M) := ⟨fun x => γ (max (a - ε / 2) (min (b + δ / 2) x)), hγ.continuous.comp
    (continuous_const.max (continuous_const.min continuous_id))⟩
  have hf : ∀ x, ∃ k t w, ‖w‖ < r ∧ f x = T k (t, w) := fun x => by
    have h3 : a - ε / 2 ≤ max (a - ε / 2) (min (b + δ / 2) x) := le_max_left _ _
    have h4 : max (a - ε / 2) (min (b + δ / 2) x) ≤ b + δ / 2 :=
      max_le (by linarith) (min_le_left _ _)
    rcases lt_or_ge (max (a - ε / 2) (min (b + δ / 2) x)) a with h5 | h5
    · exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rcases lt_or_ge b (max (a - ε / 2) (min (b + δ / 2) x)) with h6 | h6
    · exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact h _ ⟨h5, h6⟩
  choose κ t w hw hκ using hf
  have hloc : IsLocallyConstant κ := by
    refine (IsLocallyConstant.iff_eventually_eq κ).2 fun x => ?_
    filter_upwards [f.continuous.continuousAt.eventually ((T.isOpenMap (κ x)).isOpen_range.mem_nhds
      (hκ x ▸ mem_range_self _))]
    rintro y ⟨q, hq⟩
    exact (T.injective (hq.trans (hκ y))).1.symm
  have hk : ∀ x, κ x = κ a := fun x => hloc.apply_eq_of_preconnectedSpace x a
  obtain ⟨g, hg⟩ := T.exists_continuous_lift_to_coordinates' (κ a) f fun x =>
    ⟨(t x, w x), by rw [← hk x, ← hκ]⟩
  refine ⟨κ a, g, fun u hu => ?_⟩
  have he : ∀ᶠ x in 𝓝 u, f x = γ x := by
    filter_upwards [Ioo_mem_nhds (show a - ε / 2 < u by linarith [hu.1])
      (show u < b + δ / 2 by linarith [hu.2])] with x hx
    show γ (max (a - ε / 2) (min (b + δ / 2) x)) = γ x
    rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
  refine ⟨?_, he.mono fun x hx => ⟨?_, by rw [hg, hx]⟩⟩
  · obtain ⟨ρ, hρ, hρe⟩ := Manifold.exists_localRetraction (T.contMDiff_self (κ a))
      (T.mfderiv_self_injective (κ a) (g u))
    rw [hg, he.self_of_nhds] at hρ
    refine (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp u hρ (hγ u))).congr_of_eventuallyEq ?_
    filter_upwards [he, g.continuous.continuousAt.eventually hρe] with x hx hx'
    rw [comp_apply, ← hx, ← hg, hx', chartAt_self_eq]
    rfl
  · exact (congrArg norm (T.injective ((hg x).trans (hκ x))).2.1).trans_lt (hw x)

/-- The points of the legs of a curve. -/
private def leg (Φ : ℝ → M → M) (j : P → M) (p : ℝ → P) (z : ℝ × ℝ) : M := Φ z.1 (j (p z.2))

/-- Near a foot the leg is a ray of the solid torus. -/
private theorem eventually_leg_eq (hΦ : IsLegFlow π T j B lam φ V Φ S r c) {p : ℝ → P} {u s₀ : ℝ}
    {k : Fin n} {E R : ℝ → ℝ} (hR : ContinuousAt R u) (hR0 : 0 < R u) (hRr : R u < r)
    (hf : ∀ᶠ x in 𝓝 u, Φ s₀ (j (p x)) = T k (E x, -(R x : ℂ))) : ∀ᶠ z in 𝓝 (s₀, u),
      leg Φ j p z = T k (E z.2, -(Real.exp (s₀ - z.1) * R z.2 : ℝ)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => R z.2) (s₀, u) :=
    ContinuousAt.comp (f := fun z : ℝ × ℝ => z.2) (x := (s₀, u)) hR continuousAt_snd
  have hc' : ContinuousAt (fun z : ℝ × ℝ => Real.exp (s₀ - z.1) * R z.2) (s₀, u) :=
    ContinuousAt.mul (by fun_prop) hc
  filter_upwards [hc.eventually (lt_mem_nhds hR0), hc.eventually (gt_mem_nhds hRr),
    hc'.eventually (gt_mem_nhds (show Real.exp (s₀ - s₀) * R u < r by simpa using hRr)),
    (continuousAt_snd (p := ((s₀, u) : ℝ × ℝ))).eventually hf] with z h1 h2 h3 h4
  have hn : ∀ a : ℝ, 0 ≤ a → ‖-(a : ℂ)‖ = a := fun a ha => by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha]
  rcases le_total s₀ z.1 with hs | hs
  · have h5 := hΦ.tube (z.1 - s₀) (sub_nonneg.2 hs) k (E z.2) (-(R z.2 : ℂ))
      (by rw [hn _ h1.le]; exact h2.le)
    rw [← h4, ← hΦ.add, sub_add_cancel] at h5
    rw [leg, h5]
    push_cast
    simp
  · have h5 := hΦ.tube (s₀ - z.1) (sub_nonneg.2 hs) k (E z.2)
      (-(Real.exp (s₀ - z.1) * R z.2 : ℝ)) (by rw [hn _ (by positivity)]; exact h3.le)
    have h6 : (Real.exp (-(s₀ - z.1)) : ℂ) * -(Real.exp (s₀ - z.1) * R z.2 : ℝ) = -(R z.2 : ℂ) := by
      rw [mul_neg, ← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add]
      simp
    rw [h6, ← h4] at h5
    have h7 := congrArg (Φ (z.1 - s₀)) h5
    rw [← hΦ.add, ← hΦ.add, sub_add_cancel, sub_add_sub_cancel, sub_self, hΦ.zero] at h7
    exact h7.symm

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Off the binding the angle is `-1` on the page. -/
theorem angle_page (h : IsBookPage o π T H j B lam φ) {q : P} (hq : j q ∉ ⋃ i, range (L i)) :
    π (j q) = -1 :=
  (h.range_page.subset (mem_range_self q)).resolve_left hq

/-- On the page the coordinates of the manifold are those of the page. -/
theorem pageCoord_page [Nonempty P] (h : IsBookPage o π T H j B lam φ) {q : P}
    (hq : j q ∉ ⋃ i, range (L i)) : pageCoord π H j φ (-1) (j q) = φ q :=
  h.pageCoord_eq (by simp [angle_page h hq, seamAngle, h.turn_zero])

/-- Off the binding there are vectors that turn forward. -/
theorem exists_forward (h : IsBookPage o π T H j B lam φ) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ v : TangentSpace (𝓡 3) x, 0 < (conj (π x) * dC π x v).im := by
  have hH : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => H t x :=
    h.contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)
  have key : ∀ {y : M} (_ : y = x) (v : TangentSpace (𝓡 3) y),
      dC π y v = dC π x (show Space3 from v) := by
    rintro _ rfl v
    rfl
  have h0 := h.turn_zero x
  refine ⟨(show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) 0 (1 : ℝ)), ?_⟩
  have h1 := mfderiv_comp_apply (0 : ℝ)
    (((h.isOpenBook.1 _ (h.turn_notMem 0 hx)).1.mdifferentiableAt (by simp)))
    (hH.mdifferentiableAt (by simp)) (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * π x) (Complex.I * π x) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const (π x)
    simpa using this
  rw [show π ∘ (fun t => H t x) = fun t : ℝ => Complex.exp (t * Complex.I) * π x from
    funext fun t => h.angle_turn t x hx, mfderiv_eq_fderiv] at h1
  have h3 : dC π (H 0 x) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) 0 (1 : ℝ)) = Complex.I * π x :=
    h1.symm.trans h2.deriv
  rw [← key h0, h3, mul_left_comm, Complex.conj_mul', (h.isOpenBook.1 x hx).2.1]
  simp

/-- On the tangent planes of the page the area does not vanish. -/
theorem extDeriv_pageCoord_ne_zero [T2Space M] [Nonempty P] (h : IsBookPage o π T H j B lam φ)
    {x : M} (hx : x ∉ ⋃ i, range (L i)) (hπ : π x = -1) {v v' : TangentSpace (𝓡 3) x}
    (hv : dC π x v = 0) (hv' : dC π x v' = 0) (hi : LinearIndependent ℝ ![v, v']) :
    Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) x)
      ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x v,
        mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x v'] ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_forward h hx
  have hi' : LinearIndependent ℝ ![f, v, v'] := by
    refine linearIndependent_finCons.2 ⟨hi, fun hm => ?_⟩
    have h1 : dC π x f = 0 := by
      have h2 : Submodule.span ℝ (range ![v, v']) ≤
          LinearMap.ker (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x).toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, rfl⟩
        fin_cases k
        exacts [hv, hv']
      exact h2 hm
    rw [h1, mul_zero] at hf
    exact lt_irrefl _ hf
  let b₁ : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    basisOfLinearIndependentOfCardEqFinrank hi' (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x) :=
    b₁.reindex ((finRotate 3).symm.trans (finCongr finrank_euclideanSpace_fin.symm))
  have hb₁ : ⇑b₁ = ![f, v, v'] := coe_basisOfLinearIndependentOfCardEqFinrank hi' _
  have hb : frame b = ![v, v', f] := by
    funext k
    simp only [frame, b, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm, hb₁]
    fin_cases k <;> rfl
  have him : ∀ w : TangentSpace (𝓡 3) x, dC π x w = 0 → (conj (π x) * dC π x w).im = 0 :=
    fun w hw => by rw [hw, mul_zero, Complex.zero_im]
  have hs : -1 * π x ∈ Complex.slitPlane := by simp [hπ]
  by_cases ho : b.orientation = o.toFun x
  · have := h.extDeriv_pageCoord_pos (by simp) hx hs b ho (by rw [hb]; exact him v hv)
      (by rw [hb]; exact him v' hv') (by rw [hb]; exact hf)
    rw [hb] at this
    exact this.ne'
  · let i₀ : Fin (finrank ℝ Space3) := finCongr finrank_euclideanSpace_fin.symm 0
    let b' := b.unitsSMul (update 1 i₀ (-1))
    have hb' : frame b' = ![-v, v', f] := by
      funext k
      have hk : frame b k = ![v, v', f] k := congrFun hb k
      rw [frame] at hk
      rw [frame, Basis.unitsSMul_apply, hk]
      fin_cases k
      · simp [i₀]
      · rw [update_of_ne (by simp [i₀, Fin.ext_iff])]
        simp
      · rw [update_of_ne (by simp [i₀, Fin.ext_iff])]
        simp
    have ho' : b'.orientation = o.toFun x := by
      rw [Basis.orientation_neg_single]
      exact ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm ho)).symm
    have hpos := h.extDeriv_pageCoord_pos (by simp) hx hs b' ho'
      (by rw [hb']; exact him (-v) ((map_neg _ v).trans (neg_eq_zero.2 hv)))
      (by rw [hb']; exact him v' hv') (by rw [hb']; exact hf)
    obtain ⟨-, D, -, hD, -⟩ := ContactOpenBook.exists_linear_bilinear
      (lam (pageCoord π H j φ (-1) x)) (Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) x))
    rw [hb', hD] at hpos
    rw [hD]
    intro h0
    have h1 := congrArg (fun w => D w (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x v'))
      (map_neg (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x) v)
    refine hpos.ne' (h1.trans ?_)
    simp only [map_neg, LinearMap.neg_apply, h0, neg_zero]

/-- The angle in the coordinates of a tube. -/
theorem im_conj_dC_tube (h : IsBookPage o π T H j B lam φ) (i : Fin n) {p : ℝ × ℂ} (hw : p.2 ≠ 0)
    (v : ℝ × ℂ) :
    (conj (π (T i p)) * dC π (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v)).im =
      (conj p.2 * v.2).im / ‖p.2‖ ^ 2 := by
  have hx : T i p ∉ ⋃ i, range (L i) := FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i p.1 hw
  have h1 := mfderiv_comp_apply p ((h.isOpenBook.1 _ hx).1.mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) v
  have he : π ∘ T i =ᶠ[𝓝 p] fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds
      (show p ∈ Prod.snd ⁻¹' {z : ℂ | z ≠ 0} from hw)] with q hq
    exact h.angle_tube i q.1 q.2 hq
  have hu : HasFDerivAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ))
      ((fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    HasFDerivAt.comp p ((ContactOpenBook.contDiffAt_unit hw).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt hasFDerivAt_snd
  rw [he.mfderiv_eq, mfderiv_eq_fderiv, hu.fderiv] at h1
  rw [show π (T i p) = p.2 / (‖p.2‖ : ℂ) from h.angle_tube i p.1 p.2 hw,
    ← ContactOpenBook.im_conj_unit_fderiv hw]
  exact congrArg (fun z => (conj (p.2 / (‖p.2‖ : ℂ)) * z).im) h1.symm

/-- Near the binding the page is oriented by the direction inward and that of the binding. -/
theorem extDeriv_pageCoord_tube_pos [T2Space M] [Nonempty P] (h : IsBookPage o π T H j B lam φ)
    (i : Fin n) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) (T i (t, -(R : ℂ))))
      ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (T i (t, -(R : ℂ)))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) ((0 : ℝ), (1 : ℂ))),
        mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (T i (t, -(R : ℂ)))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) ((1 : ℝ), (0 : ℂ)))] := by
  have hw : ((t, -(R : ℂ)) : ℝ × ℂ).2 ≠ 0 := by simpa using hR.ne'
  have hx := FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t hw
  have hπ : π (T i (t, -(R : ℂ))) = -1 := by
    rw [h.angle_tube i t _ hw, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le, neg_div,
      div_self (by simpa using hR.ne')]
  have hd := im_conj_dC_tube h i hw
  obtain ⟨b, hb, hbe⟩ := ContactOpenBook.exists_basis_of_preservesAt
    (h.preservesOrientation i (t, -(R : ℂ)))
  let i₁ : Fin (finrank ℝ Space3) := finCongr finrank_euclideanSpace_fin.symm 1
  let i₂ : Fin (finrank ℝ Space3) := finCongr finrank_euclideanSpace_fin.symm 2
  let b' : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (T i (t, -(R : ℂ)))) :=
    (b.unitsSMul (update 1 i₁ (-1))).unitsSMul (update 1 i₂ (-1))
  have ho : b'.orientation = o.toFun (T i (t, -(R : ℂ))) := by
    rw [Basis.orientation_neg_single, Basis.orientation_neg_single]
    exact (neg_neg b.orientation).trans hb
  have hb' : frame b' = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) ((1 : ℝ), (0 : ℂ)),
      -mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) ((0 : ℝ), (1 : ℂ)),
      -mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) ((0 : ℝ), Complex.I)] := by
    funext k
    rw [frame, Basis.unitsSMul_apply, Basis.unitsSMul_apply, hbe]
    fin_cases k
    · rw [update_of_ne (by simp [i₂, Fin.ext_iff]), update_of_ne (by simp [i₁, Fin.ext_iff])]
      simp [realComplexBasis_zero]
    · rw [update_of_ne (by simp [i₂, Fin.ext_iff])]
      simp [i₁, realComplexBasis_one]
    · rw [update_of_ne (a := (finCongr _) _) (a' := i₁) (by simp [i₁, Fin.ext_iff])]
      simp [i₂, realComplexBasis_two]
  have hneg : ∀ v : ℝ × ℂ, (conj (π (T i (t, -(R : ℂ)))) * dC π (T i (t, -(R : ℂ)))
      (-mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(R : ℂ)) v)).im =
        -((conj (-(R : ℂ)) * v.2).im / ‖-(R : ℂ)‖ ^ 2) := fun v => by
    rw [← hd v]
    refine (congrArg (fun z => (conj (π (T i (t, -(R : ℂ)))) * z).im)
      (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T i (t, -(R : ℂ)))) _)).trans ?_
    exact (congrArg Complex.im (mul_neg _ _)).trans (Complex.neg_im _)
  have hpos := h.extDeriv_pageCoord_pos (c := -1) (by simp) hx (by simp [hπ]) b' ho
    (by rw [hb']; exact (hd _).trans (by simp))
    (by rw [hb']; exact (hneg _).trans (by simp))
    (by
      rw [hb']
      refine lt_of_lt_of_eq ?_ (hneg _).symm
      rw [map_neg, Complex.conj_ofReal, norm_neg, Complex.norm_real, neg_mul, Complex.neg_im,
        Complex.im_ofReal_mul, neg_div, neg_neg, Complex.I_im, mul_one]
      have := norm_pos_iff.2 hR.ne'
      positivity)
  obtain ⟨-, D, -, hD, hDs⟩ := ContactOpenBook.exists_linear_bilinear
    (lam (pageCoord π H j φ (-1) (T i (t, -(R : ℂ)))))
    (Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) (T i (t, -(R : ℂ)))))
  rw [hb', hD] at hpos
  rw [hD, hDs]
  refine hpos.trans_eq ((congrArg (D _) (map_neg (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1))
    (T i (t, -(R : ℂ)))) _)).trans (map_neg (D _) _))

/-- The area, in the page, of the parallelogram of the flow and of the curve that it carries. -/
private def legArea [Nonempty P] (π : M → ℂ) (H : ℝ → M → M) (j : P → M)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y) (Φ : ℝ → M → M) (p : ℝ → P)
    (u s : ℝ) : ℝ :=
  Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) (leg Φ j p (s, u)))
    ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (leg Φ j p (s, u))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) ((1 : ℝ), (0 : ℝ))),
      mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (leg Φ j p (s, u))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) ((0 : ℝ), (1 : ℝ)))]

section Sign

variable (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (h : IsBookPage o π T H j B lam φ) {p : ℝ → P}
  (hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ p)

include hΦ h hp

private theorem contMDiff_leg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (leg Φ j p) :=
  hΦ.contMDiff.comp (contDiff_fst.contMDiff.prodMk
    ((h.contMDiff_page.comp hp).comp contDiff_snd.contMDiff))

private theorem mfderiv_leg_fst (s u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) ((1 : ℝ), (0 : ℝ)) = V (leg Φ j p (s, u)) := by
  have hl : HasDerivAt (fun t : ℝ => (t, u)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
  have h1 := mfderiv_comp_apply s ((contMDiff_leg hΦ h hp).mdifferentiableAt (by simp))
    hl.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u)) hl.deriv).symm.trans
    (h1.symm.trans ?_)
  exact (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1)
    (hΦ.isMIntegralCurve (j (p u)) s).mfderiv).trans (one_smul ℝ _)

private theorem mfderiv_leg_snd (s u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) ((0 : ℝ), (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => leg Φ j p (s, x)) u (1 : ℝ) := by
  have hl : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) u :=
    (hasDerivAt_const u s).prodMk (hasDerivAt_id u)
  have h1 := mfderiv_comp_apply u ((contMDiff_leg hΦ h hp).mdifferentiableAt (by simp))
    hl.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u)) hl.deriv).symm.trans h1.symm

variable {u : ℝ} (hu : j (p u) ∉ ⋃ i, range (L i))

include hu

private theorem eventually_leg [T2Space M] (s : ℝ) :
    ∀ᶠ z in 𝓝 (s, u), leg Φ j p z ∉ (⋃ i, range (L i)) ∧ π (leg Φ j p z) = -1 := by
  have hc := ((h.contMDiff_page.comp hp).continuous.comp continuous_snd).continuousAt (x := (s, u))
  exact (hc.eventually (L.isClosed_carrier.isOpen_compl.mem_nhds hu)).mono fun z hz =>
    hΦ.page z.1 _ hz (angle_page h hz)

variable [T2Space M] [Nonempty P]

private theorem continuous_legArea : Continuous (legArea π H j lam φ Φ p u) := by
  have hΓ := contMDiff_leg hΦ h hp
  have hK : ∀ s : ℝ, ∀ᶠ z in 𝓝 (s, u), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (pageCoord π H j φ (-1) ∘ leg Φ j p) z := fun s =>
    (eventually_leg hΦ h hp hu s).mono fun z hz =>
      (h.contMDiffAt_pageCoord (by simp) hz.1 (by simp [hz.2])).comp z (hΓ z)
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback (hK s)
    (h.isLiouville.isSmoothForm.extDeriv.contDiffWithinAt _)
  rw [Manifold.formInChart_modelSpace] at h1
  have h3 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
    ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))]).continuous.continuousAt.comp
      (h1.contDiffAt (by simp)).continuousAt
  refine (ContinuousAt.comp (f := fun s : ℝ => (s, u)) (x := s) h3 (by fun_prop)).congr
    (.of_forall fun t => ?_)
  obtain ⟨h4, h5⟩ := (eventually_leg hΦ h hp hu t).self_of_nhds
  refine (Manifold.pullback_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2)
    (pageCoord π H j φ (-1) ∘ leg Φ j p) (Manifold.extDeriv (𝓡 2) lam) (t, u) _).trans
      (congrArg _ (funext fun k => ?_))
  have h6 := mfderiv_comp_apply (t, u) ((h.contMDiffAt_pageCoord (c := -1) (by simp) h4
    (by simp [h5])).mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (x := (t, u)) (by simp))
  fin_cases k
  exacts [h6 _, h6 _]

/-- An area that does not vanish at the start never vanishes. -/
private theorem legArea_ne_zero (h0 : legArea π H j lam φ Φ p u 0 ≠ 0) (s : ℝ) :
    legArea π H j lam φ Φ p u s ≠ 0 := by
  have hΓ := contMDiff_leg hΦ h hp
  have he := eventually_leg hΦ h hp hu s
  have hx := he.self_of_nhds
  have hker : ∀ v : ℝ × ℝ,
      dC π (leg Φ j p (s, u)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) v) = 0 := fun v => by
    refine (mfderiv_comp_apply (s, u) ((h.isOpenBook.1 _ hx.1).1.mdifferentiableAt (by simp))
      (hΓ.mdifferentiableAt (by simp)) v).symm.trans ?_
    have he' : π ∘ leg Φ j p =ᶠ[𝓝 (s, u)] fun _ => (-1 : ℂ) := he.mono fun z hz => hz.2
    rw [he'.mfderiv_eq, mfderiv_const]
    rfl
  refine extDeriv_pageCoord_ne_zero h hx.1 hx.2 (hker _) (hker _)
    (LinearIndependent.pair_iff.2 fun a b hab => ?_)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u) (a, b) = 0 := by
    have h2 := map_add (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s, u)) (a • ((1 : ℝ), (0 : ℝ)))
      (b • ((0 : ℝ), (1 : ℝ)))
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    refine h2.trans (Eq.trans ?_ hab)
    exact congrArg₂ _ (map_smul _ a _) (map_smul _ b _)
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (0, u) (a, b) = 0 := by
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ (-s)) :=
      hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hτ : HasFDerivAt (fun z : ℝ × ℝ => z + (s, 0)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, u) :=
      (hasFDerivAt_id _).add_const _
    have key : ∀ z : ℝ × ℝ, z = (s, u) → ∀ v : ℝ × ℝ, v = (a, b) →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) z v = 0 := by
      rintro _ rfl _ rfl
      exact h1
    have h3 : leg Φ j p = Φ (-s) ∘ leg Φ j p ∘ fun z : ℝ × ℝ => z + (s, 0) := funext fun z => by
      simp [leg, ← hΦ.add]
    have h4 := mfderiv_comp_apply (0, u) (hs.mdifferentiableAt (by simp))
      ((hΓ.mdifferentiableAt (by simp)).comp (0, u) hτ.differentiableAt.mdifferentiableAt)
      ((a, b) : ℝ × ℝ)
    rw [← h3] at h4
    refine h4.trans ((congrArg _ ((mfderiv_comp_apply (0, u) (hΓ.mdifferentiableAt (by simp))
      hτ.differentiableAt.mdifferentiableAt ((a, b) : ℝ × ℝ)).trans
        (key _ (by simp) _ ?_))).trans (map_zero _))
    rw [mfderiv_eq_fderiv, hτ.fderiv]
    rfl
  obtain ⟨-, D, -, hD, hDs⟩ := ContactOpenBook.exists_linear_bilinear
    (lam (pageCoord π H j φ (-1) (leg Φ j p (0, u))))
    (Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) (leg Φ j p (0, u))))
  rw [legArea, hD] at h0
  let A : ℝ × ℝ →L[ℝ] TangentSpace (𝓡 2) (pageCoord π H j φ (-1) (leg Φ j p (0, u))) :=
    (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (leg Φ j p (0, u))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (0, u))
  have h3 : a • A (1, 0) + b • A (0, 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, show a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) =
      (a, b) by ext <;> simp]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (leg Φ j p (0, u))) h2).trans
      (map_zero _)
  have h4 : ∀ v, D v v = 0 := fun v => by linarith [hDs v v]
  have h5 := congrArg (fun v => D v (A (0, 1))) h3
  have h6 := congrArg (D (A (1, 0))) h3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h4, map_zero,
    LinearMap.zero_apply, mul_zero, add_zero, zero_add, smul_eq_mul] at h5 h6
  exact ⟨(mul_eq_zero.1 h5).resolve_right h0, (mul_eq_zero.1 h6).resolve_right h0⟩

omit hu in
/-- At the start the area is the value of the Liouville form, up to a positive factor. -/
private theorem legArea_zero (hS : j (p u) ∈ S) : legArea π H j lam φ Φ p u 0 =
    c * lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] := by
  have hΓ := contMDiff_leg hΦ h hp
  have hu := hΦ.notMem_binding hS
  obtain ⟨b, hb, hbw⟩ := hΦ.liouville (p u) hS
  have h0 : leg Φ j p (0, u) = j (p u) := hΦ.zero _
  have hW : ∀ {x : M} (_ : x = j (p u)) (v : Space3) (a : EuclideanSpace ℝ (Fin 2)),
      (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (j (p u)) v) = a →
      (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x v) = a := by
    rintro _ rfl v a h
    exact h
  have hWs : MDifferentiableAt (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (j (p u)) :=
    (h.contMDiffAt_pageCoord (by simp) hu (by simp [angle_page h hu])).mdifferentiableAt (by simp)
  have hWj : pageCoord π H j φ (-1) ∘ j =ᶠ[𝓝 (p u)] φ :=
    (h.contMDiff_page.continuous.continuousAt.eventually
      (L.isClosed_carrier.isOpen_compl.mem_nhds hu)).mono fun q hq => pageCoord_page h hq
  have hdW : ∀ a : TangentSpace (𝓡∂ 2) (p u),
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (j (p u))
        (mfderiv (𝓡∂ 2) (𝓡 3) j (p u) a)) = mfderiv (𝓡∂ 2) (𝓡 2) φ (p u) a := fun a => by
    have h1 := mfderiv_comp_apply (p u) hWs (h.contMDiff_page.mdifferentiableAt (by simp)) a
    rw [hWj.mfderiv_eq] at h1
    exact h1.symm
  have hV : ∀ {x : M} (_ : x = j (p u)), (show Space3 from V x) = V (j (p u)) := by
    rintro _ rfl
    rfl
  have e1 := hW h0 (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (0, u) ((1 : ℝ), (0 : ℝ)))
    (mfderiv (𝓡∂ 2) (𝓡 2) φ (p u) b) ((congrArg (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1))
      (j (p u))) ((mfderiv_leg_fst hΦ h hp 0 u).trans ((hV h0).trans hb.symm))).trans (hdW b))
  have hjp : (fun x => leg Φ j p (0, x)) = j ∘ p := funext fun x => hΦ.zero _
  have h2 := mfderiv_leg_snd hΦ h hp 0 u
  rw [hjp] at h2
  have e2 := hW h0 (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (0, u) ((0 : ℝ), (1 : ℝ)))
    (mfderiv (𝓡∂ 2) (𝓡 2) φ (p u) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) p u (1 : ℝ)))
    ((congrArg (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (j (p u))) (h2.trans
      (mfderiv_comp_apply u (h.contMDiff_page.mdifferentiableAt (by simp))
        (hp.mdifferentiableAt (by simp)) (1 : ℝ)))).trans (hdW _))
  have key : ∀ {y y' : Y} (_ : y = y') {a a' b b' : EuclideanSpace ℝ (Fin 2)}, a = a' → b = b' →
      Manifold.extDeriv (𝓡 2) lam y ![a, b] = Manifold.extDeriv (𝓡 2) lam y' ![a', b'] := by
    rintro _ _ rfl _ _ _ _ rfl rfl
    rfl
  refine (key ((congrArg _ h0).trans (pageCoord_page h hu)) e1 e2).trans ((hbw _).trans ?_)
  exact congrArg (fun v => c * lam (φ (p u)) ![v]) (mfderiv_comp_apply u
    (h.contMDiff_coord.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) (1 : ℝ)).symm

omit hp hu in
/-- At a foot the area is the speed along the binding, up to a positive factor. -/
private theorem legArea_foot {s₀ : ℝ} {k : Fin n} {E R : ℝ → ℝ} (hE : ContDiffAt ℝ ∞ E u)
    (hR : ContDiffAt ℝ ∞ R u) (hR0 : 0 < R u) (hRr : R u < r)
    (hf : ∀ᶠ x in 𝓝 u, Φ s₀ (j (p x)) = T k (E x, -(R x : ℂ))) :
    ∃ κ, 0 < κ ∧ legArea π H j lam φ Φ p u s₀ = deriv E u * κ := by
  have he := eventually_leg_eq hΦ hR.continuousAt hR0 hRr hf
  let N : ℝ × ℝ → ℝ × ℂ := fun z => (E z.2, -(Real.exp (s₀ - z.1) * R z.2 : ℝ))
  have hN0 : N (s₀, u) = (E u, -(R u : ℂ)) := by simp [N]
  have hE' : HasDerivAt E (deriv E u) u := (hE.differentiableAt (by simp)).hasDerivAt
  have hR' : HasDerivAt R (deriv R u) u := (hR.differentiableAt (by simp)).hasDerivAt
  obtain ⟨N', hN', hN1, hN2⟩ : ∃ N' : ℝ × ℝ →L[ℝ] ℝ × ℂ, HasFDerivAt N N' (s₀, u) ∧
      N' (1, 0) = (0, (R u : ℂ)) ∧ N' (0, 1) = (deriv E u, -((deriv R u : ℝ) : ℂ)) := by
    have h0 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s₀, u) :=
      hasFDerivAt_snd
    have h1 := hE'.comp_hasFDerivAt (s₀, u) h0
    have h2 := hR'.comp_hasFDerivAt (s₀, u) h0
    have h3 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s₀, u) : ℝ × ℝ))).const_sub s₀).exp).mul h2
    exact ⟨_, h1.prodMk (Complex.ofRealCLM.hasFDerivAt.comp (s₀, u) h3).neg, by simp, by simp⟩
  obtain ⟨-, D, -, hD, hDs⟩ := ContactOpenBook.exists_linear_bilinear
    (lam (pageCoord π H j φ (-1) (T k (E u, -(R u : ℂ)))))
    (Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) (T k (E u, -(R u : ℂ)))))
  let A : ℝ × ℂ →L[ℝ] TangentSpace (𝓡 2) (pageCoord π H j φ (-1) (T k (E u, -(R u : ℂ)))) :=
    (mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) (T k (E u, -(R u : ℂ)))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (E u, -(R u : ℂ)))
  have hpos : 0 < D (A (0, 1)) (A (1, 0)) :=
    (extDeriv_pageCoord_tube_pos h k (E u) hR0).trans_eq (hD _ _)
  refine ⟨R u * D (A (0, 1)) (A (1, 0)), mul_pos hR0 hpos, ?_⟩
  have h1 : legArea π H j lam φ Φ p u s₀ =
      D (A (0, (R u : ℂ))) (A (deriv E u, -((deriv R u : ℝ) : ℂ))) := by
    have hx : leg Φ j p (s₀, u) = T k (E u, -(R u : ℂ)) := hf.self_of_nhds
    have key : ∀ {x x' : M} (_ : x = x') {a a' b b' : Space3}, a = a' → b = b' →
        Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) x)
          ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x a,
            mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x b] =
        Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-1) x')
          ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x' a',
            mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-1)) x' b'] := by
      rintro _ _ rfl _ _ _ _ rfl rfl
      rfl
    have hd : ∀ v : ℝ × ℝ, (show Space3 from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (leg Φ j p) (s₀, u) v) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (E u, -(R u : ℂ)) (N' v) := fun v => by
      have he' : leg Φ j p =ᶠ[𝓝 (s₀, u)] T k ∘ N := he
      have h2 := mfderiv_comp_apply (s₀, u) ((T.contMDiff_self k).mdifferentiableAt (by simp))
        hN'.differentiableAt.mdifferentiableAt v
      rw [← he'.mfderiv_eq, mfderiv_eq_fderiv, hN'.fderiv] at h2
      have h3 : ∀ {q : ℝ × ℂ} (_ : q = (E u, -(R u : ℂ))) (w : ℝ × ℂ),
          (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) q w) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (E u, -(R u : ℂ)) w := by
        rintro _ rfl w
        rfl
      exact h2.trans (h3 hN0 _)
    refine (key hx (hd _) (hd _)).trans ?_
    rw [hN1, hN2]
    exact hD _ _
  have h2 : ((0, (R u : ℂ)) : ℝ × ℂ) = R u • ((0 : ℝ), (1 : ℂ)) := by ext <;> simp
  have h3 : ((deriv E u, -((deriv R u : ℝ) : ℂ)) : ℝ × ℂ) =
      deriv E u • ((1 : ℝ), (0 : ℂ)) + (-deriv R u) • ((0 : ℝ), (1 : ℂ)) := by ext <;> simp
  have h4 : ∀ v, D v v = 0 := fun v => by linarith [hDs v v]
  rw [h1, h2, h3, map_add, map_smul, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [map_smul, LinearMap.smul_apply, h4, smul_eq_mul]
  ring

omit hu in
/-- The foot moves forward along the binding where the Liouville form is positive. -/
private theorem deriv_mul_pos {s₀ : ℝ} {k : Fin n} {E R : ℝ → ℝ} (hS : j (p u) ∈ S)
    (hE : ContDiffAt ℝ ∞ E u) (hR : ContDiffAt ℝ ∞ R u) (hR0 : 0 < R u) (hRr : R u < r)
    (hf : ∀ᶠ x in 𝓝 u, Φ s₀ (j (p x)) = T k (E x, -(R x : ℂ)))
    (hlam : lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] ≠ 0) :
    0 < deriv E u * lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] := by
  have hu := hΦ.notMem_binding hS
  have h0 := legArea_zero hΦ h hp hS
  obtain ⟨κ, hκ, h1⟩ := legArea_foot hΦ h hE hR hR0 hRr hf
  have hc := continuous_legArea hΦ h hp hu
  have hne := legArea_ne_zero hΦ h hp hu (by rw [h0]; exact mul_ne_zero hΦ.factor_pos.ne' hlam)
  have hpos : 0 < legArea π H j lam φ Φ p u 0 * legArea π H j lam φ Φ p u s₀ := by
    by_contra hneg
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range (legArea π H j lam φ Φ p u) := by
      rcases mul_nonpos_iff.1 (not_lt.1 hneg) with h2 | h2
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h2.2⟩ ⟨_, h2.1⟩
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h2.1⟩ ⟨_, h2.2⟩
    exact hne s hs
  rw [h0, h1] at hpos
  exact (mul_pos_iff_of_pos_left (mul_pos hΦ.factor_pos hκ)).1 (hpos.trans_eq (by ring))

end Sign

/-- **The feet of the legs** of a curve in the page form a curve about a component of the binding,
which moves forward along it where the Liouville form is positive on the given curve, and backward
where it is negative. -/
theorem IsLegFlow.exists_foot [T2Space M] (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {p : ℝ → P} (hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ p) {a b : ℝ}
    (hab : a ≤ b) (hS : ∀ u ∈ Icc a b, j (p u) ∈ S) {s₀ : ℝ}
    (hfoot : ∀ u ∈ Icc a b, ∃ k t w, ‖w‖ < r ∧ Φ s₀ (j (p u)) = T k (t, w))
    (hlam : ∀ u ∈ Icc a b, lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] ≠ 0) :
    ∃ (k : Fin n) (E R : ℝ → ℝ), ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ E u ∧ ContDiffAt ℝ ∞ R u ∧
      0 < deriv E u * lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] ∧
      ∀ᶠ x in 𝓝 u, 0 < R x ∧ R x ≤ r ∧ Φ s₀ (j (p x)) = T k (E x, -(R x : ℂ)) := by
  have : Nonempty P := ⟨p 0⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun x => Φ s₀ (j (p x)) :=
    hΦ.contMDiff.comp (contMDiff_const.prodMk (h.contMDiff_page.comp hp))
  obtain ⟨k, g, hg⟩ := exists_tube_coordinates T hγ hab hfoot
  refine ⟨k, fun x => (g x).1, fun x => -(g x).2.re, fun u hu => ?_⟩
  obtain ⟨hgs, hge⟩ := hg u hu
  have hE : ContDiffAt ℝ ∞ (fun x => (g x).1) u := contDiffAt_fst.comp u hgs
  have hR : ContDiffAt ℝ ∞ (fun x => -(g x).2.re) u :=
    (Complex.reCLM.contDiff.contDiffAt.comp u (contDiffAt_snd.comp u hgs)).neg
  have hev : ∀ᶠ x in 𝓝 u, 0 < -(g x).2.re ∧ -(g x).2.re < r ∧
      Φ s₀ (j (p x)) = T k ((g x).1, -((-(g x).2.re : ℝ) : ℂ)) := by
    filter_upwards [hge, (h.contMDiff_page.comp hp).continuous.continuousAt.eventually
      (L.isClosed_carrier.isOpen_compl.mem_nhds (hΦ.notMem_binding (hS u hu)))] with x hx hx'
    obtain ⟨h1, h2⟩ := hΦ.page s₀ _ hx' (angle_page h hx')
    obtain ⟨h3, h4⟩ := hx
    generalize g x = q at h3 h4 ⊢
    obtain ⟨t, w⟩ := q
    rw [comp_apply, h4] at h1 h2
    have hw : w ≠ 0 := by
      rintro rfl
      exact h1 (mem_iUnion.2 ⟨k, t, (T.core k t).symm⟩)
    have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    rw [h.angle_tube k t w hw, div_eq_iff hn, neg_one_mul] at h2
    have h5 : -w.re = ‖w‖ := by rw [h2]; simp
    refine ⟨by rw [h5]; exact norm_pos_iff.2 hw, by rw [h5]; exact h3, ?_⟩
    rw [h4, h5, ← h2]
  exact ⟨hE, hR, deriv_mul_pos hΦ h hp (hS u hu) hE hR hev.self_of_nhds.1 hev.self_of_nhds.2.1
    (hev.mono fun x hx => hx.2.2) (hlam u hu), hev.mono fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2⟩⟩

end FurtherProofs.ContactClass
