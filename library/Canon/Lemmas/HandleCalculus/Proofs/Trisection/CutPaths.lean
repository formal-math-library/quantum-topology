/-
Paths of cuts of one field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Cuts
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# Paths of cuts

Two cuts of a convergent flow with the same zeros below are joined by smooth paths of such cuts,
through rounded minima with one of them moved far along the flow.  The paths stay positive on any
compact set on which both are.

## Main definitions and results

* `HandleCalculus.Trisect.IsCutPath X A h k`: a smooth path of cuts positive on `A`.
* `HandleCalculus.Trisect.eqvGen_isCutPath`: cuts with the same zeros below are joined.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- A smooth family of cuts of the field with constant zeros below, positive on `A`, runs from `h`
to `k`. -/
def IsCutPath (X : M → EuclideanSpace ℝ (Fin 4)) (A : Set M) (h k : M → ℝ) : Prop :=
  ∃ H : ℝ → M → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => H q.1 q.2) ∧
    IsCutFamily (fun _ : Icc (0 : ℝ) 1 => X) (fun p => H p) ∧
    (∀ (p : Icc (0 : ℝ) 1) (x : M), X x = 0 → (H p x < 0 ↔ h x < 0)) ∧
    (∀ p : Icc (0 : ℝ) 1, ∀ x ∈ A, 0 < H p x) ∧ H 0 = h ∧ H 1 = k

/-- The rate of a function moved along the flow is its rate at the moved point. -/
theorem differential_comp_flow (hφ : IsFlowOf φ X) {v : M → ℝ}
    (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ v) (c : ℝ) (x : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => v (φ c y)) x (X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) v (φ c x) (X (φ c x)) := by
  have h1 := hφ.hasDerivAt_comp (hv.mdifferentiable (by simp)) (φ c x) 0
  rw [hφ.map_zero] at h1
  refine hφ.differential_eq_of_hasDerivAt
    (hv.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))) ?_
  convert h1 using 1
  funext s
  show v (φ c (φ s x)) = v (φ s (φ c x))
  rw [← hφ.map_add, ← hφ.map_add, add_comm]

variable {P : Type*} [TopologicalSpace P]

/-- A smooth family of functions is rated along a fixed smooth field. -/
theorem isRatedFamily_of_contMDiff
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    {u : ℝ → M → ℝ} (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => u q.1 q.2)
    {c : P → ℝ} (hc : Continuous c) : IsRatedFamily (fun _ : P => X) fun p => u (c p) where
  contMDiff _ := hu.comp (contMDiff_const.prodMk contMDiff_id)
  continuous := hu.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  continuous_rate := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
    ((contMDiff_tangentMap_family (g := u) hu).continuous.comp
      ((hc.comp continuous_fst).prodMk (hX.continuous.comp continuous_snd)))

/-- Cuts moved along a flow by continuous times form a family of cuts. -/
theorem isCutFamily_comp_flow (hflow : IsConvergentFlow X φ) {u : M → ℝ} (hu : IsFlowCut X u)
    {τ : P → ℝ} (hτ : Continuous τ) :
    IsCutFamily (fun _ : P => X) fun p x => u (φ (τ p) x) := by
  have hpt : Continuous fun q : P × M => φ (τ q.1) q.2 :=
    hflow.isFlow.continuous.comp ((hτ.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨fun p => (hu.comp_flow hflow.isFlow (τ p)).contMDiff,
    hu.contMDiff.continuous.comp hpt, ?_⟩, fun p => (hu.comp_flow hflow.isFlow (τ p)).pos⟩
  simp only [fun p x => differential_comp_flow hflow.isFlow hu.contMDiff (τ p) x]
  exact (continuous_differential_apply hflow.contMDiff_field hu.contMDiff).comp hpt

variable {F : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M} {v w : P → M → ℝ}

/-- The rounded minimum of two rated families is rated. -/
theorem IsRatedFamily.roundMin (hv : IsRatedFamily F v) (hw : IsRatedFamily F w)
    (hflow : ∀ p, IsFlowOf (ψ p) (F p)) {ε : ℝ} (hε : ε ≠ 0) :
    IsRatedFamily F fun p x => Trisect.roundMin ε (v p x) (w p x) := by
  have hd : Continuous (deriv ramp) := contDiff_ramp.continuous_deriv (by simp)
  have hC : Continuous fun q : P × M => deriv ramp ((v q.1 q.2 - w q.1 q.2) / ε) :=
    hd.comp ((hv.continuous.sub hw.continuous).div_const ε)
  refine ⟨fun p => contMDiff_roundMin (hv.contMDiff p) (hw.contMDiff p) ε,
    hv.continuous.sub (continuous_const.mul (contDiff_ramp.continuous.comp
      ((hv.continuous.sub hw.continuous).div_const ε))), ?_⟩
  simp only [fun p x => differential_roundMin (hflow p) (hv.contMDiff p) (hw.contMDiff p) hε x]
  exact ((continuous_const.sub hC).mul hv.continuous_rate).add (hC.mul hw.continuous_rate)

variable [CompactSpace M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M] in
/-- A continuous function which is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_lt {u : M → ℝ} (hu : Continuous u) {A : Set M} (hA : IsCompact A)
    (hpos : ∀ x ∈ A, 0 < u x) : ∃ c, 0 < c ∧ ∀ x ∈ A, c < u x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨z, hz, hmin⟩ := hA.exists_isMinOn hne hu.continuousOn
  exact ⟨u z / 2, half_pos (hpos z hz), fun x hx => (half_lt_self (hpos z hz)).trans_le (hmin hx)⟩

/-- On a compact space of parameters the rounded minimum of two families of cuts with the zeros
of `h` below which are positive on a compact set is again one. -/
theorem eventually_isCutFamily_roundMin [CompactSpace P] {a b : P → M → ℝ} {h : M → ℝ}
    {A : Set M} (hflow : IsConvergentFlow X φ) (ha : IsCutFamily (fun _ => X) a)
    (hb : IsCutFamily (fun _ => X) b) (hA : IsCompact A)
    (hah : ∀ p x, X x = 0 → (a p x < 0 ↔ h x < 0))
    (hbh : ∀ p x, X x = 0 → (b p x < 0 ↔ h x < 0))
    (haA : ∀ p, ∀ x ∈ A, 0 < a p x) (hbA : ∀ p, ∀ x ∈ A, 0 < b p x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCutFamily (fun _ : P => X) (fun p x => roundMin ε (a p x) (b p x)) ∧
      (∀ p x, X x = 0 → (roundMin ε (a p x) (b p x) < 0 ↔ h x < 0)) ∧
      ∀ p, ∀ x ∈ A, 0 < roundMin ε (a p x) (b p x) := by
  have hbig : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set P) ×ˢ A, ε < b q.1 q.2 := by
    refine (isCompact_univ.prod hA).eventually_forall_of_forall_eventually fun q hq => ?_
    exact (continuous_fst.continuousAt (x := ((0 : ℝ), q))).eventually_lt
      (hb.continuous.comp continuous_snd).continuousAt (hbA _ _ hq.2)
  filter_upwards [ha.eventually_roundMin hb (φ := fun _ => φ) fun _ => hflow.isFlow,
    hbig.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hb' (h0 : 0 < ε)
  refine ⟨⟨ha.toIsRatedFamily.roundMin hb.toIsRatedFamily (ψ := fun _ => φ)
    (fun _ => hflow.isFlow) h0.ne', fun p => (hε p).1.pos⟩, fun p x hx => ?_,
    fun p x hx => roundMin_pos_left h0 (haA p x hx) (hb' (p, x) ⟨trivial, hx⟩)⟩
  rw [(hε p).2 x hx, hah p x hx, hbh p x hx, or_self]

omit [CompactSpace M] in
/-- The straight path between two cuts with the same signs and the same germ at the levels. -/
theorem isCutPath_line {A : Set M} {u k : M → ℝ} (hflow : IsConvergentFlow X φ)
    (hu : IsFlowCut X u) (hk : IsFlowCut X k) (hneg : ∀ x, u x < 0 → k x < 0)
    (hpos : ∀ x, 0 < u x → 0 < k x) (hzero : ∀ x, u x = 0 → k =ᶠ[𝓝 x] u)
    (huA : ∀ x ∈ A, 0 < u x) : IsCutPath X A u k := by
  set H : ℝ → M → ℝ := fun t x => (1 - t) * u x + t * k x
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => H q.1 q.2) :=
    ((contMDiff_const.sub contMDiff_fst).mul (hu.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hk.contMDiff.comp contMDiff_snd))
  have hn : ∀ (p : Icc (0 : ℝ) 1) (x : M), u x < 0 → H p x < 0 := fun p x hx =>
    convex_Iio (0 : ℝ) hx (hneg x hx) (sub_nonneg.2 p.2.2) p.2.1 (sub_add_cancel 1 _)
  have hp : ∀ (p : Icc (0 : ℝ) 1) (x : M), 0 < u x → 0 < H p x := fun p x hx =>
    convex_Ioi (0 : ℝ) hx (hpos x hx) (sub_nonneg.2 p.2.2) p.2.1 (sub_add_cancel 1 _)
  have hr := isRatedFamily_of_contMDiff (P := Icc (0 : ℝ) 1) hflow.contMDiff_field hH
    continuous_subtype_val
  refine ⟨H, hH, ⟨hr, fun p x hx => ?_⟩, fun p x hx => ⟨fun h' => ?_, hn p x⟩,
    fun p x hx => hp p x (huA x hx), by simp [H], by simp [H]⟩
  · have h0 : u x = 0 := by
      rcases lt_trichotomy (u x) 0 with h' | h' | h'
      exacts [absurd hx (hn p x h').ne, h', absurd hx (hp p x h').ne']
    have e : (fun y => H p y) =ᶠ[𝓝 x] u := (hzero x h0).mono fun y hy => by
      show (1 - (p : ℝ)) * u y + p * k y = u y
      rw [hy]; ring
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (H p) x = differential (𝓡 4) 𝓘(ℝ, ℝ) u x from e.mfderiv_eq]
    exact hu.pos x h0
  · exact (hu.ne_zero_of_field_eq_zero hx).lt_or_gt.resolve_right fun h'' => (hp p x h'').not_gt h'

variable [T2Space M]

/-- **Two cuts with the same zeros below are joined by paths of cuts**, which are positive on a
compact set on which both are. -/
theorem eqvGen_isCutPath (hflow : IsConvergentFlow X φ) {h k : M → ℝ} (hh : IsFlowCut X h)
    (hk : IsFlowCut X k) (hz : ∀ x, X x = 0 → (k x < 0 ↔ h x < 0)) {A : Set M} (hA : IsCompact A)
    (hhA : ∀ x ∈ A, 0 < h x) (hkA : ∀ x ∈ A, 0 < k x) :
    Relation.EqvGen (IsCutPath X A) h k := by
  have hf := hflow.isFlow
  have hclosed : ∀ {u : M → ℝ}, IsFlowCut X u → IsCompact {x | 0 ≤ u x} := fun hu =>
    (isClosed_le continuous_const hu.contMDiff.continuous).isCompact
  -- the end of an orbit above one cut is above the other
  have hend : ∀ {a b : M → ℝ}, IsFlowCut X a → IsFlowCut X b →
      (∀ x, X x = 0 → (b x < 0 ↔ a x < 0)) → ∀ y ∈ {x | 0 ≤ a x}, ∀ q, X q = 0 →
      Tendsto (fun t => φ t y) atTop (𝓝 q) → 0 < b q := fun ha hb hab y hy q hq hlim =>
    (hb.ne_zero_of_field_eq_zero hq).lt_or_gt.resolve_left fun h' =>
      (hflow.pos_of_tendsto ha hy hq hlim).not_gt ((hab q hq).1 h')
  obtain ⟨S₁, hS₁⟩ := hflow.exists_forall_pos hk (hclosed hh) (hend hh hk hz)
  obtain ⟨S₂, hS₂⟩ := hflow.exists_forall_pos hh (hclosed hk)
    (hend hk hh fun x hx => (hz x hx).symm)
  set S := max (max S₁ S₂) 0
  have hS0 : 0 ≤ S := le_max_right _ _
  obtain ⟨a, ha, hka⟩ := exists_pos_lt (hk.comp_flow hf S).contMDiff.continuous (hclosed hh)
    (hS₁ S ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨b, hb, hhb⟩ := exists_pos_lt (hh.comp_flow hf S).contMDiff.continuous (hclosed hk)
    (hS₂ S ((le_max_right _ _).trans (le_max_left _ _)))
  have hτ : Continuous fun p : Icc (0 : ℝ) 1 => (p : ℝ) * S := continuous_subtype_val.mul_const S
  have hfix : ∀ {u : M → ℝ} (t : ℝ), ∀ x, X x = 0 → u (φ t x) = u x := fun t x hx => by
    rw [hf.eq_self_of_field_eq_zero hflow.contMDiff_field hx]
  have hlater : ∀ {u : M → ℝ}, IsFlowCut X u → (∀ x ∈ A, 0 < u x) →
      ∀ p : Icc (0 : ℝ) 1, ∀ x ∈ A, 0 < u (φ (p * S) x) := fun {u} hu huA p x hx => by
    rcases (mul_nonneg p.2.1 hS0).eq_or_lt with h' | h'
    · rw [← h', hf.map_zero]; exact huA x hx
    · exact hu.pos_of_lt hf (s := 0) (by rw [hf.map_zero]; exact (huA x hx).le) h'
  have hsame : ∀ {u : M → ℝ}, IsFlowCut X u →
      IsCutFamily (fun _ : Icc (0 : ℝ) 1 => X) fun _ => u :=
    fun hu => isCutFamily_const hflow.contMDiff_field hu
  obtain ⟨ε, ⟨⟨hF, hFz, hFA⟩, hG, hGz, hGA⟩, hε, hεab⟩ :=
    (((eventually_isCutFamily_roundMin hflow (hsame hh) (isCutFamily_comp_flow hflow hk hτ) hA
      (fun _ _ _ => Iff.rfl) (fun p x hx => by rw [hfix (u := k) _ x hx]; exact hz x hx)
      (fun _ => hhA)
      (hlater hk hkA)).and
    (eventually_isCutFamily_roundMin hflow (isCutFamily_comp_flow hflow hh hτ) (hsame hk) hA
      (fun p x hx => by rw [hfix (u := h) _ x hx]) (fun _ => hz) (hlater hh hhA) fun _ => hkA)).and
    (Ioo_mem_nhdsGT (lt_min ha hb))).exists
  obtain ⟨hεa, hεb⟩ := lt_min_iff.1 hεab
  have hflowed : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u (φ (q.1 * S) q.2)) :=
    fun hu => hu.comp (hf.contMDiff.comp
      ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd))
  have hround : ∀ {f g : ℝ × M → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ g →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q => roundMin ε (f q) (g q)) :=
    fun hf' hg' => hf'.sub (contMDiff_const.mul
      (contDiff_ramp.contMDiff.comp ((contDiff_id.div_const ε).contMDiff.comp (hf'.sub hg'))))
  set m : M → ℝ := fun x => roundMin ε (h x) (k x)
  set m₁ : M → ℝ := fun x => roundMin ε (h x) (k (φ S x))
  set m₂ : M → ℝ := fun x => roundMin ε (h (φ S x)) (k x)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm : ∀ x, X x = 0 → (m x < 0 ↔ h x < 0) := fun x hx => by
    simpa [m, hf.map_zero] using hFz ⟨0, h01.1⟩ x hx
  have p₁ : IsCutPath X A m m₁ :=
    ⟨fun t x => roundMin ε (h x) (k (φ (t * S) x)),
      hround (hh.contMDiff.comp contMDiff_snd) (hflowed hk.contMDiff), hF,
      fun p x hx => (hFz p x hx).trans (hm x hx).symm, hFA,
      by simp [m, hf.map_zero], by simp [m₁]⟩
  have p₂ : IsCutPath X A m m₂ :=
    ⟨fun t x => roundMin ε (h (φ (t * S) x)) (k x),
      hround (hflowed hh.contMDiff) (hk.contMDiff.comp contMDiff_snd), hG,
      fun p x hx => (hGz p x hx).trans (hm x hx).symm, hGA,
      by simp [m, hf.map_zero], by simp [m₂]⟩
  have hm₁ : IsFlowCut X m₁ := by simpa [m₁] using hF.isFlowCut ⟨1, h01.2⟩
  have hm₂ : IsFlowCut X m₂ := by simpa [m₂] using hG.isFlowCut ⟨1, h01.2⟩
  have q₁ : IsCutPath X A h m₁ := by
    refine isCutPath_line hflow hh hm₁ (fun x hx => (roundMin_le_left hε).trans_lt hx)
      (fun x hx => roundMin_pos_left hε hx (hεa.trans (hka x hx.le))) (fun x hx => ?_) hhA
    have hlt : h x < k (φ S x) - ε / 16 := by linarith [hka x hx.ge]
    filter_upwards [(hh.contMDiff.continuous.continuousAt (x := x)).eventually_lt
      (((hk.comp_flow hf S).contMDiff.continuous.sub continuous_const).continuousAt) hlt] with y hy
    exact roundMin_eq_left hε hy.le
  have q₂ : IsCutPath X A k m₂ := by
    refine isCutPath_line hflow hk hm₂ (fun x hx => (roundMin_le_right hε).trans_lt hx)
      (fun x hx => roundMin_pos_right hε hx (hεb.trans (hhb x hx.le))) (fun x hx => ?_) hkA
    have hlt : k x < h (φ S x) - ε / 16 := by linarith [hhb x hx.ge]
    filter_upwards [(hk.contMDiff.continuous.continuousAt (x := x)).eventually_lt
      (((hh.comp_flow hf S).contMDiff.continuous.sub continuous_const).continuousAt) hlt] with y hy
    exact roundMin_eq_right hε hy.le
  exact (Relation.EqvGen.rel _ _ q₁).trans _ _ _ (((Relation.EqvGen.rel _ _ p₁).symm _ _).trans
    _ _ _ ((Relation.EqvGen.rel _ _ p₂).trans _ _ _ ((Relation.EqvGen.rel _ _ q₂).symm _ _)))

end HandleCalculus.Trisect

end
