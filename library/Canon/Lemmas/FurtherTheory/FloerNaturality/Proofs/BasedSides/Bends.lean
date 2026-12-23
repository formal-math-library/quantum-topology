/-
Bends off an anchor are consistent.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Blend
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Isotopies
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.NaturalFunctor
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthShrink

/-!
# Bends off an anchor are consistent

The ball of a bend off the anchor is contracted along the boundary of the side until it misses the
spines of a function with this side which is the model there. A birth inserted in this model gives
an ordered function with the bent side, so the step is one off the spines.

## Main results

* `FurtherTheory.FloerNaturality.IsOrdered.exists_eq_coord`: an ordered function made linear near a
  zero;
* `FurtherTheory.FloerNaturality.SideFunctor.IsConsistent.of_isBend`.
-/

noncomputable section

open CategoryTheory Set Metric Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon Canon.BirthModel HandleCalculus

/-! ### Ordered functions in a chart -/

section Chart

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ} {X : M.carrier → Space}

/-- About a zero an ordered function becomes a multiple of the first coordinate of a chart which
cuts out the same side, with the same field and side and no new critical points, and nothing changes
off the chart. -/
theorem IsOrdered.exists_eq_coord (h : IsOrdered f X) {e : OpenPartialHomeomorph M.carrier Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (h0 : (0 : Space) ∈ e.target)
    (hf0 : f (e.symm 0) = 0) (hside : ∀ x ∈ e.source, f x < 0 ↔ e x 0 < 0) :
    ∃ f' a, IsOrdered f' X ∧ (∀ x, f' x < 0 ↔ f x < 0) ∧ (∀ x ∉ e.source, f' =ᶠ[𝓝 x] f) ∧
      (∀ x, IsCriticalPoint (𝓡 3) f' x → IsCriticalPoint (𝓡 3) f x) ∧ 0 < a ∧
      ∀ᶠ x in 𝓝 (e.symm 0), f' x = a * e x 0 := by
  have hX := h.splitting.pseudoGradient
  set F : Space → ℝ := fun z => f (e.symm z)
  have hF : ContDiffOn ℝ ∞ F e.target := contMDiffOn_iff_contDiffOn.1
    (h.morse.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hFd : ∀ z ∈ e.target, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hz)
  have hrate : ∀ x ∈ e.source, ∀ (u : M.carrier → ℝ) (g : Space → ℝ),
      DifferentiableAt ℝ g (e x) → (∀ y ∈ e.source, u y = g (e y)) →
      differential (𝓡 3) 𝓘(ℝ, ℝ) u x (X x) = fderiv ℝ g (e x) (chartVelocity e X (e x)) :=
    fun x hx u g hg hug => by
      rw [MorseDynamics.differential_apply_of_eq_comp he hx hg hug]
      simp only [chartVelocity, e.left_inv hx]
  have hx0 := e.map_target h0
  obtain ⟨a, r, E, C, ha, hr, hC, hCO, -, hE, hEC, hEr, hEs, hEd⟩ := Bridge.Stable.exists_blend
    e.open_target h0 hF (fun z hz => (hside _ (e.map_target hz)).trans (by rw [e.right_inv hz]))
    ((continuousOn_chartVelocity he hX.contMDiff_field).continuousAt
      (e.open_target.mem_nhds h0)) (by
      have := hrate _ hx0 f F (by rw [e.right_inv h0]; exact hFd 0 h0)
        fun y hy => by simp only [F, e.left_inv hy]
      rw [e.right_inv h0] at this
      exact this ▸ h.splitting.cut.pos _ hf0)
  set D : M.carrier → ℝ := e.source.indicator fun x => E (e x)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    Bridge.Stable.contMDiff_indicator_comp_chart he hE hC hCO hEC
  have hC' : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCO)).isClosed
  have hCs : e.symm '' C ⊆ e.source := image_subset_iff.2 fun z hz => e.map_target (hCO hz)
  set f' : M.carrier → ℝ := fun x => f x + D x
  have hout : ∀ x ∉ e.symm '' C, f' =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hC'.isOpen_compl.mem_nhds hx] with y hy
    by_cases hys : y ∈ e.source
    · simp only [f', D, indicator_of_mem hys, hEC _ fun h => hy ⟨_, h, e.left_inv hys⟩, add_zero]
    · simp only [f', D, indicator_of_notMem hys, add_zero]
  have hin : ∀ x ∈ e.source, f' x = F (e x) + E (e x) := fun x hx => by
    simp only [f', F, D, indicator_of_mem hx, e.left_inv hx]
  have hpos : ∀ x ∈ e.symm '' C, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' x (X x) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt := hCO hz
    have hd := hFd z hzt
    have hd' : DifferentiableAt ℝ E z := hE.differentiable (by simp) _
    rw [hrate _ (e.map_target hzt) f' (fun w => F w + E w) (by
      rw [e.right_inv hzt]; exact hd.add hd') hin, e.right_inv hzt, fderiv_fun_add hd hd']
    exact hEd z hz
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) f' x → f' =ᶠ[𝓝 x] f ∧ IsCriticalPoint (𝓡 3) f x :=
    fun x hx => by
      have hxC : x ∉ e.symm '' C := fun h => (hpos x h).ne' (DFunLike.congr_fun hx.2 (X x))
      exact ⟨hout x hxC, (isCriticalPoint_iff_of_eventuallyEq (hout x hxC)).1 hx⟩
  have hneg : ∀ x, f' x < 0 ↔ f x < 0 := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hin x hx, hEs _ (e.map_source hx)]
      simp only [F, e.left_inv hx]
    · simp only [f', D, indicator_of_notMem hx, add_zero]
  refine ⟨f', a, ⟨⟨h.morse.1.add hD, fun x hx =>
    (h.morse.2 x (hcrit x hx).2).congr_of_eventuallyEq (hcrit x hx).1⟩,
    ⟨hX.contMDiff_field, fun x hx => hX.eq_zero x (hcrit x hx).2, fun x hx => ?_⟩,
    ⟨h.morse.1.add hD, fun x hx => ?_⟩, fun x hx => ?_⟩, hneg,
    fun x hx => hout x fun h => hx (hCs h), fun x hx => (hcrit x hx).2, ha, ?_⟩
  · by_cases hxC : x ∈ e.symm '' C
    · exact hpos x hxC
    · rw [Canon.differential_congr (hout x hxC)]
      exact hX.pos x fun hc => hx ((isCriticalPoint_iff_of_eventuallyEq (hout x hxC)).2 hc)
  · by_cases hxC : x ∈ e.symm '' C
    · exact hpos x hxC
    · rw [Canon.differential_congr (hout x hxC)]
      exact h.splitting.cut.pos x ((hout x hxC).self_of_nhds ▸ hx)
  · rw [hneg, isLowCritical_iff_of_eventuallyEq (hcrit x hx).1]
    exact h.splitting.neg_iff x (hcrit x hx).2
  · filter_upwards [(e.isOpen_inter_preimage isOpen_ball).mem_nhds (x := e.symm 0)
      (show e.symm 0 ∈ e.source ∩ e ⁻¹' ball 0 r from ⟨hx0, by simp [e.right_inv h0, hr]⟩)]
      with x hx
    rw [hin x hx.1]
    exact hEr _ hx.2

/-- In a chart in which an ordered function is a multiple of the model without critical points a
birth is inserted. -/
theorem IsOrdered.exists_isBirth (h : IsOrdered f X) {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (hball : closedBall 0 128 ⊆ ψ.target)
    {a : ℝ} (ha : 0 < a) (hf : ∀ x ∈ ψ.source, f x = a * flat 1 (-1) (ψ x)) :
    ∃ f' Y, IsOrdered f' Y ∧ IsBirth f f' 1 (-1) a 0 ψ := by
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  set E : Space → ℝ := fun y => a * (height 1 (-1) 0 y - flat 1 (-1) y)
  set D : M.carrier → ℝ := ψ.source.indicator fun x => E (ψ x)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    Bridge.Stable.contMDiff_indicator_comp_chart hψ
      (contDiff_const.mul ((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1))))
      (isCompact_closedBall _ _) h46 fun y hy => by
        rw [mem_closedBall_zero_iff, not_le] at hy
        simp [E, height_zero_eq_flat 1 (-1) (show 2048 ≤ ‖y‖ ^ 2 by nlinarith)]
  have hb : IsBirth f (fun x => f x + D x) 1 (-1) a 0 ψ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := ha
      mem_atlas := hψ
      closedBall_subset := hball
      eq_flat := fun x hx => by rw [hf x hx, add_zero]
      eq_height := fun x hx => by
        simp only [D, indicator_of_mem hx, E, hf x hx]
        ring
      eq_outside := fun x hx => by simp [D, indicator_of_notMem hx] }
  have hm : IsMorseFunction (𝓡 3) fun x => f x + D x := isMorseFunction_of_height hb.sq hb.sq'
    ha.ne' hψ (h.morse.1.add hD) h.morse hb.eq_height fun x hx =>
      hb.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hx (hyx ▸ ψ.map_target (h46 hy))
  obtain ⟨Y, hY⟩ := hb.exists_isSplitting_of_ne h.morse.1 hm.1 h.splitting (by norm_num)
    fun x _ => (sub_zero _).symm
  exact ⟨_, Y, ⟨hm, by simpa using hY⟩, hb⟩

end Chart

section Ball

variable {M : Type*} [TopologicalSpace M] {ψ : OpenPartialHomeomorph M Space}

/-- The part of a chart over a ball holds every smaller closed ball. -/
theorem closedBall_subset_restr_target {r s : ℝ} (hr : closedBall 0 r ⊆ ψ.target) (hrs : r < s) :
    closedBall 0 r ⊆ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 s)).target := fun y hy => by
  refine ⟨hr hy, (ψ.isOpen_inter_preimage isOpen_ball).interior_eq.symm ▸
    ⟨ψ.map_target (hr hy), ?_⟩⟩
  rw [mem_preimage, ψ.right_inv (hr hy)]
  exact closedBall_subset_ball hrs hy

/-- The part of a chart over a ball lies over the closed ball. -/
theorem restr_source_subset (s : ℝ) :
    (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 s)).source ⊆ ψ.symm '' closedBall 0 s := fun x hx =>
  ⟨ψ x, ball_subset_closedBall (interior_subset hx.2).2, ψ.left_inv hx.1⟩

/-- The closed balls in a chart are closed. -/
theorem isClosed_symm_image_closedBall [T2Space M] {r : ℝ} (hr : closedBall 0 r ⊆ ψ.target) :
    IsClosed (ψ.symm '' closedBall 0 r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hr)).isClosed

/-- A chart that holds a closed ball holds a larger one. -/
theorem exists_closedBall_subset_target {r : ℝ} (hr : closedBall 0 r ⊆ ψ.target) (h0 : 0 ≤ r) :
    ∃ s, r < s ∧ closedBall 0 s ⊆ ψ.target := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : Space) r).exists_cthickening_subset_open
    ψ.open_target hr
  exact ⟨δ + r, by linarith, by rwa [cthickening_closedBall hδ.le h0] at h⟩

end Ball

/-- A bend in a chart is one in every part of the chart that holds its ball. -/
theorem IsBendIn.restr {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {ψ : OpenPartialHomeomorph M Space} {U V : Set M} (h : IsBendIn ψ U V)
    {O : Set M} (hball : closedBall 0 128 ⊆ (ψ.restr O).target) : IsBendIn (ψ.restr O) U V where
  mem_maximalAtlas := (ψ.restr O).mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).mono inter_subset_left)
  closedBall_subset := hball
  mem_iff x hx := h.mem_iff x hx.1
  mem_iff_of_notMem x hx := Bridge.Stable.mem_iff_of_notMem_core h.mem_iff h.mem_iff_of_notMem
    fun hxs => not_lt.1 fun hlt => hx <| by
      have := (ψ.restr O).map_target
        (hball (mem_closedBall_zero_iff.2 (hlt.le.trans (by norm_num))))
      rwa [show (ψ.restr O).symm (ψ x) = x from ψ.left_inv hxs] at this

namespace SideFunctor

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}

variable {g : X.carrier → ℝ} {Z : X.carrier → Space} {E : Set X.carrier} {m m' : X.carrier}
  {p p' : (X.carrier → ℝ) × (X.carrier → Space)} {U V : BasedSide X}

/-- **Bends off the anchor are consistent.** -/
theorem IsConsistent.of_isBend (hS : S.IsSimpleOffParallels) (hn : S.IsNatural)
    (hE : IsAnchor g Z E X.basepoint m m') (hp : IsSideOf g Z E p U) (hp' : IsSideOf g Z E p' V)
    {ψ : OpenPartialHomeomorph X.carrier Space} (hψ : IsBendIn ψ U.carrier V.carrier)
    (hψE : Disjoint ψ.source E) {φ : S.obj U ≅ S.obj V} (hφ : S.IsBend ψ φ) :
    S.IsConsistent g Z E p p' φ := by
  let M : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  have hwψ : X.basepoint ∉ ψ.source := disjoint_right.1 hψE (mem_anchor hE hp.1)
  -- two balls about that of the bend
  obtain ⟨s, hs, hst⟩ := exists_closedBall_subset_target hψ.closedBall_subset (by norm_num)
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hrt := (closedBall_subset_closedBall hrs.le).trans hst
  have hE' : ∀ x ∈ E, x ∉ ψ.symm '' closedBall 0 s := fun x hx ⟨y, hy, hyx⟩ =>
    disjoint_left.1 hψE (ψ.map_target (hst hy)) (hyx ▸ hx)
  have h₁ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hr)
  have h₂ := hψ.restr (closedBall_subset_restr_target hψ.closedBall_subset hs)
  set ψ₁ := ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 r)
  set ψ₂ := ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 s)
  -- a function with the side which is the model near the centre
  have h0 : (0 : Space) ∈ ψ₂.target := h₂.closedBall_subset (mem_closedBall_self (by norm_num))
  have hfc : (flatCoord 1 (-1)).symm 0 = 0 :=
    (flatCoord 1 (-1)).symm_apply_eq.2 (flatCoord_zero 1 (-1)).symm
  set e := ψ₂.transHomeomorph (flatCoord 1 (-1))
  have he0 : e.symm 0 = ψ₂.symm 0 := congrArg ψ₂.symm hfc
  have hfU : ∀ x, p.1 x < 0 ↔ x ∈ U.carrier := fun x => (Set.ext_iff.1 hp.2 x).symm
  obtain ⟨f₁, a, hf₁, hneg, hout, hcrit, ha, hlin⟩ := hp.1.ordered.exists_eq_coord (M := M) (e := e)
    (transHomeomorph_mem_maximalAtlas_of_contDiff h₂.mem_maximalAtlas _
      (contDiff_flatCoord 1 (-1)) (contDiff_flatCoord_symm 1 (-1)))
    (show (flatCoord 1 (-1)).symm 0 ∈ ψ₂.target from hfc.symm ▸ h0) (by
      have h1 := (Bridge.Stable.mem_frontier_iff_flat h₂.mem_maximalAtlas
        (fun x hx => (h₂.mem_iff x hx).1) (ψ₂.map_target h0)).2
          (by rw [ψ₂.right_inv h0]; simp [flat])
      rw [hp.2] at h1
      rw [he0]
      exact frontier_lt_subset_eq hp.1.ordered.morse.1.continuous continuous_const h1)
    fun x hx => (hfU x).trans (h₂.mem_iff x hx).1
  rw [he0] at hlin
  have ha₁ : IsAnchored g Z E f₁ p.2 := ⟨hf₁, fun q hq => hp.1.isLinearZero q (hcrit q hq),
    fun x hx => ⟨(hout x fun hxe => hE' x hx (restr_source_subset s hxe)).trans (hp.1.eq x hx).1,
      (hp.1.eq x hx).2⟩⟩
  obtain ⟨χ, hχ⟩ := exists_isFlowOf hf₁.splitting.pseudoGradient.contMDiff_field
  have hf0 : f₁ (ψ₂.symm 0) = 0 := by
    rw [hlin.self_of_nhds, show e (ψ₂.symm 0) 0 = flat 1 (-1) (ψ₂ (ψ₂.symm 0)) from rfl,
      ψ₂.right_inv h0]
    simp [flat]
  -- the ball moved there
  obtain ⟨D, hDU, hDN, hfix, l, hl, hflat⟩ := Bridge.Stable.exists_isMove_shrink
    h₂.mem_maximalAtlas (r := r) (by linarith) (closedBall_subset_restr_target hrt hrs)
    (fun x hx => (h₂.mem_iff x hx).1) (hlin.and ((isClosed_spines hf₁.splitting.cut hχ).isOpen_compl
      |>.mem_nhds fun h => h ⟨0, by rwa [hχ.map_zero]⟩))
  have hDx : ∀ x, D x ∈ U.carrier ↔ x ∈ U.carrier := fun x => by
    conv_lhs => rw [← hDU.1]
    exact D.injective.mem_set_image
  have ha₂ := ha₁.pushField D.symm fun x hx => by
    filter_upwards [(isClosed_symm_image_closedBall hst).isOpen_compl.mem_nhds (hE' x hx)] with y hy
    exact D.symm_apply_eq.2 (hfix y fun h => hy (restr_source_subset s h)).symm
  set p₂ : (X.carrier → ℝ) × (X.carrier → Space) := (f₁ ∘ D.symm.symm, pushField D.symm p.2)
  have hp₂ : IsSideOf g Z E p₂ U := ⟨ha₂, Set.ext fun x => by
    show x ∈ U.carrier ↔ f₁ (D x) < 0
    rw [hneg, hfU, hDx]⟩
  -- the birth inserted in the model
  obtain ⟨f₂, Y, hf₂, hb⟩ := ha₂.ordered.exists_isBirth (M := M) h₁.mem_maximalAtlas
    h₁.closedBall_subset (mul_pos ha hl) fun x hx => by
      show f₁ (D x) = a * l * flat 1 (-1) (ψ x)
      have hy : ψ x ∈ closedBall (0 : Space) r := ball_subset_closedBall (interior_subset hx.2).2
      have h3 := (hflat _ hy).2
      have h4 : f₁ (D (ψ₂.symm (ψ x))) = a * e (D (ψ₂.symm (ψ x))) 0 :=
        (hDN ⟨_, ⟨_, hy, rfl⟩, rfl⟩).1
      rw [show ψ₂.symm (ψ x) = x from ψ.left_inv hx.1] at h3 h4
      rw [h4, show e (D x) 0 = flat 1 (-1) (ψ₂ (D x)) from rfl, h3, mul_assoc]
  have hV : V.carrier = {x | f₂ x < 0} := Set.ext fun x => by
    by_cases hx : x ∈ ψ₁.source
    · rw [(h₁.mem_iff x hx).2, mem_ofPred_eq, hb.eq_height x hx, add_zero]
      exact ⟨mul_neg_of_pos_of_neg (mul_pos ha hl),
        fun h => neg_of_mul_neg_right h (mul_pos ha hl).le⟩
    · rw [h₁.mem_iff_of_notMem x hx, mem_ofPred_eq, hb.eq_outside x hx]
      exact Set.ext_iff.1 hp₂.2 x
  have hK : ∀ x ∉ ψ.symm '' closedBall 0 r, x ∉ ψ₁.source := fun x hx h =>
    hx (restr_source_subset r h)
  have key := IsConsistent.of_isOpen hS hE hp₂ hp' (isFlowOf_pushField D.symm hχ)
    (isClosed_symm_image_closedBall hrt).isOpen_compl (fun x hx ⟨y, hy, hyx⟩ => ?_)
    (fun x hx h => hE' x hx (image_mono (closedBall_subset_closedBall hrs.le) h)) (φ := φ)
    (fun B hB hUB hVB => .bend hUB hVB h₁ (fun h => hwψ h.1)
      (disjoint_left.2 fun x hx hxB => hK x (hB hxB) hx)
      (hn.isBend_restr hψ hwψ hφ (ψ.isOpen_inter_preimage isOpen_ball) h₁)) hf₂ hV
      fun x hx => hb.eq_outside x (hK x hx)
  · simpa using (IsConsistent.refl hS hp hp₂).trans hE hp₂ key
  · have h3 : D (ψ₂.symm y) ∈ (spines χ f₁)ᶜ := (hDN ⟨_, ⟨y, hy, rfl⟩, rfl⟩).2
    refine h3 fun ⟨t, ht⟩ => hx ⟨t, ?_⟩
    rw [← hyx]
    show f₁ (D (D.symm (χ t (D (ψ₂.symm y))))) = 0
    rw [D.apply_symm_apply, ht]

end SideFunctor

end FurtherTheory.FloerNaturality

end
