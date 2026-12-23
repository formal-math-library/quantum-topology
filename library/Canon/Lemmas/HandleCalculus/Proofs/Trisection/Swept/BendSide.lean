/-
A bend of a good side is a good side with one more tube.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Restrict
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteGlue
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendBlend
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.BendTube

/-!
# The good side of a bend

Let a splitting set be cut out by a function `k` and let a Morse function of it be `k` plus a
large constant near the frontier and in a chart, in which `k` is a small multiple of the model
without critical points.  The birth of the bend in this chart, blended with the function of a tube
about the oval, has the germ of the tubes and the bend as a splitting set: so the bend is a good
side of the old tubes and the tube of the bend.

## Main definitions

* `HandleCalculus.Trisect.IsBendTube δ T`: the properties of the tube of a bend.

## Main results

* `HandleCalculus.Trisect.exists_isGoodSide_bend`: the bend is a good side.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting Canon.BirthModel Canon.FlowHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `T` is the tube in which the side of the box of the thinness `δ` of a bend meets the top. -/
structure IsBendTube (δ : ℝ) (T : ℝ × ℂ → E3) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ T
  /-- It has the period `2π`. -/
  periodic : ∀ s w, T (s + 2 * Real.pi, w) = T (s, w)
  /-- It is immersed. -/
  bijective : ∀ p, Bijective (fderiv ℝ T p)
  /-- Only a period separates points with one image. -/
  injective : ∀ s t w w', T (s, w) = T (t, w') → w = w' ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi)
  /-- The orbits of the side run to it in the region. -/
  exists_flow : ∀ p, ∃ t ≤ 0, (∀ t' ∈ Icc t 0, boxFlow t' (boxSide p) ∈ boxRegion δ) ∧
    (∀ t' ∈ Ioc t 0, -1 < discShare (boxScale δ (boxFlow t' (boxSide p)))) ∧
    discShare (boxScale δ (boxFlow t (boxSide p))) = -1 ∧
    discInv (boxScale δ (boxFlow t (boxSide p))) = (T p, 0)
  /-- It is thin about the oval, with the squashed radius given by the product. -/
  thin : ∀ p, ‖T p‖ ^ 2 < 1024 ∧ T p 0 < 6 ∧ birthTop (T p) < 0 ∧
    ovalProduct (T p) / (δ / 100) ^ 2 = ‖Cerf.squash p.2‖ ^ 2

/-- The squashed squared radius determines the squared radius. -/
theorem norm_sq_eq_of_squash {w : ℂ} {p : ℝ} (h : p = ‖Cerf.squash w‖ ^ 2) :
    p < 1 ∧ ‖w‖ ^ 2 = p / (1 - p) := by
  have h1 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h2 : 1 - p = (1 + ‖w‖ ^ 2)⁻¹ := h ▸ one_sub_norm_squash w
  have h3 : 0 < 1 - p := by rw [h2]; positivity
  refine ⟨by linarith, ?_⟩
  rw [eq_div_iff h3.ne', h2, show p = 1 - (1 + ‖w‖ ^ 2)⁻¹ by linarith]
  field_simp
  ring

/-- On the oval's side the birth is negative. -/
theorem birthTop_neg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 400) {x : E3}
    (hx : x ∈ ovalSlab (1 / 2)) (hn : ‖x‖ ^ 2 < 1024) (hp : ovalProduct x < (δ / 100) ^ 2) :
    birthTop x < 0 := by
  obtain ⟨hV, hW, -, -⟩ := bounds_of_slab hδ hδ' hx hp
  obtain ⟨hd, -, -⟩ := discInv_discCoord_top hn (by linarith [hx.1])
  have h := bendSweep_eq hd
  rw [bendSweep_zero, height_top hn.le] at h
  change birthTop x < 0
  rw [show birthTop x = _ from h]
  nlinarith [norm_nonneg (discCoord (x, (0 : ℝ))).2]

/-- **The constants of a bend**: a thinness, the tube and a bound for the multiple of the birth. -/
theorem exists_bendConstants : ∃ (δ : ℝ) (T : ℝ × ℂ → E3) (κ₀ : ℝ), 0 < δ ∧ δ ≤ 1 / 400 ∧
    IsBendTube δ T ∧ 0 < κ₀ ∧ ∀ c ≥ (3 : ℝ), ∀ κ ∈ Ioo 0 κ₀, ∀ p,
      ovalProduct (T p) / (δ / 100) ^ 2 ∈ Ioc (9 / 25 : ℝ) (9 / 20) →
      fderiv ℝ (blendTop c κ ((δ / 100) ^ 2)) (T p) = 0 →
      ∃ d : Fin 3 → ℝ, (∀ l, d l ≠ 0) ∧ 0 < d 1 ∧ 0 < d 2 ∧ ∀ u v,
        fderiv ℝ (fderiv ℝ (blendTop c κ ((δ / 100) ^ 2))) (T p) u v = ∑ l, d l * u l * v l := by
  obtain ⟨ε, hε, hε2, hslab⟩ := exists_ovalSlab
  set δ := min ε (1 / 400)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨T, hT, hper, hbij, hinj, hflow, hmem, -⟩ :=
    exists_bendTube hδ (min_le_right _ _) (min_le_left ε (1 / 400))
  obtain ⟨κ₀, hκ₀, hcrit⟩ := exists_blend_critical hε2 hslab (k := (δ / 100) ^ 2) (by positivity)
  have hsub : ∀ p, T p ∈ ovalSlab (1 / 2) := fun p =>
    ⟨(hmem p).1.1, (hmem p).1.2.1, (hmem p).1.2.2.1, (hmem p).1.2.2.2.trans hε2⟩
  refine ⟨δ, T, κ₀, hδ, min_le_right _ _, ⟨hT, hper, hbij, hinj, hflow, fun p => ⟨(hmem p).2.1,
    by linarith [abs_le.1 (hmem p).1.1],
      birthTop_neg hδ (min_le_right _ _) (hsub p) (hmem p).2.1 ?_,
      (hmem p).2.2⟩⟩, hκ₀,
    fun c hc κ hκ p hp h0 => ?_⟩
  · have h := (norm_sq_eq_of_squash (hmem p).2.2).1
    rwa [div_lt_one (by positivity)] at h
  rcases hp.2.eq_or_lt with e | hlt
  swap
  · exact hcrit c hc κ hκ _ (hmem p).1 ⟨hp.1, hlt⟩ h0
  -- at the outer end the blend has the derivative of the birth
  exfalso
  have h5 := (hmem p).1.1
  have hd := hasFDerivAt_blendTop (c := c) (κ := κ) (k := (δ / 100) ^ 2)
    (show T p 0 < 6 by linarith [abs_le.1 h5]) (e ▸ (by norm_num : (9 / 20 : ℝ) < 1))
  have hs : deriv blendShare (9 / 20) = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall
    fun q => by rw [(blendShare_spec (9 / 20)).2.2 (by norm_num)]; exact (blendShare_spec q).1.2)
  rw [hd.fderiv, e] at h0
  simp only [blendRate, (blendShare_spec (9 / 20)).2.2 (by norm_num), hs,
    (expNegInvGlue_derivs _).1] at h0
  norm_num [expNegInvGlue.zero] at h0
  have e0 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 1)
  have e1 := DFunLike.congr_fun h0 (EuclideanSpace.single 1 1)
  have e2 := DFunLike.congr_fun h0 (EuclideanSpace.single 2 1)
  simp [hκ.1.ne'] at e0 e1 e2
  have hx : T p = axisPoint (T p 0) := by
    ext i; fin_cases i <;> simp [axisPoint, e1, e2]
  rw [hx, ovalProduct_axisPoint (by linarith [abs_le.1 h5])] at e
  rw [show T p 0 ^ 2 - 1 = 0 from e0] at e
  norm_num at e

/-- The blend is smooth left of `6` where the product is below one. -/
theorem contDiffAt_blendTop (c κ k : ℝ) {x : E3} (hx : x 0 < 6) (hp : ovalProduct x / k < 1) :
    ContDiffAt ℝ ∞ (blendTop c κ k) x := by
  have h6 : 6 - x 0 ≠ 0 := by linarith
  have hl : ContDiffAt ℝ ∞ ovalLift x := by
    unfold ovalLift; fun_prop (disch := exact h6)
  have hA : ContDiffAt ℝ ∞ ovalPlane x := by
    unfold ovalPlane; fun_prop (disch := exact h6)
  have hP : ContDiffAt ℝ ∞ (fun y => ovalProduct y / k) x := by
    unfold ovalProduct; fun_prop
  have hG : ContDiffAt ℝ ∞ (fun y => tubeLevel (ovalProduct y / k)) x :=
    (hP.div (contDiffAt_const.sub hP) (by linarith)).sub contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun y => blendShare (ovalProduct y / k)) x :=
    contDiff_blendShare.contDiffAt.comp x hP
  have he : ContDiffAt ℝ ∞ (fun y => expNegInvGlue (9 / 20 - ovalProduct y / k)) x :=
    expNegInvGlue.contDiff.contDiffAt.comp x (contDiffAt_const.sub hP)
  have hF : ContDiffAt ℝ ∞ birthTop x := by
    unfold birthTop; fun_prop
  exact ((contDiffAt_const.sub hw).mul hG).add
    (hw.mul ((contDiffAt_const.add (contDiffAt_const.mul hF)).sub he))

variable {M : ClosedOrientedManifold 3}

/-- **The bend of a good side is a good side** of the tubes and the tube of the bend. -/
theorem exists_isGoodSide_bend {δ κ₀ : ℝ} {T : ℝ × ℂ → E3} (hT : IsBendTube δ T)
    (hblend : ∀ c ≥ (3 : ℝ), ∀ κ ∈ Ioo 0 κ₀, ∀ p,
      ovalProduct (T p) / (δ / 100) ^ 2 ∈ Ioc (9 / 25 : ℝ) (9 / 20) →
      fderiv ℝ (blendTop c κ ((δ / 100) ^ 2)) (T p) = 0 →
      ∃ d : Fin 3 → ℝ, (∀ l, d l ≠ 0) ∧ 0 < d 1 ∧ 0 < d 2 ∧ ∀ u v,
        fderiv ℝ (fderiv ℝ (blendTop c κ ((δ / 100) ^ 2))) (T p) u v = ∑ l, d l * u l * v l)
    {f k : M.carrier → ℝ} {c κ : ℝ} (hc : 3 ≤ c) (hκ : κ ∈ Ioo 0 κ₀)
    (hf : IsMorseFunction (𝓡 3) f) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hU : IsSplittingSet f {x | k x < 0})
    (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x)
    (hzero : ∀ x, k x = 0 → f =ᶠ[𝓝 x] fun y => k y + c)
    {ψ : OpenPartialHomeomorph M.carrier E3} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier)
    (hball : closedBall 0 128 ⊆ ψ.target)
    (hkflat : ∀ x ∈ ψ.source, k x = κ * flat 1 (-1) (ψ x) ∧ f x = k x + c)
    {n : ℕ} {S : Fin n → ℝ × ℂ → M.carrier} (hS : IsTubes S) {g : M.carrier → ℝ}
    (hg : IsTubeFun S (3 / 4) g) (hgf : ∀ x ∈ tubeDomain S (3 / 4), f =ᶠ[𝓝 x] g)
    (hSU : tubeDomain S (3 / 4) ⊆ {x | k x < 0}) (hSψ : ∀ i p, S i p ∉ ψ.source) :
    IsTubes (Fin.snoc S (ψ.symm ∘ T)) ∧ ∃ g', IsTubeFun (Fin.snoc S (ψ.symm ∘ T)) (3 / 4) g' ∧
      IsGoodSide g' (tubeDomain (Fin.snoc S (ψ.symm ∘ T)) (3 / 4))
        {x | k x + ψ.source.indicator (fun x => κ * (height 1 (-1) 0 (ψ x) - flat 1 (-1) (ψ x))) x
          < 0} := by
  classical
  set S' : Fin (n + 1) → ℝ × ℂ → M.carrier := Fin.snoc S (ψ.symm ∘ T)
  have hS'c : ∀ i, S' i.castSucc = S i := fun i => Fin.snoc_castSucc ..
  have hS'l : S' (Fin.last n) = ψ.symm ∘ T := Fin.snoc_last ..
  have hTt : ∀ p, T p ∈ ψ.target := fun p =>
    hball (mem_closedBall_zero_iff.2 (by nlinarith [(hT.thin p).1, norm_nonneg (T p)]))
  have hnew : ∀ p, ψ.symm (T p) ∈ ψ.source ∧ ψ (ψ.symm (T p)) = T p := fun p =>
    ⟨ψ.map_target (hTt p), ψ.right_inv (hTt p)⟩
  have hS' : IsTubes S' := by
    refine ⟨Fin.forall_fin_succ'.2 ⟨fun i => (hS'c i).symm ▸ hS.contMDiff i, ?_⟩,
      Fin.forall_fin_succ'.2 ⟨fun i => (hS'c i).symm ▸ hS.periodic i, ?_⟩,
      Fin.forall_fin_succ'.2 ⟨fun i => (hS'c i).symm ▸ hS.mfderiv_bijective i, ?_⟩, ?_⟩
    · rw [hS'l]
      have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ψ.symm ∘ T) := fun p =>
        (contMDiffAt_symm_of_mem_maximalAtlas hψ (hTt p)).comp p hT.contDiff.contMDiff.contMDiffAt
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    · intro s w
      simp [hS'l, hT.periodic]
    · intro p
      rw [hS'l]
      have h : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ψ.symm ∘ T) p) := by
        have hl := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (hTt p)
        rw [mfderiv_comp p (hl.mdifferentiableAt (by simp))
          (hT.contDiff.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
        exact (hl.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (hT.bijective p)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    · intro i j s t w w' e
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · obtain ⟨rfl, h⟩ := hS.injective i j s t w w' (by rwa [hS'c, hS'c] at e)
        exact ⟨rfl, h⟩
      · rw [hS'c, hS'l] at e
        exact absurd (e ▸ (hnew (t, w')).1) (hSψ i (s, w))
      · rw [hS'c, hS'l] at e
        exact absurd (e.symm ▸ (hnew (s, w)).1) (hSψ j (t, w'))
      · rw [hS'l] at e
        exact ⟨rfl, hT.injective s t w w' (ψ.symm.injOn (hTt _) (hTt _) e)⟩
  obtain ⟨g', hg'⟩ := exists_isTubeFun hS' (show (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 by norm_num)
  refine ⟨hS', g', hg', ?_⟩
  -- the plain birth
  set K : E3 → ℝ := fun y => κ * (height 1 (-1) 0 y - flat 1 (-1) y)
  set E : M.carrier → ℝ := ψ.source.indicator fun x => K (ψ x)
  set k' : M.carrier → ℝ := fun x => k x + E x
  set f₁ : M.carrier → ℝ := fun x => f x + E x
  have h46 : closedBall (0 : E3) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ E :=
    (contMDiff_indicator_chart hψ (X := fun q => K q.2)
      ((contDiff_const.mul ((contDiff_height 1 (-1) 0).sub (contDiff_flat 1 (-1)))).comp
        contDiff_snd).contDiffOn (isCompact_closedBall _ _) h46 fun _ z _ hz => by
          rw [mem_closedBall_zero_iff, not_le] at hz
          simp [K, height_zero_eq_flat 1 (-1) (show 2048 ≤ ‖z‖ ^ 2 by nlinarith)]).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hbirth : IsBirth f f₁ 1 (-1) κ c ψ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := hκ.1
      mem_atlas := hψ
      closedBall_subset := hball
      eq_flat := fun x hx => by rw [(hkflat x hx).2, (hkflat x hx).1]
      eq_height := fun x hx => by
        simp only [f₁, E, indicator_of_mem hx, K, (hkflat x hx).2, (hkflat x hx).1]; ring
      eq_outside := fun x hx => by simp [f₁, E, indicator_of_notMem hx] }
  have hf₁ : IsMorseFunction (𝓡 3) f₁ := isMorseFunction_of_height hbirth.sq hbirth.sq' hκ.1.ne' hψ
    (hf.1.add hE) hf hbirth.eq_height fun x hx => hbirth.eventuallyEq (x := x)
      fun ⟨y, hy, hyx⟩ => hx (hyx ▸ ψ.map_target (h46 hy))
  have hk' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' := hk.add hE
  have hk'in : ∀ x ∈ ψ.source, k' x = κ * height 1 (-1) 0 (ψ x) := fun x hx => by
    simp only [k', E, indicator_of_mem hx, K, (hkflat x hx).1]; ring
  -- near its zeros the birth is the new cut plus the constant
  have hzero₁ : ∀ x, k' x = 0 → f₁ =ᶠ[𝓝 x] fun y => k' y + c := fun x hx => by
    by_cases hxs : x ∈ ψ.source
    · filter_upwards [ψ.open_source.mem_nhds hxs] with y hy
      simp only [f₁, k', (hkflat y hy).2]
      ring
    · have : k x = 0 := by simpa [k', E, indicator_of_notMem hxs] using hx
      filter_upwards [hzero x this] with y hy
      simp only [f₁, k', hy]
      ring
  -- about the oval the blend
  set p : M.carrier → ℝ := fun x => ovalProduct (ψ x) / (δ / 100) ^ 2
  set F : M.carrier → ℝ := fun x => blendTop c κ ((δ / 100) ^ 2) (ψ x)
  set C : Set M.carrier := (fun q => ψ.symm (T q)) '' (univ ×ˢ closedBall (0 : ℂ) 1)
  set f' : M.carrier → ℝ := fun x => if x ∈ C then (if p x < 73 / 200 then g' x else F x) else f₁ x
  have hp : ∀ q, p (ψ.symm (T q)) = ‖Cerf.squash q.2‖ ^ 2 := fun q => by
    simp only [p, (hnew q).2, (hT.thin q).2.2.2]
  have hgerm : ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → 1 / 5 ≤ ‖Cerf.squash q.2‖ ^ 2 →
      g' (ψ.symm (T q)) = tubeLevel (p (ψ.symm (T q))) := fun q hq h5 => by
    obtain ⟨h1, h2⟩ := norm_sq_eq_of_squash (hp q)
    have h := hg'.eq_germ (Fin.last n) q.1 q.2 hq
    rw [hS'l, comp_apply] at h
    rw [h, tubeGerm_eq, h2, tubeLevel]
    · norm_num
    · rw [h2, le_div_iff₀ (by linarith)]
      linarith [hp q]
  have hblend_low : ∀ q, p (ψ.symm (T q)) ≤ 37 / 100 →
      F (ψ.symm (T q)) = tubeLevel (p (ψ.symm (T q))) := fun q h => by
    have : blendShare (p (ψ.symm (T q))) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    simp only [p] at this
    simp [F, blendTop, blendProfile, this, p]
  have hblend_high : ∀ q, 9 / 20 ≤ p (ψ.symm (T q)) → F (ψ.symm (T q)) = f₁ (ψ.symm (T q)) :=
    fun q h => by
    obtain ⟨hs, he⟩ := hnew q
    simp only [F, blendTop, blendProfile, he,
      (blendShare_spec (ovalProduct (T q) / (δ / 100) ^ 2)).2.2
      (by simp only [p, he] at h; linarith)]
    rw [hbirth.eq_height _ hs, he, height_top (hT.thin q).1.le, expNegInvGlue.zero_of_nonpos
      (by simp only [p, he] at h; linarith), birthTop]
    ring
  -- the open tube and its compact part
  have hloc : IsOpenMap fun q : ℝ × ℂ => ψ.symm (T q) := fun O hO => by
    have hTo : IsOpenMap T := fun O hO => isOpen_iff_mem_nhds.2 fun y ⟨q, hq, hqy⟩ => hqy ▸ by
      have h := (ContDiffAt.hasStrictFDerivAt (hT.contDiff.contDiffAt (x := q)) (by simp))
      rw [← h.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hT.bijective q).2)]
      exact image_mem_map (hO.mem_nhds hq)
    show IsOpen ((fun q => ψ.symm (T q)) '' O)
    rw [show (fun q => ψ.symm (T q)) = ψ.symm ∘ T from rfl, image_comp]
    exact ψ.symm.isOpen_image_of_subset_source (hTo O hO) (by
      rintro _ ⟨q, -, rfl⟩
      exact hTt q)
  have hCc : IsCompact C := isCompact_tube_image
    (ψ.continuousOn_symm.comp_continuous hT.contDiff.continuous hTt) (fun s w => by
      simp [hT.periodic]) 1
  have hpC : ContinuousOn p C := by
    rintro _ ⟨q, -, rfl⟩
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div_const ?_ _)
    refine ContinuousAt.comp (g := ovalProduct) ?_ (ψ.continuousAt (hnew q).1)
    rw [(hnew q).2]
    exact (hasFDerivAt_ovalProduct (hT.thin q).2.1).continuousAt
  set C₀ : Set M.carrier := C ∩ p ⁻¹' Iic (9 / 20)
  have hC₀ : IsClosed C₀ := hpC.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Iic
  have hlt : ∀ q : ℝ × ℂ, p (ψ.symm (T q)) ≤ 9 / 20 → ‖q.2‖ < 1 := fun q h => by
    obtain ⟨h1, h2⟩ := norm_sq_eq_of_squash (hp q)
    have : ‖q.2‖ ^ 2 < 1 := by rw [h2, div_lt_one (by linarith)]; linarith
    nlinarith [norm_nonneg q.2]
  have hopen : IsOpen ((fun q => ψ.symm (T q)) '' (univ ×ˢ ball (0 : ℂ) 1)) :=
    hloc _ (isOpen_univ.prod isOpen_ball)
  have hpAt : ∀ q : ℝ × ℂ, ContinuousAt (fun r => p (ψ.symm (T r))) q := fun q => by
    simp only [hp]
    exact ((Cerf.contDiff_squash.continuous.comp continuous_snd).norm.pow 2).continuousAt
  have hmap : ∀ q (P : ℝ → Prop), IsOpen {r | P r} → P (p (ψ.symm (T q))) → ‖q.2‖ < 1 →
      ∀ᶠ y in 𝓝 (ψ.symm (T q)), ∃ r : ℝ × ℂ, ‖r.2‖ < 1 ∧ y = ψ.symm (T r) ∧ P (p y) := by
    intro q P hPo hPq hq
    have hO : {r : ℝ × ℂ | ‖r.2‖ < 1 ∧ P (p (ψ.symm (T r)))} ∈ 𝓝 q := inter_mem
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hq)
      ((hpAt q).eventually (hPo.mem_nhds hPq))
    filter_upwards [hloc.image_mem_nhds hO] with y ⟨r, ⟨hr, hr'⟩, e⟩
    exact ⟨r, hr, e.symm, e ▸ hr'⟩
  have hCmem : ∀ r : ℝ × ℂ, ‖r.2‖ < 1 → ψ.symm (T r) ∈ C := fun r hr =>
    ⟨r, ⟨trivial, mem_closedBall_zero_iff.2 hr.le⟩, rfl⟩
  have hA : ∀ q, p (ψ.symm (T q)) < 37 / 100 → f' =ᶠ[𝓝 (ψ.symm (T q))] g' := fun q h => by
    filter_upwards [hmap q (· < 37 / 100) (isOpen_Iio) h (hlt q (by linarith))]
      with y ⟨r, hr, hy, hyp⟩
    simp only [f', if_pos (hy ▸ hCmem r hr : y ∈ C)]
    split_ifs with h'
    · rfl
    · subst hy
      rw [hblend_low r hyp.le, hgerm r hr]
      rw [← hp]
      linarith
  have hB : ∀ q, 9 / 25 < p (ψ.symm (T q)) → p (ψ.symm (T q)) ≤ 9 / 20 →
      f' =ᶠ[𝓝 (ψ.symm (T q))] F := fun q h h' => by
    filter_upwards [hmap q (9 / 25 < ·) (isOpen_Ioi) h (hlt q h')] with y ⟨r, hr, hy, hyp⟩
    simp only [f', if_pos (hy ▸ hCmem r hr : y ∈ C)]
    split_ifs with h''
    · subst hy
      rw [hblend_low r (by linarith), hgerm r hr]
      rw [← hp]
      linarith
    · rfl
  have hout : ∀ x ∉ C₀, f' =ᶠ[𝓝 x] f₁ := fun x hx => by
    filter_upwards [hC₀.isOpen_compl.mem_nhds hx] with y hy
    by_cases hyC : y ∈ C
    · have hyp : 9 / 20 < p y := not_le.1 fun h => hy ⟨hyC, h⟩
      simp only [f', if_pos hyC, if_neg (show ¬p y < 73 / 200 by linarith)]
      obtain ⟨r, -, rfl⟩ := hyC
      exact hblend_high r hyp.le
    · exact if_neg hyC
  have hgd := hg'.isGoodDomain hS' (by norm_num)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : x ∈ C₀
    · obtain ⟨⟨q, -, rfl⟩, hq⟩ := hx
      rcases lt_or_ge (p (ψ.symm (T q))) (37 / 100) with h | h
      · exact (hg'.contMDiff _).congr_of_eventuallyEq (hA q h)
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hB q (by linarith) hq)
        obtain ⟨hs, he⟩ := hnew q
        refine ContMDiffAt.comp (g := blendTop c κ ((δ / 100) ^ 2)) _ ?_
          (contMDiffAt_of_mem_maximalAtlas hψ hs)
        rw [he]
        exact (contDiffAt_blendTop c κ _ (hT.thin q).2.1
          (by simpa [p, he] using (norm_sq_eq_of_squash (hp q)).1)).contMDiffAt
    · exact (hf₁.1.contMDiffAt).congr_of_eventuallyEq (hout x hx)
  -- the critical points inside are low, and they are below
  have hin : ∀ x ∈ C₀, k' x < 0 ∧ (IsCriticalPoint (𝓡 3) f' x →
      IsNondegenerateCriticalPoint (𝓡 3) f' x ∧ IsLowCritical f' x) := by
    rintro x ⟨⟨q, -, rfl⟩, hq⟩
    obtain ⟨hs, he⟩ := hnew q
    refine ⟨?_, fun hc' => ?_⟩
    · rw [hk'in _ hs, he, height_top (hT.thin q).1.le]
      exact mul_neg_of_pos_of_neg hκ.1 (hT.thin q).2.2.1
    rcases le_or_gt (p (ψ.symm (T q))) (9 / 25) with h | h
    · have hev := hA q (by linarith)
      have hN : ψ.symm (T q) ∈ tubeDomain S' (3 / 4) := by
        refine mem_iUnion.2
          ⟨Fin.last n, q, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, by rw [hS'l]; rfl⟩
        obtain ⟨h1, h2⟩ := norm_sq_eq_of_squash (hp q)
        have : ‖q.2‖ ^ 2 ≤ (3 / 4) ^ 2 := by
          rw [h2, div_le_iff₀ (by linarith)]; linarith
        exact pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero |>.1 this
      have hcg := (isCriticalPoint_iff_of_eventuallyEq hev).1 hc'
      obtain ⟨-, L, hL⟩ := hgd.low _ hN hcg
      exact ⟨(hgd.nondegenerate _ hN hcg).congr_of_eventuallyEq hev, hc', L, fun v hv => by
        rw [chartHessian_congr_of_eventuallyEq hev]; exact hL v hv⟩
    · have hev := hB q h hq
      have hev' : f' ∘ ψ.symm =ᶠ[𝓝 (T q)] blendTop c κ ((δ / 100) ^ 2) := by
        filter_upwards [(ψ.continuousAt_symm (hTt q)).eventually hev,
          ψ.open_target.mem_nhds (hTt q)] with y hy hy'
        rw [comp_apply, hy]
        simp only [F, ψ.right_inv hy']
      have hcrit' := (isCriticalPoint_iff_of_param ψ.open_target
        (contMDiffOn_symm_of_mem_maximalAtlas hψ) ψ.symm.injOn (fun y hy =>
          ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ hy).mfderivToContinuousLinearEquiv
            (by simp)).bijective) hsm (hTt q)).1 hc'
      rw [hev'.fderiv_eq] at hcrit'
      obtain ⟨d, hd, hd1, hd2, hH⟩ := hblend c hc κ hκ q
        ⟨by simpa [p, he] using h, by simpa [p, he] using hq⟩ hcrit'
      exact isNondegenerate_isLow_of_param ψ.open_target
        (contMDiffOn_symm_of_mem_maximalAtlas hψ) ψ.symm.injOn (fun y hy =>
          ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ hy).mfderivToContinuousLinearEquiv
            (by simp)).bijective) hsm (hTt q) hev' hcrit' hd hH ⟨1, 2, by decide, hd1, hd2⟩
  have hm : IsMorseFunction (𝓡 3) f' := ⟨hsm, fun x hx => by
    by_cases hxC : x ∈ C₀
    · exact ((hin x hxC).2 hx).1
    · exact (hf₁.2 x
        ((isCriticalPoint_iff_of_eventuallyEq (hout x hxC)).1 hx)).congr_of_eventuallyEq
        (hout x hxC)⟩
  -- the bend is its splitting set
  obtain ⟨X₀, h₀, hs₀, hh₀⟩ := id hU
  have hiff : ∀ x, IsCriticalPoint (𝓡 3) f' x → (k' x < 0 ↔ IsLowCritical f' x) := by
    intro x hx
    by_cases hxC : x ∈ C₀
    · exact iff_of_true (hin x hxC).1 ((hin x hxC).2 hx).2
    have hev := hout x hxC
    have hx₁ := (isCriticalPoint_iff_of_eventuallyEq hev).1 hx
    have hlow : IsLowCritical f' x ↔ IsLowCritical f₁ x :=
      and_congr (isCriticalPoint_iff_of_eventuallyEq hev)
        (by rw [chartHessian_congr_of_eventuallyEq hev])
    rw [hlow]
    rcases hbirth.eq_or_of_isCriticalPoint hf₁.1 hx₁ with rfl | rfl | ⟨hxs, hev₁, hxf⟩
    · have h1 : axisPoint 1 ∈ ψ.target := hbirth.axisPoint_mem_target (by norm_num)
      rw [hk'in _ (ψ.map_target h1), ψ.right_inv h1,
        hbirth.isLowCritical_iff hf₁.1 (by norm_num)]
      refine iff_of_true (mul_neg_of_pos_of_neg hκ.1 ?_) (by norm_num)
      rw [height_top (by simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])]
      simp [axisPoint]
      norm_num
    · have h1 : axisPoint (-1) ∈ ψ.target := hbirth.axisPoint_mem_target (by norm_num)
      rw [hk'in _ (ψ.map_target h1), ψ.right_inv h1,
        hbirth.isLowCritical_iff hf₁.1 (by norm_num)]
      refine iff_of_false (not_lt.2 (mul_nonneg hκ.1.le ?_)) (by norm_num)
      rw [height_top (by simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])]
      simp [axisPoint]
      norm_num
    · have e : k' x = k x := by simp [k', E, indicator_of_notMem hxs]
      rw [e, show k x < 0 ↔ h₀ x < 0 from (Set.ext_iff.1 hh₀ x).symm, hs₀.neg_iff x hxf]
      exact and_congr (isCriticalPoint_iff_of_eventuallyEq hev₁).symm
        (by rw [chartHessian_congr_of_eventuallyEq hev₁])
  have hregk : ∀ x, k' x = 0 → ¬IsCriticalPoint (𝓡 3) k' x := fun x hx hc' => by
    have hcf : IsCriticalPoint (𝓡 3) f₁ x := by
      refine (isCriticalPoint_iff_of_eventuallyEq ((hzero₁ x hx).trans
        (Eventually.of_forall fun y => add_comm _ _))).2 ?_
      exact (isCriticalPoint_const_add_iff hk' c x).2 hc'
    rcases hbirth.eq_or_of_isCriticalPoint hf₁.1 hcf with rfl | rfl | ⟨hxs, hev₁, hxf⟩
    · have h1 : axisPoint 1 ∈ ψ.target := hbirth.axisPoint_mem_target (by norm_num)
      rw [hk'in _ (ψ.map_target h1), ψ.right_inv h1, height_top (by
        simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])] at hx
      simp [axisPoint, hκ.1.ne'] at hx
      norm_num at hx
    · have h1 : axisPoint (-1) ∈ ψ.target := hbirth.axisPoint_mem_target (by norm_num)
      rw [hk'in _ (ψ.map_target h1), ψ.right_inv h1, height_top (by
        simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])] at hx
      simp [axisPoint, hκ.1.ne'] at hx
      norm_num at hx
    · have hk0 : k x = 0 := by simpa [k', E, indicator_of_notMem hxs] using hx
      refine hreg x hk0 ((isCriticalPoint_const_add_iff hk c x).1 ?_)
      exact (isCriticalPoint_iff_of_eventuallyEq ((hzero x hk0).trans
        (Eventually.of_forall fun y => add_comm _ _))).1 hxf
  have hsplit : IsSplittingSet f' {x | k' x < 0} := by
    refine isSplittingSet_of_forall hm hk' (fun x hx => ?_) hiff
    have hxC : x ∉ C₀ := fun h => (hin x h).1.ne hx
    obtain ⟨W, hW, V, -, hV⟩ := exists_local_field_pos hk' (hregk x hx)
    refine ⟨V x, ?_, hV x (mem_of_mem_nhds hW)⟩
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f' x = differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k' y + c) x
      from ((hout x hxC).trans (hzero₁ x hx)).mfderiv_eq]
    refine lt_of_lt_of_eq (hV x (mem_of_mem_nhds hW)) ?_
    exact congrArg (fun D : E3 →L[ℝ] ℝ => D (V x))
      (((hk'.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const c x)).mfderiv.trans (add_zero _)).symm
  refine ⟨f', hm, fun x hx => ?_, hsplit, fun x hx => ?_⟩
  · obtain ⟨i, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hx
    have hq' : ‖q.2‖ ≤ 3 / 4 := mem_closedBall_zero_iff.1 hq
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [hS'c]
      have hmem : S i q ∈ tubeDomain S (3 / 4) := mem_iUnion.2 ⟨i, q, ⟨trivial, hq⟩, rfl⟩
      have hnc : S i q ∉ C₀ := fun h => by
        obtain ⟨r, -, hr⟩ := h.1
        exact hSψ i q (hr ▸ (hnew r).1)
      have hev₁ : f₁ =ᶠ[𝓝 (S i q)] f := hbirth.eventuallyEq fun ⟨y, hy, hyx⟩ =>
        hSψ i q (hyx ▸ ψ.map_target (h46 hy))
      have hgg : g =ᶠ[𝓝 (S i q)] g' := by
        have ho : IsOpen (S i '' (univ ×ˢ ball (0 : ℂ) 1)) :=
          Site.isOpen_tube_image hS i isOpen_ball
        filter_upwards [ho.mem_nhds ⟨q, ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩]
          with y hy'
        obtain ⟨⟨s, w⟩, ⟨-, hw⟩, hy⟩ := hy'
        rw [← hy, hg.eq_germ i s w (mem_ball_zero_iff.1 hw), ← hS'c i,
          hg'.eq_germ _ s w (mem_ball_zero_iff.1 hw)]
      exact ((hout _ hnc).trans hev₁).trans ((hgf _ hmem).trans hgg)
    · rw [hS'l]
      refine hA q ?_
      obtain ⟨h1, h2⟩ := norm_sq_eq_of_squash (hp q)
      have h3 : p (ψ.symm (T q)) / (1 - p (ψ.symm (T q))) ≤ 9 / 16 := by
        rw [← h2]; nlinarith [norm_nonneg q.2]
      rw [div_le_iff₀ (by linarith)] at h3
      linarith
  · obtain ⟨i, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hx
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [hS'c]
      show k' (S i q) < 0
      rw [show k' (S i q) = k (S i q) by simp [k', E, indicator_of_notMem (hSψ i q)]]
      exact hSU (mem_iUnion.2 ⟨i, q, ⟨trivial, hq⟩, rfl⟩)
    · rw [hS'l, comp_apply]
      show k' _ < 0
      rw [hk'in _ (hnew q).1, (hnew q).2, height_top (hT.thin q).1.le]
      exact mul_neg_of_pos_of_neg hκ.1 (hT.thin q).2.2.1

end HandleCalculus.Trisect

end
