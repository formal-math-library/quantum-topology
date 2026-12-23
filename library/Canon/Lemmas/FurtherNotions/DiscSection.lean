/-
Developing maps of similarity structures on compact surfaces.
-/
import Canon.Lemmas.FurtherNotions.PlaneSimilarity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.SeparatedMap

/-!
# Developing maps of compact similarity surfaces

Let `F` be the universal cover of a compact surface with a similarity structure, `f : F → ℂ` its
developing map and `H` its holonomy. If `H` consists of isometries, then `f` is onto. If `H` fixes
the point `0` and does not consist of isometries, then `f` takes all values but `0`.

The proofs extend sections of `f` over discs: the surface is compact, so the radii of such discs are
bounded below by a multiple of any length that `H` changes by its stretch factors.

## Main results

* `FurtherNotions.planeSimilarities.existsUnique_smul_eq`: a similarity that is not an isometry fixes
  exactly one point.
* `FurtherNotions.range_eq_univ`: the image of the developing map if the holonomy is by isometries.
* `FurtherNotions.range_eq_compl_zero`: the image of the developing map if it is not.
-/

open Topology Metric Set Filter

noncomputable section

namespace FurtherNotions

namespace planeSimilarities

/-- A similarity of the plane that is not an isometry fixes exactly one point. -/
theorem existsUnique_smul_eq (g : planeSimilarities) (h : stretch g ≠ 1) :
    ∃! z : ℂ, g • z = z := by
  have key (g : planeSimilarities) (h : stretch g < 1) : ∃ z : ℂ, g • z = z := by
    have h1 : ContractingWith ⟨stretch g, (stretch_pos g).le⟩ fun z : ℂ => g • z :=
      ⟨h, LipschitzWith.of_dist_le_mul fun z w => by
        rw [dist_eq_norm, dist_eq_norm, norm_smul_sub_smul]
        rfl⟩
    exact ⟨h1.fixedPoint, h1.fixedPoint_isFixedPt⟩
  refine existsUnique_of_exists_of_unique ?_ fun z w hz hw => ?_
  · rcases h.lt_or_gt with h | h
    · exact key g h
    · have h1 : stretch g * stretch g⁻¹ = 1 := by rw [← stretch_mul, mul_inv_cancel, stretch_one]
      obtain ⟨z, hz⟩ := key g⁻¹ (by nlinarith [stretch_pos g⁻¹])
      exact ⟨z, by rw [← hz, smul_inv_smul, hz]⟩
  · have h1 := norm_smul_sub_smul g z w
    rw [hz, hw] at h1
    by_contra hne
    have h2 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact h (mul_right_cancel₀ h2.ne' (h1.symm.trans (one_mul _).symm))

end planeSimilarities

open planeSimilarities

variable {F : Type*} [TopologicalSpace F] {f : F → ℂ}

/-- The map `f` has a continuous section over the disc of radius `r` about `f x` that takes `f x`
to `x`. -/
def HasDiscSection (f : F → ℂ) (x : F) (r : ℝ) : Prop :=
  ∃ s : ℂ → F, ContinuousOn s (ball (f x) r) ∧ s (f x) = x ∧ ∀ z ∈ ball (f x) r, f (s z) = z

/-- Two sections over a connected set that agree at one point are equal. -/
theorem eqOn_of_sections [T2Space F] (hf : IsLocalHomeomorph f) {S : Set ℂ} (hS : IsPreconnected S)
    {s t : ℂ → F} (hs : ContinuousOn s S) (ht : ContinuousOn t S) (hfs : ∀ z ∈ S, f (s z) = z)
    (hft : ∀ z ∈ S, f (t z) = z) {a : ℂ} (ha : a ∈ S) (h : s a = t a) : EqOn s t S :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective hS hs ht
    (fun z hz => (hfs z hz).trans (hft z hz).symm) ha h

/-- A section over a disc extends to a larger disc if there are sections of one radius through all
points near its boundary. -/
theorem HasDiscSection.extend [T2Space F] (hf : IsLocalHomeomorph f) {x : F} {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (h : HasDiscSection f x r)
    (hy : ∀ y, r / 2 ≤ dist (f y) (f x) → HasDiscSection f y δ) (hδr : δ ≤ r / 2) :
    HasDiscSection f x (r + δ / 2) := by
  obtain ⟨s, hs, hsx, hfs⟩ := h
  have h1 : ∀ w ∈ ball (f x) r, ∃ σ : ℂ → F, ContinuousOn σ (ball w δ) ∧ σ w = s w ∧
      ∀ z ∈ ball w δ, f (σ z) = z := by
    intro w hw
    by_cases hwr : r / 2 ≤ dist w (f x)
    · obtain ⟨σ, h⟩ := hy (s w) (by rwa [hfs w hw])
      rw [hfs w hw] at h
      exact ⟨σ, h⟩
    · have h2 : ball w δ ⊆ ball (f x) r := ball_subset_ball' (by linarith)
      exact ⟨s, hs.mono h2, rfl, fun z hz => hfs z (h2 hz)⟩
  have : Nonempty F := ⟨x⟩
  choose! σ hσ hσw hfσ using h1
  have hr' : 0 < r + δ / 2 := by positivity
  -- the point of the smaller disc in the direction of `z`
  let w (z : ℂ) : ℂ := f x + (r / (r + δ / 2) : ℝ) • (z - f x)
  have hwc : Continuous w := by fun_prop
  have hw : ∀ z ∈ ball (f x) (r + δ / 2), w z ∈ ball (f x) r := by
    intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hr']
    exact mul_lt_mul_of_pos_left hz hr
  have hzw : ∀ z ∈ ball (f x) (r + δ / 2), z ∈ ball (w z) (δ / 2) := by
    intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    have h2 : z - w z = (δ / 2 / (r + δ / 2) : ℝ) • (z - f x) := by
      have h3 : (δ / 2 / (r + δ / 2) : ℝ) = 1 - r / (r + δ / 2) := by
        field_simp
        ring
      rw [h3, sub_smul, one_smul]
      change z - (f x + _) = _
      ring
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hr']
    exact mul_lt_mul_of_pos_left hz (by positivity)
  refine ⟨fun z => σ (w z) z, fun z₁ hz₁ => ?_, ?_, fun z hz =>
    hfσ _ (hw z hz) z (ball_subset_ball (by linarith) (hzw z hz))⟩
  · have hz₁' := ball_subset_ball (show δ / 2 ≤ δ by linarith) (hzw z₁ hz₁)
    have h2 : ∀ᶠ z in 𝓝 z₁, σ (w z₁) z = σ (w z) z := by
      filter_upwards [isOpen_ball.mem_nhds hz₁, isOpen_ball.mem_nhds hz₁',
        hwc.continuousAt.preimage_mem_nhds (ball_mem_nhds (w z₁) hδ)] with z h3 h4 h5
      have h6 : σ (w z₁) (w z) = s (w z) :=
        eqOn_of_sections hf ((convex_ball (w z₁) δ).inter (convex_ball (f x) r)).isPreconnected
          ((hσ _ (hw z₁ hz₁)).mono inter_subset_left) (hs.mono inter_subset_right)
          (fun u hu => hfσ _ (hw z₁ hz₁) u hu.1) (fun u hu => hfs u hu.2)
          ⟨mem_ball_self hδ, hw z₁ hz₁⟩ (hσw _ (hw z₁ hz₁)) ⟨h5, hw z h3⟩
      exact eqOn_of_sections hf ((convex_ball (w z₁) δ).inter (convex_ball (w z) δ)).isPreconnected
        ((hσ _ (hw z₁ hz₁)).mono inter_subset_left) ((hσ _ (hw z h3)).mono inter_subset_right)
        (fun u hu => hfσ _ (hw z₁ hz₁) u hu.1) (fun u hu => hfσ _ (hw z h3) u hu.2)
        ⟨h5, mem_ball_self hδ⟩ (h6.trans (hσw _ (hw z h3)).symm)
        ⟨h4, ball_subset_ball (by linarith) (hzw z h3)⟩
    exact (((hσ _ (hw z₁ hz₁)).continuousAt
      (isOpen_ball.mem_nhds hz₁')).congr h2).continuousWithinAt
  · have h2 : w (f x) = f x := by
      change f x + _ = _
      rw [sub_self, smul_zero, add_zero]
    change σ (w (f x)) (f x) = x
    rw [h2, hσw _ (mem_ball_self hr), hsx]

section Action

variable {L Γ : Type*} [TopologicalSpace L] [Group Γ] [MulAction Γ F] {p : F → L}
  {H : Γ →* planeSimilarities} {b g : F → ℝ}

/-- A property with a constant that holds near each point holds everywhere with one constant, if it
is invariant under a group with compact orbit space. -/
theorem exists_forall_of_eventually [CompactSpace L] (hp : IsQuotientCoveringMap p Γ)
    {P : F → ℝ → Prop} (hmono : ∀ x C C', 0 < C → C ≤ C' → P x C → P x C')
    (hinv : ∀ (γ : Γ) x C, P x C → P (γ • x) C) (hloc : ∀ x, ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, P y C) :
    ∃ C, 0 < C ∧ ∀ x, P x C := by
  obtain ⟨C, hC, h⟩ := isCompact_univ.induction_on
    (p := fun S : Set L => ∃ C, 0 < C ∧ ∀ x, p x ∈ S → P x C) ⟨1, one_pos, fun _ h => h.elim⟩
    (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, fun x hx => h x (hST hx)⟩)
    (fun S T ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨max C C', hC.trans_le (le_max_left _ _), fun x hx =>
      hx.elim (fun hx => hmono x C _ hC (le_max_left _ _) (h x hx))
        fun hx => hmono x C' _ hC' (le_max_right _ _) (h' x hx)⟩)
    (fun q _ => by
      obtain ⟨x, rfl⟩ := hp.surjective q
      obtain ⟨C, hC, h⟩ := hloc x
      refine ⟨p '' {y | P y C}, mem_nhdsWithin_of_mem_nhds
        (hp.isOpenQuotientMap.isOpenMap.image_mem_nhds h), C, hC, ?_⟩
      rintro y ⟨z, hz, hzy⟩
      obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hzy.symm
      exact hinv γ z C hz)
  exact ⟨C, hC, fun x => h x (mem_univ _)⟩

/-- Two lengths that the group changes by its stretch factors are comparable. -/
theorem exists_forall_le_mul [CompactSpace L] (hp : IsQuotientCoveringMap p Γ) (hb : Continuous b)
    (hb0 : ∀ x, 0 < b x) (hbH : ∀ γ x, b (γ • x) = stretch (H γ) * b x) (hg : Continuous g)
    (hgH : ∀ γ x, g (γ • x) = stretch (H γ) * g x) : ∃ C, 0 < C ∧ ∀ x, g x ≤ C * b x := by
  refine exists_forall_of_eventually hp (P := fun x C => g x ≤ C * b x)
    (fun x C C' _ h h1 => h1.trans (mul_le_mul_of_nonneg_right h (hb0 x).le)) (fun γ x C h => ?_)
    fun x => ⟨|g x| / b x + 1, by have := hb0 x; positivity, ?_⟩
  · rw [hgH, hbH, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (stretch_pos _).le
  · refine (hg.continuousAt.eventually_lt (continuous_const.mul hb).continuousAt ?_).mono
      fun y h => h.le
    have := hb0 x
    change g x < (|g x| / b x + 1) * b x
    rw [add_mul, div_mul_cancel₀ _ this.ne']
    linarith [le_abs_self (g x)]

/-- The group takes sections over discs to sections over discs. -/
theorem HasDiscSection.smul [ContinuousConstSMul Γ F] (hfH : ∀ γ x, f (γ • x) = H γ • f x) {x : F}
    {r : ℝ} (h : HasDiscSection f x r) (γ : Γ) :
    HasDiscSection f (γ • x) (stretch (H γ) * r) := by
  obtain ⟨s, hs, hsx, hfs⟩ := h
  have h1 : ∀ z ∈ ball (f (γ • x)) (stretch (H γ) * r), (H γ)⁻¹ • z ∈ ball (f x) r := by
    intro z hz
    rw [mem_ball_iff_norm, hfH] at hz
    rw [mem_ball_iff_norm]
    refine lt_of_mul_lt_mul_left ?_ (stretch_pos (H γ)).le
    rwa [← norm_smul_sub_smul, smul_inv_smul]
  refine ⟨fun z => γ • s ((H γ)⁻¹ • z), ?_, ?_, fun z hz => ?_⟩
  · exact (hs.comp (continuous_smul (H γ)⁻¹).continuousOn h1).const_smul γ
  · change γ • s ((H γ)⁻¹ • f (γ • x)) = _
    rw [hfH, inv_smul_smul, hsx]
  · change f (γ • s _) = z
    rw [hfH, hfs _ (h1 z hz), smul_inv_smul]

/-- The developing map of a compact surface has sections over discs whose radii are a fixed multiple
of a given length. -/
theorem exists_forall_hasDiscSection [CompactSpace L] (hp : IsQuotientCoveringMap p Γ)
    (hf : IsLocalHomeomorph f) (hfH : ∀ γ x, f (γ • x) = H γ • f x) (hb : Continuous b)
    (hb0 : ∀ x, 0 < b x) (hbH : ∀ γ x, b (γ • x) = stretch (H γ) * b x) :
    ∃ C, 0 < C ∧ ∀ x, HasDiscSection f x (b x / C) := by
  have := hp.toContinuousConstSMul
  refine exists_forall_of_eventually hp (P := fun x C => HasDiscSection f x (b x / C))
    (fun x C C' hC h ⟨s, hs, hsx, hfs⟩ => ?_) (fun γ x C h => ?_) fun x => ?_
  · have h1 : ball (f x) (b x / C') ⊆ ball (f x) (b x / C) :=
      ball_subset_ball (div_le_div_of_nonneg_left (hb0 x).le hC h)
    exact ⟨s, hs.mono h1, hsx, fun z hz => hfs z (h1 hz)⟩
  · rw [hbH, mul_div_assoc]
    exact h.smul hfH γ
  · obtain ⟨e, hx, rfl⟩ := hf x
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
    have := hb0 x
    refine ⟨4 * b x / ρ, by positivity, ?_⟩
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hρ)),
      hb.continuousAt.eventually_lt continuousAt_const (show b x < 2 * b x by linarith)]
      with y h1 h2 h3
    have h4 : ball (e y) (b y / (4 * b x / ρ)) ⊆ ball (e x) ρ := by
      refine ball_subset_ball' ?_
      have h5 : b y / (4 * b x / ρ) ≤ ρ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h6 : ρ / 2 * (4 * b x / ρ) = 2 * b x := by
          field_simp
          ring
        rw [h6]
        exact h3.le
      have h6 : dist (e y) (e x) < ρ / 2 := h2
      linarith
    exact ⟨e.symm, e.continuousOn_symm.mono (h4.trans h), e.left_inv h1,
      fun z hz => e.right_inv (h (h4 hz))⟩

/-- Let the holonomy of a compact surface fix the point `0` without consisting of isometries. Then
the surface develops onto the plane without this point. -/
theorem range_eq_compl_zero [T2Space F] [PathConnectedSpace F] [CompactSpace L]
    (hp : IsQuotientCoveringMap p Γ) (hf : IsLocalHomeomorph f)
    (hfH : ∀ γ x, f (γ • x) = H γ • f x) (hb : Continuous b) (hb0 : ∀ x, 0 < b x)
    (hbH : ∀ γ x, b (γ • x) = stretch (H γ) * b x) (h0 : ∀ γ, H γ • (0 : ℂ) = 0) {γ₀ : Γ}
    (hγ₀ : stretch (H γ₀) ≠ 1) : range f = {0}ᶜ := by
  obtain ⟨C, hC, hsec⟩ := exists_forall_hasDiscSection hp hf hfH hb hb0 hbH
  obtain ⟨C', hC', hle⟩ := exists_forall_le_mul hp hb hb0 hbH (g := fun x => ‖f x‖)
    hf.continuous.norm fun γ x => by
      have h1 := norm_smul_sub_smul (H γ) (f x) 0
      rw [h0, sub_zero, sub_zero] at h1
      rw [hfH, h1]
  -- the radii of the sections are at least a fixed multiple of the distance from `0`
  have hrad (x : F) {r : ℝ} (hr : r * (C * C') ≤ ‖f x‖) : r ≤ b x / C := by
    rw [le_div_iff₀ hC]
    refine le_of_mul_le_mul_right ?_ hC'
    rw [mul_assoc]
    exact hr.trans ((hle x).trans_eq (mul_comm _ _))
  have hsec' (x : F) {r : ℝ} (hr : r * (C * C') ≤ ‖f x‖) : HasDiscSection f x r := by
    obtain ⟨s, hs, hsx, hfs⟩ := hsec x
    have h1 := ball_subset_ball (x := f x) (hrad x hr)
    exact ⟨s, hs.mono h1, hsx, fun z hz => hfs z (h1 hz)⟩
  have hCC : 0 < C * C' := mul_pos hC hC'
  have hne (x : F) : f x ≠ 0 := by
    intro hx
    -- the section through `x` extends to all discs
    have h1 (n : ℕ) : HasDiscSection f x (b x / C * (1 + min 1 (1 / (C * C')) / 4) ^ n) := by
      induction n with
      | zero => simpa using hsec x
      | succ n ih =>
        set r := b x / C * (1 + min 1 (1 / (C * C')) / 4) ^ n with hr
        have hr0 : 0 < r := by
          have := hb0 x
          positivity
        have h2 := ih.extend hf hr0 (δ := r * (min 1 (1 / (C * C')) / 2)) (by positivity)
          (fun y hy => hsec' y ?_) ?_
        · convert h2 using 1
          rw [pow_succ, ← mul_assoc, ← hr]
          ring
        · rw [hx, dist_zero_right] at hy
          refine le_trans ?_ hy
          have h3 : min 1 (1 / (C * C')) * (C * C') ≤ 1 := by
            refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hCC.le).trans_eq ?_
            rw [div_mul_cancel₀ _ hCC.ne']
          nlinarith
        · have h3 : min 1 (1 / (C * C')) ≤ 1 := min_le_left _ _
          nlinarith
    -- so the path from `x` to its image under `γ₀` is closed
    have hγ : γ₀ • x = x := by
      obtain ⟨w⟩ := PathConnectedSpace.joined x (γ₀ • x)
      obtain ⟨R, hR⟩ := (isCompact_range (hf.continuous.comp w.continuous)).isBounded.subset_ball 0
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (r := 1 + min 1 (1 / (C * C')) / 4)
        (by linarith [show 0 < min 1 (1 / (C * C')) by positivity])).const_mul_atTop
          (div_pos (hb0 x) hC)).eventually_ge_atTop R |>.exists
      obtain ⟨s, hs, hsx, hfs⟩ := h1 n
      rw [hx] at hs hsx hfs
      have h2 := hR.trans (ball_subset_ball hn)
      have h3 := (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective
        (g₁ := s ∘ f ∘ w) (g₂ := w)
        (hs.comp_continuous (hf.continuous.comp w.continuous) fun t => h2 ⟨t, rfl⟩) w.continuous
        (funext fun t => hfs _ (h2 ⟨t, rfl⟩)) 0 (by simp [hx, hsx])
      have h4 := congrFun h3 1
      simp only [Function.comp_apply, w.target] at h4
      rw [← h4, hfH, hx, h0, hsx]
    refine hγ₀ ?_
    obtain ⟨U, hU, h⟩ := hp.disjoint x
    rw [h γ₀ ⟨x, ⟨x, mem_of_mem_nhds hU, hγ⟩, mem_of_mem_nhds hU⟩, map_one, stretch_one]
  refine Subset.antisymm (range_subset_iff.2 hne) ?_
  have hconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 0).isPreconnected
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  refine hconn.subset_of_closure_inter_subset hf.isOpenMap.isOpen_range
    ⟨f x₀, hne x₀, x₀, rfl⟩ ?_
  rintro y ⟨hy, hy0⟩
  have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hy (min (‖y‖ / 2) (‖y‖ / 2 / (C * C')))
    (by positivity)
  obtain ⟨s, -, -, hfs⟩ := hsec' x (r := ‖y‖ / 2 / (C * C')) (by
    rw [div_mul_cancel₀ _ hCC.ne']
    have h1 := hx.trans_le (min_le_left _ _)
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' y (f x)
    linarith)
  exact ⟨s y, hfs y (hx.trans_le (min_le_right _ _))⟩

/-- A compact surface whose holonomy consists of isometries develops onto the whole plane. -/
theorem range_eq_univ [Nonempty F] [CompactSpace L] (hp : IsQuotientCoveringMap p Γ)
    (hf : IsLocalHomeomorph f) (hfH : ∀ γ x, f (γ • x) = H γ • f x) (h : ∀ γ, stretch (H γ) = 1) :
    range f = univ := by
  obtain ⟨C, hC, hsec⟩ := exists_forall_hasDiscSection hp hf hfH (b := fun _ => 1) continuous_const
    (fun _ => one_pos) fun γ x => by rw [h, mul_one]
  refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun y hy => ?_, hf.isOpenMap.isOpen_range⟩
    (range_nonempty f)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hy (1 / C) (by positivity)
  obtain ⟨s, -, -, hfs⟩ := hsec x
  exact ⟨s y, hfs y hx⟩

end Action

end FurtherNotions
