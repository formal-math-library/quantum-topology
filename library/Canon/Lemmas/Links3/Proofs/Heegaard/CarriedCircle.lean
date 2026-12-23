import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basins
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circles carried by a flow

An embedded circle is carried by a flow if it is a union of orbits and of rest points of two
heights. Between two rest points that follow each other on the circle the height rises or falls
from one of the two values to the other. So a point of a given height, at which the circle runs in
a given direction, is determined by the rest point it comes from.

## Main definitions

* `Published3.Links.FlowCircle.IsCarried`: the circle is carried by the flow.

## Main results

* `Published3.Links.FlowCircle.IsCarried.exists_arc`: the rising arc through a point.
* `Published3.Links.FlowCircle.IsCarried.eq_of_tendsto`: points that come from one rest point.
-/

open Set Filter Function Topology Real

noncomputable section

namespace Published3.Links.FlowCircle

open Canon

variable {Y : Type*} [TopologicalSpace Y] {ψ : ℝ → Y → Y} {g : Y → ℝ} {C : Set Y}
  {K : Circle → Y} {lo hi : ℝ}

/-- The embedded circle `K` is a union of orbits and of rest points at which the height is `lo` or
`hi`, and off these the height changes along it at a nonzero rate. -/
structure IsCarried (ψ : ℝ → Y → Y) (g : Y → ℝ) (C : Set Y) (K : Circle → Y) (lo hi : ℝ) :
    Prop where
  continuous : Continuous K
  injective : Injective K
  flow_mem : ∀ t z, ψ t (K z) ∈ range K
  height_eq : ∀ z, K z ∈ C → g (K z) = lo ∨ g (K z) = hi
  nonempty : ∃ z, K z ∈ C
  differentiable : Differentiable ℝ fun θ => g (K (Circle.exp θ))
  deriv_ne_zero : ∀ θ, K (Circle.exp θ) ∉ C → deriv (fun θ => g (K (Circle.exp θ))) θ ≠ 0

variable [T2Space Y] [CompactSpace Y] (hψ : IsLyapunovFlow ψ g C) (hK : IsCarried ψ g C K lo hi)
include hψ hK

/-- Where the height rises along the circle, the point lies on an arc on which the height rises
from `lo` to `hi`, and comes from the beginning of the arc. -/
theorem IsCarried.exists_arc (hlohi : lo < hi) {s : ℝ}
    (hs : 0 < deriv (fun θ => g (K (Circle.exp θ))) s) (hsC : K (Circle.exp s) ∉ C) :
    ∃ a b, a < s ∧ s < b ∧ g (K (Circle.exp b)) = hi ∧
      StrictMonoOn (fun θ => g (K (Circle.exp θ))) (Icc a b) ∧
      Tendsto (fun t => ψ t (K (Circle.exp s))) atBot (𝓝 (K (Circle.exp a))) := by
  set κ : ℝ → Y := fun θ => K (Circle.exp θ)
  have hκ : Continuous κ := hK.continuous.comp Circle.exp.continuous
  have hP : IsClosed (κ ⁻¹' C) := hψ.finite.isClosed.preimage hκ
  obtain ⟨z, hz⟩ := hK.nonempty
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  have hper : ∀ r, ∃ y ∈ Ico r (r + 2 * π), κ y ∈ C := fun r => by
    obtain ⟨y, hy, he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos θ r
    exact ⟨y, hy, (congrArg (K · ∈ C) he).mp hz⟩
  -- the rest points next to `s`
  obtain ⟨a, ⟨haC, has⟩, hamax⟩ : ∃ a, IsGreatest (κ ⁻¹' C ∩ Iic s) a := by
    obtain ⟨y, hy, hyC⟩ := hper (s - 2 * π)
    have hbdd : BddAbove (κ ⁻¹' C ∩ Iic s) := bddAbove_Iic.mono inter_subset_right
    exact ⟨_, (hP.inter isClosed_Iic).csSup_mem ⟨y, hyC, by simpa using hy.2.le⟩ hbdd,
      fun r hr => le_csSup hbdd hr⟩
  obtain ⟨b, ⟨hbC, hbs⟩, hbmin⟩ : ∃ b, IsLeast (κ ⁻¹' C ∩ Ici s) b := by
    obtain ⟨y, hy, hyC⟩ := hper s
    have hbdd : BddBelow (κ ⁻¹' C ∩ Ici s) := bddBelow_Ici.mono inter_subset_right
    exact ⟨_, (hP.inter isClosed_Ici).csInf_mem ⟨y, hyC, hy.1⟩ hbdd, fun r hr => csInf_le hbdd hr⟩
  have has' : a < s := lt_of_le_of_ne has fun e => hsC (e ▸ haC)
  have hbs' : s < b := lt_of_le_of_ne hbs fun e => hsC (e ▸ hbC)
  have hab := has'.trans hbs'
  have hno : ∀ r ∈ Ioo a b, κ r ∉ C := fun r hr hrC => by
    rcases le_total r s with h | h
    · exact (hamax ⟨hrC, h⟩).not_gt hr.1
    · exact (hbmin ⟨hrC, h⟩).not_gt hr.2
  -- the height rises between them
  have hpos : ∀ r ∈ Ioo a b, 0 < deriv (fun θ => g (κ θ)) r :=
    (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
      (fun r _ => (hK.differentiable r).hasDerivAt.hasDerivWithinAt)
      fun r hr => hK.deriv_ne_zero r (hno r hr)).resolve_left
      fun hneg => (hneg s ⟨has', hbs'⟩).asymm hs
  have hmono : StrictMonoOn (fun θ => g (κ θ)) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hK.differentiable.continuous.continuousOn
      (by rwa [interior_Icc])
  have hgab : g (κ a) < g (κ b) := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hgb : g (κ b) = hi := by
    rcases hK.height_eq _ haC with h | h <;> rcases hK.height_eq _ hbC with h' | h' <;>
      simp only [κ] at hgab <;> first | exact h' | (exfalso; linarith)
  refine ⟨a, b, has', hbs', hgb, hmono, ?_⟩
  -- the orbit stays in the arc
  have hfix : ∀ t, ψ t (κ s) ∉ C := fun t h => hsC (by
    have := hψ.fixed _ h (-t)
    rw [← hψ.map_add, neg_add_cancel, hψ.map_zero] at this
    exact (congrArg (· ∈ C) this).mpr h)
  have hIoo : ∀ t, ψ t (κ s) ∈ κ '' Icc a b → ψ t (κ s) ∈ κ '' Ioo a b := fun t ⟨r, hr, e⟩ => by
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hfix t ?_, lt_of_le_of_ne hr.2 fun h => hfix t ?_⟩, e⟩
    · rw [← e, ← h]; exact haC
    · rw [← e, h]; exact hbC
  have hstay : ∀ t, ψ t (κ s) ∈ κ '' Ioo a b := by
    have hclopen : IsClopen {t | ψ t (κ s) ∈ κ '' Ioo a b} := by
      constructor
      · rw [show {t | ψ t (κ s) ∈ κ '' Ioo a b} = (fun t => ψ t (κ s)) ⁻¹' (κ '' Icc a b) from
          ext fun t => ⟨fun h => image_mono Ioo_subset_Icc_self h, hIoo t⟩]
        exact (isCompact_Icc.image hκ).isClosed.preimage (hψ.continuous_orbit _)
      · have hopen : IsOpen (Circle.exp '' Ioo a b) :=
          isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
        obtain ⟨W, hW, hWe⟩ :=
          (hK.continuous.isClosedEmbedding hK.injective).isInducing.isOpen_iff.1 hopen
        rw [show {t | ψ t (κ s) ∈ κ '' Ioo a b} = (fun t => ψ t (κ s)) ⁻¹' W from ext fun t => ?_]
        · exact hW.preimage (hψ.continuous_orbit _)
        obtain ⟨z, hz⟩ := hK.flow_mem t (Circle.exp s)
        change ψ t (κ s) ∈ κ '' Ioo a b ↔ ψ t (κ s) ∈ W
        rw [show κ '' Ioo a b = K '' (Circle.exp '' Ioo a b) from (image_image _ _ _).symm, ← hWe]
        change ψ t (K (Circle.exp s)) ∈ _ ↔ ψ t (K (Circle.exp s)) ∈ W
        rw [← hz, hK.injective.mem_set_image]
        rfl
    refine fun t => (hclopen.eq_univ ⟨0, ?_⟩).ge (mem_univ t)
    change ψ 0 (κ s) ∈ κ '' Ioo a b
    rw [hψ.map_zero]
    exact mem_image_of_mem κ ⟨has', hbs'⟩
  -- so it comes from the lower end
  obtain ⟨q, hq, hlim⟩ := hψ.reverse.exists_tendsto (κ s)
  have hlim' : Tendsto (fun t => ψ t (κ s)) atBot (𝓝 q) := by
    simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop
  obtain ⟨r, hr, rfl⟩ := (isCompact_Icc.image hκ).isClosed.mem_of_tendsto hlim'
    (Eventually.of_forall fun t => image_mono Ioo_subset_Icc_self (hstay t))
  have hlt : g (κ r) < g (κ s) := by
    have := hψ.reverse.height_lt hsC hlim
    simpa using this
  have hra : r = a := by
    by_contra hne
    by_cases hrb : r = b
    · exact hlt.not_gt (hrb ▸ hmono ⟨has'.le, hbs'.le⟩ (right_mem_Icc.2 hab.le) hbs')
    · exact hno r ⟨lt_of_le_of_ne hr.1 (Ne.symm hne), lt_of_le_of_ne hr.2 hrb⟩ hq
  exact hra ▸ hlim'

/-- Two points of one height at which the height rises along the circle are equal if they come from
one rest point. -/
theorem IsCarried.eq_of_tendsto_of_pos (hlohi : lo < hi) {s s' : ℝ}
    (hs : 0 < deriv (fun θ => g (K (Circle.exp θ))) s)
    (hs' : 0 < deriv (fun θ => g (K (Circle.exp θ))) s') (hsC : K (Circle.exp s) ∉ C)
    (hsC' : K (Circle.exp s') ∉ C) (hg : g (K (Circle.exp s)) = g (K (Circle.exp s'))) {p : Y}
    (hp : Tendsto (fun t => ψ t (K (Circle.exp s))) atBot (𝓝 p))
    (hp' : Tendsto (fun t => ψ t (K (Circle.exp s'))) atBot (𝓝 p)) :
    K (Circle.exp s) = K (Circle.exp s') := by
  obtain ⟨a, b, has, hsb, hgb, hmono, hlim⟩ := hK.exists_arc hψ hlohi hs hsC
  obtain ⟨a', b', has', hsb', hgb', hmono', hlim'⟩ := hK.exists_arc hψ hlohi hs' hsC'
  have haa : Circle.exp a = Circle.exp a' := hK.injective
    ((tendsto_nhds_unique hlim hp).trans (tendsto_nhds_unique hlim' hp').symm)
  have hshift : ∀ r, Circle.exp (a + r) = Circle.exp (a' + r) := fun r => by
    rw [Circle.exp_add, Circle.exp_add, haa]
  have hh : ∀ r, g (K (Circle.exp (a + r))) = g (K (Circle.exp (a' + r))) := fun r => by rw [hshift]
  have hbb : b - a = b' - a' := by
    have h1 := hh (b - a)
    have h2 := hh (b' - a')
    rw [add_sub_cancel, hgb] at h1
    rw [add_sub_cancel a' b', hgb'] at h2
    rcases lt_trichotomy (b - a) (b' - a') with h | h | h
    · have := hmono' (a := a' + (b - a)) (b := b') ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith)
      simp only [← h1, hgb', lt_irrefl] at this
    · exact h
    · have := hmono (a := a + (b' - a')) (b := b) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
        (by linarith)
      simp only [h2, hgb, lt_irrefl] at this
  have hss : s = a + (s' - a') := hmono.injOn ⟨has.le, hsb.le⟩ ⟨by linarith, by linarith⟩ (by
    simp only [hh, hg, add_sub_cancel])
  rw [hss, hshift, add_sub_cancel]

omit hψ [T2Space Y] [CompactSpace Y] in
/-- The circle run through in the other direction is carried as well. -/
theorem IsCarried.inv : IsCarried ψ g C (fun z => K z⁻¹) lo hi where
  continuous := hK.continuous.comp continuous_inv
  injective := hK.injective.comp inv_injective
  flow_mem t z := by
    obtain ⟨w, hw⟩ := hK.flow_mem t z⁻¹
    exact ⟨w⁻¹, by simpa using hw⟩
  height_eq z := hK.height_eq z⁻¹
  nonempty := by
    obtain ⟨z, hz⟩ := hK.nonempty
    exact ⟨z⁻¹, by simpa using hz⟩
  differentiable := by
    simp only [← Circle.exp_neg]
    exact hK.differentiable.comp differentiable_neg
  deriv_ne_zero θ hθ := by
    simp only [← Circle.exp_neg] at hθ ⊢
    rw [deriv_comp_neg (fun θ => g (K (Circle.exp θ)))]
    exact neg_ne_zero.2 (hK.deriv_ne_zero _ hθ)

omit hψ [T2Space Y] [CompactSpace Y] in
/-- The circle is carried by the reversed flow. -/
theorem IsCarried.reverse : IsCarried (fun t => ψ (-t)) (fun y => -g y) C K (-hi) (-lo) where
  continuous := hK.continuous
  injective := hK.injective
  flow_mem t := hK.flow_mem (-t)
  height_eq z hz := (hK.height_eq z hz).symm.imp neg_inj.2 neg_inj.2
  nonempty := hK.nonempty
  differentiable := hK.differentiable.neg
  deriv_ne_zero θ hθ := by
    rw [deriv.fun_neg]
    exact neg_ne_zero.2 (hK.deriv_ne_zero θ hθ)

/-- Two points of one height at which the circle runs in the same direction are equal if they come
from one rest point. -/
theorem IsCarried.eq_of_tendsto (hlohi : lo < hi) {s s' : ℝ}
    (hs : 0 < deriv (fun θ => g (K (Circle.exp θ))) s * deriv (fun θ => g (K (Circle.exp θ))) s')
    (hsC : K (Circle.exp s) ∉ C) (hsC' : K (Circle.exp s') ∉ C)
    (hg : g (K (Circle.exp s)) = g (K (Circle.exp s'))) {p : Y}
    (hp : Tendsto (fun t => ψ t (K (Circle.exp s))) atBot (𝓝 p))
    (hp' : Tendsto (fun t => ψ t (K (Circle.exp s'))) atBot (𝓝 p)) :
    K (Circle.exp s) = K (Circle.exp s') := by
  rcases mul_pos_iff.1 hs with h | h
  · exact hK.eq_of_tendsto_of_pos hψ hlohi h.1 h.2 hsC hsC' hg hp hp'
  · have hd : ∀ r, deriv (fun θ => g (K (Circle.exp θ)⁻¹)) (-r) =
        -deriv (fun θ => g (K (Circle.exp θ))) r := fun r => by
      simp only [← Circle.exp_neg]
      rw [deriv_comp_neg (fun θ => g (K (Circle.exp θ))), neg_neg]
    have := hK.inv.eq_of_tendsto_of_pos hψ hlohi (s := -s) (s' := -s')
      (by rw [hd]; exact neg_pos.2 h.1) (by rw [hd]; exact neg_pos.2 h.2)
    simp only [Circle.exp_neg, inv_inv] at this
    exact this hsC hsC' hg hp hp'

/-- A point of the circle which is no rest point comes from a rest point of height `lo` and goes to
one of height `hi`. -/
theorem IsCarried.height_mem {z : Circle} (hz : K z ∉ C) (hlohi : lo < hi) :
    (∃ q ∈ C, g q = hi ∧ g (K z) < hi ∧ Tendsto (fun t => ψ t (K z)) atTop (𝓝 q)) ∧
      ∃ q ∈ C, g q = lo ∧ lo < g (K z) ∧ Tendsto (fun t => ψ t (K z)) atBot (𝓝 q) := by
  have hcl := (isCompact_range hK.continuous).isClosed
  obtain ⟨q, hq, hlim⟩ := hψ.exists_tendsto (K z)
  obtain ⟨q', hq', hlim'⟩ := hψ.reverse.exists_tendsto (K z)
  have h1 := hψ.height_lt hz hlim
  have h2 : g q' < g (K z) := by simpa using hψ.reverse.height_lt hz hlim'
  obtain ⟨x, rfl⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun t => hK.flow_mem t z)
  obtain ⟨x', rfl⟩ := hcl.mem_of_tendsto hlim' (Eventually.of_forall fun t => hK.flow_mem (-t) z)
  have h3 := hK.height_eq x hq
  have h4 := hK.height_eq x' hq'
  have h5 : g (K x) = hi := h3.resolve_left fun h => by
    rcases h4 with h' | h' <;> linarith
  have h6 : g (K x') = lo := h4.resolve_right fun h => by linarith
  exact ⟨⟨_, hq, h5, h5 ▸ h1, hlim⟩, _, hq', h6, h6 ▸ h2,
    by simpa [comp_def] using hlim'.comp tendsto_neg_atBot_atTop⟩

end Published3.Links.FlowCircle
