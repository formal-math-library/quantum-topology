import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Basic
import Canon.Lemmas.Geometry.Manifold.CurveParam.Basic

/-!
# Orientations of a curve with a field of tangent vectors

A curve `C` in a manifold is directed by a field `τ` of vectors, read by a field `θ` of linear
forms, when it is a smooth curve through each of its points and the velocity `v` of each of its
local parametrisations is, at each parameter, the multiple `θ v • τ` of `τ`, the coefficient
depending continuously on the parameter. The coefficient is the speed of the parametrisation
along `τ`. It does not vanish, so that it has a constant sign along a parametrisation, and two
parametrisations run in the same direction where they meet exactly when their speeds there have
the same sign.

A directed curve has the orientation whose charts have positive speed and the one whose charts
have negative speed. They are opposite to one another, they differ when the curve is not empty,
and when the curve is preconnected they are its only orientations.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : Set M}
  {θ : M → E →ₗ[ℝ] ℝ} {τ : M → E}

namespace Manifold

/-- The subset `C` of `M` is a curve directed by the field `τ` of vectors, read by the field `θ`
of linear forms: it is a smooth curve through each of its points, and along each of its local
parametrisations `γ` the velocity `v` at the parameter `s` is the multiple `θ (γ s) v • τ (γ s)`
of `τ`, with a coefficient which is a continuous function of `s`. -/
def IsDirected (I : ModelWithCorners ℝ E H) (C : Set M) (θ : M → E →ₗ[ℝ] ℝ) (τ : M → E) :
    Prop :=
  (∀ x ∈ C, IsCurveAt I C x (Ioo (-1) 1)) ∧
    ∀ γ, IsLocalParam I C γ →
      (∀ s ∈ Ioo (-1 : ℝ) 1, velocity I γ s = θ (γ s) (velocity I γ s) • τ (γ s)) ∧
        ContinuousOn (fun s => θ (γ s) (velocity I γ s)) (Ioo (-1) 1)

/-- If two curves pass through the same point and run in the same direction there, and the speed
of the second has the sign of `σ`, so has the speed of the first. -/
theorem sign_of_isCodirectedAt {σ : ℝ} {γ γ' : ℝ → M} {s t : ℝ} (hst : γ s = γ' t)
    (hco : IsCodirectedAt I γ γ' s t) (h' : 0 < σ * θ (γ' t) (velocity I γ' t)) :
    0 < σ * θ (γ s) (velocity I γ s) := by
  obtain ⟨c, hc, e⟩ := hco
  rw [e, hst, map_smul, smul_eq_mul, mul_left_comm]
  exact mul_pos hc h'

namespace IsDirected

/-- The speed of a local parametrisation of a directed curve does not vanish. -/
theorem speed_ne_zero (h : IsDirected I C θ τ) {γ : ℝ → M} (hγ : IsLocalParam I C γ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : θ (γ s) (velocity I γ s) ≠ 0 := by
  intro h0
  have e := (h.2 γ hγ).1 s hs
  rw [h0, zero_smul] at e
  exact hγ.velocity_ne_zero hs e

/-- The speed of a local parametrisation of a directed curve has a constant sign. -/
theorem speed_pos_or_neg (h : IsDirected I C θ τ) {γ : ℝ → M} (hγ : IsLocalParam I C γ) :
    (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < θ (γ s) (velocity I γ s)) ∨
      ∀ s ∈ Ioo (-1 : ℝ) 1, θ (γ s) (velocity I γ s) < 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨s₁, hs₁, hd₁⟩ := h1
  obtain ⟨s₂, hs₂, hd₂⟩ := h2
  obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value hs₁ hs₂ (h.2 γ hγ).2
    (show (0 : ℝ) ∈ Icc (θ (γ s₁) (velocity I γ s₁)) (θ (γ s₂) (velocity I γ s₂)) from
      ⟨hd₁, hd₂⟩)
  exact h.speed_ne_zero hγ hs hz

/-- The speed of a local parametrisation of a directed curve has the sign of a given nonzero
number `σ` throughout, or the sign of `-σ` throughout. -/
theorem sign_or_sign (h : IsDirected I C θ τ) {γ : ℝ → M} (hγ : IsLocalParam I C γ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s)) ∨
      ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -σ * θ (γ s) (velocity I γ s) := by
  rcases h.speed_pos_or_neg hγ with hp | hn <;> rcases lt_or_gt_of_ne hσ with hσ' | hσ'
  · exact Or.inr fun s hs => mul_pos (neg_pos.2 hσ') (hp s hs)
  · exact Or.inl fun s hs => mul_pos hσ' (hp s hs)
  · exact Or.inl fun s hs => mul_pos_of_neg_of_neg hσ' (hn s hs)
  · exact Or.inr fun s hs => mul_pos_of_neg_of_neg (neg_lt_zero.2 hσ') (hn s hs)

/-- Two local parametrisations of a directed curve which pass through the same point with speeds
of the sign of the same number `σ` run in the same direction there. -/
theorem isCodirectedAt_of_sign (h : IsDirected I C θ τ) {σ : ℝ} {γ γ' : ℝ → M}
    (hγ : IsLocalParam I C γ) (hγ' : IsLocalParam I C γ') {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hst : γ s = γ' t) (h1 : 0 < σ * θ (γ s) (velocity I γ s))
    (h2 : 0 < σ * θ (γ' t) (velocity I γ' t)) : IsCodirectedAt I γ γ' s t := by
  have hb : θ (γ' t) (velocity I γ' t) ≠ 0 := h.speed_ne_zero hγ' ht
  have e1 := (h.2 γ hγ).1 s hs
  have e2 := (h.2 γ' hγ').1 t ht
  refine ⟨σ * θ (γ s) (velocity I γ s) / (σ * θ (γ' t) (velocity I γ' t)), div_pos h1 h2, ?_⟩
  have hσ : σ ≠ 0 := fun h0 => by simp [h0] at h1
  rw [mul_div_mul_left _ _ hσ]
  nth_rewrite 1 [e1]
  nth_rewrite 2 [e2]
  rw [smul_smul, div_mul_cancel₀ _ hb, hst]

/-- Through each point of a directed curve passes, at the parameter `0`, a local parametrisation
whose speed has the sign of a given nonzero number `σ`. -/
theorem exists_isLocalParam_sign (h : IsDirected I C θ τ) {x : M} (hx : x ∈ C) {σ : ℝ}
    (hσ : σ ≠ 0) : ∃ γ, IsLocalParam I C γ ∧ γ 0 = x ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s) := by
  obtain ⟨U, hU, γ, h0, harc, hCU⟩ := h.1 x hx
  have hγ : IsLocalParam I C γ := ⟨harc, U, hU, hCU⟩
  rcases h.sign_or_sign hγ hσ with h1 | h1
  · exact ⟨γ, hγ, h0, h1⟩
  · refine ⟨fun t => γ (-t), hγ.comp_neg, by simpa using h0, fun s hs => ?_⟩
    have hs' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [velocity_comp_neg (hγ.mdifferentiableAt hs'), map_neg, mul_neg, ← neg_mul]
    exact h1 (-s) hs'

/-- The orientation of a directed curve in the direction of the nonzero number `σ`: its charts
are the local parametrisations of the curve whose speed has the sign of `σ`. For `σ = 1` they
run along the field of vectors, for `σ = -1` against it. -/
def orientation (h : IsDirected I C θ τ) (σ : ℝ) (hσ : σ ≠ 0) : CurveOrientation I C where
  charts := {γ | IsLocalParam I C γ ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s)}
  isLocalParam _ hγ := hγ.1
  exists_mem x hx := by
    obtain ⟨γ, hγ, h0, hs⟩ := h.exists_isLocalParam_sign hx hσ
    exact ⟨γ, ⟨hγ, hs⟩, h0⟩
  isCodirectedAt _ hγ _ hγ' s hs t ht hst :=
    h.isCodirectedAt_of_sign hγ.1 hγ'.1 hs ht hst (hγ.2 s hs) (hγ'.2 t ht)
  mem_charts γ hγ hco := ⟨hγ, fun s hs => by
    obtain ⟨γ', hγ', h0', hs'⟩ := h.exists_isLocalParam_sign (hγ.mem hs) hσ
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
    exact sign_of_isCodirectedAt h0'.symm (hco γ' ⟨hγ', hs'⟩ s hs 0 h0 h0'.symm) (hs' 0 h0)⟩

/-- An orientation of a directed curve all of whose charts have speed of the sign of `σ` is the
orientation in the direction of `σ`. -/
theorem eq_orientation (h : IsDirected I C θ τ) {σ : ℝ} (hσ : σ ≠ 0) (o : CurveOrientation I C)
    (ho : ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s)) :
    o = h.orientation σ hσ :=
  CurveOrientation.ext_charts (Set.ext fun γ => ⟨fun hγ => ⟨o.isLocalParam γ hγ, ho γ hγ⟩,
    fun hγ => o.mem_charts γ hγ.1 fun γ' hγ' s hs t ht hst =>
      h.isCodirectedAt_of_sign hγ.1 (o.isLocalParam γ' hγ') hs ht hst (hγ.2 s hs)
        (ho γ' hγ' t ht)⟩)

/-- In a family of local parametrisations of a preconnected directed curve which is centred at
every point of the curve and runs in one direction wherever two of its members meet, the speeds
are all positive or all negative. -/
theorem speed_pos_or_neg_of_family (h : IsDirected I C θ τ) (hC : IsPreconnected C)
    {F : Set (ℝ → M)} (hF : ∀ γ ∈ F, IsLocalParam I C γ) (hcov : ∀ x ∈ C, ∃ γ ∈ F, γ 0 = x)
    (hco : ∀ γ ∈ F, ∀ γ' ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, γ s = γ' t →
      IsCodirectedAt I γ γ' s t) :
    (∀ γ ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < 1 * θ (γ s) (velocity I γ s)) ∨
      ∀ γ ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -1 * θ (γ s) (velocity I γ s) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  -- the points covered by members whose speed has the sign of `σ`
  let W : ℝ → Set M := fun σ => ⋃ γ ∈ F, ⋃ U : Set M,
    ⋃ (_ : IsOpen U ∧ C ∩ U = γ '' Ioo (-1) 1 ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s)), U
  have hW : ∀ σ, IsOpen (W σ) := fun σ =>
    isOpen_iUnion fun γ => isOpen_iUnion fun _ => isOpen_iUnion fun U =>
      isOpen_iUnion fun h => h.1
  have hmemW : ∀ σ x, x ∈ C → x ∈ W σ → ∃ γ ∈ F,
      (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * θ (γ s) (velocity I γ s)) ∧
        ∃ s ∈ Ioo (-1 : ℝ) 1, γ s = x := by
    intro σ x hxC hx
    simp only [W, mem_iUnion] at hx
    obtain ⟨γ, hγ, U, ⟨-, hCU, hsign⟩, hxU⟩ := hx
    have : x ∈ γ '' Ioo (-1) 1 := hCU ▸ ⟨hxC, hxU⟩
    obtain ⟨s, hs, rfl⟩ := this
    exact ⟨γ, hγ, hsign, s, hs, rfl⟩
  have hcover : C ⊆ W 1 ∪ W (-1) := by
    intro x hx
    obtain ⟨γ, hγ, hγ0⟩ := hcov x hx
    obtain ⟨-, U, hU, hCU⟩ := hF γ hγ
    have hxU : x ∈ U := by
      have : x ∈ C ∩ U := by
        rw [hCU]
        exact ⟨0, h0, hγ0⟩
      exact this.2
    rcases h.sign_or_sign (hF γ hγ) one_ne_zero with hs | hs
    · exact Or.inl (mem_iUnion₂.2 ⟨γ, hγ, mem_iUnion₂.2 ⟨U, ⟨hU, hCU, hs⟩, hxU⟩⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨γ, hγ, mem_iUnion₂.2 ⟨U, ⟨hU, hCU, hs⟩, hxU⟩⟩)
  have hdisj : C ∩ (W 1 ∩ W (-1)) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxC hx1 hx2
    obtain ⟨γ, hγ, hsign, s, hs, rfl⟩ := hmemW 1 x hxC hx1
    obtain ⟨γ', hγ', hsign', t, ht, hst⟩ := hmemW (-1) _ hxC hx2
    have := sign_of_isCodirectedAt hst.symm (hco γ hγ γ' hγ' s hs t ht hst.symm) (hsign' t ht)
    have := hsign s hs
    linarith
  have key : ∀ σ : ℝ, C ⊆ W σ → ∀ γ ∈ F,
      (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -σ * θ (γ s) (velocity I γ s)) → False := by
    intro σ hsub γ hγ hneg
    obtain ⟨γ', hγ', hsign', t, ht, hst⟩ :=
      hmemW σ _ ((hF γ hγ).mem h0) (hsub ((hF γ hγ).mem h0))
    have := sign_of_isCodirectedAt hst.symm (hco γ hγ γ' hγ' 0 h0 t ht hst.symm) (hsign' t ht)
    have := hneg 0 h0
    linarith
  rcases (isPreconnected_iff_subset_of_disjoint.1 hC) _ _ (hW 1) (hW (-1)) hcover hdisj with
    hsub | hsub
  · refine Or.inl fun γ hγ => ?_
    rcases h.sign_or_sign (hF γ hγ) one_ne_zero with hs | hs
    · exact hs
    · exact (key 1 hsub γ hγ hs).elim
  · refine Or.inr fun γ hγ => ?_
    rcases h.sign_or_sign (hF γ hγ) one_ne_zero with hs | hs
    · exact (key (-1) hsub γ hγ (by simpa using hs)).elim
    · exact hs

/-- A preconnected directed curve has no orientation besides the one along its field of vectors
and the one against it. -/
theorem eq_orientation_one_or_neg_one (h : IsDirected I C θ τ) (hC : IsPreconnected C)
    (o : CurveOrientation I C) :
    o = h.orientation 1 one_ne_zero ∨ o = h.orientation (-1) (neg_ne_zero.2 one_ne_zero) := by
  rcases h.speed_pos_or_neg_of_family hC o.isLocalParam o.exists_mem o.isCodirectedAt with
    h1 | h1
  · exact Or.inl (h.eq_orientation _ o h1)
  · exact Or.inr (h.eq_orientation _ o h1)

/-- On a nonempty directed curve the orientations in the directions of `σ` and of `-σ`
differ. -/
theorem orientation_ne_neg (h : IsDirected I C θ τ) (hne : C.Nonempty) {σ : ℝ} (hσ : σ ≠ 0) :
    h.orientation σ hσ ≠ h.orientation (-σ) (neg_ne_zero.2 hσ) := by
  intro heq
  obtain ⟨x, hx⟩ := hne
  obtain ⟨γ, hγ, -⟩ := (h.orientation σ hσ).exists_mem x hx
  have hγ' : γ ∈ (h.orientation (-σ) (neg_ne_zero.2 hσ)).charts := by
    rw [← heq]
    exact hγ
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have h1 := hγ.2 0 h0
  have h2 := hγ'.2 0 h0
  rw [neg_mul] at h2
  linarith

/-- The opposite of the orientation of a directed curve in the direction of `σ` is the
orientation in the direction of `-σ`. -/
theorem reverse_orientation (h : IsDirected I C θ τ) {σ : ℝ} (hσ : σ ≠ 0) :
    (h.orientation σ hσ).reverse = h.orientation (-σ) (neg_ne_zero.2 hσ) := by
  refine h.eq_orientation _ _ fun γ hγ s hs => ?_
  have hs' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hδ : IsLocalParam I C fun t => γ (-t) := hγ.1
  have hsp : 0 < σ * θ (γ (- -s)) (velocity I (fun t => γ (-t)) (-s)) := hγ.2 (-s) hs'
  have hv : velocity I (fun u => (fun t => γ (-t)) (-u)) s =
      -velocity I (fun t => γ (-t)) (-s) := velocity_comp_neg (hδ.mdifferentiableAt hs')
  simp only [neg_neg] at hv hsp
  rw [show velocity I γ s = -velocity I (fun t => γ (-t)) (-s) from hv, map_neg, mul_neg,
    neg_mul, neg_neg]
  exact hsp

/-- The charts of an orientation of a directed curve all have positive speed exactly when it is
the orientation along the field of vectors. -/
theorem forall_speed_pos_iff (h : IsDirected I C θ τ) (o : CurveOrientation I C) :
    (∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < θ (γ s) (velocity I γ s)) ↔
      o = h.orientation 1 one_ne_zero := by
  constructor
  · intro ho
    exact h.eq_orientation one_ne_zero o fun γ hγ s hs => by
      rw [one_mul]
      exact ho γ hγ s hs
  · rintro rfl γ hγ s hs
    have := hγ.2 s hs
    rwa [one_mul] at this

/-- On a nonempty preconnected directed curve, the charts of the opposite of an orientation all
have positive speed exactly when those of the orientation do not. -/
theorem forall_speed_pos_reverse_iff (h : IsDirected I C θ τ) (hC : IsPreconnected C)
    (hne : C.Nonempty) (o : CurveOrientation I C) :
    (∀ γ ∈ o.reverse.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < θ (γ s) (velocity I γ s)) ↔
      ¬ ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < θ (γ s) (velocity I γ s) := by
  rw [h.forall_speed_pos_iff, h.forall_speed_pos_iff]
  rcases h.eq_orientation_one_or_neg_one hC o with e | e
  · rw [e, h.reverse_orientation one_ne_zero]
    exact ⟨fun h' => absurd h'.symm (h.orientation_ne_neg hne one_ne_zero),
      fun h' => absurd rfl h'⟩
  · have hrev : (h.orientation (-1) (neg_ne_zero.2 one_ne_zero)).reverse =
        h.orientation 1 one_ne_zero := by
      rw [← h.reverse_orientation one_ne_zero, CurveOrientation.reverse_reverse]
    rw [e, hrev]
    exact ⟨fun _ h' => h.orientation_ne_neg hne one_ne_zero h'.symm, fun _ => rfl⟩

end IsDirected

end Manifold
