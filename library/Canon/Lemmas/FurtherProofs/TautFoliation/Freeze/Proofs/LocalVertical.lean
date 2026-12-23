/-
A contact form changed in a chart of a field.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.ChartChange
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.Mixture

/-!
# Changes of a contact form in a chart

In a chart in which a field `X` is vertical, the reading of a contact form is replaced by a form
that is near to it, with an exterior derivative near to a convex combination of the old one and a
horizontal two-form.  The result is a contact form, positive on `X`, whose Reeb vectors are near to
the cones spanned by `X` and the old ones.

## Main definitions

* `FurtherProofs.TautFoliation.IsReading`: the reading of a one-form in a chart of a field.

## Main results

* `FurtherProofs.TautFoliation.IsReading.exists_pos_forall_isNearAt`: a change in one chart;
* `FurtherProofs.TautFoliation.exists_isNear_of_changes`: changes in several places.
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 contactVolume isContactForm_iff exists_positive_basis
  apply_frame_eq)
open Manifold (pullback)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space3 M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : M → Space3} {e : M → E} {x : M}
  {l l₁ l₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ε k : ℝ}
  {φ : OpenPartialHomeomorph M Space3} {a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {V : Set Space3}

/-- The field `X` is vertical with speed `k` in the chart `φ`, and over `V` the form `l` is read as
`a` there. -/
structure IsReading (X : M → Space3) (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (φ : OpenPartialHomeomorph M Space3) (k : ℝ) (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ)
    (V : Set Space3) : Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  pos : 0 < k
  vertical : ∀ x ∈ φ.source, differential (𝓡 3) (𝓡 3) φ x (X x) = k • unitFrame 2
  contDiff : ContDiff ℝ ∞ a
  hasCompactSupport : HasCompactSupport a
  isOpen : IsOpen V
  subset_target : V ⊆ φ.target
  eq_pullback : ∀ x ∈ φ.source, φ x ∈ V → l x = pullback (𝓡 3) (𝓡 3) φ a x

namespace IsReading

variable (h : IsReading X l φ k a V)

include h

theorem contMDiffAt (hx : x ∈ φ.source) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x :=
  contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas hx

theorem mdifferentiable : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp)⟩

theorem contDiffOn_comp_symm (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) :
    ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target :=
  (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas)).contDiffOn

end IsReading

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The differential of the chart of a reading carries the forms and the derivative of `e` to those
of their readings. -/
theorem IsReading.exists_equiv (h : IsReading X l φ k a V) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hx : x ∈ φ.source) : ∃ D : Space3 ≃L[ℝ] Space3,
      (∀ v, D v = differential (𝓡 3) (𝓡 3) φ x v) ∧
      (∀ v, fderiv ℝ (e ∘ φ.symm) (φ x) (D v) = differential (𝓡 3) 𝓘(ℝ, E) e x v) ∧
      ∀ (l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ), ContDiff ℝ ∞ a' →
        (∀ᶠ z in 𝓝 x, l' z = pullback (𝓡 3) (𝓡 3) φ a' z) →
          (∀ v : Space3, l' x ![v] = a' (φ x) ![D v]) ∧ ∀ v w : Space3,
            Manifold.extDeriv (𝓡 3) l' x ![v, w] = extDeriv a' (φ x) ![D v, D w] := by
  refine ⟨h.mdifferentiable.mfderiv hx, fun v => rfl, fun v => ?_, fun l' a' ha' h' =>
    ⟨fun v => ?_, fun v w => ?_⟩⟩
  · have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (φ x) :=
      h.mdifferentiable.mdifferentiableAt_symm (φ.map_source hx)
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) e (φ.symm (φ x)) :=
      he.mdifferentiable (by simp) _
    rw [← mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (mfderiv_comp (φ x) h2 h1) _).trans ((congrArg
      (mfderiv (𝓡 3) 𝓘(ℝ, E) e (φ.symm (φ x)))
        (DFunLike.congr_fun (h.mdifferentiable.symm_comp_deriv hx) v)).trans ?_)
    rw [φ.left_inv hx]
    rfl
  · refine (DFunLike.congr_fun h'.self_of_nhds ![v]).trans ?_
    refine congrArg (a' (φ x)) (funext fun i => ?_)
    fin_cases i
    rfl
  · refine (DFunLike.congr_fun (Manifold.extDeriv_congr_of_eventuallyEq h') ![v, w]).trans
      ((DFunLike.congr_fun (Manifold.extDeriv_pullback_apply
        (eventually_of_mem (φ.open_source.mem_nhds hx) fun z hz => h.contMDiffAt hz)
        (((Manifold.isSmoothForm_self_iff a').2 ha').differentiableWithinAt (φ x))) ![v, w]).trans
      ((DFunLike.congr_fun (congrFun (Manifold.extDeriv_self a') (φ x)) _).trans ?_))
    refine congrArg (extDeriv a' (φ x)) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- The derivative of an immersion in the chart of a reading is injective. -/
theorem IsReading.injective_fderiv (h : IsReading X l φ k a V) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {y : Space3} (hy : y ∈ φ.target) :
    Function.Injective (fderiv ℝ (e ∘ φ.symm) y) := by
  obtain ⟨D, -, h1, -⟩ := h.exists_equiv he (φ.map_target hy)
  rw [φ.right_inv hy] at h1
  intro u v huv
  obtain ⟨u, rfl⟩ := D.surjective u
  obtain ⟨v, rfl⟩ := D.surjective v
  rw [h1, h1] at huv
  exact congrArg D (hed _ huv)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Over `V` the form is near every point the pull-back of its reading. -/
theorem IsReading.eventually_eq_pullback (h : IsReading X l φ k a V) (hx : x ∈ φ.source)
    (hxV : φ x ∈ V) : ∀ᶠ z in 𝓝 x, l z = pullback (𝓡 3) (𝓡 3) φ a z :=
  eventually_of_mem ((φ.isOpen_inter_preimage h.isOpen).mem_nhds ⟨hx, hxV⟩)
    fun z hz => h.eq_pullback z hz.1 hz.2

/-- The contact volume of the reading of a contact form does not vanish. -/
theorem IsReading.volumeOf_ne_zero (h : IsReading X l φ k a V) (hl : Manifold3.IsContactForm o l)
    (hx : x ∈ φ.source) (hxV : φ x ∈ V) : volumeOf a (φ x) ≠ 0 := by
  obtain ⟨D, -, -, h1⟩ := h.exists_equiv (contMDiff_const (c := (0 : ℝ))) hx
  obtain ⟨h2, h3⟩ := h1 l a h.contDiff (h.eventually_eq_pullback hx hxV)
  obtain ⟨b, hb⟩ := exists_contactVolume_frame_eq (y := φ x) x D
  obtain ⟨b', hb'⟩ := exists_positive_basis o x
  have h4 := hl.2 x b' hb'
  have h5 := (apply_frame_eq (contactVolume l) b' b).symm.trans_gt h4
  rw [hb l a h2 h3] at h5
  exact right_ne_zero_of_mul h5.ne'

/-- Every form has a reading near a compact part of a chart. -/
theorem exists_isReading (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hk : 0 < k)
    (hX : ∀ x ∈ φ.source, differential (𝓡 3) (𝓡 3) φ x (X x) = k • unitFrame 2) {K : Set Space3}
    (hK : IsCompact K) (hKφ : K ⊆ φ.target) : ∃ a V, K ⊆ V ∧ IsReading X l φ k a V := by
  obtain ⟨a, ha, hac, V, hV, hKV, hVφ, h⟩ := exists_eq_pullback_chart hl hφ hK hKφ
  exact ⟨a, V, hKV, hφ, hk, hX, ha, hac, hV, hVφ, h⟩

/-- To be near to a form at a point is a local property. -/
theorem IsNearAt.congr (h : IsNearAt o e ε X l l₁ x) (h' : ∀ᶠ z in 𝓝 x, l₁ z = l₂ z) :
    IsNearAt o e ε X l l₂ x := by
  have h1 : l₁ x = l₂ x := h'.self_of_nhds
  have h2 : Manifold.extDeriv (𝓡 3) l₁ x = Manifold.extDeriv (𝓡 3) l₂ x :=
    Manifold.extDeriv_congr_of_eventuallyEq h'
  have h3 : contactVolume l₁ x = contactVolume l₂ x := Manifold.wedgeOne_congr _ h1 h2
  obtain ⟨h4, h5, h6, h7⟩ := h
  refine ⟨fun b hb => ?_, ?_, fun v => ?_, fun v hv => h7 v ?_⟩
  · rw [← h3]
    exact h4 b hb
  · rwa [← h1]
  · rw [← h1]
    exact h6 v
  · change 0 < l₁ x ![v] ∧ ∀ w, Manifold.extDeriv (𝓡 3) l₁ x ![v, w] = 0
    rw [h1, h2]
    exact hv

/-- A contact form is near to itself. -/
theorem isNearAt_self (hl : Manifold3.IsContactForm o l) (hlX : 0 < l x ![X x]) (hε : 0 ≤ ε) :
    IsNearAt o e ε X l l x := by
  refine ⟨hl.2 x, hlX, fun v => ?_, fun v hv => ⟨0, le_rfl, v, Or.inr hv, ?_⟩⟩
  · rw [sub_self, abs_zero]
    positivity
  · rw [zero_smul, sub_zero, sub_self, map_zero, norm_zero]
    positivity

/-- To be vertical near a point is a local property. -/
theorem mem_interior_verticalSet (h : x ∈ interior (verticalSet X l₁))
    (h' : ∀ᶠ z in 𝓝 x, l₁ z = l₂ z) : x ∈ interior (verticalSet X l₂) := by
  rw [mem_interior_iff_mem_nhds] at h ⊢
  filter_upwards [h, eventually_eventually_nhds.2 h'] with z hz hz' w
  rw [← Manifold.extDeriv_congr_of_eventuallyEq hz']
  exact hz w

/-- **Changes of a contact form in several places**, each of them near to it. -/
theorem exists_isNear_of_changes {ι : Type*} [Finite ι] (hl : Manifold3.IsContactForm o l)
    (hlX : ∀ x, 0 < l x ![X x]) (hε : 0 ≤ ε) {T : ι → Set M}
    (hT : Pairwise fun i j => Disjoint (T i) (T j))
    {l' : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl' : ∀ i, Manifold.IsSmoothForm (𝓡 3) (l' i))
    (h : ∀ i, ∀ x ∉ T i, ∀ᶠ z in 𝓝 x, l' i z = l z)
    (hn : ∀ i, ∀ x, IsNearAt o e ε X l (l' i) x) :
    ∃ m : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold3.IsContactForm o m ∧
      (∀ x, 0 < m x ![X x]) ∧ IsNear e ε X l m ∧
        (∀ i x, (∀ j ≠ i, x ∉ T j) → ∀ᶠ z in 𝓝 x, m z = l' i z) ∧
          ∀ x, (∀ i, x ∉ T i) → ∀ᶠ z in 𝓝 x, m z = l z := by
  obtain ⟨m, hm, h1, h2⟩ := exists_form_of_changes hl.1 hl' h
  have h3 : ∀ x, IsNearAt o e ε X l m x := fun x => by
    by_cases hx : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := hx
      exact (hn i x).congr ((h1 i x fun j hj hj' => disjoint_left.1 (hT hj) hj' hi).mono
        fun z hz => hz.symm)
    · exact (isNearAt_self hl (hlX x) hε).congr
        ((h2 x fun i hi => hx ⟨i, hi⟩).mono fun z hz => hz.symm)
  exact ⟨m, isContactForm_iff.2 ⟨hm, fun x => (h3 x).isPositiveAt⟩, fun x => (h3 x).pos,
    ⟨fun x => (h3 x).abs_sub_le, fun x => (h3 x).exists_add⟩, h1, h2⟩

/-- **A change in a chart.**  If the reading of a contact form is changed inside a compact set to a
close enough blend, then the form itself changes to a contact form that is near to it. -/
theorem IsReading.exists_pos_forall_isNearAt [T2Space M] (h : IsReading X l φ k a V)
    (hl : Manifold3.IsContactForm o l) (hlX : ∀ x, 0 < l x ![X x])
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) (hε : 0 < ε)
    {B : Set (Space3 × Space3)} (hB : IsCompact B) (hBV : ∀ z ∈ B, z.2 ∈ V)
    (hBp : ∀ z ∈ B, 0 < volumeOf a z.2 * extDeriv a z.1 ![unitFrame 0, unitFrame 1]) :
    ∃ η > 0, ∀ K ⊆ V, IsCompact K → ∀ a', ContDiff ℝ ∞ a' → (∀ y ∉ K, a' y = a y) →
      (∀ y ∈ K, ∃ z ∈ B, ∃ b u, dist b z.1 < η ∧ dist y z.2 < η ∧ IsBlend a a' η b y u) →
      ∃ l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) l' ∧
        (∀ x ∉ φ.symm '' K, ∀ᶠ z in 𝓝 x, l' z = l z) ∧
        (∀ x ∈ φ.source, φ x ∈ V → (∀ v, extDeriv a' (φ x) ![unitFrame 2, v] = 0) →
          x ∈ verticalSet X l') ∧ ∀ x, IsNearAt o e ε X l l' x := by
  have h1 : ∀ z ∈ B, 0 < a z.2 ![unitFrame 2] := fun z hz => by
    have hy := h.subset_target (hBV z hz)
    have hx := φ.map_target hy
    obtain ⟨D, hD, -, h3⟩ := h.exists_equiv he hx
    have h4 := (h3 l a h.contDiff
      (h.eventually_eq_pullback hx ((φ.right_inv hy).symm ▸ hBV z hz))).1 (X (φ.symm z.2))
    rw [φ.right_inv hy, hD, h.vertical _ hx, ← toLinear_apply, map_smul, toLinear_apply] at h4
    exact pos_of_mul_pos_right ((hlX _).trans_eq h4) h.pos.le
  obtain ⟨η, hη, h2⟩ := exists_pos_forall_isMixed h.isOpen h.contDiff
    (((h.contDiffOn_comp_symm he).continuousOn_fderiv_of_isOpen φ.open_target (by simp)).mono
      h.subset_target) (fun y hy => h.injective_fderiv he hed (h.subset_target hy)) hε hB hBV h1 hBp
  refine ⟨η, hη, fun K hKV hK a' ha' haK hb => ?_⟩
  obtain ⟨l', hl', h3, h4⟩ := exists_change_of_chart hl.1 h.mem_maximalAtlas hK h.isOpen hKV
    h.subset_target h.eq_pullback ha' haK
  refine ⟨l', hl', h3, fun x hx hxV hv w => ?_, fun x => ?_⟩
  · obtain ⟨D, hD, -, h5⟩ := h.exists_equiv he hx
    refine ((h5 l' a' ha' (h4 x hx hxV)).2 (X x) w).trans ?_
    rw [hD, h.vertical x hx, twoForm_swap, ← secondSlot_apply, map_smul, secondSlot_apply,
      twoForm_swap, hv]
    simp
  · by_cases hx : x ∈ φ.symm '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      have hyt := h.subset_target (hKV hy)
      have hx := φ.map_target hyt
      obtain ⟨z, hz, b, u, hbz, hyz, hu⟩ := hb y hy
      obtain ⟨D, hD, h6, h5⟩ := h.exists_equiv he hx
      have h7 := h5 l a h.contDiff (h.eventually_eq_pullback hx ((φ.right_inv hyt).symm ▸ hKV hy))
      have h8 := h5 l' a' ha' (h4 _ hx ((φ.right_inv hyt).symm ▸ hKV hy))
      rw [φ.right_inv hyt] at h6 h7 h8
      exact (h2 z hz b y hbz hyz a' u hu).isNearAt (hl.2 _) h7.1 h7.2 h8.1 h8.2 h.pos
        ((hD _).trans (h.vertical _ hx)) fun v => (h6 v).symm
    · exact (isNearAt_self hl (hlX x) hε.le).congr ((h3 x hx).mono fun z hz => hz.symm)

end FurtherProofs.TautFoliation
