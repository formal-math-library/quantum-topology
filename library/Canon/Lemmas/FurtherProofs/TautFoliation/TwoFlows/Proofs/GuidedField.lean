/-
Reeb fields that are vertical in slabs of steep charts, in small discs and near given orbits.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.Gaps
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.VerticalDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.VerticalTubes
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Slabs
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChartExists
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Near

/-!
# Guided Reeb fields

The Reeb field of a contact form lies in the cones of a one-form `α`.  The contact form is changed
until its Reeb field is equal to a given field `X` in the slabs of steep charts, in given small sets
and near given pieces of orbits of `X`.  Each change is so small that the new Reeb field still lies
in cones of `α`, and its bounds do not depend on the small sets and the orbits.

## Main results

* `FurtherProofs.TautFoliation.exists_guidedField`: the field.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E} {X : M → Space} {c c' : ℝ}

/-- A chart that is steep for some cones is steep for smaller ones. -/
theorem IsSteepChart.mono {χ : OpenPartialHomeomorph M Space} (h : IsSteepChart X α e c χ)
    (hc : c ≤ c') : IsSteepChart X α e c' χ :=
  ⟨h.mem_maximalAtlas, h.exists_vertical, h.subset_target, fun x hx v hv =>
    h.steep x hx v (coneAt_subset hc hv)⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : ℝ → M → M}

/-- A contact form is made vertical in slabs of steep charts which the orbits soon leave. -/
theorem exists_vertical_slabs (hφ : IsFlowOf φ X) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hc : 0 < c) (hcc : c < c') (hX0 : ∀ x, X x ≠ 0) (hl : Manifold3.IsContactForm o l)
    (hlα : ∀ x, 0 < l x ![X x] ∧ X x ∈ coneAt α e c' x ∧ reebAt l x ⊆ coneAt α e c' x) {n : ℕ}
    {χ : Fin n → OpenPartialHomeomorph M Space} (hχ : ∀ i, IsSteepChart X α e c (χ i)) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ (l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (a b : Fin n → ℝ),
      Manifold3.IsContactForm o l' ∧ (∀ x, 0 < l' x ![X x] ∧ reebAt l' x ⊆ coneAt α e c x) ∧
        (∀ i, 2 < a i ∧ a i < b i ∧ b i < 3) ∧
        (∀ i, slab (χ i) (a i) (b i) ⊆ interior (verticalSet X l')) ∧
        ∃ κ > 0, ∀ x, ∃ s, 0 ≤ s ∧ s + κ ≤ θ ∧
          ∀ t ∈ Icc s (s + κ), ∀ i, φ t x ∉ slab (χ i) (a i) (b i) := by
  obtain ⟨l', hl', hlX, hlc, hv⟩ := exists_isContactForm_vertical he hed hα hc hcc
    (fun x => ⟨hX0 x, (hlα x).2.1⟩) hl (fun x => (hlα x).1) (fun x => (hlα x).2.2) hχ
  choose a₀ b₀ ha₀ hab₀ hb₀ hv using hv
  obtain ⟨a, b, hab, κ, hκ, hgap⟩ := exists_thin_slabs hφ hχ ha₀ hab₀ hb₀ hθ
  refine ⟨l', a, b, hl', fun x => ⟨hlX x, hlc x⟩, fun i =>
    ⟨(ha₀ i).trans (hab i).1, (hab i).2.1, (hab i).2.2.trans (hb₀ i)⟩, fun i => ?_, κ, hκ, hgap⟩
  have hy : ∀ j, Continuous fun y : Space => y j := fun j => by fun_prop
  have hopen : IsOpen ((χ i).source ∩
      χ i ⁻¹' {y | |y 0| < 2 ∧ |y 1| < 2 ∧ y 2 ∈ Ioo (a₀ i) (b₀ i)}) :=
    (χ i).isOpen_inter_preimage ((isOpen_lt (hy 0).abs continuous_const).inter
      ((isOpen_lt (hy 1).abs continuous_const).inter (isOpen_Ioo.preimage (hy 2))))
  refine fun x hx => mem_interior.2 ⟨_, fun y hy => ?_, hopen, hx.1, ?_⟩
  · refine hv i y hy.1 hy.2.1 hy.2.2.1 ?_
    rw [abs_of_pos (by linarith [ha₀ i, hy.2.2.2.1])]
    exact hy.2.2.2
  · exact ⟨hx.2.1.trans_lt (by norm_num), hx.2.2.1.trans_lt (by norm_num),
      (hab i).1.trans_le hx.2.2.2.1, hx.2.2.2.2.trans_lt (hab i).2.2⟩

/-- Two small changes of a contact form that make it vertical in small sets far from each other, and
near pieces of orbits, when it is vertical in a closed set `K` which the orbits soon leave. -/
theorem exists_isNear_isNear (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hX0 : ∀ x, X x ≠ 0) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) (hl : Manifold3.IsContactForm o l)
    (hlX : ∀ x, 0 < l x ![X x]) {K : Set M} (hK : IsClosed K)
    (hKl : K ⊆ interior (verticalSet X l)) {κ θ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ x, ∃ s, 0 ≤ s ∧ s + κ ≤ θ ∧ ∀ t ∈ Icc s (s + κ), φ t x ∉ K) {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ (N : ℕ) (S : Fin N → Set M), (∀ i, IsClosed (S i)) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ L * r) →
      (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, C * r ≤ dist (e x) (e y)) →
      ∀ (Z : Set M) (T : ℝ), Z.Finite → 0 < T →
      (∀ x ∈ Z, ∀ y ∈ Z, ∀ t, |t| ≤ 2 * (T + θ) → φ t x = y → t = 0) →
      ∃ l₁ l₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsNear e ε X l l₁ ∧
        IsNear e ε X l₁ l₂ ∧ Manifold3.IsContactForm o l₂ ∧ (∀ x, 0 < l₂ x ![X x]) ∧
        K ⊆ interior (verticalSet X l₂) ∧ (∀ i, S i ⊆ interior (verticalSet X l₂)) ∧
        ∀ x ∈ Z, ∀ t ∈ Icc (-T) T, φ t x ∈ interior (verticalSet X l₂) := by
  obtain ⟨C, hC, r₁, hr₁, hdisc⟩ := exists_vertical_discs hX he hei hed hl hlX hK hKl hε hL
  obtain ⟨δ, hδ, hleave⟩ := exists_forall_notMem hφ hX0 he.continuous hei hκ
  refine ⟨C, hC, min r₁ (δ / L), lt_min hr₁ (by positivity),
    fun r hr N S hSc hS1 hS2 Z T hZ hT hgen => ?_⟩
  have hrL : L * r ≤ δ := (le_div_iff₀' hL).1 (hr.2.le.trans (min_le_right _ _))
  obtain ⟨l₁, hl₁, hl₁X, hn₁, hK₁, hS₁⟩ :=
    hdisc r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ N S hS1 hS2
  -- every orbit soon leaves `K` and the small sets
  have hfree : ∀ x, ∃ t ∈ Icc 0 θ, φ t x ∉ K ∪ ⋃ i, S i := fun x => by
    obtain ⟨s, hs, hsκ, hs1⟩ := hgap x
    obtain ⟨t, ht, ht1⟩ := hleave N S hSc (fun i x hx y hy => (hS1 i x hx y hy).trans hrL)
      (fun i j hij => disjoint_left.2 fun y hy hy' => by
        have h1 := hS2 i j hij y hy y hy'
        rw [dist_self] at h1
        exact h1.not_gt (mul_pos hC hr.1)) (φ s x)
    have hts : t + s ∈ Icc s (s + κ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨t + s, ⟨hs.trans hts.1, hts.2.trans hsκ⟩, ?_⟩
    simp only [mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨hs1 _ hts, fun i => hφ.map_add t s x ▸ ht1 i⟩
  have hends : ∀ x, ∃ u v, u ∈ Icc (-(T + θ)) (-T) ∧ v ∈ Icc T (T + θ) ∧ φ u x ∉ K ∪ ⋃ i, S i ∧
      φ v x ∉ K ∪ ⋃ i, S i := fun x => by
    obtain ⟨s, hs, hs1⟩ := hfree (φ (-(T + θ)) x)
    obtain ⟨t, ht, ht1⟩ := hfree (φ T x)
    rw [← hφ.map_add] at hs1 ht1
    exact ⟨_, _, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hs1, ht1⟩
  choose u v hu hv hu1 hv1 using hends
  obtain ⟨l₂, hl₂, hl₂X, hn₂, hK₂, hZ₂⟩ := exists_vertical_tubes hφ he hed hl₁ hl₁X
    (hK.union (isClosed_iUnion_of_finite hSc)) (union_subset hK₁ (iUnion_subset hS₁)) hε hZ (u := u)
    (v := v) (fun x _ => by linarith [(hu x).2, (hv x).1]) (fun x hx s hs y hy t ht hst => by
      have h1 : φ (s - t) x = y := by
        rw [sub_eq_neg_add, hφ.map_add, hst, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
      have h2 : |s - t| ≤ 2 * (T + θ) := abs_le.2 ⟨by linarith [hs.1, ht.2, (hu x).1, (hv y).2],
        by linarith [hs.2, ht.1, (hu y).1, (hv x).2]⟩
      replace h2 := hgen x hx y hy _ h2 h1
      rw [h2, hφ.map_zero] at h1
      exact ⟨h1, by linarith⟩) (fun x _ => hu1 x) fun x _ => hv1 x
  exact ⟨l₁, l₂, hn₁, hn₂, hl₂, hl₂X, subset_union_left.trans hK₂, fun i =>
    (subset_iUnion S i).trans (subset_union_right.trans hK₂), fun x hx t ht =>
      hZ₂ x hx t ⟨by linarith [ht.1, (hu x).2], by linarith [ht.2, (hv x).1]⟩⟩

/-- The Reeb fields after two small changes of a contact form lie in cones, with common bounds. -/
theorem exists_forall_isReebField (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hXα : ∀ x, 0 < α x ![X x]) (hc : 0 < c) (hcc : c < c') (hl : Manifold3.IsContactForm o l)
    (hXc : ∀ x, X x ∈ coneAt α e c' x)
    (hlα : ∀ x, 0 < l x ![X x] ∧ reebAt l x ⊆ coneAt α e c' x) :
    ∃ k > 0, ∃ K > 0, ∃ ε > 0, ∀ l₁ l₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsNear e ε X l l₁ → IsNear e ε X l₁ l₂ → Manifold3.IsContactForm o l₂ →
      (∀ x, 0 < l₂ x ![X x]) → ∃ Y : M → Space,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
          IsReebField o e k K Y l₂ ∧ (∀ x, Y x ≠ 0 ∧ Y x ∈ coneAt α e c x) ∧
            ∀ x ∈ verticalSet X l₂, Y x = X x := by
  obtain ⟨k, hk, hkl⟩ := exists_coneAt_self he hX hl fun x => (hlα x).1
  obtain ⟨K, hK, hKl⟩ := exists_forall_abs_apply_le he hed hl.1
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isNear he hed hα (c := (c + c') / 2) (c' := c')
    (by linarith) (by linarith)
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isNear he hed hα (c := c) (c' := (c + c') / 2) hc
    (by linarith)
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_isNear he hed hl.1 (c := k * (3 / 4)) (c' := k)
    (by positivity) (by linarith)
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_isNear he hed hl.1 (c := k / 2) (c' := k * (3 / 4))
    (by positivity) (by linarith)
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ k / 8 :=
    ⟨min ε₁ (min ε₂ (min ε₃ (min ε₄ (k / 8)))), by positivity, by simp⟩
  refine ⟨k / 4, by positivity, K + k / 4, by positivity, ε, hε, fun l₁ l₂ hn₁ hn₂ hl₂ hl₂X => ?_⟩
  have hcone : ∀ x, reebAt l₂ x ⊆ coneAt α e c x :=
    h₂ ε ⟨hε, hle.2.1⟩ X l₁ l₂ hn₂ (fun x => coneAt_subset (by linarith) (hXc x))
      (h₁ ε ⟨hε, hle.1⟩ X l l₁ hn₁ hXc fun x => (hlα x).2)
  have hcone' : ∀ x, reebAt l₂ x ⊆ coneAt l e (k / 2) x :=
    h₄ ε ⟨hε, hle.2.2.2.1⟩ X l₁ l₂ hn₂ (fun x => coneAt_subset (by linarith) (hkl x).1)
      (h₃ ε ⟨hε, hle.2.2.1⟩ X l l₁ hn₁ (fun x => (hkl x).1) fun x => (hkl x).2)
  have hne : ∀ x, ∀ v ∈ reebAt l₂ x, v ≠ 0 := fun x v hv h =>
    hv.1.ne' (by rw [h]; exact (l₂ x).map_coord_zero 0 rfl)
  obtain ⟨Y, hY, hYr, hYX⟩ := exists_reebField hX hα hXα hl₂ fun x v hv => by
    refine lt_of_lt_of_le (mul_pos hc (norm_pos_iff.2 fun h => ?_)) (hcone x hv)
    exact hne x v hv (hed x (h.trans (map_zero _).symm))
  have hdist : ∀ x (v : Space), |l₂ x ![v] - l x ![v]| ≤
      k / 4 * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := fun x v => by
    have g1 := hn₁.abs_sub_le x v
    have g2 := hn₂.abs_sub_le x v
    have g3 := abs_sub_le (l₂ x ![v]) (l₁ x ![v]) (l x ![v])
    nlinarith [hle.2.2.2.2, norm_nonneg (differential (𝓡 3) 𝓘(ℝ, E) e x v)]
  refine ⟨Y, hY, ⟨hl₂, fun x => (hYr x).2, fun x => (hYr x).1, fun x => ?_, fun x v => ?_⟩,
    fun x => ⟨hne x _ (hYr x), hcone x (hYr x)⟩, hYX⟩
  · have g1 : k / 2 * ‖differential (𝓡 3) 𝓘(ℝ, E) e x (Y x)‖ ≤ l x ![Y x] := hcone' x (hYr x)
    linarith [(abs_le.1 (hdist x (Y x))).1]
  · have g1 := abs_sub_abs_le_abs_sub (l₂ x ![v]) (l x ![v])
    linarith [hKl x v, hdist x v]

/-- **The guided Reeb field**: it is equal to `X` in slabs of steep charts, in small sets far from
each other and near pieces of finitely many orbits. -/
theorem exists_guidedField (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hXα : ∀ x, 0 < α x ![X x]) (hc : 0 < c) (hl : Manifold3.IsContactForm o l)
    (hlα : ∀ x, 0 < l x ![X x] ∧ X x ∈ coneAt α e c x ∧ reebAt l x ⊆ coneAt α e c x) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ (n : ℕ) (χ : Fin n → OpenPartialHomeomorph M Space) (a b : Fin n → ℝ),
      ((∀ i, IsSteepChart X α e (c / 4) (χ i)) ∧
        (∀ x, ∃ i, x ∈ (χ i).source ∧ ∀ j, |χ i x j| < 1) ∧ ∀ i, 2 < a i ∧ a i < b i ∧ b i < 3) ∧
      ∃ k > 0, ∃ K > 0, ∀ L > 0, ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ (N : ℕ) (S : Fin N → Set M),
        (∀ i, IsClosed (S i)) → (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist (e x) (e y) ≤ L * r) →
        (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, C * r ≤ dist (e x) (e y)) →
        ∀ (Z : Set M) (T : ℝ), Z.Finite → 0 < T →
        (∀ x ∈ Z, ∀ y ∈ Z, ∀ t, |t| ≤ 2 * (T + θ) → φ t x = y → t = 0) →
        ∃ (Y : M → Space) (l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (U : Set M),
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
            IsReebField o e k K Y l' ∧ IsGuided X α e (c / 4) χ a b Y ∧ IsOpen U ∧ EqOn Y X U ∧
            (∀ i, S i ⊆ U) ∧ ∀ x ∈ Z, ∀ t ∈ Icc (-T) T, φ t x ∈ U := by
  have hX0 : ∀ x, X x ≠ 0 := fun x h => by
    have h1 := hXα x
    rw [h] at h1
    exact h1.ne' ((α x).map_coord_zero 0 rfl)
  obtain ⟨n, χ, hχ, hcov⟩ := exists_isSteepChart he hed hX hα hXα (c := c / 4) (by positivity)
  obtain ⟨l₀, a, b, hl₀, hl₀α, hab, hslab, κ, hκ, hgap⟩ := exists_vertical_slabs hφ he hed hα
    (c := c / 2) (by positivity) (by linarith) hX0 hl hlα (fun i => (hχ i).mono (by linarith)) hθ
  obtain ⟨k, hk, K, hK, ε, hε, hreeb⟩ := exists_forall_isReebField he hX hed hα hXα (c := c / 4)
    (by positivity) (by linarith) hl₀ (fun x => coneAt_subset (by linarith) (hlα x).2.1) hl₀α
  refine ⟨n, χ, a, b, ⟨hχ, hcov, hab⟩, k, hk, K, hK, fun L hL => ?_⟩
  obtain ⟨C, hC, r₀, hr₀, h⟩ := exists_isNear_isNear hφ hX hX0 he hei hed hl₀ (fun x => (hl₀α x).1)
    (isClosed_iUnion_of_finite fun i => (hχ i).isClosed_slab (a := a i) (b := b i)
      (by linarith [hab i]) (by linarith [hab i])) (iUnion_subset hslab) hκ (θ := θ) (fun x => by
        simpa only [mem_iUnion, not_exists] using hgap x) hε hL
  refine ⟨C, hC, r₀, hr₀, fun r hr N S hSc hS1 hS2 Z T hZ hT hgen => ?_⟩
  obtain ⟨l₁, l₂, hn₁, hn₂, hl₂, hl₂X, hK₂, hS₂, hZ₂⟩ := h r hr N S hSc hS1 hS2 Z T hZ hT hgen
  obtain ⟨Y, hY, hYl, hYα, hYX⟩ := hreeb l₁ l₂ hn₁ hn₂ hl₂ hl₂X
  exact ⟨Y, l₂, interior (verticalSet X l₂), hY, hYl, ⟨fun x => (hYα x).1, fun x => (hYα x).2,
    fun i x hx h0 h1 h2 => ⟨1, (hYX x (interior_subset (hK₂ (mem_iUnion.2 ⟨i, hx, h0.le, h1.le,
      h2.1.le, h2.2.le⟩)))).trans (one_smul _ _).symm⟩⟩, isOpen_interior,
    fun x hx => hYX x (interior_subset hx), hS₂, hZ₂⟩

end FurtherProofs.TautFoliation
