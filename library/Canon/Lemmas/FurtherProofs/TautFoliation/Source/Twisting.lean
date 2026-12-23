/-
The form of a foliation, changed in a tube about a leaf loop to the twisted form.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Confoliation
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Frame
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Plaques
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.SmallTwist
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistedCurves

/-!
# A foliation with a twist

The form of a Lipschitz foliation is changed in a tube about a leaf loop to the twisted form.  The
new form is Lipschitz with a non-negative contact volume, and the leaves that the twist moves are
joined, by curves in its kernel, to points where the contact volume is positive.

## Main definitions

* `FurtherProofs.TautFoliation.IsTwisting X T α₁`: the form `α₁` is this change.

## Main results

* `FurtherProofs.TautFoliation.IsTube.exists_isTwisting`: it exists.
* `FurtherProofs.TautFoliation.IsTwisting.image_moved_subset`: the leaves that move are joined to
  points with a positive contact volume.
-/

open Filter Manifold Module Set
open scoped ContDiff NNReal Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt exists_positive_basis isPositiveAt_iff frame)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {Z : (x : M) → TangentSpace (𝓡 3) x} {α α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → M} {ε : ℝ} {X : Space3 → M} {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ} {g f k : ℝ ≃o ℝ} {σ : ℝ}
  {J : Set ℝ}

/-- A three-form is positive at a point if it is positive on the image of the standard frame under a
map that preserves the orientation. -/
theorem isPositiveAt_of_preservesAt {f : Space3 → M} {p : Space3}
    {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hf : (Manifold.Orientation.euclidean 3).PreservesAt o f p)
    (h : 0 < Ω (f p) fun i => mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.single i 1)) :
    IsPositiveAt o Ω (f p) := by
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isPositiveAt o
  obtain ⟨b, hb⟩ := exists_positive_basis o (f p)
  have h0 := (preservesAt_euclidean_iff (hΩ₀ (f p))).1 hf
  have h1 := (isPositiveAt_iff Ω₀ hb).1 (hΩ₀ (f p))
  let c := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))
  have hc : ⇑c = frame b := funext fun i => b.reindex_apply _ i
  have h2 : ∀ (W : TangentSpace (𝓡 3) (f p) [⋀^Fin 3]→L[ℝ] ℝ)
      (v : Fin 3 → TangentSpace (𝓡 3) (f p)), W v = W (frame b) * c.det v := fun W v => by
    rw [← hc]
    exact DFunLike.congr_fun (W.toAlternatingMap.eq_smul_basis_det c) v
  rw [h2] at h h0
  exact (isPositiveAt_iff Ω hb).2 (pos_of_mul_pos_left h ((pos_iff_pos_of_mul_pos h0).1 h1).le)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of the pull-backs of two forms is that of the forms on the image of the standard
frame. -/
theorem wedgeOneAt_pullbackForm (X : Space3 → M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (z : Space3) :
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (pullbackForm X α z)
      (Manifold.pullback (𝓡 3) (𝓡 3) (M := Space3) X η z) (fun i => EuclideanSpace.single i 1) =
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η (X z)
      fun i => mfderiv (𝓡 3) (𝓡 3) X z (EuclideanSpace.single i 1) :=
  (DFunLike.congr_fun (congrFun (Manifold.pullback_wedgeOne (I := 𝓡 3) (I' := 𝓡 3) (M := Space3) X
    (ContinuousLinearMap.mul ℝ ℝ) α η) z) fun i => EuclideanSpace.single i 1).symm

/-- The one-form `α₁` is the form `α`, changed in the tube `X` to the twisted form. -/
structure IsTwisting (X : Space3 → M) (T : IsTwistedTube (pullbackForm X α) r ρ κ κ' H g f k σ J)
    (α₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- Off the tube the form is the old one. -/
  eq_of_notMem : ∀ x ∉ X '' region r κ κ', α₁ x = α x
  /-- In the tube the form is the twisted one. -/
  apply_mfderiv : ∀ z ∈ region r κ κ', ∀ v : Space3,
    α₁ (X z) (fun _ => mfderiv (𝓡 3) (𝓡 3) X z v) = T.form z fun _ => v

/-- The tube preserves orientation near the axis. -/
theorem IsTube.preservesAt_of_mem (hX : IsTube o Z α γ ε X) {z : Space3} (h1 : z 1 ∈ Ioo (-ε) ε)
    (h2 : z 2 ∈ Ioo (-ε) ε) : (Manifold.Orientation.euclidean 3).PreservesAt o X z := by
  rw [← atHeight_self z, atHeight_eq]
  exact hX.preservesAt _ _ h1 _ h2

theorem IsTube.preservesAt_of_mem_region (hX : IsTube o Z α γ ε X) (hκ : κ ≤ ε) (hκ' : κ' ≤ ε)
    {z : Space3} (hz : z ∈ region r κ κ') :
    (Manifold.Orientation.euclidean 3).PreservesAt o X z :=
  hX.preservesAt_of_mem (Ioo_subset_Ioo (neg_le_neg hκ) hκ hz.2.1)
    (Ioo_subset_Ioo (neg_le_neg hκ') hκ' hz.2.2)

/-- The twisted form in a tube defines a form on the manifold. -/
theorem IsTube.exists_isTwisting (hX : IsTube o Z α γ ε X)
    (T : IsTwistedTube (pullbackForm X α) r ρ κ κ' H g f k σ J) (hκ : κ ≤ ε) (hκ' : κ' ≤ ε) :
    ∃ α₁, IsTwisting X T α₁ := by
  have hr := T.isLeafFamily.pos
  have hr1 := T.isLeafFamily.le
  have key : ∀ z ∈ region r κ κ', ∀ z' ∈ region r κ κ', z' 0 = z 0 + 1 → z' 1 = z 1 → z' 2 = z 2 →
      T.form z' = T.form z ∧
        ∀ v : Space3, (mfderiv (𝓡 3) (𝓡 3) X z' v : Space3) = mfderiv (𝓡 3) (𝓡 3) X z v := by
    intro z hz z' hz' h0 h1 h2
    rw [← atHeight_self z, atHeight_eq, ← atHeight_self z', atHeight_eq, h0, h1, h2]
    exact ⟨T.form_add ⟨hz.1.1, by linarith [hz'.1.2]⟩ hz.2.1 _, hX.mfderiv_add _ _ _⟩
  have hε : Ioo (-κ) κ ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hκ) hκ
  have hε' : Ioo (-κ') κ' ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hκ') hκ'
  suffices h : ∀ z ∈ region r κ κ', ∀ z' ∈ region r κ κ', X z = X z' → T.form z = T.form z' ∧
      ∀ v : Space3, (mfderiv (𝓡 3) (𝓡 3) X z v : Space3) = mfderiv (𝓡 3) (𝓡 3) X z' v by
    obtain ⟨α₁, h1, h2⟩ :=
      exists_pushforward (fun z hz => hX.preservesAt_of_mem_region hκ hκ' hz) h α
    exact ⟨α₁, h1, h2⟩
  intro z hz z' hz' he
  rw [← atHeight_self z, atHeight_eq, ← atHeight_self z', atHeight_eq] at he
  obtain ⟨⟨n, hn⟩, h1, h2⟩ := hX.eq_of_apply_eq _ _ _ (hε hz.2.1) _ (hε hz'.2.1) _ (hε' hz.2.2) _
    (hε' hz'.2.2) he
  have hn1 : (-2 : ℝ) < n := by linarith [hz.1.2, hz'.1.1]
  have hn2 : (n : ℝ) < 2 := by linarith [hz.1.1, hz'.1.2]
  have hn3 : n = -1 ∨ n = 0 ∨ n = 1 := by
    have : -2 < n := by exact_mod_cast hn1
    have : n < 2 := by exact_mod_cast hn2
    omega
  rcases hn3 with rfl | rfl | rfl
  · exact key z' hz' z hz (by rw [hn]; push_cast; ring) h1.symm h2.symm
  · have : z' = z := by
      rw [← atHeight_self z, atHeight_eq, ← atHeight_self z', atHeight_eq, hn, h1, h2,
        Int.cast_zero, add_zero]
    rw [this]
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨h3, h4⟩ := key z hz z' hz' (by rw [hn, Int.cast_one]) h1 h2
    exact ⟨h3.symm, fun v => (h4 v).symm⟩

/-- The leaves that move are in a smaller tube. -/
theorem IsTwistedTube.two_mem_of_label {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsTwistedTube a r ρ κ κ' H g f k σ J) {z : Space3} (hz : z ∈ region r κ κ')
    (hl : h.label z ∈ J) : z 2 ∈ Ioo (-(κ' / 2)) (κ' / 2) := by
  have h1 := h.isTwist.subset hl
  have h2 := step_mem_Icc (σ := σ) (κ := κ) (y := z 1)
  rw [← h.twistedHeight_label z]
  exact convex_Ioo _ _ (h.mem _ hz.1 _ hz.2.1 _ h1)
    (h.mem _ hz.1 _ hz.2.1 _ (h.isTwist.turning_mem_Ioo h1)) (sub_nonneg.2 h2.2) h2.1 (by ring)

/-- Each point in the tube is the image of a point with first coordinate between zero and one. -/
theorem IsTube.exists_mem_region (hX : IsTube o Z α γ ε X) (hr : r ≤ 1 / 8) {x : M}
    (hx : x ∈ X '' region r κ κ') : ∃ z ∈ region r κ κ', z 0 ∈ Icc 0 1 ∧ X z = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have h0 : z = !₂[z 0, z 1, z 2] := (atHeight_self z).symm.trans (atHeight_eq z (z 2))
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  rcases lt_or_ge (z 0) 0 with h4 | h4
  · refine ⟨!₂[z 0 + 1, z 1, z 2], ⟨⟨?_, ?_⟩, h3⟩, ⟨?_, ?_⟩, ?_⟩
    · change -r < z 0 + 1
      linarith
    · change z 0 + 1 < 1 + r
      linarith
    · change 0 ≤ z 0 + 1
      linarith
    · change z 0 + 1 ≤ 1
      linarith
    · rw [hX.apply_add, ← h0]
  rcases le_or_gt (z 0) 1 with h5 | h5
  · exact ⟨z, ⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, rfl⟩
  · refine ⟨!₂[z 0 - 1, z 1, z 2], ⟨⟨?_, ?_⟩, h3⟩, ⟨?_, ?_⟩, ?_⟩
    · change -r < z 0 - 1
      linarith
    · change z 0 - 1 < 1 + r
      linarith
    · change 0 ≤ z 0 - 1
      linarith
    · change z 0 - 1 ≤ 1
      linarith
    · rw [← hX.apply_add, sub_add_cancel, ← h0]

/-- The part of the tube in which the twisted form is new. -/
def core (κ κ' : ℝ) : Set Space3 :=
  {z | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc (-(κ / 2)) (κ / 2) ∧ z 2 ∈ Icc (-(κ' / 2)) (κ' / 2)}

/-- It is in the tube. -/
theorem IsTwistedTube.core_subset {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsTwistedTube a r ρ κ κ' H g f k σ J) : core κ κ' ⊆ region r κ κ' := by
  have hr := h.isLeafFamily.pos
  have hκ := h.pos
  have hκ' : 0 < κ' := by
    have h1 := h.mem 0 ⟨by linarith, by linarith⟩ 0 ⟨by linarith, hκ⟩ 0 ⟨by linarith, hκ⟩
    linarith [h1.1, h1.2]
  exact fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1.1],
      by linarith [hz.2.1.2]⟩, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

/-- Its image is closed. -/
theorem IsTube.isClosed_core [T2Space M] (hX : IsTube o Z α γ ε X) : IsClosed (X '' core κ κ') :=
  ((isCompact_box isCompact_Icc isCompact_Icc isCompact_Icc).image hX.contMDiff.continuous).isClosed

/-- The leaves in the tube that move. -/
def IsTwistedTube.moved {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsTwistedTube a r ρ κ κ' H g f k σ J) : Set Space3 :=
  {z ∈ region r κ κ' | h.isLeafFamily.isBilipschitzFamily.inverse (z 0, z 1) (z 2) ∈ J}

theorem IsTwistedTube.isOpen_moved {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsTwistedTube a r ρ κ κ' H g f k σ J) : IsOpen h.moved := by
  obtain ⟨C, hC⟩ := h.isLeafFamily.isBilipschitzFamily.exists_lipschitzWith_inverse
  exact isOpen_region.inter (h.isTwist.isOpen.preimage (hC.continuous.comp
    (by fun_prop : Continuous fun z : Space3 => ((z 0, z 1), z 2))))

namespace IsTwisting

variable {T : IsTwistedTube (pullbackForm X α) r ρ κ κ' H g f k σ J} (h : IsTwisting X T α₁)
  (hX : IsTube o Z α γ ε X) (hκ : κ ≤ ε) (hκ' : κ' ≤ ε)

include h

omit [IsManifold (𝓡 3) ∞ M] in
theorem eventually_apply_mfderiv {z : Space3} (hz : z ∈ region r κ κ') : ∀ᶠ z in 𝓝 z,
    ∀ v : Space3, α₁ (X z) (fun _ => mfderiv (𝓡 3) (𝓡 3) X z v) = T.form z fun _ => v :=
  mem_of_superset (isOpen_region.mem_nhds hz) h.apply_mfderiv

include hX hκ hκ'

/-- The form is the old one where the twisted form is so. -/
theorem eq_of_form_eq {z : Space3} (hz : z ∈ region r κ κ') (he : T.form z = pullbackForm X α z) :
    α₁ (X z) = α (X z) := by
  obtain ⟨A, hA, -⟩ := hX.preservesAt_of_mem_region hκ hκ' hz
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := A.surjective (v 0)
  have hv : v = fun _ => mfderiv (𝓡 3) (𝓡 3) X z w := funext fun i => by
    rw [Subsingleton.elim i 0, ← hw, hA]
  rw [hv]
  exact (h.apply_mfderiv z hz w).trans (DFunLike.congr_fun he fun _ => w)

/-- The form is the old one off a compact set. -/
theorem eq_of_notMem_core {x : M} (hx : x ∉ X '' core κ κ') : α₁ x = α x := by
  by_cases hxr : x ∈ X '' region r κ κ'
  · obtain ⟨z, hz, hz0, rfl⟩ := hX.exists_mem_region T.isLeafFamily.le hxr
    refine h.eq_of_form_eq hX hκ hκ' hz ?_
    by_cases hl : T.label z ∈ J
    · refine T.form_eq_of_lt (not_le.1 fun h1 => hx ⟨z, ⟨hz0, abs_le.1 h1, ?_⟩, rfl⟩)
      exact Ioo_subset_Icc_self (T.two_mem_of_label hz hl)
    · exact T.form_eq_of_label hl
  · exact h.eq_of_notMem x hxr

/-- Near each point the form is the old one or the twisted one. -/
theorem eventually_eq_or [T2Space M] (x : M) :
    (∀ᶠ y in 𝓝 x, α₁ y = α y) ∨ ∃ z ∈ region r κ κ', X z = x := by
  by_cases hx : x ∈ X '' core κ κ'
  · obtain ⟨z, hz, rfl⟩ := hx
    exact .inr ⟨z, T.core_subset hz, rfl⟩
  · exact .inl (mem_of_superset (hX.isClosed_core.isOpen_compl.mem_nhds hx) fun y hy =>
      h.eq_of_notMem_core hX hκ hκ' hy)

/-- The new form is Lipschitz. -/
theorem isLipschitzAt [T2Space M] (hα : ∀ x, IsLipschitzAt α x) (x : M) : IsLipschitzAt α₁ x := by
  obtain he | ⟨z, hz, rfl⟩ := h.eventually_eq_or hX hκ hκ' x
  · exact (hα x).congr he
  · exact isLipschitzAt_of_preservesAt hX.contMDiff (hX.preservesAt_of_mem_region hκ hκ' hz)
      (T.exists_lipschitzOnWith_form z) (h.eventually_apply_mfderiv hz)

/-- The new form has a non-negative contact volume. -/
theorem hasNonnegVolumeAt [T2Space M] (hα : ∀ x, HasNonnegVolumeAt o α x) (x : M) :
    HasNonnegVolumeAt o α₁ x := by
  obtain he | ⟨z, hz, rfl⟩ := h.eventually_eq_or hX hκ hκ' x
  · exact (hα x).congr he
  · exact hasNonnegVolumeAt_of_preservesAt hX.contMDiff (hX.preservesAt_of_mem_region hκ hκ' hz)
      (T.exists_lipschitzOnWith_form z) (h.eventually_apply_mfderiv hz)
      (T.hasNonnegVolumeAt hz)

/-- The product of the new form with a two-form is positive. -/
theorem isPositiveAt [T2Space M] {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x)
    (hT : ∀ z ∈ region r κ κ', 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (T.form z)
      (Manifold.pullback (𝓡 3) (𝓡 3) (M := Space3) X η z) fun i => EuclideanSpace.single i 1)
    (x : M) : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α₁ η) x := by
  obtain he | ⟨z, hz, rfl⟩ := h.eventually_eq_or hX hκ hκ' x
  · intro b hb
    rw [Manifold.wedgeOne_congr _ he.self_of_nhds rfl]
    exact hη x b hb
  · refine isPositiveAt_of_preservesAt (hX.preservesAt_of_mem_region hκ hκ' hz)
      ((hT z hz).trans_eq ?_)
    have h1 : pullbackForm X α₁ z = T.form z := by
      ext v
      rw [show v = fun _ => v 0 from funext fun i => by rw [Subsingleton.elim i 0]]
      exact h.apply_mfderiv z hz (v 0)
    rw [← h1]
    exact wedgeOneAt_pullbackForm X α₁ η z

/-- Off the leaves that move the leaves of the foliation stay in the kernel of the new form. -/
theorem eventually_eq [T2Space M] (hα : IsLipschitzFoliation S Z α) {ρ₀ : ℝ} {L : ℝ≥0}
    {w : ℝ → ℝ → ℝ → ℝ} (hw : IsLeafHeight α ε X ρ₀ L w) (hρ₀ : ρ₀ ≤ ε) (hr : r ≤ ρ₀) (hρ : ρ ≤ ρ₀)
    (hH : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-ρ) ρ, ∀ l ∈ Ioo (-ρ) ρ, H (t, y) l = w t y l) {x : M}
    (hx : x ∉ X '' T.moved) {φ : OpenPartialHomeomorph M (Plane × Line)} (hφ : φ ∈ S)
    (hxφ : x ∈ φ.source) : ∀ᶠ y in 𝓝 x, (φ y).2 = (φ x).2 → α₁ y = α y := by
  obtain he | ⟨z, hz, rfl⟩ := h.eventually_eq_or hX hκ hκ' x
  · exact he.mono fun y hy _ => hy
  set l := T.isLeafFamily.isBilipschitzFamily.inverse (z 0, z 1) (z 2)
  have hlJ : l ∉ J := fun hl => hx ⟨z, ⟨hz, hl⟩, rfl⟩
  have hl : H (z 0, z 1) l = z 2 := T.isLeafFamily.isBilipschitzFamily.apply_inverse _ _
  have hlρ : l ∈ Ioo (-ρ) ρ := T.mem_of_mem _ hz.1 _ hz.2.1 _ (hl ▸ hz.2.2)
  have hκρ : Ioo (-κ) κ ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg T.le) T.le
  have hρρ : Ioo (-ρ) ρ ⊆ Ioo (-ρ₀) ρ₀ := Ioo_subset_Ioo (neg_le_neg hρ) hρ
  have hz0 : z = !₂[z 0, z 1, w (z 0) (z 1) l] := by
    rw [← hH _ hz.1 _ (hκρ hz.2.1) _ hlρ, hl]
    exact (atHeight_self z).symm.trans (atHeight_eq z (z 2))
  have h1 := hw.eventually_eq hα hX hρ₀ (t := z 0) (y := z 1) (l := l)
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ (hρρ (hκρ hz.2.1)) (hρρ hlρ) hφ (hz0 ▸ hxφ)
  rw [← hz0] at h1
  have h2 : ∀ᶠ z' in 𝓝 z, (φ (X z')).2 = (φ (X z)).2 → α₁ (X z') = α (X z') := by
    filter_upwards [h1, isOpen_region.mem_nhds hz] with z' h2 hz' h3
    refine h.eq_of_form_eq hX hκ hκ' hz' (T.form_eq_of_label ?_)
    have h4 : twistedHeight H f k σ κ r (z' 0, z' 1) l = z' 2 := by
      rw [twistedHeight, T.isTwist.turning_eq_self hlJ, h2 h3,
        hH _ hz'.1 _ (hκρ hz'.2.1) _ hlρ]
      ring
    have h5 := T.label_apply (z' 0) (z' 1) l
    rw [h4, ← atHeight_eq, atHeight_self] at h5
    rwa [h5]
  obtain ⟨f, hf, hfz, hXf, -⟩ :=
    exists_localInverse hX.contMDiff (hX.preservesAt_of_mem_region hκ hκ' hz)
  have h3 : Tendsto f (𝓝 (X z)) (𝓝 z) := hf.continuousAt.mono_right (congrArg 𝓝 hfz).le
  filter_upwards [h3.eventually h2, hXf] with y h3 h4 h5
  rw [h4] at h3
  exact h3 h5

/-- A set that is left by no curve in the kernel of the new form and contains the points with a
positive contact volume contains the leaves that move. -/
theorem image_moved_subset {U R : Set M} (hU : ∀ z ∈ region r κ κ', X z ∈ U)
    (hR : ∀ x ∈ U, HasPositiveVolumeAt o α₁ x → x ∈ R)
    (hc : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c → (∀ t, c t ∈ U) →
      (∀ t, α₁ (c t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = 0) → c 1 ∈ R → c 0 ∈ R) :
    X '' T.moved ⊆ R := by
  rintro _ ⟨z, ⟨hz, hl⟩, rfl⟩
  have h1 := T.mem_of_curves (R := X ⁻¹' R) (fun z hz hv => hR _ (hU z hz)
    (hasPositiveVolumeAt_of_preservesAt hX.contMDiff (hX.preservesAt_of_mem_region hκ hκ' hz)
      (T.exists_lipschitzOnWith_form z) (h.eventually_apply_mfderiv hz)
      hv))
    (fun c hcs hcr hc0 => hc (X ∘ c) ((hX.contMDiff.of_le (by simp)).comp hcs.contMDiff)
      (fun t => hU _ (hcr t)) fun t => ?_)
    (fun y _ s => by simpa using congrArg (· ∈ R) (hX.apply_add 0 y s)) hz.1 hz.2.1 hl
  · rw [T.isLeafFamily.isBilipschitzFamily.apply_inverse, ← atHeight_eq, atHeight_self] at h1
    exact h1
  · have h2 := mfderiv_comp t ((hX.contMDiff (c t)).mdifferentiableAt (by simp))
      (hcs.differentiable one_ne_zero t).mdifferentiableAt
    refine (congrArg (α₁ (X (c t))) (funext fun _ => ?_)).trans
      ((h.apply_mfderiv _ (hcr t) (deriv c t)).trans (hc0 t))
    refine (DFunLike.congr_fun h2 (1 : ℝ)).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) X (c t)) ?_)
    exact (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1) mfderiv_eq_fderiv).trans
      fderiv_apply_one_eq_deriv

end IsTwisting

end FurtherProofs.TautFoliation
