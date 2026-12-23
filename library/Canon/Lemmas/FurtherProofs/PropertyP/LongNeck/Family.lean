/-
Families of framed manifolds with a common long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Exchange

/-!
# Families of manifolds with a common neck

Let the manifolds `X a b` be made up of a left half, a part of `L a`, and a right half, a part of
`R b`, which overlap in a neck that does not depend on `a` and `b`.  Then the halves can be
exchanged: the manifolds `X a b` and `X a b'` agree on their left halves, and `X a b` and `X a' b`
on their right halves.

## Main definitions

* `FurtherProofs.PropertyP.IsNeckEnd s Φ`: the end of a half as a half cylinder.
* `FurtherProofs.PropertyP.IsNeckFamily`: the families.

## Main results

* `FurtherProofs.PropertyP.IsTwistedCutoff.trans`: identifications with shared cut-offs compose.
* `FurtherProofs.PropertyP.IsNeckFamily.isExchange`: the exchange of halves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] {ι : Type*}

section Trans

variable {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [MulAction G M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [MulAction G M₂] [TopologicalSpace M₃]
  [ChartedSpace H M₃] [MulAction G M₃]
  {e₁ : ι → (x : M₁) → TangentSpace I x} {e₂ : ι → (x : M₂) → TangentSpace I x}
  {e₃ : ι → (x : M₃) → TangentSpace I x} {j : OpenPartialHomeomorph M₁ M₂}
  {k : OpenPartialHomeomorph M₂ M₃} {δ : ℝ} {χ₁ : M₁ → ℝ} {χ₂ : M₂ → ℝ} {χ₃ : M₃ → ℝ}

/-- The support of a shared cut-off on the image of a point of its support. -/
private theorem mem_tsupport_of_mem_tsupport {N N' : Type*} [TopologicalSpace N]
    [TopologicalSpace N'] (j : OpenPartialHomeomorph N N') {χ : N → ℝ} {χ' : N' → ℝ}
    (h : ∀ x ∈ j.source, χ' (j x) = χ x) {x : N} (hx : x ∈ j.source) (hx' : x ∈ tsupport χ) :
    j x ∈ tsupport χ' := by
  rw [tsupport, mem_closure_iff_frequently] at hx' ⊢
  exact (j.continuousAt hx).frequently ((hx'.and_eventually (j.open_source.mem_nhds hx)).mono
    fun y hy => by
      rw [Function.mem_support, h y hy.2]
      exact hy.1)

/-- **Identifications with shared cut-offs compose.** -/
theorem IsTwistedCutoff.trans (h : IsTwistedCutoff G e₁ e₂ j δ χ₁ χ₂)
    (h' : IsTwistedCutoff G e₂ e₃ k δ χ₂ χ₃) : IsTwistedCutoff G e₁ e₃ (j.trans k) δ χ₁ χ₃ where
  identification := h.identification.trans h'.identification
  cutoff :=
    { contMDiff := h.cutoff.contMDiff
      contMDiff' := h'.cutoff.contMDiff'
      tsupport_subset := fun x hx => ⟨h.cutoff.tsupport_subset hx, h'.cutoff.tsupport_subset
        (mem_tsupport_of_mem_tsupport j h.cutoff.apply_eq (h.cutoff.tsupport_subset hx) hx)⟩
      tsupport_subset' := fun x hx => by
        rw [OpenPartialHomeomorph.trans_target]
        refine ⟨h'.cutoff.tsupport_subset' hx, h.cutoff.tsupport_subset'
          (mem_tsupport_of_mem_tsupport k.symm (fun y hy => ?_) (h'.cutoff.tsupport_subset' hx) hx)⟩
        rw [← h'.cutoff.apply_eq _ (k.map_target hy), k.right_inv hy]
      apply_eq := fun x hx => (h'.cutoff.apply_eq _ hx.2).trans (h.cutoff.apply_eq x hx.1)
      abs_le := h'.cutoff.abs_le
      nonneg := h.cutoff.nonneg
      abs_frameDeriv_le := h'.cutoff.abs_frameDeriv_le }
  smul_mem g x hx := ⟨h.smul_mem g x hx.1, by
    show j (g • x) ∈ k.source
    rw [h.map_smul g x hx.1]
    exact h'.smul_mem g _ hx.2⟩
  map_smul g x hx := by
    show k (j (g • x)) = g • k (j x)
    rw [h.map_smul g x hx.1]
    exact h'.map_smul g _ hx.2
  apply_smul := h'.apply_smul

end Trans

/-- The map `Φ` identifies a half cylinder with the end of `L`, on which `s` is the time. -/
structure IsNeckEnd {L N : Type*} (s : L → ℝ) (Φ : ℝ × N → L) : Prop where
  time_eq (t : ℝ) (y : N) : 0 < t → s (Φ (t, y)) = t
  exists_eq (x : L) : 0 < s x → ∃ y, Φ (s x, y) = x

variable {κ κ' : Type*} {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)]
  [∀ a b, ChartedSpace H (X a b)] [∀ a b, MulAction G (X a b)]
  {L : κ → Type*} [∀ a, TopologicalSpace (L a)] [∀ a, ChartedSpace H (L a)]
  [∀ a, MulAction G (L a)]
  {R : κ' → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace H (R b)]
  [∀ b, MulAction G (R b)] {N : Type*}

variable (G) in
/-- The manifolds `X a b` are the unions of a part of `L a` and a part of `R b`, which overlap in a
neck of length `2 T`. -/
structure IsNeckFamily (e' : ∀ a, ι → (x : L a) → TangentSpace I x)
    (e'' : ∀ b, ι → (x : R b) → TangentSpace I x) (e : ∀ a b, ι → (x : X a b) → TangentSpace I x)
    (i : ∀ a b, OpenPartialHomeomorph (L a) (X a b))
    (k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)) (s : ∀ a, L a → ℝ) (s' : ∀ b, R b → ℝ)
    (σ : ∀ a b, X a b → ℝ) (Φ : ∀ a, ℝ × N → L a) (Ψ : ∀ b, ℝ × N → R b) (T : ℝ) : Prop where
  isLongNeck (a : κ) (b : κ') :
    IsLongNeck G (e' a) (e'' b) (e a b) (i a b) (k a b) (s a) (s' b) (σ a b) T
  isNeckEnd_left (a : κ) : IsNeckEnd (s a) (Φ a)
  isNeckEnd_right (b : κ') : IsNeckEnd (s' b) (Ψ b)
  apply_eq (a : κ) (b : κ') (t : ℝ) (y : N) : 0 < t → t < 2 * T →
    i a b (Φ a (t, y)) = k a b (Ψ b (2 * T - t, y))

variable {e : ∀ a b, ι → (x : X a b) → TangentSpace I x}
  {e' : ∀ a, ι → (x : L a) → TangentSpace I x} {e'' : ∀ b, ι → (x : R b) → TangentSpace I x}
  {i : ∀ a b, OpenPartialHomeomorph (L a) (X a b)} {k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)}
  {s : ∀ a, L a → ℝ} {s' : ∀ b, R b → ℝ} {σ : ∀ a b, X a b → ℝ} {Φ : ∀ a, ℝ × N → L a}
  {Ψ : ∀ b, ℝ × N → R b} {T : ℝ}

/-- **Manifolds with a common neck exchange their halves.** -/
theorem IsNeckFamily.isExchange (h : IsNeckFamily G e' e'' e i k s s' σ Φ Ψ T) (hT : 0 < T) {D : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D) :
    IsExchange G e (fun a b b' => (i a b).symm.trans (i a b'))
      (fun a a' b => (k a b).symm.trans (k a' b)) (D / T) (fun a b x => neckLeft (σ a b x / T))
      fun a b x => neckRight (σ a b x / T) := by
  have hL := fun a b => (h.isLongNeck a b).isTwistedCutoff_left hT hD
  have hR := fun a b => (h.isLongNeck a b).isTwistedCutoff_right hT hD
  have hl : ∀ a b x, neckLeft (σ a b x / T) ≠ 0 → x ∈ (i a b).target := fun a b x hx =>
    by_contra fun h' => hx ((hL a b).cutoff.eq_zero' h')
  have hr : ∀ a b x, neckRight (σ a b x / T) ≠ 0 → x ∈ (k a b).target := fun a b x hx =>
    by_contra fun h' => hx ((hR a b).cutoff.eq_zero' h')
  have hs : ∀ a b b', (i a b).source = (i a b').source := fun a b b' => by
    rw [(h.isLongNeck a b).left.source_eq, (h.isLongNeck a b').left.source_eq]
  have hs' : ∀ a a' b, (k a b).source = (k a' b).source := fun a a' b => by
    rw [(h.isLongNeck a b).right.source_eq, (h.isLongNeck a' b).right.source_eq]
  have hσ : ∀ a b x, x ∈ (i a b).target →
      s a ((i a b).symm x) < 2 * T ∧ σ a b x = s a ((i a b).symm x) - T := fun a b x hx => by
    have h1 : s a ((i a b).symm x) < 2 * T := by
      simpa [(h.isLongNeck a b).left.source_eq] using (i a b).map_target hx
    rw [← (h.isLongNeck a b).left.apply_eq _ h1, (i a b).right_inv hx]
    exact ⟨h1, rfl⟩
  have hσ' : ∀ a b x, x ∈ (k a b).target →
      s' b ((k a b).symm x) < 2 * T ∧ -σ a b x = s' b ((k a b).symm x) - T := fun a b x hx => by
    have h1 : s' b ((k a b).symm x) < 2 * T := by
      simpa [(h.isLongNeck a b).right.source_eq] using (k a b).map_target hx
    rw [← (h.isLongNeck a b).right.apply_eq _ h1, (k a b).right_inv hx]
    exact ⟨h1, rfl⟩
  refine ⟨fun a b b' => (hL a b).symm.trans (hL a b'), fun a a' b => (hR a b).symm.trans (hR a' b),
    fun a b b' x hx => ?_, fun a a' b x hx => ?_, fun a b x => neckLeft_mul_self_add _,
    fun a b b' x hx => ?_, fun a a' b x hx => ?_, fun a a' b b' x hx hx' => ?_⟩
  · have h1 := hl a b x hx
    have h2 : (i a b).symm x ∈ (i a b').source := hs a b b' ▸ (i a b).map_target h1
    show i a b ((i a b').symm (i a b' ((i a b).symm x))) = x
    rw [(i a b').left_inv h2, (i a b).right_inv h1]
  · have h1 := hr a b x hx
    have h2 : (k a b).symm x ∈ (k a' b).source := hs' a a' b ▸ (k a b).map_target h1
    show k a b ((k a' b).symm (k a' b ((k a b).symm x))) = x
    rw [(k a' b).left_inv h2, (k a b).right_inv h1]
  · obtain ⟨h1, h2⟩ := hσ a b x (hl a b x hx)
    show neckRight (σ a b' (i a b' ((i a b).symm x)) / T) = _
    rw [(h.isLongNeck a b').left.apply_eq _ h1, h2]
  · obtain ⟨h1, h2⟩ := hσ' a b x (hr a b x hx)
    have h3 := (h.isLongNeck a' b).right.apply_eq _ h1
    rw [← h2, neg_inj] at h3
    show neckLeft (σ a' b (k a' b ((k a b).symm x)) / T) = _
    rw [h3]
  · have h1 := hl a b x hx
    have h2 := hr a b x hx'
    obtain ⟨h3, h5⟩ := hσ a b x h1
    have h4 : 0 < s a ((i a b).symm x) := by
      rw [(h.isLongNeck a b).right.target_eq] at h2
      have h6 : -σ a b x < T := h2
      linarith
    obtain ⟨y, hy⟩ := (h.isNeckEnd_left a).exists_eq _ h4
    set t := s a ((i a b).symm x)
    show k a' b' ((k a b').symm (i a b' ((i a b).symm x))) =
      i a' b' ((i a' b).symm (k a' b ((k a b).symm x)))
    have h6 : ∀ a b, Ψ b (2 * T - t, y) ∈ (k a b).source := fun a b => by
      rw [(h.isLongNeck a b).right.source_eq]
      show s' b _ < 2 * T
      rw [(h.isNeckEnd_right b).time_eq _ _ (by linarith)]
      linarith
    have h7 : ∀ a, Φ a (t, y) ∈ (i a b).source := fun a => by
      rw [(h.isLongNeck a b).left.source_eq]
      show s a _ < 2 * T
      rwa [(h.isNeckEnd_left a).time_eq _ _ h4]
    have h8 : (k a b).symm x = Ψ b (2 * T - t, y) := by
      rw [← (i a b).right_inv h1, ← hy, h.apply_eq a b t y h4 h3, (k a b).left_inv (h6 a b)]
    rw [h8, ← hy, h.apply_eq a b' t y h4 h3, ← h.apply_eq a' b t y h4 h3,
      (k a b').left_inv (h6 a b'), (i a' b).left_inv (h7 a'), h.apply_eq a' b' t y h4 h3]

end FurtherProofs.PropertyP
