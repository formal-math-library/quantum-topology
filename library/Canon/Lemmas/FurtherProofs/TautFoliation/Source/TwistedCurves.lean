/-
Curves in the kernel of the twisted form in a tube.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistedVolume

/-!
# Curves in the kernel of the twisted form

Each point on a leaf that moves in the twist is joined, by curves in the kernel of the twisted form,
to a point where the contact volume is positive.  The curves run across the loop at a fixed place,
and along the loop beside the twist.

## Main results

* `FurtherProofs.TautFoliation.IsTwistedTube.mem_of_curves`: the points are joined.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A set that is left by no curve in the kernel of a form, in an open set, contains both or none of
two points that are joined by a curve in a graph. -/
theorem mem_of_graph {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {D R : Set Space3}
    (hR : ∀ c : ℝ → Space3, ContDiff ℝ 1 c → (∀ t, c t ∈ D) →
      (∀ t, a (c t) (fun _ => deriv c t) = 0) → c 1 ∈ R → c 0 ∈ R) {s : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    (h : ∀ x ∈ segment ℝ p q, graph s x ∈ D ∧ ContDiffAt ℝ ∞ s x ∧
      a (graph s x) (fun _ => fderiv ℝ (graph s) x (q - p)) = 0) (hq : graph s q ∈ R) :
    graph s p ∈ R := by
  let w : ℝ → ℝ × ℝ := fun t => p + Real.smoothTransition t • (q - p)
  have hw : ∀ t, w t ∈ segment ℝ p q := fun t => by
    rw [segment_eq_image']
    exact ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩
  have hws : ContDiff ℝ 1 w :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hd : ∀ t, HasDerivAt w (deriv Real.smoothTransition t • (q - p)) t := fun t =>
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt.smul_const
      (q - p)).const_add p
  have h1 := hR (graph s ∘ w) (contDiff_iff_contDiffAt.2 fun t =>
    ((contDiffAt_graph (h _ (hw t)).2.1).of_le (by simp)).comp t hws.contDiffAt)
    (fun t => (h _ (hw t)).1) (fun t => ?_) (by simpa [w] using hq)
  · simpa [w] using h1
  · have h2 := ((contDiffAt_graph (h _ (hw t)).2.1).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t (hd t)
    rw [h2.deriv, map_smul, apply_smul]
    exact mul_eq_zero_of_right _ (h _ (hw t)).2.2

namespace IsTwistedTube

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ}
  {g f k : ℝ ≃o ℝ} {σ : ℝ} {J : Set ℝ} (h : IsTwistedTube a r ρ κ κ' H g f k σ J)

include h

/-- The graphs between the leaves that move are in the tube. -/
theorem graph_between_mem {p : ℝ × ℝ} (ht : p.1 ∈ Ioo (-r) (1 + r)) (hy : p.2 ∈ Ioo (-κ) κ)
    {l m : ℝ} (hl : l ∈ Ioo (-κ) κ) (hm : m ∈ Ioo (-κ) κ) :
    graph (between H σ κ l m) p ∈ region r κ κ' := by
  have h1 := h.mem _ ht _ hy l hl
  have h2 := h.mem _ ht _ hy m hm
  have h3 := step_mem_Icc (σ := σ) (κ := κ) (y := p.2)
  have h4 : between H σ κ l m p ∈ Ioo (-(κ' / 2)) (κ' / 2) :=
    convex_Ioo _ _ h1 h2 (sub_nonneg.2 h3.2) h3.1 (by ring)
  exact ⟨ht, hy, by change _ < between H σ κ l m p; linarith [h4.1, h4.2],
    by change between H σ κ l m p < _; linarith [h4.1, h4.2]⟩

/-- A set that is left by no curve in the kernel of the twisted form, that contains the points with
a positive contact volume and has period one, contains the leaves that move in the twist. -/
theorem mem_of_curves {R : Set Space3}
    (hR : ∀ z ∈ region r κ κ', HasPositiveVolumeAt (M := Space3)
      (Manifold.Orientation.euclidean 3) h.form z → z ∈ R)
    (hc : ∀ c : ℝ → Space3, ContDiff ℝ 1 c → (∀ t, c t ∈ region r κ κ') →
      (∀ t, h.form (c t) (fun _ => deriv c t) = 0) → c 1 ∈ R → c 0 ∈ R)
    (hp : ∀ y ∈ Ioo (-κ) κ, ∀ s, !₂[1, y, s] ∈ R ↔ !₂[0, y, s] ∈ R)
    {t y l : ℝ} (ht : t ∈ Ioo (-r) (1 + r)) (hy : y ∈ Ioo (-κ) κ) (hl : l ∈ J) :
    !₂[t, y, H (t, y) l] ∈ R := by
  have hκ := h.pos
  have hr := h.isLeafFamily.pos
  have hr1 := h.isLeafFamily.le
  have hκρ : Ioo (-κ) κ ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le
  have hσ2 : σ * σ = 1 := by rcases h.isTwist.sign with rfl | rfl <;> norm_num
  -- the side of the loop at which nothing moves
  set b := -(3 / 4 * κ) * σ with hb
  have hσb : σ * b = -(3 / 4 * κ) := by linear_combination -(3 / 4 * κ) * hσ2
  have hbκ : b ∈ Ioo (-κ) κ := by
    rcases h.isTwist.sign with h1 | h1 <;> rw [hb, h1] <;> constructor <;> linarith
  have hb0 : step σ κ b = 0 := step_eq_zero hκ (by linarith)
  have hbl : κ / 2 < |b| := by
    rcases h.isTwist.sign with h1 | h1 <;> rw [hb, h1]
    · rw [mul_one, abs_neg, abs_of_pos] <;> linarith
    · rw [mul_neg, mul_one, neg_neg, abs_of_pos] <;> linarith
  have hbet : ∀ t l m, graph (between H σ κ l m) (t, b) = !₂[t, b, H (t, b) l] := fun t l m => by
    have : between H σ κ l m (t, b) = H (t, b) l := by
      simp only [between, hb0]
      ring
    rw [graph, this]
  -- across the loop
  have hacross : ∀ t ∈ Ioo (-r) (1 + r), ∀ l ∈ Ioo (-κ) κ, ∀ y ∈ Ioo (-κ) κ, ∀ y' ∈ Ioo (-κ) κ,
      graph (between H σ κ l (turning f k r t l)) (t, y) ∈ R →
        graph (between H σ κ l (turning f k r t l)) (t, y') ∈ R := by
    intro t ht l hl y hy y' hy' hR
    have hm := h.isTwist.turning_mem_Ioo (r := r) (t := t) hl
    refine mem_of_graph hc (fun x hx => ?_) hR
    obtain ⟨hx1, hx2⟩ := ((convex_singleton t).prod (convex_Ioo (-κ) κ)).segment_subset
      (x := (t, y')) (y := (t, y)) ⟨rfl, hy'⟩ ⟨rfl, hy⟩ hx
    have hx1 : x.1 = t := hx1
    have hxt : x.1 ∈ Ioo (-r) (1 + r) := hx1 ▸ ht
    exact ⟨h.graph_between_mem hxt hx2 hl hm, h.contDiffAt_between hxt hx2 (hκρ hl) (hκρ hm),
      h.form_apply_fderiv_graph hxt hx2 (hκρ hl) (hκρ hm) (by rw [hx1]) _⟩
  -- along the loop
  have halong : ∀ l ∈ Ioo (-κ) κ, ∀ t ∈ Ioo (-r) (1 + r), ∀ t' ∈ Ioo (-r) (1 + r),
      !₂[t, b, H (t, b) l] ∈ R → !₂[t', b, H (t', b) l] ∈ R := by
    intro l hl t ht t' ht' hR
    refine mem_of_graph (s := fun p => H p l) (p := (t', b)) (q := (t, b)) hc (fun x hx => ?_) hR
    obtain ⟨hxt, hx2⟩ := ((convex_Ioo (-r) (1 + r)).prod (convex_singleton b)).segment_subset
      (x := (t', b)) (y := (t, b)) ⟨ht', rfl⟩ ⟨ht, rfl⟩ hx
    have hx2 : x.2 = b := hx2
    have hxκ : x.2 ∈ Ioo (-κ) κ := hx2 ▸ hbκ
    have hxb : κ / 2 < |x.2| := hx2 ▸ hbl
    have h1 := h.mem _ hxt _ hxκ l hl
    have h2 := h.isLeafFamily.contDiffAt _ hxt _ (hκρ hxκ) l (hκρ hl)
    refine ⟨⟨hxt, hxκ, ?_, ?_⟩, h2, ?_⟩
    · change _ < H x l
      linarith [h1.1, h1.2]
    · change H x l < _
      linarith [h1.1, h1.2]
    · rw [h.form_eq_of_lt (z := graph (fun p => H p l) x) hxb,
        (hasFDerivAt_graph (h2.differentiableAt (by simp))).2]
      exact h.isLeafFamily.apply_eq_zero _ hxt _ (hκρ hxκ) l (hκρ hl) _
  have h0 : (0 : ℝ) ∈ Ioo (-r) (1 + r) := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ Ioo (-r) (1 + r) := ⟨by linarith, by linarith⟩
  have hA : J ⊆ {x | !₂[0, b, H (0, b) x] ∈ R} := by
    refine h.isTwist.subset_of _ (fun x hx => ?_) fun x hx hgx => ?_
    · have hxJ : x ∈ J := by
        by_contra hxJ
        obtain ⟨h2, h3⟩ := h.isTwist.apply_eq x hxJ
        rw [h2, h3, sub_self, mul_zero] at hx
        exact hx.false
      have hxκ := h.isTwist.subset hxJ
      obtain ⟨y₁, hy₁, hpos⟩ := exists_mul_deriv_step_pos hκ h.isTwist.sign
      have ht : 5 / 2 * r ∈ Ioo (-r) (1 + r) := ⟨by linarith, by linarith⟩
      have hm := h.isTwist.turning_mem_Ioo (r := r) (t := 5 / 2 * r) hxκ
      have hlab : h.label (graph (between H σ κ x (turning f k r (5 / 2 * r) x)) (5 / 2 * r, y₁)) =
        x := h.label_apply _ _ _
      have h2 := hR _ (h.graph_between_mem (p := (5 / 2 * r, y₁)) ht hy₁ hxκ hm)
        (h.hasPositiveVolumeAt (h.graph_between_mem (p := (5 / 2 * r, y₁)) ht hy₁ hxκ hm)
          ⟨by change 2 * r < 5 / 2 * r; linarith, by change 5 / 2 * r < 3 * r; linarith⟩ hpos
          (by rwa [hlab]))
      have h3 := hacross _ ht x hxκ y₁ hy₁ b hbκ h2
      rw [hbet] at h3
      exact halong x hxκ _ ht 0 h0 h3
    · have hb' := hκρ hbκ
      have h2 : H (0, b) (g x) = g x := h.isLeafFamily.eq_self 0 ⟨by linarith, by linarith⟩ b hb' _
      have h3 : H (1, b) x = g x := by
        simpa using h.isLeafFamily.eq_holonomy 0 ⟨by linarith, hr⟩ b hb' x
      have h4 := hp b hbκ (g x)
      change !₂[0, b, H (0, b) (g x)] ∈ R ↔ _
      rw [h2, ← h4, ← h3]
      exact ⟨halong x (h.isTwist.subset hx) 1 h1 0 h0, halong x (h.isTwist.subset hx) 0 h0 1 h1⟩
  -- the new leaf through the point
  set z : Space3 := !₂[t, y, H (t, y) l]
  have hz : twistedHeight H f k σ κ r (t, y) (h.label z) = H (t, y) l := h.twistedHeight_label z
  have hmJ : h.label z ∈ J := by
    by_contra hm
    rw [twistedHeight, h.isTwist.turning_eq_self hm] at hz
    have h2 : h.label z = l := (h.isLeafFamily.isBilipschitzFamily.strictMono (t, y)).injective
      (by rw [← hz]; ring)
    exact hm (h2 ▸ hl)
  have hmκ := h.isTwist.subset hmJ
  have h2 := halong _ hmκ 0 h0 t ht (hA hmJ)
  rw [← hbet t _ (turning f k r t (h.label z))] at h2
  have h3 := hacross t ht _ hmκ b hbκ y hy h2
  have h4 : graph (between H σ κ (h.label z) (turning f k r t (h.label z))) (t, y) = z :=
    congrArg (fun s => (!₂[t, y, s] : Space3)) hz
  rwa [h4] at h3

end IsTwistedTube

end FurtherProofs.TautFoliation
