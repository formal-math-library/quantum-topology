/-
The twisted one-form in a tube about a leaf loop.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.LeafFamily
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Step

/-!
# The twisted form in a tube

The leaves in a tube about a leaf loop are cut along the loop and glued again after a twist, which
changes along the loop.  The result is no foliation: where the twist changes the new form has a
positive contact volume.

## Main definitions

* `FurtherProofs.TautFoliation.IsTwistedTube a r ρ κ κ' H g f k σ J`: a family of leaves and a
  twist.
* `FurtherProofs.TautFoliation.IsTwistedTube.form`: the new form.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A family of leaves of a Lipschitz form, and a twist with labels so small that it only moves
leaves in the tube of height `κ'`. -/
structure IsTwistedTube (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (r ρ κ κ' : ℝ) (H : ℝ × ℝ → ℝ → ℝ)
    (g f k : ℝ ≃o ℝ) (σ : ℝ) (J : Set ℝ) : Prop where
  /-- The family of leaves. -/
  isLeafFamily : IsLeafFamily a r ρ H g
  /-- The form is Lipschitz. -/
  exists_lipschitzOnWith : ∀ z, ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U
  /-- The twist. -/
  isTwist : IsTwist g κ f k σ J
  /-- The twist has a positive size. -/
  pos : 0 < κ
  /-- The size of the twist is small. -/
  le : κ ≤ ρ
  /-- The leaves that move are near the axis. -/
  mem : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-κ) κ, ∀ l ∈ Ioo (-κ) κ,
    H (t, y) l ∈ Ioo (-(κ' / 2)) (κ' / 2)
  /-- The leaves through the tube have small labels. -/
  mem_of_mem : ∀ t ∈ Ioo (-r) (1 + r), ∀ y ∈ Ioo (-κ) κ, ∀ l, H (t, y) l ∈ Ioo (-κ') κ' →
    l ∈ Ioo (-ρ) ρ

/-- The heights after the twist. -/
def twistedHeight (H : ℝ × ℝ → ℝ → ℝ) (f k : ℝ ≃o ℝ) (σ κ r : ℝ) (p : ℝ × ℝ) (l : ℝ) : ℝ :=
  (1 - step σ κ p.2) * H p l + step σ κ p.2 * H p (turning f k r p.1 l)

/-- The tube, cut open. -/
def region (r κ κ' : ℝ) : Set Space3 :=
  {z | z 0 ∈ Ioo (-r) (1 + r) ∧ z 1 ∈ Ioo (-κ) κ ∧ z 2 ∈ Ioo (-κ') κ'}

theorem isOpen_region {r κ κ' : ℝ} : IsOpen (region r κ κ') := by
  have h : ∀ i : Fin 3, Continuous fun z : Space3 => z i := fun i => by fun_prop
  exact (isOpen_Ioo.preimage (h 0)).inter
    ((isOpen_Ioo.preimage (h 1)).inter (isOpen_Ioo.preimage (h 2)))

namespace IsTwistedTube

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ}
  {g f k : ℝ ≃o ℝ} {σ : ℝ} {J : Set ℝ} (h : IsTwistedTube a r ρ κ κ' H g f k σ J)

include h

/-- The new heights are a bilipschitz family. -/
theorem isBilipschitzFamily : IsBilipschitzFamily (twistedHeight H f k σ κ r) := by
  have hH := h.isLeafFamily.isBilipschitzFamily
  have hK := (h.isTwist.isBilipschitzFamily_turning (r := r) h.pos).comp_left
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  obtain ⟨D, hD⟩ := exists_lipschitzWith_step (σ := σ) (κ := κ)
  obtain ⟨C, hC, -⟩ := id hH
  refine hH.interpolate (hH.comp hK) (hD.comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)))
    (fun _ => step_mem_Icc) (B := C * (2 * κ).toNNReal) fun p l => ?_
  have h1 := hC.dist_le_mul (p, turning f k r p.1 l) (p, l)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [h.pos])]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  by_cases hl : l ∈ J
  · have h2 := h.isTwist.subset hl
    have h3 := h.isTwist.turning_mem_Ioo (r := r) (t := p.1) h2
    exact abs_le.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
  · rw [h.isTwist.turning_eq_self hl, sub_self, abs_zero]
    linarith [h.pos]

/-- The label of the new leaf through a point. -/
def label (z : Space3) : ℝ := h.isBilipschitzFamily.inverse (z 0, z 1) (z 2)

theorem twistedHeight_label (z : Space3) :
    twistedHeight H f k σ κ r (z 0, z 1) (h.label z) = z 2 :=
  h.isBilipschitzFamily.apply_inverse _ _

theorem label_apply (t y l : ℝ) : h.label !₂[t, y, twistedHeight H f k σ κ r (t, y) l] = l :=
  h.isBilipschitzFamily.inverse_apply _ _

/-- The height of the lower or first leaf. -/
def first (z : Space3) : ℝ := H (z 0, z 1) (h.label z)

/-- The height of the second leaf. -/
def second (z : Space3) : ℝ := H (z 0, z 1) (turning f k r (z 0) (h.label z))

/-- The twisted form. -/
def form : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := blend a (step σ κ) h.first h.second

theorem exists_lipschitzWith_label : ∃ C, LipschitzWith C h.label := by
  obtain ⟨C, hC⟩ := h.isBilipschitzFamily.exists_lipschitzWith_inverse
  have hp : ∀ i : Fin 3, LipschitzWith ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖₊
    fun z : Space3 => z i := fun i => (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).lipschitz
  exact ⟨_, hC.comp (((hp 0).prodMk (hp 1)).prodMk (hp 2))⟩

theorem exists_lipschitzWith : ∃ C, LipschitzWith C h.first ∧ LipschitzWith C h.second := by
  obtain ⟨C, hC⟩ := h.exists_lipschitzWith_label
  obtain ⟨D, hD, -⟩ := h.isLeafFamily.isBilipschitzFamily
  obtain ⟨E, hE, -⟩ := h.isTwist.isBilipschitzFamily_turning (r := r) h.pos
  have hp : ∀ i : Fin 3, LipschitzWith ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖₊
    fun z : Space3 => z i := fun i => (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).lipschitz
  exact ⟨_, (hD.comp (((hp 0).prodMk (hp 1)).prodMk hC)).weaken (le_max_left _ _),
    (hD.comp (((hp 0).prodMk (hp 1)).prodMk (hE.comp ((hp 0).prodMk hC)))).weaken
      (le_max_right _ _)⟩

/-- The twisted form is Lipschitz. -/
theorem exists_lipschitzOnWith_form (z : Space3) : ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K h.form U := by
  obtain ⟨C, h1, h2⟩ := h.exists_lipschitzWith
  exact exists_lipschitzOnWith_blend contDiff_step h.exists_lipschitzOnWith h1 h2 z

/-- The labels in the tube are small. -/
theorem label_mem_Ioo {z : Space3} (hz : z ∈ region r κ κ') :
    h.label z ∈ Ioo (-ρ) ρ ∧ turning f k r (z 0) (h.label z) ∈ Ioo (-ρ) ρ := by
  have hκ : Ioo (-κ) κ ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le
  by_cases hl : h.label z ∈ J
  · exact ⟨hκ (h.isTwist.subset hl), hκ (h.isTwist.turning_mem_Ioo (h.isTwist.subset hl))⟩
  · have h1 := h.twistedHeight_label z
    have h2 := h.isTwist.turning_eq_self (r := r) (t := z 0) hl
    have h3 : h.label z ∈ Ioo (-ρ) ρ := by
      refine h.mem_of_mem (z 0) hz.1 (z 1) hz.2.1 _ ?_
      rw [twistedHeight, h2] at h1
      rw [show H (z 0, z 1) (h.label z) = z 2 by rw [← h1]; ring]
      exact hz.2.2
    exact ⟨h3, h2.symm ▸ h3⟩

/-- The twisted form is the old one on the leaves that do not move. -/
theorem form_eq_of_label {z : Space3} (hz : h.label z ∉ J) : h.form z = a z := by
  have h1 := h.twistedHeight_label z
  have h2 := h.isTwist.turning_eq_self (r := r) (t := z 0) hz
  rw [twistedHeight, h2] at h1
  have h3 : H (z 0, z 1) (h.label z) = z 2 := by rw [← h1]; ring
  have h4 : h.first z = z 2 := h3
  have h5 : h.second z = z 2 := by rw [second, h2, h3]
  rw [form, blend, h4, h5, atHeight_self, sub_self, zero_mul, zero_smul, sub_zero, ← add_smul,
    sub_add_cancel, one_smul]

/-- The twisted form is the old one away from the loop. -/
theorem form_eq_of_lt {z : Space3} (hz : κ / 2 < |z 1|) : h.form z = a z := by
  have hσ : |σ * z 1| = |z 1| := by
    rcases h.isTwist.sign with rfl | rfl <;> simp
  have h1 := h.twistedHeight_label z
  rw [twistedHeight] at h1
  rw [form, blend, deriv_step_eq_zero h.pos (hσ ▸ hz), mul_zero, zero_smul, sub_zero]
  rcases lt_abs.1 (hσ ▸ hz) with h2 | h2
  · rw [step_eq_one h.pos h2.le] at h1 ⊢
    have h3 : h.second z = z 2 := by rw [← h1, second]; ring
    rw [h3, atHeight_self, sub_self, zero_smul, one_smul, zero_add]
  · rw [step_eq_zero h.pos (by linarith)] at h1 ⊢
    have h3 : h.first z = z 2 := by rw [← h1, first]; ring
    rw [h3, atHeight_self, zero_smul, sub_zero, one_smul, add_zero]

/-- The twisted form has period one. -/
theorem form_add {t y : ℝ} (ht : t ∈ Ioo (-r) r) (hy : y ∈ Ioo (-κ) κ) (s : ℝ) :
    h.form !₂[t + 1, y, s] = h.form !₂[t, y, s] := by
  have hr := h.isLeafFamily.pos
  have hr1 := h.isLeafFamily.le
  have hy' : y ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le hy
  have e0 : ∀ l, H (t, y) l = l := h.isLeafFamily.eq_self t ⟨ht.1, by linarith [ht.2]⟩ y hy'
  have e1 : ∀ l, H (t + 1, y) l = g l := h.isLeafFamily.eq_holonomy t ht y hy'
  have k0 : ∀ l, turning f k r t l = k l := fun l => turning_of_le hr (by linarith [ht.2])
  have k1 : ∀ l, turning f k r (t + 1) l = f l := fun l => turning_of_ge hr (by linarith [ht.1])
  set l := h.label !₂[t + 1, y, s] with hl
  have h1 : twistedHeight H f k σ κ r (t + 1, y) l = s := h.twistedHeight_label !₂[t + 1, y, s]
  have h2 : h.label !₂[t, y, s] = g l := by
    have h3 : twistedHeight H f k σ κ r (t, y) (g l) = s := by
      rw [← h1]
      simp only [twistedHeight, e0, e1, k0, k1, h.isTwist.apply_apply]
    rw [← h3, h.label_apply]
  have h4 : h.first !₂[t + 1, y, s] = h.first !₂[t, y, s] := by
    change H (t + 1, y) (h.label !₂[t + 1, y, s]) = H (t, y) (h.label !₂[t, y, s])
    rw [h2, e0, e1]
  have h5 : h.second !₂[t + 1, y, s] = h.second !₂[t, y, s] := by
    change H (t + 1, y) (turning f k r (t + 1) (h.label !₂[t + 1, y, s])) =
      H (t, y) (turning f k r t (h.label !₂[t, y, s]))
    rw [h2, e0, e1, k0, k1, h.isTwist.apply_apply]
  have h6 : ∀ u, a (atHeight !₂[t + 1, y, s] u) = a (atHeight !₂[t, y, s] u) := fun u => by
    rw [atHeight_eq, atHeight_eq]
    exact h.isLeafFamily.apply_add t y u
  rw [form, blend, blend, h4, h5, h6, h6]
  rfl

end IsTwistedTube

end FurtherProofs.TautFoliation
