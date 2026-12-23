/-
The standard Hopf link as a web without vertices.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The Hopf link as a web

Each circle of the standard Hopf link is carried to the unit circle by a similarity of space, and
the two are disjoint, so the link is a web without vertices.

## Main results

* `GaugeAnalysis.WebAtlas.hopfWeb`: the web.
* `GaugeAnalysis.WebAtlas.norm_le_of_mem_hopfWeb`: it lies in the ball of radius `3 r / 8`.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.FlatModel InstantonWeb.CircleWeb InstantonWeb.FoamSphere

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- A local model of one closed set is one of its union with a closed set missing the point. -/
theorem hasLocalModel_union {X Y S : Set Space} {p : Space} (h : HasLocalModel X p S)
    (hY : IsClosed Y) (hp : p ∉ Y) : HasLocalModel (X ∪ Y) p S := by
  obtain ⟨φ, hpφ, h0, hs, hs', hm⟩ := h
  exact ⟨φ.restrOpen Yᶜ hY.isOpen_compl, ⟨hpφ, hp⟩, h0, hs.mono inter_subset_left,
    hs'.mono inter_subset_left, fun x hx => (or_iff_left hx.2).trans (hm x hx.1)⟩

/-- Translation followed by scaling. -/
def similarity {c : ℝ} (hc : c ≠ 0) (a : Space) : Space ≃ₜ Space :=
  (Homeomorph.addRight a).trans (Homeomorph.smulOfNeZero c hc)

theorem contDiff_similarity {c : ℝ} (hc : c ≠ 0) (a : Space) :
    ContDiff ℝ ∞ (similarity hc a) ∧ ContDiff ℝ ∞ (similarity hc a).symm :=
  ⟨(contDiff_id.add contDiff_const).const_smul c,
    (contDiff_id.const_smul c⁻¹).add contDiff_const⟩

/-- The exchange of the last two coordinates. -/
def exchange : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => pt (x 0) (x 2) (x 1)
      invFun := fun x => pt (x 0) (x 2) (x 1)
      left_inv := fun x => coord_ext fun k => by fin_cases k <;> rfl
      right_inv := fun x => coord_ext fun k => by fin_cases k <;> rfl
      map_add' := fun x y => coord_ext fun k => by fin_cases k <;> simp
      map_smul' := fun t x => coord_ext fun k => by fin_cases k <;> simp }

theorem exchange_apply (x : Space) : exchange x = pt (x 0) (x 2) (x 1) := rfl

variable {r : ℝ}

/-- The similarity of a circle of the link with the unit circle. -/
def circleMap (hr : 0 < r) (σ : ℝ) : Space ≃ₜ Space :=
  similarity (c := 4 / r) (by positivity) (pt (σ * (r / 8)) 0 0)

theorem circleMap_apply (hr : 0 < r) (σ : ℝ) (x : Space) (k : Fin 3) :
    circleMap hr σ x k = 4 / r * (x k + pt (σ * (r / 8)) 0 0 k) := rfl

/-- The link is the union of two similar copies of the unit circle. -/
theorem hopfLink_eq_preimage (hr : 0 < r) :
    hopfLink r = circleMap hr 1 ⁻¹' circleSet ∪
      (circleMap hr (-1)).trans exchange.toHomeomorph ⁻¹' circleSet := by
  have e : ∀ a b : ℝ, (4 / r * a) ^ 2 + (4 / r * b) ^ 2 = 1 ↔ a ^ 2 + b ^ 2 = (r / 4) ^ 2 :=
    fun a b => by
      constructor <;> intro h <;> field_simp at h ⊢ <;> exact h
  ext x
  simp [hopfLink, circleSet, exchange_apply, circleMap_apply, e, hr.ne', sub_eq_add_neg]

theorem isClosed_circle (e : Space ≃ₜ Space) : IsClosed (e ⁻¹' circleSet) :=
  isCompact_circleSet.isClosed.preimage e.continuous

/-- The two circles are disjoint. -/
theorem disjoint_circle_preimage (hr : 0 < r) {x : Space} (h : x ∈ circleMap hr 1 ⁻¹' circleSet) :
    x ∉ (circleMap hr (-1)).trans exchange.toHomeomorph ⁻¹' circleSet := by
  intro h'
  simp [circleSet, exchange_apply, circleMap_apply, hr.ne'] at h h'
  obtain ⟨h2, h⟩ := h
  obtain ⟨h1, h'⟩ := h'
  rw [h1] at h
  rw [h2] at h'
  field_simp at h h'
  have ex : x 0 * r = 0 := by linarith
  rw [(mul_eq_zero.1 ex).resolve_right hr.ne'] at h
  nlinarith

/-- The standard Hopf link as a web. -/
def hopfWeb (hr : 0 < r) : Web where
  carrier := hopfLink r
  vertices := ∅
  isCompact_carrier := by
    rw [hopfLink_eq_preimage hr]
    exact ((Homeomorph.isCompact_preimage _).2 isCompact_circleSet).union
      ((Homeomorph.isCompact_preimage _).2 isCompact_circleSet)
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge p hp := by
    rw [hopfLink_eq_preimage hr] at hp ⊢
    obtain ⟨hs, hs'⟩ := contDiff_similarity (c := 4 / r) (by positivity) (pt (1 * (r / 8)) 0 0)
    obtain ⟨ht, ht'⟩ := contDiff_similarity (c := 4 / r) (by positivity) (pt (-1 * (r / 8)) 0 0)
    rcases hp.1 with h | h
    · exact hasLocalModel_union (hasLocalModel_preimage _ hs hs' (hasLocalModel_circleSet h))
        (isClosed_circle _) (disjoint_circle_preimage hr h)
    · rw [union_comm]
      exact hasLocalModel_union (hasLocalModel_preimage _ (exchange.contDiff.comp ht)
        (ht'.comp exchange.symm.contDiff) (hasLocalModel_circleSet h))
        (isClosed_circle _) fun h' => disjoint_circle_preimage hr h' h
  planar_vertex _ hv := hv.elim

@[simp] theorem carrier_hopfWeb (hr : 0 < r) : (hopfWeb hr).carrier = hopfLink r := rfl

/-- The link lies near the origin. -/
theorem norm_le_of_mem_hopfWeb (hr : 0 < r) {x : Space} (h : x ∈ hopfLink r) :
    ‖x‖ ≤ 3 * r / 8 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases h with ⟨e, q⟩ | ⟨e, q⟩ <;> rw [e]
  · have b : -(3 * r / 8) ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
    nlinarith
  · have b : x 0 ≤ 3 * r / 8 := by nlinarith [sq_nonneg (x 2)]
    nlinarith

end GaugeAnalysis.WebAtlas

end
