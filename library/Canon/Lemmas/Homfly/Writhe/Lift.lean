/-
Lifts of curves running inside framed closed curves.
-/
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Homfly.Writhe.Loops
import Canon.Lemmas.Knot.OrientedImage

/-!
# Lifts of curves running inside closed curves

A smooth curve inside the union of disjoint embedded closed curves of period `1` runs inside one
of them and factors smoothly through its parametrisation.

## Main results

* `Homfly.Writhe.IsFramed.exists_lift`: the lift.
* `Homfly.Writhe.IsFramed.deriv_lift`: the velocity of the lift.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c v : Fin n → ℝ → R3}

/-- The velocity of framed curves vanishes nowhere. -/
theorem IsFramed.deriv_ne (h : IsFramed c v) (i : Fin n) (t : ℝ) : deriv (c i) t ≠ 0 :=
  (h.indep i t).ne_zero 0

/-- The derivative of a framed curve has period `1`. -/
theorem IsFramed.periodic_deriv (h : IsFramed c v) (i : Fin n) : Periodic (deriv (c i)) 1 :=
  NormalBand.periodic_deriv (h.periodic i)

/-- The link of framed closed curves, with curves of period `2π`. -/
def IsFramed.link (h : IsFramed c v) : Knot.Link (𝓡 3) R3 n :=
  loopLink c h.contDiff h.periodic h.deriv_ne h.inj

/-- The components of the link of framed closed curves. -/
@[simp]
theorem IsFramed.link_apply (h : IsFramed c v) (i : Fin n) (s : ℝ) :
    h.link i s = c i (s / (2 * Real.pi)) :=
  rfl

/-- The velocity of the link of framed closed curves. -/
theorem IsFramed.deriv_link (h : IsFramed c v) (i : Fin n) (s : ℝ) :
    deriv (h.link i) s = (2 * Real.pi)⁻¹ • deriv (c i) (s / (2 * Real.pi)) :=
  deriv_comp_div ((h.contDiff i).differentiable (by simp)) s

/-- A smooth curve inside the union of the curves factors smoothly through one of them. -/
theorem IsFramed.exists_lift (h : IsFramed c v) {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ)
    (hm : ∀ t, ∃ j s, γ t = c j s) :
    ∃ j θ, ContDiff ℝ ∞ θ ∧ ∀ t, γ t = c j (θ t) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hrange : ∀ k, range (h.link k) = range (c k) := fun k =>
    Set.Subset.antisymm (range_subset_iff.2 fun u => mem_range_self _)
      (range_subset_iff.2 fun u => ⟨u * (2 * Real.pi), by
        rw [h.link_apply, mul_div_assoc, div_self hπ, mul_one]⟩)
  obtain ⟨j, s, hs⟩ := hm 0
  have hcl : ∀ k, IsClosed (range (c k)) := fun k =>
    ((h.periodic k).compact_of_continuous one_ne_zero (h.contDiff k).continuous).isClosed
  have hcompl : (γ ⁻¹' range (c j))ᶜ = ⋃ k ∈ {k : Fin n | k ≠ j}, γ ⁻¹' range (c k) := by
    ext u
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hu
      obtain ⟨k, w, hw⟩ := hm u
      exact ⟨k, fun e => hu ⟨w, e ▸ hw.symm⟩, w, hw.symm⟩
    · rintro ⟨k, hk, w, hw⟩ ⟨w', hw'⟩
      exact hk (h.inj k j w w' (hw.trans hw'.symm)).1
  have hclopen : IsClopen (γ ⁻¹' range (c j)) := by
    refine ⟨(hcl j).preimage hγ.continuous, isClosed_compl_iff.1 ?_⟩
    rw [hcompl]
    exact (Set.toFinite _).isClosed_biUnion fun k _ => (hcl k).preimage hγ.continuous
  have hall : ∀ t, γ t ∈ range (c j) := by
    rcases isClopen_iff.1 hclopen with he | he
    · exact absurd (show (0 : ℝ) ∈ γ ⁻¹' range (c j) from ⟨s, hs.symm⟩) (by simp [he])
    · exact fun t => he.symm.subset (mem_univ t)
  obtain ⟨φ, hφ, hφe⟩ := Knot.Link.exists_contDiff_lift_of_range_subset (γ := h.link j)
    (h.link.contMDiff j).contDiff (h.link.periodic j)
    (fun t => by
      rw [h.deriv_link]
      exact smul_ne_zero (inv_ne_zero hπ) (h.deriv_ne j _))
    (fun a b e => (h.link.injective e).2) hγ
    (by rw [hrange]; exact range_subset_iff.2 hall)
  exact ⟨j, fun t => φ t / (2 * Real.pi), hφ.div_const _, hφe⟩

/-- The velocity of a factored curve. -/
theorem IsFramed.deriv_lift (h : IsFramed c v) {γ : ℝ → R3} {j : Fin n} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (e : ∀ t, γ t = c j (θ t)) (t : ℝ) :
    deriv γ t = deriv θ t • deriv (c j) (θ t) := by
  rw [show γ = fun t => c j (θ t) from funext e]
  exact (((h.contDiff j).differentiable (by simp) _).hasDerivAt.scomp t
    (hθ.differentiable (by simp) t).hasDerivAt).deriv

/-- An increasing lift of a simple curve of period `1` has degree one. -/
theorem IsFramed.lift_add_one (h : IsFramed c v) {γ : ℝ → R3} (hγ : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k) {j : Fin n} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hmono : StrictMono θ) (e : ∀ t, γ t = c j (θ t)) (t : ℝ) : θ (t + 1) = θ t + 1 := by
  obtain ⟨-, k, hk⟩ := h.inj j j (θ (t + 1)) (θ t) ((e _).symm.trans ((hγ t).trans (e t)))
  have hlt := hmono (show t < t + 1 by linarith)
  have hk0 : (0 : ℝ) < k := by linarith
  rcases eq_or_lt_of_le (Int.add_one_le_iff.2 (Int.cast_pos.1 hk0)) with hk1 | hk1
  · rw [← hk1] at hk; push_cast at hk; linarith
  exfalso
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 hk1
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo (show t ≤ t + 1 by linarith) hθ.continuousOn
    (show θ t + 1 ∈ Ioo (θ t) (θ (t + 1)) from ⟨by linarith, by linarith⟩)
  obtain ⟨m, hm⟩ := hinj x t (by rw [e x, e t, hxe, h.periodic j])
  have ha : (0 : ℝ) < m := by linarith [hx.1]
  have : (1 : ℤ) ≤ m := Int.add_one_le_iff.2 (Int.cast_pos.1 ha)
  have : (1 : ℝ) ≤ m := by exact_mod_cast this
  linarith [hx.2]

/-- Two lifts of one curve point differ by an integer and see the same velocity and field. -/
theorem IsFramed.eq_of_eq (h : IsFramed c v) {i j : Fin n} {s t : ℝ} (e : c i s = c j t) :
    i = j ∧ deriv (c i) s = deriv (c j) t ∧ v i s = v j t ∧ ∃ k : ℤ, s - t = k := by
  obtain ⟨rfl, k, hk⟩ := h.inj i j s t e
  have hs : s = t + k * 1 := by linarith
  subst hs
  exact ⟨rfl, (h.periodic_deriv i).int_mul k t, (h.periodic_field i).int_mul k t, k, hk⟩

end Homfly.Writhe
