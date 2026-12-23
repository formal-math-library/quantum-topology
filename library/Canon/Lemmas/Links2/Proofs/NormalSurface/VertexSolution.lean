import Canon.Bridge.Proofs.NormalSurface.VertexSolution
import Canon.Lemmas.Links2.Proofs.Triangulation.NormalSurface
import Canon.Published2.NormalSurface.VertexSolution

/-!
# Vertex solutions

For a triangulated space the proofs call a vector of disc numbers a vertex solution if it is that of
a normal surface and lies on an extremal ray of the normal cone, where the extremal rays are
described by sums of two vectors. The second condition is the official notion of a vertex solution
of the Haken normal cone.

## Main results

* `Published2.Links.NormalSurface.spansExtremeRay_iff`: vectors on extremal rays.
* `Published2.Links.NormalSurface.isVertexSolution_iff`: vertex solutions.
-/

namespace Published2.Links.NormalSurface

/-- A ray of a cone of nonnegative vectors is a face exactly when the two summands of a vector on it
are multiples of this vector. -/
theorem isFaceOf_hull_singleton_iff {ι : Type*} {C : PointedCone ℝ (ι → ℝ)}
    (hC : ∀ x ∈ C, ∀ i, 0 ≤ x i) {w : ι → ℝ} (hw : w ∈ C) (hw0 : w ≠ 0) :
    (PointedCone.hull ℝ {w}).IsFaceOf C ↔
      ∀ x ∈ C, ∀ y ∈ C, x + y = w → ∃ c : ℝ, x = c • w := by
  have hray : ∀ y, y ∈ PointedCone.hull ℝ {w} ↔ ∃ r : ℝ, 0 ≤ r ∧ r • w = y := by
    intro y
    rw [PointedCone.hull, Submodule.mem_span_singleton]
    exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  constructor
  · intro h x hx y hy hxy
    obtain ⟨r, -, rfl⟩ := (hray x).1 (h.mem_of_smul_add_mem hx hy one_pos
      (by rw [one_smul, hxy]; exact (hray w).2 ⟨1, zero_le_one, one_smul _ _⟩))
    exact ⟨r, rfl⟩
  · refine fun h => ⟨fun y hy => ?_, fun {x y a} hx hy ha hxy => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := (hray y).1 hy
      exact PointedCone.smul_mem _ hr hw
    obtain ⟨r, hr, hsum⟩ := (hray _).1 hxy
    obtain rfl | hr' := hr.eq_or_lt
    · have hx0 : x = 0 := funext fun i => by
        have h1 : a * x i + y i = 0 := by simpa using (congrFun hsum i).symm
        have h2 := hC x hx i
        have h3 := hC y hy i
        show x i = 0
        nlinarith
      exact hx0 ▸ Submodule.zero_mem _
    · obtain ⟨c, hc⟩ := h _ (PointedCone.smul_mem _ (div_pos ha hr').le hx) _
        (PointedCone.smul_mem _ (one_div_pos.2 hr').le hy) (by
          rw [div_eq_inv_mul, mul_smul, one_div, ← smul_add, ← hsum, inv_smul_smul₀ hr'.ne'])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have hwi : 0 < w i := lt_of_le_of_ne (hC w hw i) (Ne.symm hi)
      have hci : a / r * x i = c * w i := congrFun hc i
      have hc0 : 0 ≤ c := by
        have h2 : 0 ≤ a / r * x i := mul_nonneg (div_pos ha hr').le (hC x hx i)
        exact nonneg_of_mul_nonneg_left (hci ▸ h2) hwi
      refine (hray x).2 ⟨r / a * c, mul_nonneg (div_pos hr' ha).le hc0, ?_⟩
      rw [mul_smul, ← hc, smul_smul, div_mul_div_cancel₀ ha.ne', div_self hr'.ne', one_smul]

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M} {v : T.NormalDiscType → ℕ}

/-- **Extremal rays agree.** For every triangulation, a vector of disc numbers lies on an extremal
ray of the normal cone of the proofs exactly when it is a vertex solution of the official Haken
normal cone. -/
theorem spansExtremeRay_iff : T.SpansExtremeRay v ↔
    NormalSurface.IsVertexSolution (_root_.NormalSurface.hakenCone T.complex)
      fun i => (v (Triangulation.discType T i) : ℤ) := by
  let e := Triangulation.discType T
  have hmem (x : T.NormalDiscType → ℝ) :
      x ∘ e ∈ _root_.NormalSurface.hakenCone T.complex ↔ x ∈ T.normalCone :=
    TriangulationB.mem_hakenCone_iff_mem_normalCone (Triangulation.equiv T) (Homeomorph.refl M) x
  have hv : (fun i => ((v (e i) : ℤ) : ℝ)) = (fun d => (v d : ℝ)) ∘ e :=
    funext fun i => Int.cast_natCast _
  have h0 : (fun i => (v (e i) : ℤ)) ≠ 0 ↔ v ≠ 0 := by
    simp only [Function.ne_iff, Pi.zero_apply, ne_eq, Int.natCast_eq_zero]
    exact e.exists_congr_left.trans (exists_congr fun d => by rw [e.apply_symm_apply])
  rw [NormalSurface.IsVertexSolution, h0, hv]
  refine and_congr_right fun hv0 => ?_
  have hC : ∀ x ∈ _root_.NormalSurface.hakenCone T.complex, ∀ i, 0 ≤ x i := fun x hx => hx.1
  have hw0 : (fun d => (v d : ℝ)) ∘ e ≠ 0 := fun h => hv0 (funext fun d => by
    simpa using congrFun h (e.symm d))
  constructor
  · rintro ⟨hw, h⟩
    refine (isFaceOf_hull_singleton_iff hC ((hmem _).2 hw) hw0).2 fun x hx y hy hxy => ?_
    have hsymm (z : _ → ℝ) : (z ∘ e.symm) ∘ e = z :=
      funext fun i => congrArg z (e.symm_apply_apply i)
    rw [← hsymm x, hmem] at hx
    rw [← hsymm y, hmem] at hy
    obtain ⟨c, hc⟩ := h _ hx _ hy (e.surjective.injective_comp_right
      ((congrArg₂ (· + ·) (hsymm x) (hsymm y)).trans hxy))
    exact ⟨c, (hsymm x).symm.trans (congrArg (· ∘ e) hc)⟩
  · intro h
    have hw := h.le (Submodule.subset_span rfl)
    refine ⟨(hmem _).1 hw, fun x hx y hy hxy => ?_⟩
    obtain ⟨c, hc⟩ := (isFaceOf_hull_singleton_iff hC hw hw0).1 h _ ((hmem x).2 hx) _
      ((hmem y).2 hy) (congrArg (· ∘ e) hxy)
    exact ⟨c, e.surjective.injective_comp_right hc⟩

/-- **Vertex solutions agree.** For every triangulation, a vector of disc numbers is a vertex
solution of the proofs exactly when it is an official vertex solution of the Haken normal cone and
counts the discs of a normal surface. -/
theorem isVertexSolution_iff : T.IsVertexSolution v ↔
    (∃ S, T.IsNormalSurfaceWithCoordinates S v) ∧
      NormalSurface.IsVertexSolution (_root_.NormalSurface.hakenCone T.complex)
        fun i => (v (Triangulation.discType T i) : ℤ) :=
  and_congr_right fun _ => spansExtremeRay_iff

end Published2.Links.NormalSurface
