/-
The surface dual to the second class of a standard cobordism at its two ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds

/-!
# The curves at the ends of a standard cobordism

The surface dual to `w₂` in the standard cobordism of an excision is the line times `ω` off the tori
and the plane over the feet of `ω` on the neck.  So it meets the early end in `ω` and the late end
in `ω'`.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.meetsInCurves`: the curves at the two ends.
-/

open Set

noncomputable section

namespace FarTopology.Excision

/-- The curve meets a torus in its feet. -/
theorem IsCollarPair.mem_curve_iff {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X F c) (k : Fin 2) (θ : Circle × Circle)
    (s : ℝ) : c k (θ, s) ∈ X.curve ↔ θ ∈ F := by
  simpa using Set.ext_iff.1 (hc.1 k).2.2.2.2 (θ, s)

namespace TorusExcision.StandardCobordism

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

/-- Over the rays of the neck the surface lies over the feet. -/
theorem neck_mem_curve_iff (θ : Circle × Circle) {z : ℂ} (hz : (z ^ 2).im = 0) :
    S.neck (θ, z) ∈ S.curve ↔ θ ∈ D.feet := by
  refine ⟨?_, fun h => Or.inr ⟨(θ, z), ⟨h, trivial⟩, rfl⟩⟩
  rintro (⟨p, ⟨-, hp⟩, e⟩ | ⟨q, ⟨hq, -⟩, e⟩)
  · exact (S.neck_notMem θ z hz ⟨p, ⟨trivial, hp.2⟩, e⟩).elim
  · rwa [S.injective_neck e] at hq

/-- On the first piece the surface is the line times the curve. -/
theorem body_mem_curve_iff (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
    S.body (t, y) ∈ S.curve ↔ y ∈ X.curve := by
  have hm : (t, y) ∈ (univ : Set ℝ) ×ˢ D.toriᶜ := ⟨trivial, hy⟩
  refine ⟨?_, fun h => Or.inl ⟨(t, y), ⟨trivial, h, hy⟩, rfl⟩⟩
  rintro (⟨⟨t', y'⟩, ⟨-, hp⟩, e⟩ | ⟨⟨θ, z⟩, ⟨hθ, -⟩, e⟩)
  · obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸ S.injOn_body (mk_mem_prod trivial hp.2) hm e
    exact hp.1
  · have hz : (z ^ 2).im ≠ 0 := fun h => S.neck_notMem θ z h ⟨_, hm, e.symm⟩
    rw [S.neck_eq θ z hz] at e
    have h := congrArg Prod.snd (S.injOn_body
      (mk_mem_prod trivial (D.isCollarPair.notMem_coreTori _ θ hz)) hm e)
    rw [← show _ = y from h]
    exact (D.isCollarPair.mem_curve_iff _ θ _).2 hθ

/-- **The surface dual to `w₂` meets the two ends in their curves.** -/
theorem meetsInCurves : CobordismData.MeetsInCurves S.left S.right S.curve X.curve X'.curve := by
  refine ⟨fun t _ y => ?_, fun t _ y => ?_⟩
  · by_cases hy : y ∈ D.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      rw [left_of_core, S.neck_mem_curve_iff, D.isCollarPair.mem_curve_iff]
      split_ifs <;> simp [sq, Complex.mul_im]
    · rw [left_of_off S t hy, S.body_mem_curve_iff t hy]
  · by_cases hy : y ∈ D.symm.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      change S.right (t, D.collar' k (θ, 0)) ∈ S.curve ↔ D.collar' k (θ, 0) ∈ X'.curve
      rw [right_of_core, S.neck_mem_curve_iff, D.isCollarPair'.mem_curve_iff]
      split_ifs <;> simp [sq, Complex.mul_im]
    · rw [right_of_off S t hy, S.body_mem_curve_iff t (D.mapsTo_uncut hy)]
      exact D.symm.cut_mem_curve_iff y hy

end TorusExcision.StandardCobordism

end FarTopology.Excision

end
