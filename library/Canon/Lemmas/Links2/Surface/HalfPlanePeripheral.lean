/-
A peripheral loop of the open half-plane without a point.
-/
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Surface.Peripheral

/-!
# A peripheral loop of the punctured half-plane

The open half-plane without the point `(2, 0)` is a sphere with two punctures.  The circle of radius
`1` about this point is a loop round one of them.
-/

namespace Published2.PuncturedHalfPlane

open Skein.SurfaceDiagram

/-- The circle of radius `1` about the point that is removed from the open half-plane goes
round this point. -/
theorem isPeripheralLoop_circle : Surface.IsPeripheralLoop
    {x : OpenPuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1} := by
  have h0 : ∀ z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), 0 < 2 + (z : ℂ).re := fun z => by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (z : ℂ))).1
    have h2 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
    linarith
  let f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → OpenPuncturedPlane.surface := fun z =>
    ⟨⟨!₂[2 + (z : ℂ).re, (z : ℂ).im], (h0 z).le⟩, h0 z, fun h => z.2.2 (by
      have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h
      have h2 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
      simp [PuncturedPlane.centre] at h1 h2
      exact Complex.ext h1 h2)⟩
  let g : OpenPuncturedPlane.surface → ℂ := fun x => ⟨x.1.1 0 - 2, x.1.1 1⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp continuous_subtype_val
  have hx : ∀ i, Continuous fun x : OpenPuncturedPlane.surface => x.1.1 i := fun i =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hg : Continuous g :=
    Complex.equivRealProdCLM.symm.continuous.comp (((hx 0).sub continuous_const).prodMk (hx 1))
  have hgf : ∀ z, g (f z) = z := fun z => by
    apply Complex.ext <;> simp [g, f]
  have hfg : ∀ x, ‖g x‖ ≤ 1 → ∃ z, f z = x := fun x h => by
    refine ⟨⟨g x, mem_closedBall_zero_iff.2 h, fun h1 => ?_⟩, ?_⟩
    · have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      exact OpenPuncturedPlane.apply_one_ne_zero x (sub_eq_zero.1 h2) h3
    · apply Subtype.ext
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [f, g]
  have hn : ∀ x, ‖g x‖ = 1 ↔ (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1 := fun x => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, sub_zero]
  refine ⟨f, ⟨.of_comp hf hg (by rw [show g ∘ f = Subtype.val from funext hgf]; exact .subtypeVal),
    ?_⟩, Set.ext fun x => (Iff.trans ?_ (hn x))⟩
  · have e : Set.range f = {x | ‖g x‖ ≤ 1} := by
      ext x
      refine ⟨?_, hfg x⟩
      rintro ⟨z, rfl⟩
      show ‖g (f z)‖ ≤ 1
      rw [hgf]
      exact mem_closedBall_zero_iff.1 z.2.1
    rw [e]
    exact isClosed_le hg.norm continuous_const
  · constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hgf]
      exact hz
    · intro h
      obtain ⟨z, rfl⟩ := hfg x h.le
      exact ⟨z, by rwa [hgf] at h, rfl⟩

end Published2.PuncturedHalfPlane
