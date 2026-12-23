/-
Symmetries of the orbifold of a Hopf map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift

/-!
# Changes of the signs of the square roots

At a zero of one of the two functions of a Hopf map, the change of the sign of its square root is a
symmetry of the manifold over the orbifold.  So the projection is not injective near such points.

## Main results

* `FurtherProofs.Orbifold.IsHopfSpace.exists_isLift_refl`: the symmetry.
* `FurtherProofs.Orbifold.IsHopfSpace.isSharp`: the projection.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}

namespace IsHopfSpace

variable (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
include h hψ

/-- **The change of the signs** of the square roots of functions which have a zero. -/
theorem exists_isLift_refl {x : M} {a b : ℤˣ} (ha : a = 1 ∨ (ψ x).1 = 0) (hb : b = 1 ∨ (ψ x).2 = 0)
    {W : Set (Cover I M)} {r : Cover I M → ℂ × ℂ} (hr : IsRoot I ψ W r) (hW : lift x ∈ W) :
    ∃ e : OpenPartialHomeomorph (Cover I M) (Cover I M), OrbifoldSpace.IsLift (.refl M) x e ∧
      ∀ y ∈ e.source, r (e y) = ((a : ℤ) * (r y).1, (b : ℤ) * (r y).2) := by
  have hsq : ((r (lift x)).1 ^ 2, (r (lift x)).2 ^ 2) = ψ x := by rw [hr.sq_eq hW, proj_lift]
  rw [← hsq] at ha hb
  have h0 {a : ℤˣ} {u : ℂ} (h : a = 1 ∨ u ^ 2 = 0) : u = ((a : ℤ) : ℂ) * u := by
    obtain rfl | h := h
    · simp
    · simp [(pow_eq_zero_iff two_ne_zero).1 h]
  have h1 (a : ℤˣ) : ((a : ℤ) : ℂ) ^ 2 = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or a <;> simp
  have hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => (((a : ℤ) : ℂ) * p.1, ((b : ℤ) : ℂ) * p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  exact h.exists_isLift (j := .refl M) hψ h contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn
    (fun _ _ => rfl) (mem_univ x) hr (r' := fun y => ((a : ℤ) * (r y).1, (b : ℤ) * (r y).2))
    ⟨hr.isOpen, hg.contMDiff.comp_contMDiffOn hr.contMDiffOn, fun hy => by
      rw [← hr.sq_eq hy, mul_pow, mul_pow, h1, h1, one_mul, one_mul]⟩ hW hW
    (Prod.ext (h0 ha) (h0 hb))

/-- **All points near which the projection is injective** are regular. -/
theorem isSharp : IsSharp I M := by
  rintro y ⟨V, hV, hi⟩
  rw [← lift_mem_regular_iff]
  by_contra hy
  rw [h.mem_regular_iff, proj_lift, not_and_or, not_not, not_not] at hy
  obtain ⟨W, r, hW, hr, -⟩ := h.exists_isRoot (lift (proj y))
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℤˣ, (a = -1 ∧ b = 1 ∨ a = 1 ∧ b = -1) ∧
      (a = 1 ∨ (ψ (proj y)).1 = 0) ∧ (b = 1 ∨ (ψ (proj y)).2 = 0) :=
    hy.elim (fun h1 => ⟨-1, 1, .inl ⟨rfl, rfl⟩, .inr h1, .inl rfl⟩)
      fun h1 => ⟨1, -1, .inr ⟨rfl, rfl⟩, .inl rfl, .inr h1⟩
  obtain ⟨e, he, her⟩ := h.exists_isLift_refl hψ ha hb hr hW
  -- the projection is injective near the chosen point, too
  set m := move (base y)
  have hm : lift (proj y) ∈ m.source := lift_mem_source y
  have h1 : ∀ᶠ z in 𝓝 (lift (proj y)), z ∈ m.source ∧ m z ∈ V :=
    (m.open_source.eventually_mem hm).and ((m.continuousAt hm).eventually_mem (by
      rwa [move_base]))
  have h2 : Tendsto e (𝓝 (lift (proj y))) (𝓝 (lift (proj y))) := by simpa using he.tendsto_lift
  obtain ⟨z, hzr, hz, hez, hzW, hze⟩ :=
    ((mem_closure_iff_frequently.1 (dense_regular (lift (proj y)))).and_eventually
      (h1.and ((h2.eventually h1).and ((hr.isOpen.eventually_mem hW).and
        (e.open_source.eventually_mem he.lift_mem_source))))).exists
  have h3 : e z = z := m.injOn hez.1 hz.1 (hi hez.2 hz.2 (by
    rw [proj_move _ hez.1, proj_move _ hz.1, he.proj_apply hze]
    rfl))
  have h4 := her z hze
  have h5 := h.mem_regular_iff.1 hzr
  rw [← hr.sq_eq hzW] at h5
  rw [h3] at h4
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
  · exact h5.1 (by simpa [self_eq_neg] using congrArg Prod.fst h4)
  · exact h5.2 (by simpa [self_eq_neg] using congrArg Prod.snd h4)

end IsHopfSpace

end FurtherProofs.Orbifold
