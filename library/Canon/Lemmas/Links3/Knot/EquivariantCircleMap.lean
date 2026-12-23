/-
Maps to the circle that are equivariant for a circle action are locally trivial.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Equivariant maps to the circle

Let the circle act continuously on a space `X`, and let `p : X → S¹` turn `N ≠ 0` times as fast as
the action: `p (c • x) = c ^ N * p x`.  Then `p` is a locally trivial fibre bundle, because a point
over `u` can be moved into the fibre over `w` by an `N`-th root of `w / u`.

## Main results

* `Published3.exists_trivialization_of_act`: such a map is trivial near every point of the circle.
-/

noncomputable section

namespace Published3

/-- The `N`-th root of a point of the circle with the smallest argument. -/
def circleRoot (N : ℕ) (u : Circle) : Circle := Circle.exp (Complex.arg u / N)

/-- The `N`-th power of the `N`-th root is the point itself. -/
theorem circleRoot_pow {N : ℕ} (hN : N ≠ 0) (u : Circle) : circleRoot N u ^ N = u := by
  rw [circleRoot, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)]
  exact Circle.exp_arg u

/-- The `N`-th root is continuous away from `-1`. -/
theorem continuousOn_circleRoot (N : ℕ) :
    ContinuousOn (circleRoot N) {u : Circle | u ≠ -1} := by
  intro u hu
  refine ContinuousAt.continuousWithinAt ?_
  refine Circle.exp.continuous.continuousAt.comp (ContinuousAt.div_const ?_ _)
  refine ContinuousAt.comp (f := fun u : Circle => (u : ℂ)) (Complex.continuousAt_arg ?_)
    continuous_subtype_val.continuousAt
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hu ?_, Circle.coe_ne_zero u⟩
  rw [← Circle.exp_arg u, h]
  ext
  simp

variable {X : Type*} [TopologicalSpace X]

/-- A map `p` to the circle on a space with a continuous circle action along which `p` turns `N ≠ 0`
times as fast as the action is a locally trivial fibre bundle. -/
theorem exists_trivialization_of_act (act : Circle → X → X)
    (hact : Continuous fun q : Circle × X => act q.1 q.2) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ a b x, act a (act b x) = act (a * b) x) {N : ℕ} (hN : N ≠ 0) (p : C(X, Circle))
    (hp : ∀ c x, p (act c x) = c ^ N * p x) (w : Circle) :
    ∃ e : Bundle.Trivialization (p ⁻¹' {w}) p, w ∈ e.baseSet := by
  have hroot : ∀ u, circleRoot N (u / w) ^ N = u / w := fun u => circleRoot_pow hN _
  have hcont : ContinuousOn (fun u : Circle => circleRoot N (u / w)) {u | u / w ≠ -1} :=
    (continuousOn_circleRoot N).comp (continuous_id.div_const w).continuousOn fun u hu => hu
  have hopen : IsOpen {u : Circle | u / w ≠ -1} :=
    isOpen_ne.preimage (continuous_id.div_const w)
  refine ⟨{
    toFun := fun x => (p x, ⟨act (circleRoot N (p x / w))⁻¹ x, ?_⟩)
    invFun := fun y => act (circleRoot N (y.1 / w)) y.2
    source := p ⁻¹' {u | u / w ≠ -1}
    target := {u | u / w ≠ -1} ×ˢ Set.univ
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hopen.preimage p.continuous
    open_target := hopen.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := {u | u / w ≠ -1}
    open_baseSet := hopen
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, ?_⟩
  · rw [Set.mem_preimage, Set.mem_singleton_iff, hp, inv_pow, hroot, inv_div, div_mul_cancel]
  · exact fun x hx => ⟨hx, Set.mem_univ _⟩
  · rintro ⟨u, x, hx⟩ ⟨hu, -⟩
    have hx' : p x = w := hx
    change p (act (circleRoot N (u / w)) x) / w ≠ -1
    rw [hp, hroot, hx', div_mul_cancel]
    exact hu
  · intro x _
    change act (circleRoot N (p x / w)) (act (circleRoot N (p x / w))⁻¹ x) = x
    rw [hmul, mul_inv_cancel, hone]
  · rintro ⟨u, x, hx⟩ -
    have hx' : p x = w := hx
    have hpu : p (act (circleRoot N (u / w)) x) = u := by
      rw [hp, hroot, hx', div_mul_cancel]
    refine Prod.ext hpu (Subtype.ext ?_)
    change act (circleRoot N (p (act (circleRoot N (u / w)) x) / w))⁻¹
      (act (circleRoot N (u / w)) x) = x
    rw [hpu, hmul, inv_mul_cancel, hone]
  · refine p.continuous.continuousOn.prodMk
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_)
    have h1 : ContinuousOn (fun x => (circleRoot N (p x / w))⁻¹) (p ⁻¹' {u | u / w ≠ -1}) :=
      (hcont.comp p.continuous.continuousOn fun x hx => hx).inv
    exact hact.comp_continuousOn (h1.prodMk continuousOn_id)
  · have h1 : ContinuousOn (fun y : Circle × (p ⁻¹' {w}) => circleRoot N (y.1 / w))
        ({u | u / w ≠ -1} ×ˢ Set.univ) :=
      hcont.comp continuous_fst.continuousOn fun y hy => hy.1
    exact hact.comp_continuousOn
      (h1.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
  · change w / w ≠ -1
    rw [div_self']
    exact fun h => Circle.neg_ne_self 1 h.symm

end Published3
