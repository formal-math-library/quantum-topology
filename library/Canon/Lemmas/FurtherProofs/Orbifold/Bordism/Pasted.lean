/-
Isomorphisms of bundles over orbifolds which agree at the regular points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres

/-!
# Isomorphisms at the regular points

Isomorphisms of bundles over orbifolds are not unique at the singular points.  They may be pasted if
they agree at the regular ones.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.of_regular`: pasted isomorphisms.
* `FurtherProofs.Orbifold.MetricBundle.exists_isCovered_of_regular`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : OpenPartialHomeomorph X' X}

theorem MetricFrame.IsPositive.lift_mem_regular_iff (h : T'.IsPositive T j) {x : X'}
    (hx : x ∈ j.source) : lift (j x) ∈ (regular : Set (Cover I X)) ↔
      lift x ∈ (regular : Set (Cover I' X')) := by
  obtain ⟨e, he, -⟩ := h x hx
  rw [← he.apply_lift, he.mem_regular_iff he.lift_mem_source]

namespace EqOnRegular

variable {α : Type*} {f g : X → α} {s : Set X}

theorem apply (h : EqOnRegular I f g s) {x : X} (hx : x ∈ s)
    (hr : lift x ∈ (regular : Set (Cover I X))) : f x = g x := by
  have h1 := h (lift x) hr
  rw [proj_lift] at h1
  exact h1 hx

theorem mono (h : EqOnRegular I f g s) {t : Set X} (ht : t ⊆ s) : EqOnRegular I f g t :=
  fun z hz hzt => h z hz (ht hzt)

theorem comp (h : EqOnRegular I f g s) (hj : T'.IsPositive T j) :
    EqOnRegular I' (fun x => f (j x)) (fun x => g (j x)) (j.source ∩ j ⁻¹' s) := fun _ hz hzs =>
  h.apply hzs.2 ((hj.lift_mem_regular_iff hzs.1).2 (OrbifoldSpace.lift_mem_regular_iff.2 hz))

end EqOnRegular

/-- **Pasted isomorphisms.**  Near each point there is an isomorphism which is the given one at the
regular points and at the point itself. -/
theorem MetricBundle.IsCovered.of_regular {F' : MetricBundle T' V} {F : MetricBundle T V}
    {U : X' → V ≃ₗᵢ[ℝ] V} (h : ∀ x ∈ j.source, ∃ (i : OpenPartialHomeomorph X' X) (U' : _),
      F'.IsCovered F i U' ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧ U' x = U x ∧
        ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → U' y = U y) : F'.IsCovered F j U := by
  intro x hx
  obtain ⟨i, U', h1, hxi, hij, hU, hr⟩ := h x hx
  obtain ⟨e, W, he⟩ := h1 x hxi
  obtain ⟨s, hs, hso, hxs⟩ :=
    eventually_nhds_iff.1 ((j.open_source.eventually_mem hx).and (hij.and hr))
  have hs' := hso.preimage (continuous_proj (I := I') (X := X'))
  refine ⟨e.restrOpen _ hs', W, (he.toIsLift.restr hs' (by rwa [mem_preimage, proj_lift])).congr
    fun y hy => ⟨(hs _ hy.2).1, (hs _ hy.2).2.1.symm⟩, fun k l y hy => he.isCovered k l y hy.1,
    fun {y} hy hy' => (he.apply_eq hy.1 hy').trans ?_⟩
  obtain rfl | hy' := hy'
  · rw [proj_lift, hU]
  · exact (hs _ hy.2).2.2 (lift_mem_regular_iff.2 hy')

/-- **Isomorphisms which are given at the regular points.**  If near each point there is one which
agrees with the given ones, then there is one over all of `j`, with the properties `P` of those near
each point. -/
theorem MetricBundle.exists_isCovered_of_regular {F' : MetricBundle T' V} {F : MetricBundle T V}
    {U : X' → V ≃ₗᵢ[ℝ] V} {P : X' → (V ≃ₗᵢ[ℝ] V) → Prop} (hP : ∀ x ∉ j.source, P x (U x))
    (h : ∀ x ∈ j.source, ∃ (i : OpenPartialHomeomorph X' X) (U' : _),
      F'.IsCovered F i U' ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧ P x (U' x) ∧
        ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → U' y = U y) :
    ∃ U₁, F'.IsCovered F j U₁ ∧ ∀ x, P x (U₁ x) := by
  classical
  choose i U' h1 h2 h3 h4 h5 using h
  let U₁ (x : X') : V ≃ₗᵢ[ℝ] V := if hx : x ∈ j.source then U' x hx x else U x
  have hU {x : X'} (hx : x ∈ j.source) : U₁ x = U' x hx x := dif_pos hx
  refine ⟨U₁, .of_regular fun x hx =>
    ⟨i x hx, U' x hx, h1 x hx, h2 x hx, h3 x hx, (hU hx).symm, ?_⟩, fun x => ?_⟩
  · filter_upwards [h5 x hx, j.open_source.mem_nhds hx] with y hy hyj hr
    rw [hy hr, hU hyj, (h5 y hyj).self_of_nhds hr]
  · by_cases hx : x ∈ j.source
    · exact hU hx ▸ h4 x hx
    · exact (congrArg (P x) (dif_neg hx)).mpr (hP x hx)

end FurtherProofs.Orbifold
