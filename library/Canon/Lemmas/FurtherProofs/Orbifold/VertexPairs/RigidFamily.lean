/-
Disjoint parts of an orbifold over which flat connections are rigid.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidUnion

/-!
# Disjoint rigid parts

Let flat connections be rigid over some disjoint open parts of an orbifold.  Over the union they are
gauge equivalent, irreducible and non-degenerate as well, but the parallel sections are constant on
each part only.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsLocallyRigidOver`

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidOver.isLocallyRigidOver`: rigid parts.
* `FurtherProofs.Orbifold.QuaternionBundle.IsLocallyRigidOver.iUnion`: disjoint unions.
-/

open scoped Manifold Quaternion Topology
open Set Filter Function

namespace FurtherProofs.Orbifold

/-- Sections over disjoint open parts are one section over the union. -/
theorem exists_eventuallyEq_iUnion {X V μ : Type*} [TopologicalSpace X] [Nonempty V] {Z : μ → Set X}
    (hZ : ∀ m, IsOpen (Z m)) (hd : Pairwise (Disjoint on Z)) (f : μ → X → V) :
    ∃ g : X → V, ∀ m, ∀ x ∈ Z m, g =ᶠ[𝓝 x] f m := by
  classical
  refine ⟨fun x => if h : ∃ m, x ∈ Z m then f h.choose x else Classical.arbitrary V,
    fun m x hx => ?_⟩
  filter_upwards [(hZ m).mem_nhds hx] with y hy
  have h : ∃ m, y ∈ Z m := ⟨m, hy⟩
  rw [dif_pos h, hd.eq (not_disjoint_iff.2 ⟨y, h.choose_spec, hy⟩)]

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T} {S : Set X}

/-- The covariant derivative at a point only depends on the section near the point. -/
theorem covForm_congr {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : X → ℍ[ℝ]} {x : X}
    (hA : A x = B x) (hf : f =ᶠ[𝓝 x] g) : F.covForm A f x = F.covForm B g x := PiLp.ext fun k => by
  rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq hf, hf.self_of_nhds,
    hA]

/-- Connections which are flat over `S` are gauge equivalent, irreducible and non-degenerate there.
The part `S` may consist of several pieces. -/
structure IsLocallyRigidOver (F : QuaternionBundle T) (S : Set X) : Prop where
  isOpen : IsOpen S
  exists_isTransformOver {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} :
    F.IsFlatOver S A → F.IsFlatOver S B → ∃ u, F.IsTransformOver S u A B
  eq_zero {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} : F.IsFlatOver S A →
    (∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = 0) → ∀ x ∈ S, f x = 0
  exists_covForm_eq {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : F.IsFlatOver S A →
    F.IsConnection a → (∀ i j, ∀ x ∈ S, F.covExtDeriv A a i j x = 0) →
      ∃ f : X → ℍ[ℝ], ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x

/-- Rigid parts. -/
theorem IsRigidOver.isLocallyRigidOver (h : F.IsRigidOver S) : F.IsLocallyRigidOver S where
  isOpen := h.isOpen
  exists_isTransformOver := h.exists_isTransformOver
  eq_zero {A f} hA hf x hx := by
    obtain ⟨r, hr⟩ := h.exists_eq_const hA fun y hy => ⟨(hf y hy).1, (hf y hy).2.2⟩
    have h1 := (hf x hx).2.1
    rw [hr x hx, Quaternion.re_coe] at h1
    rw [hr x hx, h1, Quaternion.coe_zero]
  exists_covForm_eq := h.exists_covForm_eq

/-- **Disjoint unions.** -/
theorem IsLocallyRigidOver.iUnion {μ : Type*} {Z : μ → Set X}
    (h : ∀ m, F.IsLocallyRigidOver (Z m)) (hd : Pairwise (Disjoint on Z)) :
    F.IsLocallyRigidOver (⋃ m, Z m) where
  isOpen := isOpen_iUnion fun m => (h m).isOpen
  exists_isTransformOver {A B} hA hB := by
    choose u hu using fun m => (h m).exists_isTransformOver (hA.mono (subset_iUnion Z m))
      (hB.mono (subset_iUnion Z m))
    obtain ⟨v, hv⟩ := exists_eventuallyEq_iUnion (fun m => (h m).isOpen) hd u
    refine ⟨v, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact (hu m).congr (hv m) x hm
  eq_zero {A f} hA hf x hx := by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact (h m).eq_zero (hA.mono (subset_iUnion Z m)) (fun y hy => hf y (mem_iUnion_of_mem m hy))
      x hm
  exists_covForm_eq {A a} hA ha h0 := by
    choose f hf using fun m => (h m).exists_covForm_eq (hA.mono (subset_iUnion Z m)) ha
      fun i j x hx => h0 i j x (mem_iUnion_of_mem m hx)
    obtain ⟨g, hg⟩ := exists_eventuallyEq_iUnion (fun m => (h m).isOpen) hd f
    refine ⟨g, fun x hx => ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2, h3⟩ := hf m x hm
    exact ⟨h1.congr_of_eventuallyEq (hg m x hm), (hg m x hm).self_of_nhds ▸ h2,
      (covForm_congr rfl (hg m x hm)).trans h3⟩

end QuaternionBundle

end FurtherProofs.Orbifold
