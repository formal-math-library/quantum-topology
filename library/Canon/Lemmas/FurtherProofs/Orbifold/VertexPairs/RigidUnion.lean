/-
Unions of parts of an orbifold over which flat connections are rigid.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticTransforms

/-!
# Unions of rigid parts

Let flat connections be rigid over two open parts of an orbifold and over their intersection.  Then
they are rigid over the union.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsRigidOver.union`
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {S S' : Set X}

theorem IsFlatOver.mono (hA : F.IsFlatOver S' A) (h : S ⊆ S') : F.IsFlatOver S A :=
  ⟨hA.1, fun i j x hx => hA.2 i j x (h hx)⟩

/-- **Unions of rigid parts** whose intersection is rigid. -/
theorem IsRigidOver.union [I.Boundaryless] (h : F.IsRigidOver S) (h' : F.IsRigidOver S')
    (hi : F.IsRigidOver (S ∩ S')) : F.IsRigidOver (S ∪ S') := by
  classical
  -- functions on the union
  have key {V : Type _} {f g : X → V} (hfg : ∀ x ∈ S ∩ S', f x = g x) :
      ∃ u : X → V, (∀ x ∈ S, u =ᶠ[𝓝 x] f) ∧ ∀ x ∈ S', u =ᶠ[𝓝 x] g := by
    refine ⟨S.piecewise f g, fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [h.isOpen.mem_nhds hx] with y hy using S.piecewise_eq_of_mem _ _ hy
    · filter_upwards [h'.isOpen.mem_nhds hx] with y hy
      by_cases hyS : y ∈ S
      · exact (S.piecewise_eq_of_mem _ _ hyS).trans (hfg y ⟨hyS, hy⟩)
      · exact S.piecewise_eq_of_notMem _ _ hyS
  refine ⟨h.isOpen.union h'.isOpen, h.nonempty.mono subset_union_left, fun {A B} hA hB => ?_,
    fun {A f} hA hf => ?_, fun {A a} hA ha hd => ?_⟩
  · obtain ⟨f, hf⟩ := h.exists_isTransformOver (hA.mono subset_union_left)
      (hB.mono subset_union_left)
    obtain ⟨g, hg, hfg⟩ : ∃ g, F.IsTransformOver S' g A B ∧ ∀ x ∈ S ∩ S', f x = g x := by
      obtain ⟨g, hg⟩ := h'.exists_isTransformOver (hA.mono subset_union_right)
        (hB.mono subset_union_right)
      obtain h1 | h1 := (hf.mono inter_subset_left).eq_or_eq_neg hi
        (hA.mono (inter_subset_left.trans subset_union_left)) (hg.mono inter_subset_right)
      exacts [⟨g, hg, h1⟩, ⟨_, hg.neg, h1⟩]
    obtain ⟨u, hu, hu'⟩ := key hfg
    exact ⟨u, fun x hx => hx.elim (hf.congr hu x) (hg.congr hu' x)⟩
  · obtain ⟨r, hr⟩ := h.exists_eq_const (hA.mono subset_union_left) fun x hx => hf x (.inl hx)
    obtain ⟨r', hr'⟩ := h'.exists_eq_const (hA.mono subset_union_right) fun x hx => hf x (.inr hx)
    obtain ⟨y, hy, hy'⟩ := hi.nonempty
    have h1 : (r : ℍ[ℝ]) = r' := (hr y hy).symm.trans (hr' y hy')
    exact ⟨r, fun x hx => hx.elim (hr x) fun hx => (hr' x hx).trans h1.symm⟩
  · obtain ⟨f, hf⟩ := h.exists_covForm_eq (hA.mono subset_union_left) ha fun i j x hx =>
      hd i j x (.inl hx)
    obtain ⟨g, hg⟩ := h'.exists_covForm_eq (hA.mono subset_union_right) ha fun i j x hx =>
      hd i j x (.inr hx)
    obtain ⟨u, hu, hu'⟩ := key fun x hx => hi.eq_of_covForm_eq
      (hA.mono (inter_subset_left.trans subset_union_left)) (fun x hx => hf x hx.1)
        (fun x hx => hg x hx.2) hx
    have h1 {S : Set X} {f : X → ℍ[ℝ]} (hf : ∀ x ∈ S, F.IsSmoothAt f x ∧ (f x).re = 0 ∧
        F.covForm A f x = a x) (hu : ∀ x ∈ S, u =ᶠ[𝓝 x] f) (x : X) (hx : x ∈ S) :
        F.IsSmoothAt u x ∧ (u x).re = 0 ∧ F.covForm A u x = a x := by
      obtain ⟨h1, h2, h3⟩ := hf x hx
      refine ⟨h1.congr_of_eventuallyEq (hu x hx), (hu x hx).self_of_nhds ▸ h2,
        h3 ▸ PiLp.ext fun i => ?_⟩
      rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq (hu x hx),
        (hu x hx).self_of_nhds]
    exact ⟨u, fun x hx => hx.elim (h1 hf hu x) (h1 hg hu' x)⟩

end FurtherProofs.Orbifold.QuaternionBundle
