/-
Lemmas only: split functions without jumps across one family.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension

/-!
# Functions without jumps across a family

An integer-valued function that splits along a family of circles and two further families, and does
not jump across the third of them, agrees off the circles with one that splits along the first two.

## Main results

* `FloerAnalysis.exists_isSplit_of_hasJump_zero`: the extension.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **Extension across a family.**  A function that splits along `A` and the union of `B` and the
family `c`, and does not jump across the circles of `c`, is off them one that splits along `A` and
`B`. -/
theorem exists_isSplit_of_hasJump_zero {A B : Set S} (hA : IsClosed A) (hB : IsClosed B)
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) (hABC : ∀ p ∈ A, p ∈ B → p ∉ circleSet c)
    {h : S → ℤ} (hh : IsSplit A (B ∪ circleSet c) h)
    (hjump : ∀ l θ, c l (Circle.exp θ) ∉ A ∪ B → HasJump h (c l) θ 0) :
    ∃ g : S → ℤ, IsSplit A B g ∧ ∀ x ∉ A ∪ B ∪ circleSet c, g x = h x := by
  set C := A ∪ B ∪ circleSet c with hCdef
  have hcc : IsClosed (circleSet c) := isClosed_iUnion_of_finite fun i => hc.isClosed_range i
  have hCc : IsClosed C := (hA.union hB).union hcc
  have hcont : ContinuousOn h Cᶜ := hh.continuousOn.mono fun x hx hm => hx <| by
    rcases hm with hm | hm | hm
    exacts [Or.inl (Or.inl hm), Or.inl (Or.inr hm), Or.inr hm]
  have hloc : ∀ u ∈ (A ∪ B)ᶜ, u ∈ closure Cᶜ ∧ ∃ l, ∀ᶠ y in 𝓝 u, y ∈ Cᶜ → h y = l := by
    intro u hu
    by_cases huc : u ∈ circleSet c
    · obtain ⟨l, v, rfl⟩ := mem_iUnion.1 huc
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      exact HS.exists_eventually_eq_of_hasJump_zero hCc
        (fun x hx y hy => eq_of_continuousOn_of_isPreconnected hcont
          isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hy
          (mem_connectedComponentIn hx))
        hc (hA.union hB) subset_union_right (fun x hx => hx.elim Or.inr Or.inl) hu (hjump l θ hu)
    · have huC : u ∈ Cᶜ := fun hm => hm.elim hu huc
      exact ⟨subset_closure huC, h u, (Surgery.eventually_eq_of_continuousOn hCc.isOpen_compl hcont
        huC).mono fun _ hy _ => hy⟩
  choose! hcl l hl using hloc
  have hlim : ∀ u ∈ (A ∪ B)ᶜ, Tendsto h (𝓝[Cᶜ] u) (𝓝 (l u)) := fun u hu =>
    tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 (hl u hu)).mono fun _ h => h.symm)
  set g := extendFrom Cᶜ h
  have hgc : ContinuousOn g (A ∪ B)ᶜ := continuousOn_extendFrom hcl fun u hu => ⟨_, hlim u hu⟩
  have hgC : ∀ x, x ∉ C → g x = h x := fun x hx => extendFrom_eq (subset_closure hx) (hcont x hx)
  refine ⟨g, fun p => ?_, hgC⟩
  by_cases hpa : p ∈ A
  swap
  · exact ⟨Aᶜ, hA.isOpen_compl, hpa, 0, g, continuousOn_const,
      hgc.mono fun x hx hm => hm.elim hx.1 hx.2, fun x _ => (zero_add _).symm⟩
  by_cases hpb : p ∈ B
  swap
  · exact ⟨Bᶜ, hB.isOpen_compl, hpb, g, 0, hgc.mono fun x hx hm => hm.elim hx.2 hx.1,
      continuousOn_const, fun x _ => (add_zero _).symm⟩
  obtain ⟨U, hU, hpU, u, v, hu, hv, huv⟩ := hh p
  refine ⟨U \ circleSet c, hU.sdiff hcc, ⟨hpU, hABC p hpa hpb⟩, u, v,
    hu.mono fun x hx => ⟨hx.1.1, hx.2⟩,
    hv.mono fun x hx => ⟨hx.1.1, fun hm => hm.elim hx.2 hx.1.2⟩, fun x hx => ?_⟩
  rw [hgC x fun hm => hm.elim hx.2 hx.1.2, huv x ⟨hx.1.1, fun hm => ?_⟩]
  rcases hm with hm | hm | hm
  exacts [hx.2 (Or.inl hm), hx.2 (Or.inr hm), hx.1.2 hm]

end FloerAnalysis

end
