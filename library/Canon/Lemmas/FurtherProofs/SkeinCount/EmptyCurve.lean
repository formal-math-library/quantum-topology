/-
The empty curve in a skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# The empty curve

The empty curve is holomorphic for every almost complex structure, and its boundary is the empty
link.

## Main results

* `SkeinCount.isBoundaryLink_iff_of_isEmpty`: its boundary.
* `SkeinCount.eventually_isEmpty_approach`: the curves near it are empty.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

section BareMap

variable {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}

/-- The empty curve. -/
def BareMap.empty (L : Set X) : BareMap L :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := .empty _ _
  { carrier := Empty
    borderedRiemannSurface :=
      { toIsManifold := .empty _, t2 := fun p => p.elim, isHolomorphicInside := fun _ h => h.elim }
    toFun := Empty.elim
    continuous_toFun := continuous_of_const fun p => p.elim
    mapsTo_boundary := fun p => p.elim
    isBare := fun p => p.elim }

instance : IsEmpty (BareMap.empty L).carrier := inferInstanceAs (IsEmpty Empty)

/-- Empty curves are isomorphic. -/
theorem BareMap.isIsomorphic_of_isEmpty [IsEmpty u.carrier] [IsEmpty v.carrier] :
    u.IsIsomorphic v :=
  ⟨⟨Equiv.equivOfIsEmpty _ _, fun p => isEmptyElim p, fun p => isEmptyElim p⟩,
    ⟨⟨continuous_of_const fun p => isEmptyElim p, fun e _ _ _ z _ =>
      isEmptyElim (e.symm (EuclideanHalfSpace.ofComplex z))⟩,
    ⟨continuous_of_const fun p => isEmptyElim p, fun e _ _ _ z _ =>
      isEmptyElim (e.symm (EuclideanHalfSpace.ofComplex z))⟩⟩, funext fun p => isEmptyElim p⟩

/-- Bare maps near the empty one are empty. -/
theorem eventually_isEmpty_approach [IsEmpty u.carrier] (P : Finset u.carrier) :
    ∀ᶠ q in u.approach P, IsEmpty q.1.carrier := by
  filter_upwards [BareMap.eventually_isCloseOff (P := P) isOpen_empty (fun p => isEmptyElim p)
    isOpen_univ (fun _ => mem_univ _) one_pos] with q hq
  refine ⟨fun p => ?_⟩
  obtain ⟨a, -, -⟩ := hq.2.2 p fun ⟨a, _⟩ => isEmptyElim a
  exact isEmptyElim a

end BareMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The empty bare map is holomorphic. -/
theorem isHolomorphic_of_isEmpty {L : Set X} {u : BareMap L} [IsEmpty u.carrier]
    (J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    u.IsHolomorphic J' :=
  ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩

/-- A framed link that bounds the empty curve is empty. -/
theorem isBoundaryLink_iff_of_isEmpty {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [IsEmpty S] {Y : Type}
    {u : S → Y}
    {F : Set ℂ} {i : thickening F → Y} {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    {D : Homfly.ClosedLink F} :
    IsBoundaryLink i v u D ↔ D = Homfly.ClosedLink.empty F := by
  constructor
  · rintro ⟨γ, -⟩
    obtain ⟨⟨m, n, f, g⟩, h⟩ := D
    obtain rfl : n = 0 := by
      by_contra hn
      exact isEmptyElim (γ ⟨0, Nat.pos_of_ne_zero hn⟩ 0)
    obtain rfl : m = 0 := by
      have h0 := h.2.2.2.2.2.2.2.1
      rw [image_empty, range_eq_empty_iff] at h0
      by_contra hm
      exact h0.elim ⟨0, Nat.pos_of_ne_zero hm⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
      (funext fun j => j.elim0) (funext fun j => j.elim0))))))
  · rintro rfl
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun p => isEmptyElim p,
      fun j => j.elim0⟩

end SkeinCount
