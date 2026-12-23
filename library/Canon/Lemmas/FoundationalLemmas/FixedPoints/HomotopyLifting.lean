import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint
import Canon.Topology.Category.DeltaGenerated.Quillen.Deform
import Canon.Topology.Category.DeltaGenerated.Quillen.FibreLoops
import Canon.AlgebraicTopology.LoopSpace.Recognition

/-!
# Weak homotopy equivalences lift against cubes up to homotopy

Replace `f : X → Y` by the space of points of `X` with a path ending at their image, mapped to
the start of the path.  This is a Serre fibration, weakly equivalent to `f`, so it has fillers
against the boundary of every cube when `f` is a weak homotopy equivalence.  A filler is a lift of
a map of the cube up to a homotopy prescribed on the boundary.

## Main results

* `FoundationalLemmas.FixedPoints.LiftsUpToHomotopy`: lifting up to a homotopy prescribed on a
  subset.
* `FoundationalLemmas.FixedPoints.liftsUpToHomotopy_cube`: the property for a cube and its
  boundary.
-/

open Set Topology DeltaGeneratedQuillen unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace FoundationalLemmas.FixedPoints

universe u v w

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `f` lifts maps out of `K` relative to `A` up to homotopy: for `a : A → X`, `b : K → Y` and a
homotopy `h` from `f ∘ a` to `b` on `A` there are an extension `c` of `a` and a homotopy from
`f ∘ c` to `b` that extends `h`. -/
def LiftsUpToHomotopy (f : C(X, Y)) (K : Type v) [TopologicalSpace K] (A : Set K) : Prop :=
  ∀ (a : C(A, X)) (b : C(K, Y)) (h : C(A × I, Y)), (∀ z, h (z, 0) = f (a z)) →
    (∀ z : A, h (z, 1) = b z) →
    ∃ (c : C(K, X)) (Γ : C(K × I, Y)), (∀ z : A, c z = a z) ∧ (∀ k, Γ (k, 0) = f (c k)) ∧
      (∀ k, Γ (k, 1) = b k) ∧ ∀ (z : A) (t : I), Γ (z, t) = h (z, t)

/-- Lifting up to homotopy passes along a homeomorphism of pairs. -/
theorem LiftsUpToHomotopy.of_homeomorph {f : C(X, Y)} {K : Type v} [TopologicalSpace K]
    {K' : Type w} [TopologicalSpace K'] {A : Set K} {A' : Set K'} (e : K ≃ₜ K')
    (hA : ∀ x, x ∈ A ↔ e x ∈ A') (hl : LiftsUpToHomotopy f K' A') :
    LiftsUpToHomotopy f K A := fun a b h h0 h1 => by
  have hmem : ∀ y : A', e.symm y.1 ∈ A := fun y =>
    (hA _).2 (by rw [e.apply_symm_apply]; exact y.2)
  let back : C(A', A) := ⟨fun y => ⟨e.symm y.1, hmem y⟩, by fun_prop⟩
  have hback : ∀ z : A, back ⟨e z, (hA z).1 z.2⟩ = z := fun z =>
    Subtype.ext (e.symm_apply_apply z)
  obtain ⟨c, Γ, hc, hΓ0, hΓ1, hΓ⟩ := hl (a.comp back) (b.comp e.symm)
    (h.comp (back.prodMap (ContinuousMap.id I))) (fun _ => h0 _) (fun _ => h1 _)
  exact ⟨c.comp e, Γ.comp ((e : C(K, K')).prodMap (ContinuousMap.id I)),
    fun z => (hc ⟨_, (hA z).1 z.2⟩).trans (congrArg a (hback z)), fun _ => hΓ0 _,
    fun k => (hΓ1 _).trans (congrArg b (e.symm_apply_apply k)),
    fun z t => (hΓ ⟨_, (hA z).1 z.2⟩ t).trans (congrArg (fun w => h (w, t)) (hback z))⟩

/-- A weak homotopy equivalence is bijective on path components and homotopy groups, in the form
the fibration lemmas use. -/
theorem isPiBijective_of_isWeakHomotopyEquiv {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) :
    IsPiBijective f := by
  have h0 : f.onPathComponents = pi0Map f := funext fun z => by
    induction z using ZerothHomotopy.rec
    rfl
  have hn : ∀ n x, f.onHomotopyGroup (Fin n) x = piMap f rfl n := fun n x => funext fun z => by
    induction z using Quotient.inductionOn'
    rfl
  exact ⟨h0 ▸ hf.1, fun n x => hn n x ▸ hf.2 n x⟩

/-- The start of the paths that end in the image of a weak homotopy equivalence is bijective on
path components and homotopy groups. -/
theorem isPiBijective_endPathsStart {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) :
    IsPiBijective (endPathsStart f) := by
  let i : C(X, EndPaths f) := ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩
  let r : C(EndPaths f, X) := ⟨fun p => p.1.1, by fun_prop⟩
  let Φ : C((EndPaths f × I) × I, Y) := ⟨fun q => q.1.1.1.2 (max q.2 q.1.2), by fun_prop⟩
  let F : C(EndPaths f × I, EndPaths f) := ⟨fun q => ⟨(q.1.1.1, Φ.curry q), by
      change q.1.1.2 (max 1 q.2) = f q.1.1.1
      rw [max_eq_left le_one']
      exact q.1.2⟩, by fun_prop⟩
  have hi : IsPiBijective i := bijective_of_deformation i r (fun _ => rfl) F
    (fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
      change p.1.2 (max t 0) = p.1.2 t
      rw [max_eq_left nonneg'])))
    (fun p => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => by
      change p.1.2 (max t 1) = f p.1.1
      rw [max_eq_right le_one']
      exact p.2)))
    (fun _ _ => rfl)
  exact isPiBijective_of_precomp hi (isPiBijective_of_isWeakHomotopyEquiv hf)

/-- **A weak homotopy equivalence lifts against cubes up to homotopy.** -/
theorem liftsUpToHomotopy_cube {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (n : ℕ) :
    LiftsUpToHomotopy f (Fin n → I) (Cube.boundary (Fin n)) := fun a b h h0 h1 => by
  obtain ⟨hp0, hpn⟩ := isPiBijective_endPathsStart hf
  let h' : C(Cube.boundary (Fin n) × I, Y) := ⟨fun q => h (q.1, σ q.2), by fun_prop⟩
  let a' : C(Cube.boundary (Fin n), EndPaths f) := ⟨fun z => ⟨(a z, h'.curry z), by
      change h (z, σ 1) = f (a z)
      rw [symm_one, h0]⟩, by fun_prop⟩
  obtain ⟨L, hLa, hLb⟩ := hasCubeLifts_of_bijective (isSerreFibration_endPathsStart f) hp0.2 hpn
    n a' b fun z => by
      change b z = h (z, σ 0)
      rw [symm_zero, h1]
  refine ⟨⟨fun k => (L k).1.1, by fun_prop⟩, ⟨fun q => (L q.1).1.2 (σ q.2), by fun_prop⟩,
    fun z => congrArg (fun p : EndPaths f => p.1.1) (hLa z), fun k => ?_, fun k => ?_,
    fun z t => ?_⟩
  · change (L k).1.2 (σ 0) = f (L k).1.1
    rw [symm_zero]
    exact (L k).2
  · change (L k).1.2 (σ 1) = b k
    rw [symm_one]
    exact DFunLike.congr_fun hLb k
  · change (L z.1).1.2 (σ t) = h (z, t)
    rw [hLa z]
    change h (z, σ (σ t)) = h (z, t)
    rw [symm_symm]

end FoundationalLemmas.FixedPoints
