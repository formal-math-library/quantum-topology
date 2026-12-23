import Canon.Models.WeakEquivalence.Defs
import Canon.Published2.RelativeLifting

/-!
# The homotopy extension and lifting property of a pair

The proofs state the homotopy extension and lifting property for a pair of a space and a subset of
it, with homotopies as maps on products with the interval. These are the official properties for the
inclusion of the subset, for all pairs and all maps. The part of the boundary of a cube that the
proofs use is the official open box, when a point of a cube is read as its first coordinate and the
others.

## Main results

* `help_iff`: lifts up to a homotopy relative to the subset.
* `helpHomotopy_iff`: lifts with a prescribed homotopy on the subset.
* `cubeJ_eq`: the open box.
-/

open unitInterval Published2.RelativeLifting

namespace Published2.Links.RelativeLifting

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- The lifting property of the proofs for a pair `(K, A)` is the official one for the inclusion of
`A` in `K`. -/
theorem help_iff (f : C(X, Y)) (A : Set K) :
    WeakEquivalence.Help f K A ↔
      LiftsUpToHomotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(A, K)) f := by
  have hA : Set.range (⟨Subtype.val, continuous_subtype_val⟩ : C(A, K)) = A := Subtype.range_coe
  constructor
  · intro h b a e
    obtain ⟨c, hc, hr⟩ := h a b fun z => (DFunLike.congr_fun e z).symm
    exact ⟨c, ContinuousMap.ext hc, hA.symm ▸ hr.symm⟩
  · intro h a b e
    obtain ⟨c, hc, hr⟩ := h b a (ContinuousMap.ext fun z => (e z).symm)
    exact ⟨c, DFunLike.congr_fun hc, (hA ▸ hr).symm⟩

/-- The lifting property of the proofs for a pair `(K, A)` with a prescribed homotopy on `A` is the
official homotopy extension and lifting property for the inclusion of `A` in `K`. -/
theorem helpHomotopy_iff (f : C(X, Y)) (A : Set K) :
    WeakEquivalence.HelpHomotopy f K A ↔
      HasHELP (⟨Subtype.val, continuous_subtype_val⟩ : C(A, K)) f := by
  constructor
  · intro H b a h
    obtain ⟨c, Γ, hc, h0, h1, hh⟩ := H a b ⟨fun p => h (σ p.2, p.1), by fun_prop⟩
      (fun z => by simp) fun z => by simp
    exact ⟨c, ⟨⟨fun p => Γ (p.2, σ p.1), by fun_prop⟩, fun k => by simp [h1],
      fun k => by simp [h0]⟩, ContinuousMap.ext hc, fun t z => (hh z (σ t)).trans (by simp)⟩
  · intro H a b h h0 h1
    obtain ⟨c, Γ, hc, hh⟩ := H b a ⟨⟨fun p => h (p.2, σ p.1), by fun_prop⟩, fun z => by simp [h1],
      fun z => by simp [h0]⟩
    exact ⟨c, ⟨fun p => Γ (σ p.2, p.1), by fun_prop⟩, DFunLike.congr_fun hc, fun k => by simp,
      fun k => by simp, fun z t =>
        (hh (σ t) z).trans (congrArg (fun s => h (z, s)) (unitInterval.symm_symm t))⟩

/-- The part of the boundary of the cube that the proofs use is the official open box: the first
coordinate of a point is `0`, or one of the others is `0` or `1`. -/
theorem cubeJ_eq (n : ℕ) :
    WeakEquivalence.cubeJ n = (fun y => (y 0, fun j => y j.succ)) ⁻¹' openBox (Fin n) :=
  rfl

end Published2.Links.RelativeLifting
