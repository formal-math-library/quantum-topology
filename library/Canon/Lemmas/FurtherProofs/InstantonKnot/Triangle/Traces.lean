/-
The three bordisms of a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Fillings

/-!
# The traces of a surgery triangle

The three manifolds of a surgery triangle are levels of one closed four-manifold.  The parts between
them are bordisms.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTriangle`: slices which are the manifolds of a surgery triangle.
* `FurtherProofs.InstantonKnot.IsTriangle.IsTrace`: its three bordisms.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.exists_isTrace`: they exist.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit Join

/-- The slices `N` are the manifolds of a surgery triangle, by the maps `ψ` off the cores `τ'`. -/
structure IsTriangle (N : Fin 3 → FloerSlice) (κ : ℝ × ℂ → (N 0).Space)
    (f : (N 0).Space → (N 1).Space) (ν : ℝ × ℂ → (N 1).Space) (f' : (N 0).Space → (N 2).Space)
    (ν' : ℝ × ℂ → (N 2).Space) (hτ : IsTube (unroll κ))
    (ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞)
    (τ' : ∀ k, Circle × ℂ → (N k).Space) : Prop where
  fst : (N 0).marked.IsSurgery (N 1).marked κ f ν
  snd : (N 0).marked.IsSurgery (N 2).marked (turnedTube κ 1) f' ν'
  curve_fst : (N 1).marked.curve = f '' (N 0).marked.curve ∪ range fun s : ℝ => ν (s, 1 / 2)
  curve_snd : (N 2).marked.curve = f' '' (N 0).marked.curve
  isFilling (k : Fin 3) : IsFilling k (unroll κ) (ψ k) (τ' k)
  eq_zero : ∀ y ∈ hτ.exterior, ψ 0 y = y
  eq_one : ∀ y ∈ hτ.exterior, ψ 1 y = f y
  eq_two : ∀ y ∈ hτ.exterior, ψ 2 y = f' y

namespace IsTriangle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space}

/-- The three bordisms of the triangle. -/
structure IsTrace (h : IsTriangle N κ f ν f' ν' hτ ψ τ')
    {T : MetricFrame (𝓡 4) (Circuit hτ) 4} (F : QuaternionBundle T)
    (W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)) : Prop where
  preconnectedSpace (i : Fin 3) : PreconnectedSpace (W i).Space
  exists_isEmbedded (i : Fin 3) : ∃ j, (W i).IsEmbedded F (between hτ i (i + 1))
    (fun _ => earlyEnd (neck hτ (h.isFilling i)))
    (fun _ => lateEnd (neck hτ (h.isFilling (i + 1)))) j

/-- **The bordisms of the triangle exist.** -/
theorem exists_isTrace (h : IsTriangle N κ f ν f' ν' hτ ψ τ')
    {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T}
    (hF : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (neck hτ (h.isFilling k))) :
    ∃ W, h.IsTrace F W := by
  have hi (i : Fin 3) : clock (i + 1) = clock ((i + 1 : Fin 3) : ℕ) :=
    clock_eq_clock_iff.2 ⟨((i + 1) / 3 : ℕ), by
      exact_mod_cast (Nat.mod_add_div' (i + 1) 3).symm⟩
  choose W j hW hj using fun i : Fin 3 => exists_isEmbedded_between (a := i) (b := i + 1) le_rfl
    (by linarith) (isNeckAt_neck (h.isFilling i) rfl) (isNeckAt_neck (h.isFilling (i + 1)) (hi i))
    (hF i) (hF (i + 1))
  exact ⟨W, hW, fun i => ⟨j i, hj i⟩⟩

end IsTriangle

end FurtherProofs.InstantonKnot
