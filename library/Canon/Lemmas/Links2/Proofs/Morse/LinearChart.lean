/-
Linear charts of vector fields: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Morse.GradientLike
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.OfMorse

/-!
# Linear charts of vector fields

On manifolds modelled on `ℝⁿ` the linear charts of the proofs are the official ones.  The proofs
allow an index larger than the dimension in a linear chart; it stands for the dimension.  The flows
with linear zeros that the proofs make from gradient-like fields are, among all flows with linear
zeros, those whose field is gradient-like in the official sense.

## Main results

* `Published2.Links.Morse.isLinearChart_iff`: linear charts.
* `Published2.Links.Morse.exists_linearZeroFlow_eq_iff`: flows of gradient-like fields.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}

/-- The linear charts of index `i` of the proofs are the official linear charts of index `i`, or of
index `n` if `i` is larger than the dimension `n`. -/
theorem isLinearChart_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} :
    Canon.IsLinearChart X p i φ ↔ Published2.Morse.IsLinearChart (𝓡 n) X p (min i n) φ := by
  have key : ∀ v w : EuclideanSpace ℝ (Fin n),
      (∀ l, w l = Canon.morseSign i l * v l) ↔ w = Published2.Morse.standardField (min i n) v :=
    fun v w => by
      rw [PiLp.ext_iff]
      refine forall_congr' fun l => ?_
      simp only [Canon.morseSign, Published2.Morse.standardField, lt_min_iff, l.2, and_true]
      split_ifs <;> simp
  refine ⟨fun h => ⟨isCentredChart_iff.2 ⟨h.mem_atlas, h.mem_source, h.map_center⟩,
    min_le_right _ _, fun x hx => (key _ _).1 (h.differential_apply x hx)⟩, fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := isCentredChart_iff.1 h.toIsCentredChart
  exact ⟨h1, h2, h3, fun x hx => (key _ _).2 (h.mfderiv_apply x hx)⟩

/-- The proofs make a flow with linear zeros from a gradient-like field of a Morse function on a
closed three-manifold.  The flows with linear zeros that arise in this way from the function `f` are
those whose field is gradient-like for `f` in the official sense. -/
theorem exists_linearZeroFlow_eq_iff {M : Canon.ClosedOrientedManifold 3} {f : M.carrier → ℝ}
    (hf : Canon.IsMorseFunction (𝓡 3) f) (G : Canon.LinearZeroFlow M) :
    (∃ h : Canon.IsGradientLike f G.field, h.linearZeroFlow hf G.isFlow = G) ↔
      Published2.Morse.IsGradientLike (𝓡 3) f G.field := by
  rw [isGradientLike_iff]
  refine ⟨fun ⟨h, _⟩ => ⟨hf.1, h⟩, fun ⟨_, h⟩ => ⟨h, ?_⟩⟩
  have hz : (h.linearZeroFlow hf G.isFlow).zeros = G.zeros := by
    ext i p
    rw [h.mem_linearZeroFlow_zeros hf G.isFlow]
    refine ⟨fun hp => ?_, G.isLinearZero i p⟩
    obtain ⟨φ, hφ⟩ := Canon.IsLinearZero.exists_chart hp
    obtain ⟨j, hj⟩ := G.exists_mem_zeros p ((hφ.eq_zero_iff hφ.mem_source).2 rfl)
    exact Canon.IsLinearZero.unique hp (G.isLinearZero j p hj) ▸ hj
  cases G
  exact (Canon.LinearZeroFlow.mk.injEq ..).mpr ⟨rfl, rfl, hz⟩

end Published2.Links.Morse
