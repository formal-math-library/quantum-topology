/-
The local systems given by a cochain which counts the turns about a set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkedTriangulation

/-!
# Local systems from turns

Let a cochain `c` modulo two count the turns about a set, and let its coboundary be `ε` times the
cup product of two winding cochains.  If `ε = 0` then `(-1) ^ c` is a local system of signs off the
set with the unit `-1` along each small circle about it.  If `ε = 1` then `c` and the two winding
cochains are the cochains of a system with anticommuting monodromies.

## Main definitions

* `HandleCalculus.Gompf.IsTurnCochain.signTwist`: the system of signs.

## Main results

* `HandleCalculus.Gompf.IsTurnCochain.signTwist_val`: its unit along a small circle.
* `HandleCalculus.Gompf.IsTurnCochain.isAnticommuting`: the other case.
-/

open Set Topology
open Canon (SingularSimplex EdgeTwist subtypeInclusion)
open HandleCalculus.Wall (ClosedFour)
open Published2.Links.LocalCoefficients (edgeTwist_ext)

noncomputable section

namespace HandleCalculus.Gompf

/-- A simplex of a part of a space has its range in the part. -/
theorem range_subtypeInclusion_comp {X : Type} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (σ : SingularSimplex A k) : range ((subtypeInclusion A).comp σ) ⊆ A :=
  range_subset_iff.2 fun t => (σ t).2

namespace IsTurnCochain

section

variable {X : Type} [TopologicalSpace X] {P V : Set X} {u v : C(V, Circle)} {ε : ZMod 2}
  {c : SingularSimplex X 1 → ZMod 2}

/-- The cochain is one along a small circle about the set. -/
theorem eq_one (h : IsTurnCochain P u v ε c) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : E × ℂ → X} (hj : IsOpenEmbedding j) (hV : range j ⊆ V) (hP : ∀ p, j p ∈ P ↔ p.2 = 0)
    {γ : SingularSimplex ↥(V \ P) 1} {p : E × ℂ}
    (hγ : ∀ t, (γ t : X) = j (p.1, p.2 * Circle.exp (2 * Real.pi * t 1))) :
    c ((subtypeInclusion (V \ P)).comp γ) = 1 := by
  have h1 := h.turn (j := ⟨j, hj.continuous⟩) hj hV hP (p := p) fun h0 =>
    (γ (Canon.simplexVertex 0)).2.2 (by rw [hγ, h0, zero_mul]; exact (hP _).2 rfl)
  rw [← h1]
  exact congrArg c (ContinuousMap.ext hγ)

/-- **The system of signs** off a set about which a cocycle modulo two counts the turns. -/
def signTwist (h : IsTurnCochain P u v 0 c) (R : Type) [CommRing R] : EdgeTwist ↥(V \ P) R where
  val e := signUnit R (c ((subtypeInclusion (V \ P)).comp e))
  val_face_one σ := by
    have h1 := h.face_one _ (range_subtypeInclusion_comp σ)
    rw [zero_mul, add_zero] at h1
    exact (congrArg (signUnit R) h1).trans (signUnit_add _ _)

/-- The system of signs is its own inverse. -/
theorem signTwist_inv (h : IsTurnCochain P u v 0 c) (R : Type) [CommRing R] :
    (h.signTwist R).inv = h.signTwist R :=
  edgeTwist_ext fun _ => signUnit_inv _

/-- Along a small circle about the set the unit of the system of signs is `-1`. -/
theorem signTwist_val (h : IsTurnCochain P u v 0 c) (R : Type) [CommRing R] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j : E × ℂ → X} (hj : IsOpenEmbedding j)
    (hV : range j ⊆ V) (hP : ∀ p, j p ∈ P ↔ p.2 = 0) {γ : SingularSimplex ↥(V \ P) 1} {p : E × ℂ}
    (hγ : ∀ t, (γ t : X) = j (p.1, p.2 * Circle.exp (2 * Real.pi * t 1))) :
    (h.signTwist R).val γ = -1 :=
  (congrArg (signUnit R) (h.eq_one hj hV hP hγ)).trans signUnit_one

/-- **The cochains of a system with anticommuting monodromies** off the set. -/
theorem isAnticommuting (h : IsTurnCochain P u v 1 c) :
    IsAnticommuting (winding (u.comp (.inclusion sdiff_subset)))
      (winding (v.comp (.inclusion sdiff_subset)))
      fun e : SingularSimplex ↥(V \ P) 1 => c ((subtypeInclusion (V \ P)).comp e) := by
  refine ⟨winding_face _, winding_face _, fun σ => ?_⟩
  have h1 := h.face_one _ (range_subtypeInclusion_comp σ)
  rw [one_mul] at h1
  have h2 : ∀ (w : C(V, Circle)) (e : SingularSimplex ↥(V \ P) 1), windingOn w
      ((subtypeInclusion (V \ P)).comp e) = winding (w.comp (.inclusion sdiff_subset)) e :=
    fun w e => (windingOn_comp_inclusion sdiff_subset w (range_subtypeInclusion_comp e)).symm.trans
      (windingOn_comp _ e)
  refine h1.trans (congrArg _ ?_)
  rw [← h2, ← h2]
  rfl

end

end IsTurnCochain

end HandleCalculus.Gompf
