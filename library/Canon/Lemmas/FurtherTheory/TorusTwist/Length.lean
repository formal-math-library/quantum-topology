/-
The length of the meridian of the once-punctured torus in lambda lengths.
-/
import Canon.Lemmas.FurtherTheory.TorusTwist.Square
import Canon.Lemmas.FurtherTheory.TorusTwist.Traces
import Canon.Lemmas.FurtherTheory.TorusTwistFormula
import Canon.Lemmas.Teichmuller.Penner.LambdaAnalytic
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# The length of the meridian

With lambda lengths `a`, `b`, `c` of the three arcs of the triangulated once-punctured torus, the
meridian has `cosh (ℓ / 2) = (a² + b² + c²) / (2 b c)`.

## Main statements

* `FurtherTheory.lengthFunction_meridian`: this closed form.
-/

open Topology Filter Set FareySet FareySet.IdealTriangulation Teichmuller Teichmuller.Penner
  FareySet.Developing
open scoped MatrixGroups

noncomputable section

open Surface.IdealTriangulation (puncturedTorus)

namespace FurtherTheory

open TorusTwist

/-- **The length of the meridian.** -/
theorem lengthFunction_meridian {Sbar : Type*} [TopologicalSpace Sbar]
    {ι : Surface.puncturedTorus → Sbar} {gg nn : ℕ} (hS : Surface.IsPuncturedSurface ι gg nn)
    {d : C(Circle, Surface.puncturedTorus)}
    (hmer : ∀ z, (d z : Circle × Circle) = (z, Circle.exp Real.pi)) (z : DecoratedSpace ι) :
    FiniteAreaSpace.lengthFunction d z.forget = torusLength
      (fun e => Real.exp (DecoratedSpace.signedLength z (puncturedTorus.edgeSet e) / 2)) := by
  have : T2Space Surface.puncturedTorus := hS.isOfType.t2Space
  have : ConnectedSpace Surface.puncturedTorus := hS.isOfType.connectedSpace
  obtain ⟨G, C, E, _, _, _, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
      exists_marking_of_connected puncturedTorus
  obtain ⟨B₀⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨Q, A, B, v, x, y, w, hQ, s1, s2, ⟨e0, e1, e2⟩, e3, e4⟩ := exists_isSquareLift hπ hL
  obtain ⟨l, hl, hl1, -⟩ := exists_meridian_lift T hQ hmer
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ d, sbtw a d b := fun a b h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  set lam : Fin 3 → ℝ :=
      fun e => Real.exp (DecoratedSpace.signedLength z (puncturedTorus.edgeSet e) / 2)
  have hlam : ∀ e, 0 < lam e := fun e => Real.exp_pos _
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength (j := ι) hS T hπ hL B₀
    (lam := fun e => ⟨lam e, hlam e⟩) (x := z) fun e => rfl
  change IsVectorModel T ι (pennerVec T lam B₀) Φ z at hx
  set u := pennerVec T lam B₀
  have hu : ∀ a b d, sbtw a d b → 0 < vecDet3 (u a) (u d) (u b) := fun a b d h =>
    vecDet3_pos_of_sbtw (fun a b d he hd => vecDet3_pennerVec_pos T hlam B₀ he hd) h
  have habs : ∀ {a b : C} {i : Fin 3}, T.label s(a, b) = some i →
      |vecDet (u a) (u b)| = lam i := fun h => abs_vecDet_pennerVec T hlam B₀ hin h
  obtain ⟨NA, hNA⟩ := hx.exists_matrix A
  obtain ⟨NB, hNB⟩ := hx.exists_matrix B
  obtain ⟨MA, MB, hMA, -, hA, -⟩ := exists_normal_matrices (hlam 0) (hlam 1)
    (hlam 2) (habs e0) (habs e1) (habs e2) (habs e3) (habs e4) (hu _ _ _ s1) (hu _ _ _ s2)
    (hQ.smul_left.1 ▸ hNA v) (hQ.smul_left.2 ▸ hNA w) (hQ.smul_bottom.1 ▸ hNB v)
    (hQ.smul_bottom.2 ▸ hNB x)
  have h0 := hlam 0
  have h1 := hlam 1
  have h2 := hlam 2
  have htr : |NA 0 0 + NA 1 1| =
      (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) / (lam 0 * lam 1 * lam 2) * lam 0 := by
    rw [← abs_of_pos (show (0 : ℝ) < (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) /
      (lam 0 * lam 1 * lam 2) * lam 0 by positivity), ← hA]
    rcases hMA with rfl | rfl
    · rfl
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply, ← neg_add,
        abs_neg]
  rw [hx.lengthFunction_eq hl hl1 hNA, htr,
    show (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) / (lam 0 * lam 1 * lam 2) * lam 0 / 2 =
      (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) / (2 * (lam 1 * lam 2)) by field_simp,
    max_eq_right (by
      rw [one_le_div (by positivity)]
      nlinarith [sq_nonneg (lam 1 - lam 2), sq_nonneg (lam 0)])]
  rfl

end FurtherTheory

end
