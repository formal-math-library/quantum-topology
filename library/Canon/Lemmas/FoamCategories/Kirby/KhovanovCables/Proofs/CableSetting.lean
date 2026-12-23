/-
Framed links over their diagrams, with tubes for cables.
-/
import Canon.Lemmas.Diagram.FamilyGridWindows
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.DrawnCable
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CrossingMarking
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FlatParameters
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.Presentation
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily

/-!
# Framed links over their diagrams

A framed tangle diagram without ends is read off the projection of a link.  For its cables the link
is taken straight and horizontal near the marked points, with a ribbon tube so narrow that all
cables are drawn as parallels.

## Main definitions

* `FoamCat.CableSetting`: such links and tubes.
* `FoamCat.CableSetting.cable`: their drawn cables.

## Main results

* `FoamCat.FramedTangle.IsDiagramOf.exists_cableSetting`: every framed link has them.
-/

open Diagram Filter
open scoped Manifold Topology

noncomputable section

/-- The windows of a grid may be taken small: a component with a crossing is long enough, and
without crossings they do not matter. -/
theorem Diagram.IsFamilyGrid.exists_le {n : ℕ} {D : PlaneDiagram n} {z : Fin n → ℝ → ℝ} {ε δ : ℝ}
    (h : IsFamilyGrid D z ε δ) : ∃ δ' ≤ 4, IsFamilyGrid D z ε δ' := by
  by_cases hc : ∃ i j a b, D.IsCrossingParam i j a b
  · obtain ⟨i, j, a, b, hab⟩ := hc
    have hab' : D.IsCrossingParam i j (a + 2 * Real.pi) b := ⟨by rw [D.periodic i, hab.1],
      fun h' => hab.2 ((show SameParam i i a (a + 2 * Real.pi) from ⟨rfl, -1, by
        push_cast; ring⟩).trans h')⟩
    have h1 := h.separated i j j _ _ _ _ hab hab' (by linarith [Real.pi_pos])
    rw [sub_add_cancel_left, abs_neg, abs_of_pos Real.two_pi_pos] at h1
    exact ⟨δ, by linarith [Real.pi_le_four], h⟩
  · push Not at hc
    refine ⟨1, by norm_num, h.ε_pos, one_pos, fun i j _ a b _ _ hab => absurd hab (hc i j a b),
      h.deriv_ne_zero, fun i j a b hab => absurd hab (hc i j a b), fun i j s s' t t' hs hs' e => ?_,
      fun i j a b hab => absurd hab (hc i j a b), fun i j a b hab => absurd hab (hc i j a b),
      fun i j a b hab => absurd hab (hc i j a b)⟩
    exact (h.complete i j s s' t t' hs hs' e).imp_right fun ⟨a, b, hab, _⟩ =>
      absurd hab (hc i j a b)

namespace FoamCat

variable {r : ℕ}

/-- **Near the marked points there are no crossings**, and none before them for half as long
again. -/
theorem StrandParameters.clear_point {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}
    (P : StrandParameters T D δ) (M : TangleMarking T) {i j : Fin r} {a b : ℝ}
    (hab : D.IsCrossingParam i j a b) :
    P.place (M.point i) ≤ a - δ ∨ a + 3 / 2 * δ ≤ P.place (M.point i) :=
  let ⟨_, _, hd⟩ := M.exists_point_strand i
  P.clear _ _ i _ hd j a b hab

/-- **A framed link over its diagram** `T`, with a tube for cables.  The curves of the projection
have parallels at the levels up to `level`, which cross in windows of radius `window`.  The marked
points lie right after crossings, and before them the link is straight and horizontal.  The tube
belongs to the mirror image and is so narrow that its real places lie over the parallels. -/
structure CableSetting (T : FramedTangle r [] []) where
  /-- The link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r
  /-- The projection of the link. -/
  diagram : PlaneDiagram r
  /-- The bound of the levels of the parallels. -/
  level : ℝ
  /-- The radius of the windows around the crossings. -/
  window : ℝ
  /-- The width of the tube. -/
  width : ℝ
  /-- The parameters of the strands of `T`. -/
  strands : StrandParameters T diagram window
  /-- The marked points. -/
  marking : TangleMarking T
  /-- The tube. -/
  tube : Knot.Tube link.mirror
  isProjectionOf : diagram.IsProjectionOf link
  isFamilyGrid : IsFamilyGrid diagram (fun i t => link i t 2) level window
  isRibbon : tube.IsRibbon width
  width_le : 2 * width ≤ level
  window_le : window ≤ 4
  marked : ∀ i j a b, diagram.IsCrossingParam i j a b → ∃ a', IsExit strands i a' (marking.point i)
  flat : ∀ i, ∃ d > 0, d < window / 4 ∧ ∃ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 ∧ ∀ s, |s| ≤ d →
    link i (strands.place (marking.point i) - window / 4 + s) =
      link i (strands.place (marking.point i) - window / 4) + s • v

/-- **Every framed link has a setting for its cables**, and its cabling functors are those of the
tube there. -/
theorem FramedTangle.IsDiagramOf.exists_cableSetting {k : Type} [Field k] [CharZero k]
    {T : FramedTangle r [] []} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hT : T.IsDiagramOf L) {τ : Knot.Tube L.mirror}
    (hτ : ∀ i, (τ.corePair i).linkingNumber 0 1 = -T.framing i) {A : Lasagna.Theory.{0} k 2}
    {F : KirbyColour.MultilinearFunctor k r} (hF : KirbyColour.IsKhovanovCablingFunctor A τ F) :
    ∃ S : CableSetting T, KirbyColour.IsKhovanovCablingFunctor A S.tube F := by
  obtain ⟨o, D, comp, par, hm, ⟨L', hL, hD⟩, hc⟩ := hT
  obtain ⟨ε, δ', hgrid'⟩ := D.exists_isFamilyGrid (z := fun i t => L' i t 2)
    (fun i => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L'.contDiff i).continuous)
    (fun i t => congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (L'.periodic i t))
    fun i j a b h => by
      rcases hD.height_lt_or h.1 h.2 with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [h'.ne', h'.ne]
  obtain ⟨δ, hδ', hgrid⟩ := hgrid'.exists_le
  obtain ⟨P⟩ := FramedTangle.nonempty_strandParameters hm hc hgrid.δ_pos hgrid.separated
  obtain ⟨M, hM⟩ := P.exists_marking
  have hδ := hgrid.δ_pos
  have hfar : ∀ i j a b, D.IsCrossingParam i j a b →
      5 / 4 * δ ≤ |a - (P.place (M.point i) - δ / 4)| := fun i j a b hab => by
    rcases P.clear_point M hab with h | h
    · exact (le_abs_self _).trans' (by linarith)
    · exact (neg_le_abs _).trans' (by linarith)
  obtain ⟨D₁, L₁, hL₁, hD₁, hagree, hoff, hflat⟩ := hD.exists_flat (ρ := δ / 4) (by positivity)
    fun i j a b hab => (hfar i j a b hab).trans' (by linarith)
  have hwin : ∀ i j a b, D.IsCrossingParam i j a b → ∀ t, |t - a| < δ → L₁ i t = L' i t :=
    fun i j a b hab t ht => hoff i t fun m => by
      have h1 := hfar i j (a - m * (2 * Real.pi)) b ⟨by
        rw [(D.periodic i).sub_int_mul_eq, hab.1], fun h => hab.2
          ((show SameParam i i a (a - m * (2 * Real.pi)) from ⟨rfl, m, by ring⟩).trans h)⟩
      have h2 := abs_sub_abs_le_abs_sub (a - m * (2 * Real.pi) - (P.place (M.point i) - δ / 4))
        (t - (P.place (M.point i) - δ / 4) - m * (2 * Real.pi))
      rw [show a - m * (2 * Real.pi) - (P.place (M.point i) - δ / 4) - (t -
        (P.place (M.point i) - δ / 4) - m * (2 * Real.pi)) = a - t by ring, abs_sub_comm a t] at h2
      linarith
  obtain ⟨ε', -, hgrid'⟩ := hgrid.exists_of_eq (z' := fun i t => L₁ i t 2)
    (fun i j a b => hagree.isCrossingParam_iff) fun i j a b hab t ht => by
      have e := hwin i j a b hab t ht
      exact ⟨by rw [hD₁.1, hD.1, e], by rw [e]⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε < ε' :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _) |>.mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds hgrid'.ε_pos)
  obtain ⟨w, hw, τ₁, hτ₁, hF₁⟩ := (hsmall.and (hF.eventually_exists_isRibbon
    (hm.of_agreesAtCrossings hagree) hc (hL.trans hL₁) hD₁ hτ)).exists
  refine ⟨{
    link := L₁
    diagram := D₁
    level := ε'
    window := δ
    width := w
    strands := P.ofAgreesAtCrossings hagree
    marking := M
    tube := τ₁
    isProjectionOf := hD₁
    isFamilyGrid := hgrid'
    isRibbon := hτ₁
    width_le := hw.le
    window_le := hδ'
    marked := fun i j a b hab => hM i j a b (hagree.isCrossingParam_iff.1 hab)
    flat := fun i => ?_ }, hF₁⟩
  · obtain ⟨d, hd, v, hv, h⟩ := hflat i
    exact ⟨min d (δ / 8), lt_min hd (by positivity), (min_le_right _ _).trans_lt (by linarith), v,
      hv, fun s hs => h s (hs.trans (min_le_left _ _))⟩

namespace CableSetting

open KirbyColour

variable {T : FramedTangle r [] []} (S : CableSetting T) {m : Fin r → ℕ} {x : Parallel m → ℝ}
  (hx : ArePlaces x)

/-- The cables have regular projections. -/
theorem exists_isProjectionOf_cable :
    ∃ E, PlaneDiagram.IsProjectionOf E (placedCable S.tube hx) :=
  S.isRibbon.exists_isProjectionOf_placedCable S.isProjectionOf.mirror S.isFamilyGrid.mirror
    S.width_le hx

/-- **The cable** with the parallels at the places `x`, drawn on its projection. -/
def cable : DrawnLink :=
  have h := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf
    (S.exists_isProjectionOf_cable hx).choose_spec
  { diagram := h.choose
    uncoloured := h.choose_spec.choose_spec.1
    apart := h.choose_spec.choose_spec.2.1
    numComponents := _
    link := placedCable S.tube hx
    chart := h.choose_spec.choose
    draws := h.choose_spec.choose_spec.2.2 }

/-- The framed cables are framed vertically. -/
theorem isVerticalLink_cable (m : Fin r → ℕ) :
    Lasagna.IsVerticalLink (framedCable S.tube m) (S.cable (arePlaces_copyRadius (m := m))).link :=
  S.isRibbon.isVerticalLink_framedCable m

end CableSetting

end FoamCat

end
