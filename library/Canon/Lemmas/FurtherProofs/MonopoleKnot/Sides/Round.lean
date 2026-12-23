/-
The angle of a closure is constant round the annuli of the sutured manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Turn

/-!
# The angle round an annulus

The band and the product piece of a closure of `M` meet `M` in its collar.  Over an annulus of `M`
the angle of the closure is a function of the depth and of the position across the annulus.

## Main results

* `MonopoleKnot.Sides.exists_lift_of_mem_outer`
-/

open Set
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The product piece. -/
private theorem exists_lift_of_jB {m : M} (hm : m ∈ (𝓡∂ 3).interior M) {q : Surface.standard g × ℝ}
    (hq : q ∈ d.slab) (e : B.jA m = B.jB q) : ∃ x > 0, ∃ y, K.lift (x, y) = m ∧
      ∀ i z t, γ.collarToBoundary i (z, t) = y → ∀ w,
        turn S (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (w, t))))) =
          turn S (S.jW (B.jA m)) := by
  obtain ⟨i, ⟨z, r⟩, hr, hq1, rfl⟩ := (B.eq_iff m hm q hq).1 e
  have hx := elliptic_fst_pos hr.1 hq.2
  refine ⟨_, hx, _, rfl, fun i' z' t ht w => ?_⟩
  obtain ⟨rfl, hzt⟩ := γ.eq_of_collarToBoundary_eq ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
  have hw : (d.band i' (w, r), q.2) ∈ d.slab := ⟨d.band_mem_punctured i' hr.2, hq.2⟩
  rw [e, turn_jB S hq]
  refine (congrArg (fun u => turn S (S.jW u)) ((B.eq_iff _ (K.lift_mem_interior hx) _ hw).2
    ⟨i', (w, r), hr, rfl, rfl⟩)).trans (turn_jB S hw)

/-- The ends. -/
private theorem exists_lift_of_endMap {ε : ℝ} {P : Set M} (hP : γ.IsSide ε P)
    (F : EndSurface γ ε P d) {f : ℝ → ℂ} (hF : ∀ s ∈ Ioo 0 (π / 2), ∀ x,
      turn S (S.jW (endMap B F (s, x))) = f s) {m : M} (hm : m ∈ (𝓡∂ 3).interior M) {s : ℝ}
    (hs : s ∈ Ioo 0 (π / 2)) {a : F.S} (e : B.jA m = endMap B F (s, a)) :
    ∃ x > 0, ∃ y, K.lift (x, y) = m ∧ ∀ i z t, γ.collarToBoundary i (z, t) = y → ∀ w,
      turn S (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (w, t))))) =
        turn S (S.jW (B.jA m)) := by
  rcases F.cover a with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
  swap
  · exact exists_lift_of_jB S hm ⟨hq, angle_mem hP.sq_eq_one hs⟩ (e.trans (endMap_kB B F hP hq hs))
  obtain ⟨v, hv, hv0, -, hc⟩ := exists_sideMap_eq_lift K hP hy hs
  refine ⟨v.1, hv0, v.2, hv.symm.trans (B.injOn_jA hm (sideMap_mem_interior K hP hy hs)
    (e.trans (endMap_kA B F hy s))).symm, fun i z t ht w => ?_⟩
  rcases hc with ⟨i', z', t', -, ht', r, hr, -, hv'⟩ | ⟨rfl, hy'⟩
  swap
  · exact absurd ht (hy' i (z, t))
  obtain ⟨rfl, hzt⟩ := γ.eq_of_collarToBoundary_eq (ht'.trans ht.symm)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
  have h1 : K.lift (v.1, γ.collarToBoundary i' (w, t')) =
      sideMap K γ ε (s, join γ ε i' (w, r)) := by
    rw [sideMap_join K hP i' hr, BoundaryCollar.arm_apply, ← hv']
  rw [h1, ← endMap_kA B F (join_mem_sideOpen hP i' hr.ne') s, hF s hs, e, hF s hs]

/-- The points of the band and of the product piece in `M` are in the collar.  Round an annulus the
angle is constant. -/
theorem exists_lift_of_mem_outer {m : M} (hm : m ∈ (𝓡∂ 3).interior M)
    (ho : S.jW (B.jA m) ∈ outer S) : ∃ x > 0, ∃ y, K.lift (x, y) = m ∧
      ∀ i z t, γ.collarToBoundary i (z, t) = y → ∀ w,
        turn S (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (w, t))))) =
          turn S (S.jW (B.jA m)) := by
  have hinj := S.isOpenEmbedding_jW.injective
  rcases ho with ⟨⟨u, a⟩, hu, e⟩ | ⟨q, hq, e⟩
  swap
  · exact exists_lift_of_jB S hm hq (hinj e.symm)
  have hu' := mem_bandOpens.1 hu
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · have hs : -u ∈ Ioo 0 (π / 2) := ⟨neg_pos.2 h0, by linarith [hu'.1]⟩
    refine exists_lift_of_endMap S γ.isSide_rPlus E (f := fun s => exp ((2 * -s : ℝ) * I))
      (fun s hs a => ?_) hm hs (a := a) (hinj ?_)
    · rw [← S.jS_neg s hs, turn_jS S (mem_bandOpens.2 ⟨neg_lt_neg hs.2, by
        linarith [hs.1, Real.pi_pos]⟩)]
    · rw [← S.jS_neg (-u) hs, neg_neg, e]
  · exact absurd e (S.jS_zero_ne _ _)
  · refine exists_lift_of_endMap S γ.isSide_rMinus E' (f := fun s => exp ((2 * s : ℝ) * I))
      (fun s hs a => ?_) hm (s := u) ⟨h0, hu'.2⟩ (a := h a) (hinj ?_)
    · obtain ⟨a, rfl⟩ := h.surjective a
      exact (congrArg (turn S) (S.jS_pos s hs a).symm).trans
        (turn_jS S (mem_bandOpens.2 ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩))
    · rw [← S.jS_pos u ⟨h0, hu'.2⟩, e]

end FurtherProofs.MonopoleKnot.Sides
