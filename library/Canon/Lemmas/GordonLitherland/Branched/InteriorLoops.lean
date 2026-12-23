/-
Smooth representatives off the edge of the loops of a spanning surface.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.SeifertSmoothPath
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Skein.WindowReplacement

/-!
# Loops off the edge

A loop of a connected surface with edge is moved to a base point off the edge, pushed off the
edge, and made smooth in the rest of the surface.

## Main results

* `Knot.GordonLitherland.exists_contDiff_representsLoop_notMem`: every element of the fundamental
  group is carried by a smooth closed curve that misses the edge.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3}

/-- A smooth curve of unit length that rests near both ends at one point closes up to a smooth
curve of period `2π`. -/
theorem contDiff_fract_div {f : ℝ → E3} (hf : ContDiff ℝ ∞ f) {a : E3}
    (hf0 : ∀ t : ℝ, t ≤ 1 / 3 → f t = a) (hf1 : ∀ t : ℝ, 2 / 3 ≤ t → f t = a) :
    ContDiff ℝ ∞ fun t => f (Int.fract (t / (2 * Real.pi))) := by
  have h := Skein.WindowReplacement.contDiff_comp_fract (Q := ℝ)
    (g := fun p => f p.1 - a) ((hf.comp contDiff_fst).sub contDiff_const) (a := 1 / 3) (b := 2 / 3)
    (by norm_num) (by norm_num) fun x _ hx => sub_eq_zero.2 <| by
      rcases le_or_gt (1 / 3 : ℝ) x with h1 | h1
      · exact hf1 x (le_of_lt (not_le.1 fun h2 => hx ⟨h1, h2⟩))
      · exact hf0 x h1.le
  have h2 := h.comp ((contDiff_id.div_const (2 * Real.pi)).prodMk (contDiff_const (c := (0 : ℝ))))
  have h3 := h2.add (contDiff_const (c := a))
  simpa [Function.comp_def] using h3

/-- **Loops off the edge.**  Every element of the fundamental group of a connected surface with
edge is carried by a smooth closed curve that misses the edge. -/
theorem exists_contDiff_representsLoop_notMem (hconn : IsConnected F) (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {x₀ : F}
    (g : FundamentalGroup F x₀) :
    ∃ b : C(Circle, F), ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : E3)) ∧
      FundamentalGroup.RepresentsLoop g b ∧ ∀ z, (b z : E3) ∉ C := by
  obtain ⟨cs, hM, -, -, hbd⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
  let _ := cs
  have := hM
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hpint : ∀ p : F, (𝓡∂ 2).IsInteriorPoint p ↔ (p : E3) ∉ C := fun p => by
    have h : p ∈ (𝓡∂ 2).boundary F ↔ (p : E3) ∈ C := by rw [hbd]; rfl
    rw [← not_iff_not.2 h, ← mem_compl_iff, ModelWithCorners.compl_boundary]
    rfl
  obtain ⟨y, hy⟩ := (isPathConnected_diff_of_isSurfaceWithEdgeAt hconn hint hedge).nonempty
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 hconn
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  set y₀ : F := ⟨y, hy.1⟩
  set q : Path y₀ x₀ := PathConnectedSpace.somePath y₀ x₀
  obtain ⟨L', hL', hL'i⟩ := Manifold.exists_path_homotopic_isInteriorPoint
    ((hpint y₀).2 hy.2) (q.trans (γ.trans q.symm))
  let P : Path (⟨y, hy⟩ : ↥(F \ C)) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨L' t, (L' t).2, (hpint _).1 (hL'i t)⟩
      continuous_toFun := (continuous_subtype_val.comp L'.continuous).subtype_mk _
      source' := Subtype.ext (show ((L' 0 : F) : E3) = y by rw [L'.source])
      target' := Subtype.ext (show ((L' 1 : F) : E3) = y by rw [L'.target]) }
  obtain ⟨P', f, hP', hf, hfP, hf0, hf1, -⟩ := exists_smooth_path hC hint P one_pos
  have hf01 : ∀ s : ℝ, f (Int.fract s) ∈ F \ C := fun s => by
    rw [show Int.fract s = ((⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ : I) : ℝ)
      from rfl, hfP]
    exact (P' _).2
  have hsm := contDiff_fract_div hf hf0 hf1
  have hper : Function.Periodic (fun t : ℝ =>
      (⟨f (Int.fract (t / (2 * Real.pi))), (hf01 _).1⟩ : F)) (2 * Real.pi) := fun t =>
    Subtype.ext <| by
      show f (Int.fract ((t + 2 * Real.pi) / (2 * Real.pi))) = f (Int.fract (t / (2 * Real.pi)))
      rw [add_div, div_self (by positivity), Int.fract_add_one]
  obtain ⟨b, hb⟩ := exists_circleMap_of_periodic (hsm.continuous.subtype_mk _) hper
  have hbE : ∀ t : ℝ, (b (Circle.exp t) : E3) = f (Int.fract (t / (2 * Real.pi))) := fun t =>
    congrArg Subtype.val (hb t)
  refine ⟨b, by simpa only [hbE] using hsm, ?_, fun z => ?_⟩
  · let incl : C(↥(F \ C), F) := ⟨fun p => ⟨p, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    have h1 : FundamentalGroup.RepresentsLoop
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (P'.map incl.continuous))) b := by
      refine FundamentalGroup.representsLoop_fromPath _ b fun t => Subtype.ext ?_
      rw [hbE, mul_div_cancel_left₀ _ (by positivity)]
      show f (Int.fract (t : ℝ)) = (P' t : E3)
      rcases t.2.2.eq_or_lt with h | h
      · rw [h, Int.fract_one, show t = 1 from Subtype.ext h, P'.target, hf0 0 (by norm_num)]
      · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, hfP]
    have h2 : (P'.map incl.continuous).Homotopic (q.trans (γ.trans q.symm)) :=
      (hP'.map incl).trans hL'
    rw [Path.Homotopic.Quotient.eq.2 h2] at h1
    have e : Path.Homotopic.Quotient.mk (q.trans (γ.trans q.symm)) =
        Path.Homotopic.Quotient.mk ((q.trans γ).trans q.symm) :=
      Quotient.sound ⟨(Path.Homotopy.transAssoc q γ q.symm).symm⟩
    rw [e, FundamentalGroup.mk_trans_trans_symm,
      FundamentalGroup.representsLoop_mulEquivOfPath_iff, hγ] at h1
    exact h1
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hbE]
    exact (hf01 _).2

end Knot.GordonLitherland
