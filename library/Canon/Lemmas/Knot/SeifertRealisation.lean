import Canon.Lemmas.Knot.OrientedSpanSurface
import Canon.Lemmas.Knot.SeifertMatrixOfCurves
import Canon.Lemmas.Knot.SeifertRealisation.Linking
import Canon.Lemmas.Knot.SeifertRealisation.Rank
import Canon.Lemmas.Knot.SpanType

/-!
# Every matrix with unimodular skew part is a Seifert matrix

The surface `x z = p y` in a cylinder, for a polynomial `p` with `2 g + 1` zeros, consists of two
discs joined by `2 g + 1` strips.  Its boundary is a knot, and its genus is `g`.  The loops through
neighbouring strips have all linking numbers that are needed with ellipses around strips, so all
integer matrices `V` of size `2 g` for which `V - Vᵀ` is unimodular come from twists of the surface
around such ellipses.

## Main results

* `Knot.SeifertRealisation.exists_isSeifertMatrix_of_isUnit_det`
-/

open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot.SeifertRealisation

/-- Closed curves in a set that are independently linked with curves off the set bound the rank of
its first cohomology from below. -/
theorem card_le_finrank_H1 {F : Set (EuclideanSpace ℝ (Fin 3))}
    [Module.Finite ℤ (Bruschlinsky.H1 F)] {r : ℕ} {α c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ∀ i, ContDiff ℝ 1 (α i)) (hαp : ∀ i, Function.Periodic (α i) (2 * Real.pi))
    (hαF : ∀ i t, α i t ∈ F) (hc : ∀ k, ContDiff ℝ 1 (c k))
    (hcp : ∀ k, Function.Periodic (c k) (2 * Real.pi)) (hcF : ∀ k t, c k t ∉ F)
    (hu : (Matrix.of fun k i => curveLinkingNumber (c k) (α i)).det ≠ 0) :
    r ≤ Module.finrank ℤ (Bruschlinsky.H1 F) := by
  let γ : Fin r → C(Circle, F) := fun i =>
    curveLoop (fun t => (⟨α i t, hαF i t⟩ : F)) ((hα i).continuous.subtype_mk _)
      fun t => Subtype.ext (hαp i t)
  let f : ∀ k, C(F, ↥(Set.range (c k))ᶜ) := fun k =>
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => hcF k t (ht ▸ x.2)⟩, by fun_prop⟩
  have h : LinearIndependent ℤ fun k =>
      Bruschlinsky.cls ((solidAngleCircle (hc k) (hcp k)).comp (f k)) := by
    refine LinearIndependent.of_comp (LinearMap.pi fun i => Bruschlinsky.degree (γ i)) ?_
    refine Eq.subst (motive := fun v : Fin r → Fin r → ℤ => LinearIndependent ℤ v)
      (funext fun k => funext fun i => ?_) (Matrix.linearIndependent_rows_of_det_ne_zero hu)
    have hℓ : ∀ z, (f k (γ i z) : EuclideanSpace ℝ (Fin 3)) ∉ Set.range (c k) := fun z => (f k _).2
    exact curveLinkingNumber_eq_linkingWith (hc k) (hcp k) (hα i)
      ⟨fun z => f k (γ i z), by fun_prop⟩ hℓ fun t => congrArg Subtype.val (curveLoop_exp _ _ _ t)
  simpa using h.fintype_card_le_finrank

/-- **Every matrix with unimodular skew part is a Seifert matrix** of a knot. -/
theorem exists_isSeifertMatrix_of_isUnit_det {g : ℕ} {V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ}
    (hV : IsUnit (V - Vᵀ).det) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsSeifertMatrix K V := by
  obtain ⟨K, ν, -, hF⟩ := exists_isOrientedSpan (n := 2 * g + 1) ⟨g, rfl⟩
  obtain ⟨g', hg, hfin, hrank⟩ := hF.exists_isOfType
  choose x z hx hz hxp hzp hx0 hα using fun l : Fin (2 * g) =>
    exists_loopCurve_mem (n := 2 * g + 1) (Nat.succ_lt_succ l.2)
  have hαs := fun l : Fin (2 * g) => contDiff_loopCurve l (hx l) (hz l)
  have hαp := fun l : Fin (2 * g) => periodic_loopCurve l (hxp l) (hzp l)
  have hlk : ∀ i j : Fin (2 * g + 1), i < j → ∀ l : Fin (2 * g), curveLinkingNumber
      (gapEllipse (fun k => k - 1 / 2) 0 (2 * (2 * g + 1 : ℕ)) i j) (loopCurve l (x l) (z l)) =
        (if (l : ℕ) + 1 = j then 1 else 0) - if (l : ℕ) + 1 = i then 1 else 0 := fun i j hij l =>
    curveLinkingNumber_gapEllipse_loopCurve hij (by positivity) (hx l) (hz l) (hxp l) (hzp l)
      (hx0 l)
  have hone : (Matrix.of fun k l : Fin (2 * g) =>
      (if (l : ℕ) + 1 = (k.succ : Fin (2 * g + 1)) then 1 else 0) -
        if (l : ℕ) + 1 = (0 : Fin (2 * g + 1)) then (1 : ℤ) else 0) = 1 := by
    ext k l
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  have hgg : g' = g := by
    have h1 := finrank_H1_le (2 * g)
    have h2 := card_le_finrank_H1 (F := surface (2 * g + 1)) (fun l => (hαs l).of_le (by simp)) hαp
      hα (c := fun k => gapEllipse (fun k => k - 1 / 2) 0 (2 * (2 * g + 1 : ℕ)) 0 k.succ)
      (fun k => contDiff_ellipse.of_le (by simp)) (fun k => periodic_ellipse)
      (fun k => gapEllipse_notMem_surface 0 k.succ (Fin.succ_pos k)) (by
        simp only [hlk _ _ (Fin.succ_pos _), hone, Matrix.det_one]
        exact one_ne_zero)
    omega
  subst hgg
  obtain ⟨μ, hμ⟩ := hF.exists_isOrientedSurface hg
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves hF.isCompact hF.isSurfaceAt
    hF.isSurfaceWithEdgeAt hμ.2.2.2.1 hμ.2.2.2.2.1 (fun γ w hγ hw => (hμ.2.2.2.2.2 γ w hγ hw).1)
    _ hαs hαp hα
  refine exists_isSeifertMatrix hμ hg hαs hαp hα hS (y := fun k => k - 1 / 2) (fun i j hij => ?_)
    (b := 2 * (2 * g' + 1 : ℕ)) (by positivity) (fun i j hij => gapEllipse_notMem_surface i j hij)
    hlk ?_ hV
  · exact sub_lt_sub_right (by exact_mod_cast hij) _
  · rw [hone]
    simp

end Knot.SeifertRealisation
