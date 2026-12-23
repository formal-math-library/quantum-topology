/-
Maps between the orbifolds of two complex functions which keep the orientation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Over
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Orientations of the orbifolds of Hopf maps

A partial diffeomorphism between the manifolds under two orbifolds of Hopf maps which carries one
Hopf map to the other lifts to the manifolds over them.  If it preserves orientations, then so do
the lifts: at the regular points because the projections are local diffeomorphisms, and at the
others by continuity.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOver.isPositive_of_isLift`: maps which lift.
* `FurtherProofs.Orbifold.MetricFrame.IsOver.isPositive`: maps which carry one Hopf map to the
  other.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Other signs of the square roots. -/
private theorem IsRoot.mul {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {ψ : X → ℂ × ℂ}
    {W : Set (Cover I X)} {r : Cover I X → ℂ × ℂ} (h : IsRoot I ψ W r) {a b : ℂ} (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) : IsRoot I ψ W fun y => (a * (r y).1, b * (r y).2) where
  isOpen := h.isOpen
  contMDiffOn :=
    (((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contMDiff
      (f := fun p : ℂ × ℂ => (a * p.1, b * p.2))).comp_contMDiffOn h.contMDiffOn
  sq_eq hy := by rw [mul_pow, mul_pow, ha, hb, one_mul, one_mul, h.sq_eq hy]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {ψ : M → ℂ × ℂ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [OrbifoldSpace I' M']
  {ψ' : M' → ℂ × ℂ} {j : OpenPartialHomeomorph M' M} {T : MetricFrame I M n}
  {T' : MetricFrame I' M' n} {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- **Partial homeomorphisms which lift** keep the orientation of the frames if they preserve
orientations at the regular points. -/
theorem MetricFrame.IsOver.isPositive_of_isLift [I'.Boundaryless] (hT' : T'.IsOver o')
    (hT : T.IsOver o) (hp' : ∀ y ∈ regular, MDifferentiableAt I' I' (proj : Cover I' M' → M') y)
    (hp : ∀ y ∈ regular, MDifferentiableAt I I (proj : Cover I M → M) y)
    (hj : ∀ y ∈ (regular : Set (Cover I' M')), proj y ∈ j.source →
      MDifferentiableAt I' I j (proj y) ∧ o'.PreservesAt o j (proj y))
    (he : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I') j x e) :
    T'.IsPositive T j := by
  obtain ⟨hn, -⟩ := id hT
  obtain ⟨hn', h0⟩ := hT'
  refine hT.isPositive_of_frameSign hp he hn fun y hy hx => Eq.trans ?_
    ((Manifold.frameSign_mfderiv_of_preservesAt (hj y hy hx).2 (hn.trans hn'.symm) _).trans
      (h0 y hy))
  exact congrArg (fun L : E' →L[ℝ] E => Manifold.frameSign (V := E) (o.toFun (j (proj y)))
    fun i => L (T'.cover.frame (Fin.cast hn i) y)) (mfderiv_comp y (hj y hy hx).1 (hp' y hy))

/-- **Partial diffeomorphisms which carry one Hopf map to the other and preserve orientations** keep
the orientation of the frames. -/
theorem MetricFrame.IsOver.isPositive [I.Boundaryless] [I'.Boundaryless] (hψ : IsHopfMap I ψ)
    (h : IsHopfSpace I ψ) (h' : IsHopfSpace I' ψ') (hT' : T'.IsOver o') (hT : T.IsOver o)
    (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (hψ' : ∀ x ∈ j.source, ψ (j x) = ψ' x) (ho : ∀ x ∈ j.source, o'.PreservesAt o j x) :
    T'.IsPositive T j := by
  refine hT'.isPositive_of_isLift hT (fun y _ => h'.contMDiff_proj.mdifferentiableAt (by simp))
    (fun y _ => h.contMDiff_proj.mdifferentiableAt (by simp)) (fun y _ hy =>
      ⟨(hj.contMDiffAt (j.open_source.mem_nhds hy)).mdifferentiableAt (by simp), ho _ hy⟩)
      fun x hx => ?_
  by_contra hG
  obtain ⟨W, r, hW, hr, -⟩ := h.exists_isRoot (lift (j x))
  obtain ⟨W', r', hW', hr', -⟩ := h'.exists_isRoot (lift x)
  have h1 : ((r (lift (j x))).1 ^ 2, (r (lift (j x))).2 ^ 2) =
      ((r' (lift x)).1 ^ 2, (r' (lift x)).2 ^ 2) := by
    rw [hr.sq_eq hW, hr'.sq_eq hW', proj_lift, proj_lift, hψ' x hx]
  have h2 {u v : ℂ} (h : u ^ 2 = v ^ 2) : ∃ a : ℂ, a ^ 2 = 1 ∧ u = a * v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    exacts [⟨1, by simp, by simp⟩, ⟨-1, by simp, by simp⟩]
  obtain ⟨a, ha, ha'⟩ := h2 (congrArg Prod.fst h1)
  obtain ⟨b, hb, hb'⟩ := h2 (congrArg Prod.snd h1)
  obtain ⟨e, he, -⟩ := h.exists_isLift hψ h' hj hj' hψ' hx hr (hr'.mul ha hb) hW hW'
    (Prod.ext ha' hb')
  exact hG ⟨e, he⟩

end FurtherProofs.Orbifold

end
