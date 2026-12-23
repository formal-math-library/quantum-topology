import Canon.Lemmas.Links.Proofs.Skein.BoundaryAlgebra
import Canon.Lemmas.Links.Proofs.Skein.SmoothAnnulus
import Canon.Other.Proofs.Skein.ThreadedDiagram
import Canon.Skein.ThreadedDiagram

/-!
# Threaded primitive diagrams

`Canon.ThreadedDiagram` and `Skein.ThreadedDiagram` are both primitive diagrams on a surface with a
number on each component. The components have period `1` in the first and period `2π` in the second,
the discs and annuli that are excluded are topological in the first and smooth in the second, and
only the second keeps the components away from the boundary of the surface.

## Main results

* `Published.Links.ThreadedDiagram.equiv`: the diagrams of the second kind are those of the first
  kind that lie in the interior, so on a surface without boundary the two notions are the same.
* `Published.Links.ThreadedDiagram.skeinAlgebraEquiv_skein`: their skeins are the same.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Published.Links.ThreadedDiagram

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- A smooth curve with nonzero velocity keeps this property when its parameter is multiplied by
a nonzero constant. -/
theorem mfderiv_comp_const_mul_ne_zero {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {c : ℝ}
    (hc : c ≠ 0) {t : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) I γ (c * t) (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (c * s)) t (1 : ℝ) ≠ 0 := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => c * s) t
      (c • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_mul c).hasMFDerivAt
  have h' := ((hγ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hd).mfderiv
  intro h₀
  have h₁ : mfderiv 𝓘(ℝ, ℝ) I γ (c * t) (c • (1 : ℝ)) = 0 :=
    (DFunLike.congr_fun h' (1 : ℝ)).symm.trans h₀
  exact h ((smul_eq_zero.1 (((mfderiv 𝓘(ℝ, ℝ) I γ (c * t)).map_smul c (1 : ℝ)).symm.trans
    h₁)).resolve_left hc)

/-- A component of a link of period `2π`, as a simple closed curve of period `1`. -/
def curve (L : Knot.Link I F n) (i : Fin n) : Canon.SimpleClosedCurve I F where
  toFun t := L i (2 * π * t)
  contMDiff_toFun := (L.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff
  periodic t := by
    simp only [mul_add, mul_one]
    exact L.periodic i _
  injective_mod s t h := by
    obtain ⟨-, k, hk⟩ := L.injective h
    refine ⟨-k, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination -hk
  immersion t := mfderiv_comp_const_mul_ne_zero (L.contMDiff i) two_pi_pos.ne' fun h =>
    L.mfderiv_ne_zero i _ (ContinuousLinearMap.ext_ring h)

/-- The points of a component do not depend on the period. -/
theorem range_curve (L : Knot.Link I F n) (i : Fin n) : (curve L i).range = range (L i) :=
  (mul_left_surjective₀ two_pi_pos.ne').range_comp (L i)

/-- Disjoint simple closed curves of period `1`, as the components of a link of period `2π`. -/
def link [IsManifold I ∞ F] [T2Space F] (γ : Fin n → Canon.SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) : Knot.Link I F n where
  toFun i t := γ i ((2 * π)⁻¹ * t)
  contMDiff' i := (γ i).contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff
  periodic' i t := by
    simp only [mul_add]
    rw [inv_mul_cancel₀ two_pi_pos.ne']
    exact (γ i).periodic _
  mfderiv_ne_zero' i t h := mfderiv_comp_const_mul_ne_zero (γ i).contMDiff_toFun
    (inv_ne_zero two_pi_pos.ne') ((γ i).immersion _) (by rw [h]; rfl)
  injective' i j s t h := by
    obtain rfl : i = j := by_contra fun hij =>
      (hγ hij).le_bot ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩
    obtain ⟨k, hk⟩ := (γ i).injective_mod _ _ h
    refine ⟨rfl, -k, ?_⟩
    have := two_pi_pos.ne'
    field_simp at hk
    push_cast
    linear_combination -hk

/-- Changing the period of a link twice gives the link back. -/
theorem link_curve [IsManifold I ∞ F] [T2Space F] (L : Knot.Link I F n)
    (hL : Pairwise fun i j => Disjoint (curve L i).range (curve L j).range) :
    link (curve L) hL = L :=
  Knot.Link.ext fun i t => congrArg (L i) (mul_inv_cancel_left₀ two_pi_pos.ne' t)

/-- Changing the period of a simple closed curve twice gives the curve back. -/
theorem curve_link [IsManifold I ∞ F] [T2Space F] (γ : Fin n → Canon.SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) : curve (link γ hγ) = γ := by
  funext i
  have h : (curve (link γ hγ) i).toFun = (γ i).toFun :=
    funext fun t => congrArg (γ i) (inv_mul_cancel_left₀ two_pi_pos.ne' t)
  generalize curve (link γ hγ) i = δ at h
  generalize γ i = δ' at h
  cases δ
  cases δ'
  congr

/-- The points of a curve do not depend on the period. -/
theorem range_link [IsManifold I ∞ F] [T2Space F] (γ : Fin n → Canon.SimpleClosedCurve I F)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) (i : Fin n) :
    range (link γ hγ i) = (γ i).range :=
  (mul_left_surjective₀ (inv_ne_zero two_pi_pos.ne')).range_comp (γ i)

end Curves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The point set of a simple closed curve in the interior of a surface is a smooth simple closed
curve. -/
theorem isSmoothSimpleClosedCurve_range {γ : Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hγ : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) : Surface.IsSmoothSimpleClosedCurve γ.range :=
  ⟨γ, γ.contMDiff_toFun, γ.periodic, fun t => (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv => by
    have h : v • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) = 0 :=
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t).map_smul v (1 : ℝ)).symm.trans
        ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (mul_one v)).trans hv)
    exact (smul_eq_zero.1 h).resolve_right (γ.immersion t), γ.injective_mod, hγ, rfl⟩

/-- A simple closed curve in the interior bounds a disc exactly when it bounds a smooth disc. -/
theorem boundsDisc_iff {γ : Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hγ : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) :
    γ.BoundsDisc ↔ Surface.BoundsSmoothDisk γ.range :=
  (SmoothDisc.boundsSmoothDisk_iff_boundsDisk (isSmoothSimpleClosedCurve_range hγ)).symm

/-- Two simple closed curves in the interior bound an annulus together exactly when they cobound a
smooth annulus. -/
theorem coboundAnnulus_iff {γ δ : Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hγ : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) (hδ : ∀ t, (𝓡∂ 2).IsInteriorPoint (δ t)) :
    γ.CoboundAnnulus δ ↔ Surface.CoboundSmoothAnnulus γ.range δ.range :=
  (SmoothAnnulus.coboundSmoothAnnulus_iff_coboundAnnulus (isSmoothSimpleClosedCurve_range hγ)
    (isSmoothSimpleClosedCurve_range hδ)).symm

/-- A component in the interior stays there when the period changes. -/
theorem isInteriorPoint_curve (w : Skein.ThreadedDiagram F) (i : Fin w.n) (t : ℝ) :
    (𝓡∂ 2).IsInteriorPoint (curve w.curves i t) :=
  w.isInteriorPoint i _

/-- A threaded diagram with components of period `2π`, as one with components of period `1`. -/
def toPeriodOne (w : Skein.ThreadedDiagram F) : Canon.ThreadedDiagram (𝓡∂ 2) F where
  diagram :=
    { numComponents := w.n
      component := curve w.curves
      disjoint := fun i j hij => Set.disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
        hij (w.curves.injective (hs.trans ht.symm)).1
      not_boundsDisc := fun i => by
        rw [boundsDisc_iff (isInteriorPoint_curve w i), range_curve]
        exact w.not_boundsSmoothDisk_range i }
  isPrimitive i j hij := by
    show ¬ (curve w.curves i).CoboundAnnulus (curve w.curves j)
    rw [coboundAnnulus_iff (isInteriorPoint_curve w i) (isInteriorPoint_curve w j), range_curve,
      range_curve]
    exact w.not_coboundSmoothAnnulus_range i j
  degree := w.colour

/-- A threaded diagram in the interior of the surface with components of period `1`, as one with
components of period `2π`. -/
def ofPeriodOne (D : Canon.ThreadedDiagram (𝓡∂ 2) F)
    (hD : ∀ i t, (𝓡∂ 2).IsInteriorPoint (D.diagram.component i t)) : Skein.ThreadedDiagram F where
  n := D.diagram.numComponents
  curves := link D.diagram.component D.diagram.disjoint
  isInteriorPoint i t := hD i _
  not_boundsSmoothDisk_range i := by
    rw [range_link, ← boundsDisc_iff (hD i)]
    exact D.diagram.not_boundsDisc i
  not_coboundSmoothAnnulus_range i j := by
    rw [range_link, range_link]
    rcases eq_or_ne i j with rfl | hij
    · exact Surface.not_coboundSmoothAnnulus_self _
    · rw [← coboundAnnulus_iff (hD i) (hD j)]
      exact D.isPrimitive hij
  colour := D.degree

/-- **Threaded diagrams.** A `Skein.ThreadedDiagram` on a surface is the same as a
`Canon.ThreadedDiagram` whose components lie in the interior of the surface. The numbers of the
components are kept, and the curves too, up to the change of their period. -/
def equiv : Skein.ThreadedDiagram F ≃ {D : Canon.ThreadedDiagram (𝓡∂ 2) F //
    ∀ i t, (𝓡∂ 2).IsInteriorPoint (D.diagram.component i t)} where
  toFun w := ⟨toPeriodOne w, isInteriorPoint_curve w⟩
  invFun D := ofPeriodOne D.1 D.2
  left_inv w := by
    obtain ⟨n, L, h₁, h₂, h₃, k⟩ := w
    simp only [ofPeriodOne, toPeriodOne]
    congr
    exact link_curve L _
  right_inv D := by
    obtain ⟨⟨⟨n, γ, hd, hb⟩, hp, k⟩, hD⟩ := D
    simp only [ofPeriodOne, toPeriodOne]
    congr
    · exact curve_link γ _
    · exact proof_irrel_heq _ _

/-- The components correspond, up to the change of period. -/
theorem component_equiv (w : Skein.ThreadedDiagram F) (i : Fin w.n) (t : ℝ) :
    (equiv w).1.diagram.component i t = w.curves i (2 * π * t) :=
  rfl

/-- The numbers at the components correspond. -/
theorem degree_equiv (w : Skein.ThreadedDiagram F) : (equiv w).1.degree = w.colour :=
  rfl

/-- **The skein of a threaded diagram.** The isomorphism of the two skein algebras of an oriented
surface carries `Canon.ThreadedDiagram.skein` to `Skein.ThreadedDiagram.skein`. -/
theorem skeinAlgebraEquiv_skein [SecondCountableTopology F] (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) (w : Skein.ThreadedDiagram F) :
    BoundarySkein.skeinAlgebraEquiv o R A finrank_euclideanSpace_fin
      ((equiv w).1.skein o.toOther R A) = w.skein o R A := by
  rw [Canon.ThreadedDiagram.skein, map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
  refine (Polynomial.aeval_algHom_apply _ _ _).symm.trans ?_
  refine congrArg (fun x => Polynomial.aeval x (Polynomial.Chebyshev.C R (w.colour i))) ?_
  exact (BoundarySkein.skeinAlgebraEquiv_skein o R A _ (curve w.curves i)
    (isInteriorPoint_curve w i)).trans (congrArg _ (range_curve w.curves i))

end Published.Links.ThreadedDiagram
