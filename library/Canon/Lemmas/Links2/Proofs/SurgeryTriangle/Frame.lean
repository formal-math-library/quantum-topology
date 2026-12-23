import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse

/-!
# Frames of surgery triangles and triples of framed knots

The proofs draw a knot on a Heegaard surface as a frame: lower circles, tunnels and coordinates of
a torus, with the meridian and the longitude as axes. The three families of circles that they take
from a frame form official Heegaard triples subordinate to a framed knot.

## Main results

* `exists_isTwoHandleTriple`: the lower circles, the cores with the meridian, and the middle family.
* `exists_isTwoHandleTriple_coreLongitude`: the same with the longitude for the meridian.
-/

open scoped Manifold ContDiff
open Set Function Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace Published2.Links.SurgeryTriangle

/-- The quarter turn of the plane, clockwise. -/
def quarterTurn : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

theorem quarterTurn_apply (x : ℝ × ℝ) : quarterTurn x = (x.2, -x.1) :=
  rfl

/-- The quarter turn keeps the cross. -/
theorem quarterTurn_mem_cross {r : ℝ} {x : ℝ × ℝ} : quarterTurn x ∈ cross r ↔ x ∈ cross r := by
  have h : (∃ m : ℤ, |-x.1 - m| < r) ↔ ∃ m : ℤ, |x.1 - m| < r := by
    refine (Equiv.neg ℤ).exists_congr fun m => ?_
    rw [← abs_neg]
    simp [add_comm]
  rw [mem_cross, mem_cross, quarterTurn_apply, h, or_comm]

theorem quarterTurn_fst : quarterTurn (1, 0) = -(0, 1) := by
  simp [quarterTurn_apply]

theorem quarterTurn_snd : quarterTurn (0, 1) = (1, 0) := by
  simp [quarterTurn_apply]

theorem quarterTurn_meridian (v : ℝ) : quarterTurn (0, v) = (v, 0) := by
  simp [quarterTurn_apply]

theorem signedArea_neg_left (a b : ℂ) : signedArea (-a) b = signedArea b a := by
  simp only [signedArea, Complex.neg_re, Complex.neg_im]
  ring

theorem signedArea_neg_right (a b : ℂ) : signedArea a (-b) = -signedArea a b := by
  simp only [signedArea, Complex.neg_re, Complex.neg_im]
  ring

/-- The quarter turn maps the cross onto itself. -/
theorem image_quarterTurn_cross (r : ℝ) : quarterTurn '' cross r = cross r := by
  refine Subset.antisymm (image_subset_iff.2 fun x => quarterTurn_mem_cross.2) fun x hx => ?_
  refine ⟨quarterTurn.symm x, quarterTurn_mem_cross.1 ?_, quarterTurn.apply_symm_apply x⟩
  rwa [quarterTurn.apply_symm_apply]

section Turned

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The turned coordinates are local diffeomorphisms on the cross. -/
theorem isLocalDiffeomorphAt_turned {x : ℝ × ℝ} (hx : x ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (F.torus ∘ quarterTurn) x :=
  IsLocalDiffeomorphAt.comp (hf := quarterTurn.toDiffeomorph.isLocalDiffeomorph x) (g := F.torus)
    (hg := F.torus_isLocalDiffeomorphAt _ (quarterTurn_mem_cross.2 hx))

/-- The derivative of the turned coordinates. -/
theorem mfderiv_turned {x : ℝ × ℝ} (hx : x ∈ cross F.radius) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.torus ∘ quarterTurn) x v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (quarterTurn x) (quarterTurn v) := by
  refine (mfderiv_comp_apply x ((F.torus_isLocalDiffeomorphAt _
    (quarterTurn_mem_cross.2 hx)).mdifferentiableAt (by simp))
    quarterTurn.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v).trans ?_
  rw [quarterTurn.hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

/-- The turned coordinates run against the second coordinate. -/
theorem mfderiv_turned_fst {x : ℝ × ℝ} (hx : x ∈ cross F.radius) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.torus ∘ quarterTurn) x ((1 : ℝ), (0 : ℝ)) : ℂ) =
      -(mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (quarterTurn x) ((0 : ℝ), (1 : ℝ)) : ℂ) := by
  let L : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (quarterTurn x)
  exact (mfderiv_turned F hx _).trans ((congrArg L quarterTurn_fst).trans (map_neg L _))

/-- The frame with the coordinates of the torus turned by a quarter: the longitude takes the place
of the meridian. -/
def turned : TriangleFrame S t where
  lower := F.lower
  band := F.band
  torus := F.torus ∘ quarterTurn
  radius := F.radius
  base := F.base
  radius_pos := F.radius_pos
  radius_lt := F.radius_lt
  lower_isSmoothEmbedding := F.lower_isSmoothEmbedding
  lower_disjoint := F.lower_disjoint
  isBand := F.isBand
  band_pos := F.band_pos
  band_disjoint := F.band_disjoint
  torus_periodic x m n := by
    have h := F.torus_periodic (quarterTurn x) n (-m)
    rwa [show ((quarterTurn x).1 + (n : ℝ), (quarterTurn x).2 + ((-m : ℤ) : ℝ)) =
      quarterTurn (x.1 + m, x.2 + n) by simp [quarterTurn_apply, add_comm]] at h
  torus_isLocalDiffeomorphAt _ hx := isLocalDiffeomorphAt_turned F hx
  torus_injective x hx y hy h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (quarterTurn_mem_cross.2 hx) _
      (quarterTurn_mem_cross.2 hy) h
    refine ⟨⟨-n, ?_⟩, m, hm⟩
    rw [Int.cast_neg, ← hn]
    simp only [quarterTurn_apply]
    ring
  torus_pos x hx := by
    have h := F.torus_pos _ (quarterTurn_mem_cross.2 hx)
    rw [mfderiv_turned_fst F hx, mfderiv_turned F hx, quarterTurn_snd]
    exact h.trans_eq (signedArea_neg_left _ _).symm
  band_ne_torus i p hp x hx := F.band_ne_torus i p hp _ (quarterTurn_mem_cross.2 hx)
  lower_transverse_core := F.lower_transverse_core
  lower_transverse_meridian k θ v h := by
    rw [mfderiv_turned F (F.meridian_mem_cross v), quarterTurn_snd, quarterTurn_meridian]
    refine F.lower_transverse_longitude k θ v ?_
    rwa [comp_apply, quarterTurn_meridian] at h
  lower_transverse_longitude k θ u h := by
    rw [mfderiv_turned_fst F (F.longitude_mem_cross u)]
    exact fun e => F.lower_transverse_meridian k θ (-u) h
      (neg_eq_zero.1 ((signedArea_neg_right _ _).symm.trans e))
  lower_avoids x h₁ h₂ := F.lower_avoids _ h₂ (by rwa [quarterTurn_apply, abs_neg])
  lower_avoids_phases := F.lower_avoids_phases
  lower_isPreconnected := F.lower_isPreconnected
  base_notMem := F.base_notMem
  base_outside := by
    rw [image_comp, image_quarterTurn_cross]
    exact F.base_outside
  outside_isPreconnected := by
    rw [image_comp, image_quarterTurn_cross]
    exact F.outside_isPreconnected

/-- The meridian system of the turned frame consists of the cores and the longitude. -/
theorem meridianSystem_turned : (turned F).meridianSystem = F.coreLongitude := by
  refine congrArg (Fin.snoc (α := fun _ => Circle → S) fun i => graphCircle (F.band i) 0) ?_
  exact congrArg Manifold.circleDescent
    (funext fun s => congrArg F.torus (quarterTurn_meridian (s / (2 * Real.pi))))

end Turned

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} (F : TriangleFrame S t)

/-- The families of a frame on a closed surface form an official Heegaard triple subordinate to a
framed knot, for every small width at which they do not separate the surface: the meridian system
holds the meridian, the middle family the framing and translates of the other circles. -/
theorem exists_isTwoHandleTriple (hS : _root_.Surface.IsOfType S (t + 1) 0 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      (∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) →
        IsTwoHandleTriple F.lower F.meridianSystem (F.middleSystem hε hε') F.base 1 := by
  obtain ⟨Q, K, circ, lo, hi, ch, q, -, -, ε₀, hε₀, h⟩ :=
    F.exists_isSmall (finite_singleton F.base) rfl (singleton_subset_iff.2
      ⟨mem_univ _, fun h => h.elim F.base_notMem F.base_notMem_coarse⟩)
  exact ⟨ε₀, hε₀, fun ε hε hε' hlt hc =>
    FloerTheory.NegativeDefinite.isTwoHandleTriple_frame (h ε hε hε' hlt) hS hc⟩

/-- The cores with the longitude hold the meridian of a framed knot as well: with the lower circles
and the middle family of the turned frame they form an official Heegaard triple subordinate to it,
for every small width at which the families do not separate the surface. -/
theorem exists_isTwoHandleTriple_coreLongitude (hS : _root_.Surface.IsOfType S (t + 1) 0 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      (∀ i, i ≠ 0 → IsPreconnected (circleSet ((turned F).families hε hε' i))ᶜ) →
        IsTwoHandleTriple F.lower F.coreLongitude ((turned F).middleSystem hε hε') F.base 1 := by
  rw [← meridianSystem_turned]
  exact exists_isTwoHandleTriple (turned F) hS

end Published2.Links.SurgeryTriangle
