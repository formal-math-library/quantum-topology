/-
The pieces of a surface that is cut along circles.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.SphereMaps
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# The pieces of a surface that is cut along circles

A surface cut along circles, with the holes closed by hemispheres, consists of what is left of the
old surface and of the hemispheres.  Every point of it is either what is left of a point off the
circles or lies on exactly one closed hemisphere, and on the rims the hemispheres are the limits of
the two sides of the circle.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces f ε N`: the pieces of the cut surface `N`.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.cap_eq_rest`: next to a rim a hemisphere is what is left of
  the old surface.
* `FurtherTheory.FRSGluing.CutPieces.rest_or_cap`: the two kinds of points.
-/

open BordismB Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

variable {M N : ClosedOrientedManifold 2} {ι : Type}

/-- The pieces of the surface `N` that is `M` cut along the circles of `f`, the part of
`SurfaceCut` without marked points and cobordism. -/
structure CutPieces (f : ι → S2 → M.carrier) (ε : ℝ) (N : ClosedOrientedManifold 2) where
  /-- There are finitely many circles. -/
  finite_index : Finite ι
  /-- The width of the annuli is admissible. -/
  width : 0 < ε ∧ ε < 1
  /-- On the annuli the maps `f i` are smooth and preserve orientation. -/
  collar_oriented : ∀ i u, |height u| < ε →
    IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M) (f i) u
  /-- The annuli are embedded disjointly. -/
  collar_injective : ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v
  /-- The map of what is left of `M`. -/
  rest : M.carrier → N.carrier
  /-- The maps of the upper and lower hemispheres, continued over the annulus. -/
  cap : ι → Bool → S2 → N.carrier
  /-- The rest is smooth and keeps its orientation. -/
  rest_oriented : ∀ x ∉ equators f, IsOrientedAt (M := M) (N := N) rest x
  /-- The rest is embedded. -/
  rest_injOn : InjOn rest (equators f)ᶜ
  /-- The caps are smooth and keep their orientation. -/
  cap_oriented : ∀ i b, ∀ u ∈ polarCap ε b,
    IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := N) (cap i b) u
  /-- The caps are embedded disjointly. -/
  cap_injective : ∀ i j b c, ∀ u ∈ polarCap ε b, ∀ v ∈ polarCap ε c,
    cap i b u = cap j c v → i = j ∧ b = c ∧ u = v
  /-- A cap meets the rest exactly in its half of the annulus, through `f`. -/
  overlap : ∀ x ∉ equators f, ∀ i b, ∀ u ∈ polarCap ε b,
    rest x = cap i b u ↔ side b * height u < 0 ∧ x = f i u
  /-- The pieces cover the surface. -/
  cover : ∀ y, (∃ x ∉ equators f, rest x = y) ∨ ∃ i b, ∃ u ∈ polarCap ε b, cap i b u = y

variable {f : ι → S2 → M.carrier} {ε : ℝ}

theorem mem_equators_iff {X : Type} {f : ι → S2 → X} {x : X} :
    x ∈ equators f ↔ ∃ i u, height u = 0 ∧ f i u = x := by
  simp [equators]

/-- The height changes sign with the side. -/
theorem abs_height_lt {b : Bool} {u : S2} (hε : 0 < ε) (h : u ∈ polarCap ε b)
    (hu : side b * height u ≤ 0) : |height u| < ε := by
  have h' : -ε < side b * height u := h
  cases b <;> simp only [side, Bool.false_eq_true, if_true, if_false, one_mul, neg_one_mul] at h' hu
  · exact abs_lt.2 ⟨by linarith, by linarith⟩
  · exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem mem_polarCap_of_nonneg {b : Bool} {u : S2} (hε : 0 < ε) (hu : 0 ≤ side b * height u) :
    u ∈ polarCap ε b :=
  lt_of_lt_of_le (neg_neg_iff_pos.2 hε) hu

theorem mem_polarCap_of_abs {b : Bool} {u : S2} (hu : |height u| < ε) : u ∈ polarCap ε b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  show -ε < side b * height u
  cases b <;> simp only [side, Bool.false_eq_true, if_true, if_false] <;> linarith

namespace CutPieces

variable (K : CutPieces f ε N)
include K

/-- Off the equator the annuli avoid the circles. -/
theorem collar_notMem {i : ι} {u : S2} (hu : |height u| < ε) (h0 : height u ≠ 0) :
    f i u ∉ equators f := fun h => by
  obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 h
  exact h0 ((K.collar_injective j i v u (by rw [hv, abs_zero]; exact K.width.1) hu e).2 ▸ hv)

/-- **Next to a rim a hemisphere is what is left of `M`.** -/
theorem cap_eq_rest {i : ι} {b : Bool} {u : S2} (hu : u ∈ polarCap ε b)
    (h : side b * height u < 0) : K.cap i b u = K.rest (f i u) :=
  ((K.overlap (f i u) (K.collar_notMem (abs_height_lt K.width.1 hu h.le)
    fun h0 => by simp [h0] at h) i b u hu).2 ⟨h, rfl⟩).symm

/-- **Every point is what is left of a point off the circles or lies on a closed hemisphere.** -/
theorem rest_or_cap (y : N.carrier) : (∃ x ∉ equators f, K.rest x = y) ∨
    ∃ i b u, 0 ≤ side b * height u ∧ K.cap i b u = y := by
  rcases K.cover y with h | ⟨i, b, u, hu, rfl⟩
  · exact Or.inl h
  · rcases lt_or_ge (side b * height u) 0 with h | h
    · exact Or.inl ⟨f i u, K.collar_notMem (abs_height_lt K.width.1 hu h.le)
        fun h0 => by simp [h0] at h, (K.cap_eq_rest hu h).symm⟩
    · exact Or.inr ⟨i, b, u, h, rfl⟩

/-- The two kinds of points are different. -/
theorem rest_ne_cap {x : M.carrier} (hx : x ∉ equators f) {i : ι} {b : Bool} {u : S2}
    (hu : 0 ≤ side b * height u) : K.rest x ≠ K.cap i b u := fun h =>
  not_lt.2 hu ((K.overlap x hx i b u (mem_polarCap_of_nonneg K.width.1 hu)).1 h).1

/-- The circles form a closed set. -/
theorem isClosed_equators : IsClosed (equators f) := by
  have := K.finite_index
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  have hc : IsCompact {u : S2 | height u = 0} :=
    (isClosed_eq continuous_height continuous_const).isCompact
  exact hc.image_of_continuousOn fun u (hu : height u = 0) =>
    (K.collar_oriented i u (by rw [hu, abs_zero]; exact K.width.1)).1.continuousAt.continuousWithinAt

omit K in
/-- A map that is oriented near a point is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_isOrientedAt {M N : ClosedOrientedManifold 2}
    {g : M.carrier → N.carrier} {x : M.carrier}
    (h : ∀ᶠ y in 𝓝 x, IsOrientedAt (M := M) (N := N) g y) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h.mono fun _ hy => hy.1)
    h.self_of_nhds.2.bijective_mfderiv

omit K in
theorem isOpen_polarCap (ε : ℝ) (b : Bool) : IsOpen (polarCap ε b) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_height)

/-- Off the circles `rest` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_rest {x : M.carrier} (hx : x ∉ equators f) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K.rest x :=
  isLocalDiffeomorphAt_of_isOrientedAt
    ((K.isClosed_equators.isOpen_compl.eventually_mem hx).mono fun y hy => K.rest_oriented y hy)

/-- The continued hemispheres are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_cap {i : ι} {b : Bool} {u : S2} (hu : u ∈ polarCap ε b) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (K.cap i b) u :=
  isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := N)
    (((isOpen_polarCap ε b).eventually_mem hu).mono fun v hv => K.cap_oriented i b v hv)

/-- The annuli are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_collar {i : ι} {u : S2} (hu : |height u| < ε) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f i) u :=
  isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := M)
    (((isOpen_lt continuous_height.abs continuous_const).eventually_mem hu).mono
      fun v hv => K.collar_oriented i v hv)

end CutPieces

/-- Every point of the equator is a limit of points on either side of it. -/
theorem exists_tendsto_of_height_eq_zero {u : S2} (hu : height u = 0) (b : Bool) :
    ∃ w : ℕ → S2, Filter.Tendsto w Filter.atTop (𝓝 u) ∧ ∀ n, side b * height (w n) < 0 := by
  obtain ⟨x, y, z, hp⟩ : ∃ x y z : ℝ, spacePoint u = (x, y, z) := ⟨_, _, _, rfl⟩
  have hz : z = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp).symm.trans hu
  have h1 : x ^ 2 + y ^ 2 = 1 := by
    have h := DefectTQFT.RoundSheets.sqLength_spacePoint u
    simpa [hp, sqLength, hz] using h
  let p : ℝ → ℝ × ℝ × ℝ := fun t => (Real.cos t * x, Real.cos t * y, Real.sin t)
  have hq : ∀ t, sqLength (p t) = 1 := fun t => by
    simp only [sqLength, p]
    linear_combination Real.cos t ^ 2 * h1 + Real.sin_sq_add_cos_sq t
  have hc : Continuous fun t => ofSpace (p t) := continuous_iff_continuousAt.2 fun t =>
    (contMDiffAt_ofSpace (by rw [hq]; exact one_pos)).continuousAt.comp
      (f := p) (by fun_prop)
  have h0 : ofSpace (p 0) = u := by
    rw [← DefectTQFT.RoundSheets.ofSpace_spacePoint u, hp, hz]
    simp [p]
  have hs : ∀ n : ℕ, 0 < Real.sin (1 / ((n : ℝ) + 1)) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) (lt_of_le_of_lt ?_ (by
      linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi))
    rw [div_le_one hn]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨fun n => ofSpace (p (-side b * (1 / ((n : ℝ) + 1)))), ?_, fun n => ?_⟩
  · have h := (hc.tendsto 0).comp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (-side b) |>.trans (by rw [mul_zero]))
    rwa [h0] at h
  · rw [height, spacePoint_ofSpace_of_sqLength (hq _)]
    cases b
    · simpa [side, p] using hs n
    · simpa [side, p] using hs n


end FurtherTheory.FRSGluing

end
