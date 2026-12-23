/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPicture

/-!
# Half-discs that widen away from the wall

At the port of a boundary edge the half-plane coordinates of the face give half-discs of the
surface.  The places may depend on the distance from the edge, so that a half-disc is narrow at the
edge and reaches beyond the port away from it.  One of them is a strip of two strands at the edge
and contains a vertex beside the port further on.

## Main definitions

* `FurtherTheorems.SLnInjective.funnelDisc`: the half-disc.
* `FurtherTheorems.SLnInjective.Strip.IsFunnel`: a funnel from a strip to a vertex.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceCharts.isOrientedHalfDisc_funnelDisc`: it is a half-disc, and
  injective.
* `FurtherTheorems.SLnInjective.Strip.exists_isFunnel`: there is a funnel.
-/

open scoped Manifold ContDiff
open Set Function Real Skein Skein.WebPicture Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The half-disc at a port whose places depend on the distance from the edge. -/
def funnelDisc {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (r : ℝ) (g : ℝ → ℝ → ℝ)
    (x : EuclideanHalfSpace 2) : S :=
  c !₂[r * x.1 0, g (x.1 0) (x.1 1)]

section Plane

variable {g : ℝ → ℝ → ℝ}

/-- The map of the plane that scales the first coordinate and moves the second one by a function
of both. -/
def funnelMap (r : ℝ) (g : ℝ → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[r * z 0, g (z 0) (z 1)]

/-- The map is smooth if the function is. -/
theorem contDiff_funnelMap (r : ℝ) (hg : ContDiff ℝ ∞ (uncurry g)) :
    ContDiff ℝ ∞ (funnelMap r g) := by
  have h := fun i => contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
    (n := ∞)) i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (h 0)
  · exact hg.comp ((h 0).prodMk (h 1))

/-- The map preserves orientation if the function increases in the second coordinate. -/
theorem det_fderiv_funnelMap_pos {r : ℝ} (hr : 0 < r) (hg : ContDiff ℝ ∞ (uncurry g))
    (hg' : ∀ t y, 0 < deriv (g t) y) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (funnelMap r g) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hp : ∀ j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasFDerivWithinAt_euclidean (t := univ)).1
    ((contDiff_funnelMap r hg).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hG := (hg.differentiable (by simp) (z 0, z 1)).hasFDerivAt
  have h0 : ∀ v, fderiv ℝ (funnelMap r g) z v 0 = r * v 0 := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
      (((h1 0).hasFDerivAt Filter.univ_mem).unique ((hp 0).const_mul r))
  have h2 : ∀ v, fderiv ℝ (funnelMap r g) z v 1 = fderiv ℝ (uncurry g) (z 0, z 1) (v 0, v 1) :=
    fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
      (((h1 1).hasFDerivAt Filter.univ_mem).unique (HasFDerivAt.comp (g := uncurry g)
        (f := fun y : EuclideanSpace ℝ (Fin 2) => (y 0, y 1)) z hG ((hp 0).prodMk (hp 1))))
  have h3 : fderiv ℝ (uncurry g) (z 0, z 1) (0, 1) = deriv (g (z 0)) (z 1) :=
    (HasDerivAt.deriv (f := g (z 0)) (hG.comp_hasDerivAt (z 1)
      ((hasDerivAt_const (z 1) (z 0)).prodMk (hasDerivAt_id (z 1))))).symm
  rw [HalfPlaneBoundary.det_eq]
  simp only [h0, h2]
  simpa [h3] using mul_pos hr (hg' (z 0) (z 1))

end Plane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- **The half-disc** at the port of a boundary edge: only at the edge itself it has to be in the
window of the port. -/
theorem IsFaceCharts.isOrientedHalfDisc_funnelDisc (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : lam.IsBoundaryEdge (lam.side f k)) {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (uncurry g)) (hg' : ∀ t y, 0 < deriv (g t) y)
    (hgk : ∀ y, |g 0 y - portPlace k| < 1 / 2) :
    IsOrientedHalfDisc o (funnelDisc (κ f) r g) ∧ Function.Injective (funnelDisc (κ f) r g) := by
  let σ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨funnelMap r g x.1, mul_nonneg hr.le x.2⟩
  have hσ : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (σ ((𝓡∂ 2).symm y)) = funnelMap r g y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ σ := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact (contDiff_funnelMap r hg).contDiffOn.congr fun y hy => hσ y hy
  have hσo : halfPlaneOrientation.Preserves halfPlaneOrientation σ :=
    (Manifold.Orientation.preserves_ofModel_iff _ hs.continuous
      ((contDiff_funnelMap r hg).differentiable (by simp)) fun y hy => hσ y hy).2
      fun _ => det_fderiv_funnelMap_pos hr hg hg' _
  have hgk' : ∀ t, t = 0 → ∀ y, |g t y - portPlace k| < 1 / 2 := fun t ht y => ht ▸ hgk y
  -- the points of the boundary
  have hB : ∀ x, funnelDisc (κ f) r g x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0 := fun x => by
    refine ⟨fun h => by_contra fun h0 => ?_, fun h0 => ?_⟩
    · exact hk.notMem_boundary (p := !₂[r * x.1 0, g (x.1 0) (x.1 1)])
        (mul_pos hr (lt_of_le_of_ne x.2 (Ne.symm h0))) h
    · exact (hk.mem_boundary_iff hb (p := !₂[r * x.1 0, g (x.1 0) (x.1 1)])
        (mul_nonneg hr.le x.2) (hgk' _ h0 _)).2 (mul_eq_zero_of_right r h0)
  have hinj : Function.Injective (funnelDisc (κ f) r g) := fun x y hxy => by
    have h0 : x.1 0 = 0 ↔ y.1 0 = 0 := (hB x).symm.trans (hxy ▸ hB y)
    have h : (!₂[r * x.1 0, g (x.1 0) (x.1 1)] : EuclideanSpace ℝ (Fin 2)) =
        !₂[r * y.1 0, g (y.1 0) (y.1 1)] := by
      by_cases hx : x.1 0 = 0
      · exact hk.eq_of_apply_eq_port hb (mul_nonneg hr.le x.2) (mul_nonneg hr.le y.2)
          (hgk' _ hx _) (hgk' _ (h0.1 hx) _) hxy
      · exact hk.injOn f (mul_pos hr (lt_of_le_of_ne x.2 (Ne.symm hx)))
          (mul_pos hr (lt_of_le_of_ne y.2 fun h => hx (h0.2 h.symm))) hxy
    have e0 : x.1 0 = y.1 0 := mul_left_cancel₀ hr.ne'
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    have e1 : g (x.1 0) (x.1 1) = g (y.1 0) (y.1 1) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    rw [e0] at e1
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact e0
    · exact (strictMono_of_deriv_pos (hg' _)).injective e1
  have hc : ∀ x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) (σ x) ∧
      halfPlaneOrientation.PreservesAt o (fun y : EuclideanHalfSpace 2 => κ f y.1) (σ x) := by
    intro x
    by_cases hx : x.1 0 = 0
    · exact hk.contMDiffAt_half hb (hgk' _ hx _)
    · have hp : 0 < (σ x).1 0 := mul_pos hr (lt_of_le_of_ne x.2 (Ne.symm hx))
      have hi := HalfPlanes.contMDiff_incl 2
      refine ⟨(hk.contMDiffAt f _ hp).comp (σ x) (hi (σ x)), ?_⟩
      exact Manifold.Orientation.PreservesAt.comp (g := κ f) (f := HalfPlanes.incl 2)
        (hk.preservesAt f _ hp) (HalfPlanes.preserves_incl 2 _ (σ x))
        ((hk.contMDiffAt f _ hp).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  refine ⟨⟨fun x => (hc x).1.comp x (hs x), fun x => ?_, hinj.injOn, hB⟩, hinj⟩
  exact Manifold.Orientation.PreservesAt.comp (g := fun y : EuclideanHalfSpace 2 => κ f y.1)
    (f := σ) (hc x).2 (hσo x) ((hc x).1.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))

/-- The places `g` of a *funnel* from the strip `T` at the port of the side `k` to a vertex with `n`
legs beside this port, at every distance from the edge.  Near the edge the places are those of the
strip, and further on they reach from the vertex at the place `portPlace k - 1` to the strip.  The
two strands of the strip stay at their places `a`. -/
structure Strip.IsFunnel {N j : ℕ} (T : Strip N j 2) (k : Fin 3) (n : ℕ) (a : Fin 2 → ℝ)
    (g : ℝ → ℝ → ℝ) : Prop where
  /-- The places of the two strands. -/
  place : ∀ (i : Fin 2) (l : Fin N), (l : ℕ) = j + i →
    strandPlace k N l = portPlace k - 1 + a i / 4
  /-- The places are smooth. -/
  contDiff : ContDiff ℝ ∞ (uncurry g)
  /-- The places increase. -/
  deriv_pos : ∀ t y, 0 < deriv (g t) y
  /-- Near the edge. -/
  near : ∀ t ≤ 3 / 4, ∀ y, g t y = T.place k (N / 2 * (y - a 0) - 1 / 2)
  /-- Away from the edge. -/
  far : ∀ t, 7 / 8 ≤ t → ∀ y, -(1 - 1 / (2 * (n : ℝ))) ≤ y → y ≤ a 1 →
    g t y = portPlace k - 1 + y / 4
  /-- The two strands. -/
  strand : ∀ t i, g t (a i) = portPlace k - 1 + a i / 4
  /-- The funnel is not much wider than the vertex and the port. -/
  mem_Ioo : ∀ t y, g t y ∈ Ioo (portPlace k - 5 / 4) (portPlace k + 3 / 8)
  /-- The other strands on the right are outside the funnel. -/
  lt_strandPlace : ∀ t y, ∀ l : Fin N, j + 1 < (l : ℕ) → g t y < strandPlace k N l

/-- **There is a funnel from a strip to a vertex beside the port.** -/
theorem Strip.exists_isFunnel {N j n : ℕ} (hn : 0 < n) (hj : j + 2 ≤ N) (T : Strip N j 2)
    (k : Fin 3) {a : Fin 2 → ℝ} (ha : ∀ (i : Fin 2) (l : Fin N), (l : ℕ) = j + i →
      strandPlace k N l = portPlace k - 1 + a i / 4) : ∃ g, T.IsFunnel k n a g := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjN : (j : ℝ) + 2 ≤ N := by exact_mod_cast hj
  -- the two strands
  have hA : ∀ i : Fin 2, a i = 4 + (2 * (j + (i : ℕ)) + 1 - N) / N := fun i => by
    have h := ha i ⟨j + i, by omega⟩ rfl
    rw [strandPlace, strandPos] at h
    push_cast at h
    linarith
  have hA0 : a 0 = 4 + (2 * j + 1 - N) / N := by simpa using hA 0
  have hA1 : a 1 = a 0 + 2 / N := by
    rw [hA, hA0]
    field_simp
    push_cast [Fin.val_one]
    ring
  have hA3 : 3 < a 0 := by
    have : -1 < (2 * j + 1 - N) / (N : ℝ) := by
      rw [lt_div_iff₀ hN]
      linarith
    linarith
  have hA1' : a 1 / 4 + 1 / (4 * N) ≤ 5 / 4 := by
    rw [hA1, hA0]
    have : (2 * j + 1 - N) / (N : ℝ) + 2 / N + 1 / N ≤ 1 := by
      rw [← add_div, ← add_div, div_le_one hN]
      linarith
    have e : 1 / (4 * (N : ℝ)) = 1 / N / 4 := by ring
    linarith
  -- away from the edge
  have hn' : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hn2 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    gcongr
    linarith
  have hN2 : 0 < 2 / (N : ℝ) := by positivity
  obtain ⟨s, hs, hs', hsm, hsid⟩ := Bigon.exists_compressLineIcc (l := -1)
    (lo := -(1 - 1 / (2 * (n : ℝ)))) (hi := a 1) (r := a 1 + 1 / N) (by linarith)
    (by linarith) (lt_add_of_pos_right _ (by positivity))
  set h : ℝ → ℝ := fun y => portPlace k - 1 + s y / 4 with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_const.add (hs.div_const 4)
  have hhd : ∀ y, HasDerivAt h (deriv s y / 4) y := fun y =>
    ((hs.differentiable (by simp) y).hasDerivAt.div_const 4).const_add _
  have hai : ∀ i, a i ∈ Icc (-(1 - 1 / (2 * (n : ℝ)))) (a 1) :=
    Fin.forall_fin_two.2 ⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  have hh0 : ∀ i, h (a i) = portPlace k - 1 + a i / 4 := fun i =>
    congrArg (fun y => portPlace k - 1 + y / 4) (hsid _ (hai i))
  have hhlt : ∀ y, h y < portPlace k - 1 + a 1 / 4 + 1 / (4 * N) := fun y => by
    have e : 1 / (4 * (N : ℝ)) = 1 / N / 4 := by ring
    rw [hh, e]
    linarith [(hsm y).2]
  -- at the edge
  obtain ⟨hP, hP'⟩ := T.contDiff_place k
  set q : ℝ → ℝ := fun y => T.place k (N / 2 * (y - a 0) - 1 / 2) with hq
  have hqs : ContDiff ℝ ∞ q :=
    hP.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)
  have hqd : ∀ y, HasDerivAt q (deriv (T.place k) (N / 2 * (y - a 0) - 1 / 2) * (N / 2)) y :=
    fun y => (hP.differentiable (by simp) _).hasDerivAt.comp y
      (((((hasDerivAt_id y).sub_const (a 0)).const_mul (N / 2 : ℝ)).sub_const
        (1 / 2)).congr_deriv (mul_one _))
  have hstr : ∀ (i : Fin 2) (l : Fin N), (l : ℕ) = j + i →
      T.place k (strandPos 2 i) = strandPlace k N l := fun i l hl => by
    have h1 := abs_strandPos_lt_one i
    rw [Strip.place, T.squeeze_eq _ ⟨neg_le_of_abs_le h1.le, le_of_abs_le h1.le⟩,
      ← T.strand i l hl, strandPlace]
  have hq0 : ∀ i, q (a i) = portPlace k - 1 + a i / 4 := fun i => by
    rw [← ha i ⟨j + i, by omega⟩ rfl, ← hstr i _ rfl, hq]
    refine congrArg (T.place k) ?_
    fin_cases i
    · simp [strandPos]
      norm_num
    · simp [strandPos, hA1]
      field_simp
      norm_num
  have hqlt : ∀ (y : ℝ) (l : Fin N), j + 1 < (l : ℕ) → q y < strandPlace k N l := by
    intro y l hl
    by_contra hc
    have h1 := hstr 1 ⟨j + 1, by omega⟩ rfl
    have h2 : strandPlace k N ⟨j + 1, by omega⟩ < strandPlace k N l := by
      have : ((j : ℝ) + 1) < l := by exact_mod_cast hl
      rw [strandPlace, strandPlace, strandPos, strandPos]
      push_cast
      gcongr
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hP.continuous.continuousOn
      (show strandPlace k N l ∈ uIcc (T.place k (strandPos 2 1))
        (T.place k (N / 2 * (y - a 0) - 1 / 2)) from
        mem_uIcc.2 (Or.inl ⟨h1.trans_le h2.le, not_lt.1 hc⟩))
    exact (T.other l (fun i => by omega) c).1 (by
      rw [strandPlace, Strip.place] at hc
      linarith)
  -- between them
  set c : ℝ → ℝ := fun t => smoothTransition (8 * t - 6) with hc
  have hcs : ContDiff ℝ ∞ c :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hc0 : ∀ t, 0 ≤ c t := fun t => smoothTransition.nonneg _
  have hc1 : ∀ t, 0 ≤ 1 - c t := fun t => sub_nonneg.2 (smoothTransition.le_one _)
  have hc01 : ∀ t, 1 - c t + c t = 1 := fun t => sub_add_cancel _ _
  have hcr : ∀ t, 7 / 8 ≤ t → c t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by linarith)
  have hmix : ∀ {A : Set ℝ}, Convex ℝ A → ∀ {x y : ℝ} (t : ℝ), x ∈ A → y ∈ A →
      (1 - c t) * x + c t * y ∈ A := fun hA _ _ t hx hy => hA hx hy (hc1 t) (hc0 t) (hc01 t)
  refine ⟨fun t y => (1 - c t) * q y + c t * h y, ha, ?_, fun t y => ?_, fun t ht y => ?_,
    fun t ht y hy hy' => ?_, fun t i => ?_, fun t y => ⟨?_, ?_⟩, fun t y l hl => ?_⟩
  · exact ((contDiff_const.sub (hcs.comp contDiff_fst)).mul (hqs.comp contDiff_snd)).add
      ((hcs.comp contDiff_fst).mul (hhs.comp contDiff_snd))
  · refine (((hqd y).const_mul (1 - c t)).add ((hhd y).const_mul (c t))).deriv.symm ▸ ?_
    exact hmix (convex_Ioi 0) t (mul_pos (hP' _) (by positivity)) (div_pos (hs' y) (by norm_num))
  · have : c t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [this, hq]
  · simp [hcr t ht, hh, hsid y ⟨hy, hy'⟩]
  · rw [hq0, hh0, ← add_mul, hc01, one_mul]
  · refine hmix (convex_Ioi _) t ?_ ?_
    · have := neg_lt_of_abs_lt (T.abs_place_sub_lt k (N / 2 * (y - a 0) - 1 / 2))
      exact mem_Ioi.2 (by rw [hq]; linarith)
    · exact mem_Ioi.2 (by rw [hh]; linarith [(hsm y).1])
  · refine hmix (convex_Iio _) t ?_ ?_
    · have := lt_of_abs_lt (T.abs_place_sub_lt k (N / 2 * (y - a 0) - 1 / 2))
      exact mem_Iio.2 (by rw [hq]; linarith)
    · exact mem_Iio.2 (by linarith [hhlt y])
  · refine hmix (convex_Iio _) t (hqlt y l hl) (mem_Iio.2 ((hhlt y).trans_le ?_))
    have h1 := ha 1 ⟨j + 1, by omega⟩ rfl
    have h2 : (j : ℝ) + 2 ≤ l := by exact_mod_cast hl
    have e : 1 / (4 * (N : ℝ)) = 1 / N / 4 := by ring
    rw [← h1, strandPlace, strandPlace, strandPos, strandPos, add_assoc, e, ← add_div, ← add_div]
    push_cast
    gcongr
    linarith

/-- The two strands of a funnel are beside the vertex.  (The name `Strip.IsFunnel.place` is taken by
the field of the structure.) -/
theorem Strip.IsFunnel.place_bounds {N j n : ℕ} {T : Strip N j 2} {k : Fin 3} {a : Fin 2 → ℝ}
    {g : ℝ → ℝ → ℝ} (h : T.IsFunnel k n a g) (hj : j + 2 ≤ N) :
    3 < a 0 ∧ a 1 = a 0 + 2 / N ∧ a 1 < 5 := by
  have h0 := h.place 0 ⟨j, by omega⟩ (by simp)
  have h1 := h.place 1 ⟨j + 1, by omega⟩ rfl
  have h2 := _root_.abs_lt.1 (abs_strandPos_lt_one (⟨j, by omega⟩ : Fin N))
  have h3 := _root_.abs_lt.1 (abs_strandPos_lt_one (⟨j + 1, by omega⟩ : Fin N))
  rw [strandPlace] at h0 h1
  refine ⟨by linarith, ?_, by linarith⟩
  have e : strandPos N ⟨j + 1, by omega⟩ = strandPos N ⟨j, by omega⟩ + 2 / N := by
    rw [strandPos, strandPos, ← add_div]
    push_cast
    ring
  linarith

end FurtherTheorems.SLnInjective
