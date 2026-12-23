/-
The Euler measure of a triply periodic domain from a surface that represents it.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.EulerField
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberExists

/-!
# The Euler measure of a triply periodic domain

A triply periodic domain of three families of circles is represented by a map of a compact surface
with boundary whose boundary runs in the circles.  The Euler number of the tangent bundle pulled
back by this map, relative to the outward normal, depends on the domain alone: it is a quarter of
the Euler term in the formula for the Chern pairing of a class of triangles.

## Main definitions

* `FurtherNotions.TriangleChern.IsRepresentative a b c P F e Φ`: the map represents the domain.

## Main results

* `FurtherNotions.TriangleChern.IsRepresentative.exists_isEulerNumber`: representatives have a relative
  Euler number.
* `FurtherNotions.TriangleChern.IsRepresentative.isEulerNumber_iff`: the Euler term is four times the
  relative Euler number of every representative.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass PoleDegree
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Real ComplexConjugate

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {d : ℕ}

/-- The map `Φ` of the piece `F` of a surface, bounded by the curves `e`, *represents* the domain
`P` of the three families `a`, `b`, `c` of circles: it is smooth, an immersion along the boundary,
maps each boundary curve into one of the circles, and a regular value off the circles has as many
preimages in `F`, counted with the signs of the determinants of the derivative, as the value of
`P` there says. -/
structure IsRepresentative (a b c : Fin d → Circle → S) (P : S → ℤ) {m : ℕ} (F : Set T)
    (e : Fin m → Circle → T) (Φ : T → S) : Prop where
  /-- The curves bound the piece. -/
  isPiece : IsPiece F e
  /-- The map is smooth. -/
  contMDiffAt : ∀ x ∈ F, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ x
  /-- Along the boundary the map is an immersion. -/
  det_ne_zero : ∀ k t, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (e k t) : ℂ →L[ℝ] ℂ).det ≠ 0
  /-- Each boundary curve is mapped into a circle. -/
  range_subset : ∀ k, ∃ i, range (Φ ∘ e k) ⊆ range (a i) ∨ range (Φ ∘ e k) ⊆ range (b i) ∨
    range (Φ ∘ e k) ⊆ range (c i)
  /-- The domain counts the preimages. -/
  sum_sign_eq : ∀ p ∈ offTriple a b c,
    (∀ x ∈ F, Φ x = p → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0) →
    ∑ᶠ x ∈ F ∩ Φ ⁻¹' {p},
      (SignType.sign (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det : ℤ) = P p

/-- A vector parallel to one that crosses a third crosses it too. -/
theorem im_ne_zero_of_parallel {u v w : ℂ} (hu : u ≠ 0) (h : (conj v * u).im = 0)
    (hw : (conj v * w).im ≠ 0) : (conj u * w).im ≠ 0 := by
  have hv : v ≠ 0 := fun e => hw (by simp [e])
  have hn := (Complex.normSq_pos.2 hv).ne'
  have hr : (conj v * u).re ≠ 0 := fun e => mul_ne_zero ((map_ne_zero _).2 hv) hu
    (Complex.ext e h)
  have key : Complex.normSq v * (conj u * w).im = (conj v * u).re * (conj v * w).im -
      (conj v * u).im * (conj v * w).re := by
    simp only [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [h, zero_mul, sub_zero] at key
  exact fun e => mul_ne_zero hr hw (by rw [← key, e, mul_zero])

omit [ChartedSpace ℂ S] [TopologicalSpace S] in
/-- The points of the circles are not off them. -/
theorem notMem_offTriple (a b c : Fin d → Circle → S) : (∀ i t, a i t ∉ offTriple a b c) ∧
    (∀ i t, b i t ∉ offTriple a b c) ∧ ∀ i t, c i t ∉ offTriple a b c :=
  ⟨fun i t h => h (Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))),
    fun i t h => h (Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))),
    fun i t h => h (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))⟩

/-- A field that points to sides of curves crosses them. -/
theorem im_ne_zero_of_pointsTo {g : Fin d → Circle → S} {s : Fin d → ℝ} {V : S → ℂ}
    (h : PointsTo g s V) (i : Fin d) (t : Circle) : (conj (velocity (g i) t) * V (g i t)).im ≠ 0 :=
  fun e => by simpa [e] using h i t

variable [RiemannSurface S] [RiemannSurface T] [CompactSpace S] {a b c : Fin d → Circle → S}
  {z : S} {P : S → ℤ} {m : ℕ} {F : Set T} {e : Fin m → Circle → T} {Φ : T → S}

/-- **A field for a representative.**  A field that crosses the circles changes off them to one
whose zeros are finitely many regular values of a given representative.  The new field crosses the
image of the boundary. -/
theorem IsRepresentative.exists_field (hR : IsRepresentative a b c P F e Φ) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) {V : S → ℂ} (hV : IsContinuousField V)
    {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V) (hPb : PointsTo b sb V)
    (hPc : PointsTo c sc V) :
    ∃ W, IsContinuousField W ∧ {p | W p = 0}.Finite ∧ (∀ p ∉ offTriple a b c, W p = V p) ∧
      (∀ p, W p = 0 → p ∈ offTriple a b c) ∧
      (∀ x ∈ F, W (Φ x) = 0 → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0) ∧
      ∀ k t, (conj (velocity (Φ ∘ e k) t) * W (Φ (e k t))).im ≠ 0 := by
  have hΦd : ∀ x ∈ F, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x := fun x hx =>
    (hR.contMDiffAt x hx).mdifferentiableAt (by simp)
  obtain ⟨haC, hbC, hcC⟩ := notMem_offTriple a b c
  have hclosed : IsClosed (offTriple a b c)ᶜ := by
    rw [offTriple, compl_compl]
    exact ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).union
        (isClosed_iUnion_of_finite hc.isClosed_range)
  have hVC : ∀ p ∈ (offTriple a b c)ᶜ, V p ≠ 0 := by
    rw [offTriple, compl_compl]
    rintro p ((hp | hp) | hp) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exacts [hPa.ne_zero i t, hPb.ne_zero i t, hPc.ne_zero i t]
  obtain ⟨W, hW, hWC, hfin, hWreg⟩ := exists_field_zeros_mem hV hclosed hVC
    (dense_regular_values hR.isPiece.isCompact hΦd)
  refine ⟨W, hW, hfin, hWC, fun p h => by_contra fun hp => hVC p hp ((hWC p hp).symm.trans h),
    fun x hx h => hWreg _ h x hx rfl, fun k t => ?_⟩
  have heF : ∀ t, e k t ∈ F := fun t => (hR.isPiece.mem_and_notMem_interior k t).1
  have he := hR.isPiece.isCurveFamily.contMDiff k
  have hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => Φ (e k (Circle.exp θ)) := fun θ =>
    ((hR.contMDiffAt _ (heF _)).of_le (by simp)).comp θ (he θ)
  have hvel : velocity (Φ ∘ e k) t ≠ 0 := fun h => by
    have key : ∀ {a b : ℂ}, (conj a * b).im ≠ 0 → a ≠ 0 := fun h e => h (by simp [e])
    exact key (im_conj_mul_quarter_ne_zero (hR.det_ne_zero k t)
      (hR.isPiece.isCurveFamily.velocity_ne_zero k t))
      ((velocity_comp he hδ (hasFDerivAt_mfderiv (hΦd _ (heF t)))).symm.trans h)
  have key : ∀ {g : Fin d → Circle → S} {s : Fin d → ℝ}, IsCurveFamily g → PointsTo g s V →
      (∀ i t, g i t ∉ offTriple a b c) → ∀ i, range (Φ ∘ e k) ⊆ range (g i) →
      (conj (velocity (Φ ∘ e k) t) * W (Φ (e k t))).im ≠ 0 := fun {g s} hg hgV hgC i h => by
    obtain ⟨u, hu⟩ := h (mem_range_self t)
    have h1 := im_ne_zero_of_pointsTo hgV i u
    rw [← hWC _ (hgC i u), hu] at h1
    exact im_ne_zero_of_parallel hvel (im_velocity_eq_zero (hg.contMDiff i) (hg.injective i) hδ h
      (hg.velocity_ne_zero i u) hu) h1
  obtain ⟨i, h | h | h⟩ := hR.range_subset k
  exacts [key ha hPa haC i h, key hb hPb hbC i h, key hc hPc hcC i h]

/-- **Representatives have an Euler number.** -/
theorem IsRepresentative.exists_isEulerNumber (hR : IsRepresentative a b c P F e Φ)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) {V : S → ℂ}
    (hV : IsContinuousField V) {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V)
    (hPb : PointsTo b sb V) (hPc : PointsTo c sc V) : ∃ n, IsEulerNumber F e Φ n := by
  obtain ⟨W, hW, hfin, -, -, hreg, htr⟩ := hR.exists_field ha hb hc hV hPa hPb hPc
  have hfinX := finite_preimage hR.isPiece.isCompact
    (fun x hx => (hR.contMDiffAt x hx).mdifferentiableAt (by simp)) hfin hreg
  exact FurtherNotions.TriangleChern.exists_isEulerNumber hR.isPiece
    (fun x hx => (hR.contMDiffAt x hx).of_le (by simp)) hR.det_ne_zero hW hfin htr
    (X := hfinX.toFinset) (fun x => by simp) fun x hx =>
      hreg x (hfinX.mem_toFinset.1 hx).1 (hfinX.mem_toFinset.1 hx).2

open scoped Classical in
/-- **The Euler term and the relative Euler number.**  The Euler term of a triply periodic domain
is four times the Euler number, relative to the outward normal, of the tangent bundle pulled back
to any surface that represents the domain. -/
theorem IsRepresentative.isEulerNumber_iff (hR : IsRepresentative a b c P F e Φ)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hac : Crosses a c) (hbc : Crosses b c) {V σ : S → ℂ} (hV : IsContinuousField V)
    {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V) (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c) {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {n : ℤ} :
    IsEulerNumber F e Φ n ↔
      eulerValue a b c V σ Z sgn P ja jb jc = ((4 * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
  have key : ∀ {n : ℤ}, IsEulerNumber F e Φ n →
      eulerValue a b c V σ Z sgn P ja jb jc = ((4 * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    intro n hn
    obtain ⟨W, hW, hfin, hWC, hoff, hreg, htr⟩ := hR.exists_field ha hb hc hV hPa hPb hPc
    choose j hj using exists_index hW hfin
    -- the field does not turn against the circles
    have hturn : ∀ {g : Fin d → Circle → S} {s : Fin d → ℝ}, IsCurveFamily g → PointsTo g s V →
        (∀ i t, g i t ∉ offTriple a b c) → ∀ i, Winds (fun θ => velocity (g i) (Circle.exp θ) /
          W (g i (Circle.exp θ))) ((0 : Fin d → ℤ) i) := fun {g s} hg hgV hgC i => by
      have h := fun t => im_ne_zero_of_pointsTo hgV i t
      simp only [← hWC _ (hgC i _)] at h
      have hW0 : ∀ t, W (g i t) ≠ 0 := fun t e => h t (by simp [e])
      exact winds_zero_of_im_ne_zero (SpinPairing.continuous_velocity_div (hg.contMDiff i)
        (O := {p | W p ≠ 0}) (fun φ hφ => (hW φ hφ).mono inter_subset_left) (fun p hp => hp)
        fun θ => hW0 _) (fun θ => (im_div_ne_zero (h _)).2)
        (by rw [Circle.exp_two_pi, Circle.exp_zero])
    -- count the preimages of its zeros
    have hfinX := finite_preimage hR.isPiece.isCompact
      (fun x hx => (hR.contMDiffAt x hx).mdifferentiableAt (by simp)) hfin hreg
    have hmain := hn.eq_sum hR.isPiece (fun x hx => (hR.contMDiffAt x hx).of_le (by simp))
      hR.det_ne_zero hW hfin htr hj (X := hfinX.toFinset) (fun x => by simp) fun x hx =>
        hreg x (hfinX.mem_toFinset.1 hx).1 (hfinX.mem_toFinset.1 hx).2
    have hcount : n = ∑ q ∈ hfin.toFinset, j q * P q := by
      rw [hmain, ← Finset.sum_fiberwise_of_maps_to (t := hfin.toFinset) (g := Φ) fun x hx =>
        hfin.mem_toFinset.2 (hfinX.mem_toFinset.1 hx).2]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq0 : W q = 0 := hfin.mem_toFinset.1 hq
      have hset : F ∩ Φ ⁻¹' {q} = ↑(hfinX.toFinset.filter (Φ · = q)) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Finset.coe_filter,
          Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hq0⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [← hR.sum_sign_eq q (hoff q hq0) fun x hx h => hreg x hx (h ▸ hq0), hset,
        finsum_mem_coe_finset, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2, mul_comm]
    obtain ⟨haC, hbC, hcC⟩ := notMem_offTriple a b c
    rw [eulerValue_eq_sum_of_field ha hb hc hab hac hbc hV hPa hPb hPc hσ hzero hsgn hZoff
      (fun q hq => hoff q (hfin.mem_toFinset.1 hq)) (fun φ hφ => (hW φ hφ).mono sdiff_subset)
      (fun p hp h => hp (hfin.mem_toFinset.2 h)) (fun q _ => hj q) (hturn ha hPa haC)
      (hturn hb hPb hbC) (hturn hc hPc hcC) hP, hcount]
    simp
  refine ⟨key, fun h => ?_⟩
  obtain ⟨k, hk⟩ := hR.exists_isEulerNumber ha hb hc hV hPa hPb hPc
  have h1 := mul_right_cancel₀ Complex.two_pi_I_ne_zero ((key hk).symm.trans h)
  norm_cast at h1
  rwa [show n = k by lia]

end FurtherNotions.TriangleChern
