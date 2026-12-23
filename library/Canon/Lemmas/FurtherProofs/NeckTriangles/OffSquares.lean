/-
Maps of the disc that are triangles outside shrinking squares, and their limits.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.LimitOffPoints
import Canon.Lemmas.FurtherProofs.NeckTriangles.TriangleOfRegions
import Mathlib.Analysis.Convex.Measure

/-!
# Triangles outside squares

The part of a triangle of a long neck outside the neck is a map of the disc that solves the equation
of a family over the triangle only outside small squares, of which there are boundedly many in the
strip and in the chart at `-1`.  When the sides of the squares tend to zero and the Dirichlet
integrals are bounded, a subsequence converges off finitely many points to a holomorphic triangle.

## Main definitions

* `FurtherProofs.NeckTriangles.farFrom`: the plane without closed squares.
* `FurtherProofs.NeckTriangles.IsSolutionOffSquares`: a solution outside squares.
* `FurtherProofs.NeckTriangles.IsTriangleOffSquares`: a triangle outside squares.

## Main results

* `FurtherProofs.NeckTriangles.exists_subseq_triangle_off_squares`: the limit.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

/-! ### The plane without squares -/

section Squares

variable {ι : Type*} [Finite ι]

/-- The plane without the closed squares of half side `δ` about the points `Z i`. -/
def farFrom {ι : Type*} (Z : ι → ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i, δ < dist p (Z i)}

omit [Finite ι] in
/-- A set that is disjoint from the squares lies off them. -/
theorem subset_farFrom_of_disjoint {Z : ι → ℝ × ℝ} {δ : ℝ} {s : Set (ℝ × ℝ)}
    (h : ∀ i, Disjoint s (closedBall (Z i) δ)) : s ⊆ farFrom Z δ := fun _ hp i =>
  not_le.1 fun hle => disjoint_left.1 (h i) hp (mem_closedBall.2 hle)

/-- It is open. -/
theorem isOpen_farFrom (Z : ι → ℝ × ℝ) (δ : ℝ) : IsOpen (farFrom Z δ) := by
  simp only [farFrom, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const)

/-- Its frontier has no area. -/
theorem volume_frontier_farFrom (Z : ι → ℝ × ℝ) (δ : ℝ) : volume (frontier (farFrom Z δ)) = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  refine measure_mono_null (t := ⋃ i, sphere (Z i) δ) (fun z hz => ?_)
    (measure_iUnion_null_iff.2 fun i => Measure.addHaar_sphere _ _ _)
  rw [(isOpen_farFrom Z δ).frontier_eq] at hz
  obtain ⟨i, hi⟩ : ∃ i, dist z (Z i) ≤ δ := by
    by_contra! h
    exact hz.2 h
  have hle : δ ≤ dist z (Z i) := closure_minimal (s := farFrom Z δ) (t := {p | δ ≤ dist p (Z i)})
    (fun p hp => (hp i).le)
    (isClosed_le continuous_const (continuous_id.dist continuous_const)) hz.1
  exact mem_iUnion.2 ⟨i, le_antisymm hi hle⟩

/-- The part of the strip away from the puncture and the squares has a frontier without area. -/
theorem volume_frontier_strip_farFrom (Z : ι → ℝ × ℝ) (δ ε : ℝ) :
    volume (frontier ({p : ℝ × ℝ | ε < dist p 0} ∩ farFrom Z δ)) = 0 := by
  refine measure_mono_null ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null ?_
      (volume_frontier_farFrom Z δ))
  simpa [farFrom] using volume_frontier_farFrom (fun _ : Unit => (0 : ℝ × ℝ)) ε

/-- The part of the chart at `-1` before some time and off the squares has a frontier without
area. -/
theorem volume_frontier_corner_farFrom (Z : ι → ℝ × ℝ) (δ c : ℝ) :
    volume (frontier ({p : ℝ × ℝ | p.2 < -c} ∩ farFrom Z δ)) = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  exact measure_mono_null ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null
      (Convex.addHaar_frontier _ (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (-c)))
      (volume_frontier_farFrom Z δ))

end Squares

/-! ### Triangles outside squares -/

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

variable (i j l) in
/-- **A solution outside squares.**  In the strip farther than `ε` from the puncture and in the
chart at `-1` before the time `-c`, off squares of half side `δ` about the points `Z₁ a` and `Z₂ a`,
the map `f` of the disc solves the equation of the family `J`, with boundary values on the three
tori and Dirichlet integral at most `A` in each chart. -/
structure IsSolutionOffSquares {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (ε c A δ : ℝ)
    {ι₁ ι₂ : Type*} (Z₁ : ι₁ → ℝ × ℝ) (Z₂ : ι₂ → ℝ × ℝ)
    (f : ℂ → SymmetricProductSpace D.Surface D.d) : Prop where
  /-- The equation and the first two boundary values. -/
  lower : IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
    (fun p => J (discChart 1 (p.1 + p.2 * I)))
    (lowerDomain ∩ ({p | ε < dist p 0} ∩ farFrom Z₁ δ)) (cornerForm 1 f)
  /-- The equation and the first and third boundary values. -/
  upper : IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
    (fun p => J (discChart 1 (p.1 + p.2 * I)))
    (upperDomain ∩ ({p | ε < dist p 0} ∩ farFrom Z₁ δ)) (cornerForm 1 f)
  /-- The equation and the last two boundary values. -/
  corner : IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
    (fun p => J (discChart (-I) (p.1 + p.2 * I)))
    ({p | p.2 < -c} ∩ farFrom Z₂ δ) (cornerForm (-I) f)
  /-- The Dirichlet integral in the strip. -/
  strip_le : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ ({p | ε < dist p 0} ∩ farFrom Z₁ δ),
    ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 f) z‖ ^ 2) ≤ ENNReal.ofReal A
  /-- The Dirichlet integral in the chart at `-1`. -/
  corner_le : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ ({p | p.2 < -c} ∩ farFrom Z₂ δ),
    ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm (-I) f) z‖ ^ 2) ≤ ENNReal.ofReal A

/-- **A triangle outside squares**: a solution outside squares that tends to `x`, `y` and `v` at the
vertices. -/
structure IsTriangleOffSquares {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (ε c A δ : ℝ)
    {ι₁ ι₂ : Type*} (Z₁ : ι₁ → ℝ × ℝ) (Z₂ : ι₂ → ℝ × ℝ)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (f : ℂ → SymmetricProductSpace D.Surface D.d) : Prop
    extends IsSolutionOffSquares i j l e J ε c A δ Z₁ Z₂ f where
  /-- The first corner. -/
  first : ∀ η > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
    dist (e (cornerForm 1 f z)) (e x.1) < η
  /-- The second corner. -/
  second : ∀ η > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
    dist (e (cornerForm (-I) f z)) (e y.1) < η
  /-- The third corner. -/
  third : ∀ η > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine 1 R,
    dist (e (cornerForm 1 f z)) (e v.1) < η

/-! ### The limit -/

/-- Where maps of the disc converge in a turned chart, off a finite set, they converge near the
points of the open disc there. -/
theorem exists_mem_nhdsWithin_of_cornerForm {W : Type*} [UniformSpace W] {g : ℕ → ℂ → W}
    {g₀ : ℂ → W} {r : ℂ} (hr : ‖r‖ = 1) {O B : Set (ℝ × ℝ)} (hO : IsOpen O)
    (h : TendstoLocallyUniformlyOn (fun n => cornerForm r (g n)) (cornerForm r g₀) atTop
      ((O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)) {F : Set ℂ}
    (hF : (fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) '' B ⊆ F) {p : ℝ × ℝ} (hpO : p ∈ O)
    (hp : discChart r (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 \ F)
    (hpS : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {V : Set (W × W)} (hV : V ∈ uniformity W) :
    ∃ t ∈ 𝓝[ball 0 1 \ F] (discChart r (p.1 + p.2 * I)), ∀ᶠ n in atTop, ∀ z ∈ t,
      (g₀ z, g n z) ∈ V := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  set P : ℂ → ℝ × ℝ := fun z => ((stripInv (r⁻¹ * z)).re, (stripInv (r⁻¹ * z)).im) with hP
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ -I ∧ z ≠ I := fun z hz =>
    ⟨fun h => by simp [h] at hz, fun h => by simp [h] at hz⟩
  have hrb : ∀ z ∈ ball (0 : ℂ) 1, r⁻¹ * z ∈ ball (0 : ℂ) 1 := fun z hz => by simpa [hr] using hz
  have hPc : ContinuousOn P (ball 0 1) :=
    (continuous_re.prodMk continuous_im).comp_continuousOn (continuousOn_stripInv.comp
      (by fun_prop : Continuous fun z : ℂ => r⁻¹ * z).continuousOn fun z hz =>
        ⟨ball_subset_closedBall (hrb z hz), fun hv => hv.elim (hne _ (hrb z hz)).1
          (hne _ (hrb z hz)).2⟩)
  have hchart : ∀ z ∈ ball (0 : ℂ) 1, discChart r ((P z).1 + (P z).2 * I) = z := fun z hz => by
    rw [hP, re_add_im, discChart, stripMap_stripInv_of_ne (mem_ball_zero_iff.1 (hrb z hz)).le
      (hne _ (hrb z hz)).1 (hne _ (hrb z hz)).2, mul_inv_cancel_left₀ hr0]
  have hPp : P (discChart r (p.1 + p.2 * I)) = p := by
    rw [hP]
    simp only [discChart, inv_mul_cancel_left₀ hr0, stripInv_stripMap (re_coord_mem hpS)]
    simp
  have hPS : ∀ z ∈ ball (0 : ℂ) 1, P z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz =>
    ⟨⟨(re_stripInv_pos (mem_ball_zero_iff.1 (hrb z hz))).le,
      (re_stripInv_lt_one (mem_ball_zero_iff.1 (hrb z hz))).le⟩, mem_univ _⟩
  obtain ⟨t, ht, hev⟩ := h V hV p ⟨⟨hpO, hpS⟩, fun hB => hp.2 (hF ⟨p, hB, rfl⟩)⟩
  have hcont : Tendsto P (𝓝[ball 0 1 \ F] (discChart r (p.1 + p.2 * I))) (𝓝 p) := by
    have h := (hPc _ hp.1).mono (t := ball 0 1) (sdiff_subset (t := F))
    rwa [ContinuousWithinAt, hPp] at h
  have hmem : ∀ᶠ z in 𝓝[ball 0 1 \ F] (discChart r (p.1 + p.2 * I)), P z ∈ t := by
    have h1 : Tendsto P (𝓝[ball 0 1 \ F] (discChart r (p.1 + p.2 * I)))
        (𝓝[(O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [hcont.eventually (hO.mem_nhds hpO), self_mem_nhdsWithin] with z hz hzF
      exact ⟨⟨hz, hPS z hzF.1⟩, fun hB => hzF.2 (hF ⟨P z, hB, hchart z hzF.1⟩)⟩
    exact h1 ht
  refine ⟨{z | P z ∈ t ∧ z ∈ ball (0 : ℂ) 1}, hmem.and
    (mem_of_superset self_mem_nhdsWithin fun z hz => hz.1), hev.mono fun n hn z hz => ?_⟩
  simpa only [cornerForm, hchart z hz.2] using hn (P z) hz.1

/-- **From the charts to the disc.**  Maps of the disc that converge in the strip away from the
puncture and in the chart at `-1`, off finite sets, converge in the open disc off the images of
these. -/
theorem tendstoLocallyUniformlyOn_ball_of_charts {W : Type*} [UniformSpace W] {g : ℕ → ℂ → W}
    {g₀ : ℂ → W} {ε c : ℝ} (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε → (turnCoord I p).2 < -c)
    {B₁ B₂ : Set (ℝ × ℝ)}
    (h₁ : TendstoLocallyUniformlyOn (fun n => cornerForm 1 (g n)) (cornerForm 1 g₀) atTop
      (({p | ε < dist p 0} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₁))
    (h₂ : TendstoLocallyUniformlyOn (fun n => cornerForm (-I) (g n)) (cornerForm (-I) g₀) atTop
      (({p | p.2 < -c} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₂)) :
    TendstoLocallyUniformlyOn g g₀ atTop (ball 0 1 \
      ((fun p : ℝ × ℝ => discChart 1 (p.1 + p.2 * I)) '' B₁ ∪
        (fun p : ℝ × ℝ => discChart (-I) (p.1 + p.2 * I)) '' B₂)) := by
  intro V hV z hz
  have hn := mem_ball_zero_iff.1 hz.1
  set p : ℝ × ℝ := ((stripInv z).re, (stripInv z).im) with hp
  have hpS : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨(re_stripInv_pos hn).le, (re_stripInv_lt_one hn).le⟩, mem_univ _⟩
  have hpz : discChart 1 (p.1 + p.2 * I) = z := by
    rw [hp, re_add_im, discChart, one_mul, stripMap_stripInv hn]
  by_cases hd : ε < dist p 0
  · have h := exists_mem_nhdsWithin_of_cornerForm norm_one
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)) h₁ subset_union_left hd
      (hpz.symm ▸ hz) hpS hV
    rwa [hpz] at h
  · have hp0 : p ≠ 0 := fun h => (re_stripInv_pos hn).ne' (congrArg Prod.fst h)
    have hlt := hεc p hpS hp0 (not_lt.1 hd)
    obtain ⟨hΦS, hΦeq, -, -⟩ := turnCoord_I_spec hpS hp0 (ne_one_zero_of_dist_le hε1 (not_lt.1 hd))
    have h := exists_mem_nhdsWithin_of_cornerForm (r := -I) (by simp)
      (isOpen_lt continuous_snd continuous_const) h₂ subset_union_right hlt
      (by rw [hΦeq, hpz]; exact hz) hΦS hV
    rwa [hΦeq, hpz] at h

variable (Δ : MultiAnalyticData D)
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

set_option maxHeartbeats 800000 in
include hij hjl hil hfam he in
/-- **The triangle of the limit.**  Maps that are solutions outside boundedly many squares whose
sides tend to zero, with one bound on the Dirichlet integrals, have a subsequence that converges in
the two charts, off finite sets that the squares avoid, to a holomorphic triangle. -/
theorem exists_subseq_triangle_off_squares {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {Z₁ : ℕ → ι₁ → ℝ × ℝ} {Z₂ : ℕ → ι₂ → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {ε c A : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε → (turnCoord I p).2 < -c)
    {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d}
    (hf : ∀ n, IsSolutionOffSquares i j l e J ε c A (δ n) (Z₁ n) (Z₂ n) (f n)) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (B₁ B₂ : Set (ℝ × ℝ)),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧ B₁.Finite ∧ B₂.Finite ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (f (φ n)))
        (e ∘ cornerForm 1 (diskExtension U)) atTop
        (({p | ε < dist p 0} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₁) ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm (-I) (f (φ n)))
        (e ∘ cornerForm (-I) (diskExtension U)) atTop
        (({p | p.2 < -c} ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B₂) ∧
      (∀ z ∉ B₁, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ farFrom (Z₁ (φ n)) (δ (φ n))) ∧
      ∀ z ∉ B₂, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ farFrom (Z₂ (φ n)) (δ (φ n)) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Q₁ : Set (ℝ × ℝ) := {p | ε < dist p 0} with hQ₁
  set Q₂ : Set (ℝ × ℝ) := {p | p.2 < -c} with hQ₂
  have hQ₁o : IsOpen Q₁ := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hQ₂o : IsOpen Q₂ := isOpen_lt continuous_snd continuous_const
  -- the squares avoid a neighbourhood of every point off a finite set
  by_contra hG
  obtain ⟨θ₁, C₁, hθ₁, hC₁, hav₁⟩ := exists_subseq_avoids Z₁ hδ
  obtain ⟨θ₂, C₂, hθ₂, hC₂, hav₂⟩ := exists_subseq_avoids (fun n => Z₂ (θ₁ n))
    (hδ.comp hθ₁.tendsto_atTop)
  have hfar₁ : ∀ z ∉ C₁, ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ farFrom (Z₁ (θ₁ (θ₂ n))) (δ (θ₁ (θ₂ n))) := fun z hz =>
    (hav₁ z hz).imp fun r h => ⟨h.1, (hθ₂.tendsto_atTop.eventually h.2).mono fun n hn =>
      subset_farFrom_of_disjoint hn⟩
  have hfar₂ : ∀ z ∉ C₂, ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ farFrom (Z₂ (θ₁ (θ₂ n))) (δ (θ₁ (θ₂ n))) := fun z hz =>
    (hav₂ z hz).imp fun r h => ⟨h.1, h.2.mono fun n hn => subset_farFrom_of_disjoint hn⟩
  set θ : ℕ → ℕ := θ₁ ∘ θ₂ with hθ
  have hθm : StrictMono θ := hθ₁.comp hθ₂
  obtain ⟨F₁, hF₁, hF₁eq⟩ := Δ.exists_structureFamily (K := fun _ : Unit => J) continuous_const
    (fun _ => hfam) hε
  obtain ⟨F₂, hF₂, hF₂eq⟩ := Δ.exists_structureFamily_corner (K := fun _ : Unit => J)
    continuous_const (fun _ => hfam) (half_pos hc)
  have hF₂' : ∀ p ∈ Q₂ ∩ S, F₂ () p = J (discChart (-I) (p.1 + p.2 * I)) := fun p hp => by
    have hpc : p.2 < -c := hp.1
    have hd : ∀ a : ℝ, c / 2 < dist p (a, 0) := fun a => by
      refine lt_of_lt_of_le ?_ (le_max_right (dist p.1 a) (dist p.2 0))
      rw [Real.dist_eq, sub_zero, abs_of_neg (hpc.trans_le (neg_nonpos.2 hc.le))]
      linarith
    exact hF₂eq () p hp.2 (hd 0) (hd 1) (hpc.le.trans (neg_nonpos.2 hc.le))
  have hinf : ∀ {t₀ : ℝ} {O : Set (ℝ × ℝ)}, IsOpen O → ((1 / 2 : ℝ), t₀) ∈ O →
      (O ∩ S).Infinite := fun {t₀ O} hOo hmem =>
    infinite_of_mem_nhds _ (inter_mem (hOo.mem_nhds hmem)
      (Icc_prod_univ_mem_nhds ⟨by norm_num, mem_univ _⟩))
  have hmid : ∀ {t : ℝ}, ε < |t| → ((1 / 2 : ℝ), t) ∈ Q₁ := fun {t} ht => lt_of_lt_of_le ht (by
    refine le_trans ?_ (le_max_right (dist (1 / 2 : ℝ) 0) (dist t 0))
    rw [Real.dist_eq, sub_zero])
  have hexh₁ : ∀ {ψ : ℕ → ℕ}, Tendsto ψ atTop atTop → ∀ z ∈ Q₁, z ∉ C₁ → ∃ r > 0,
      ∀ᶠ n in atTop, closedBall z r ⊆ Q₁ ∩ farFrom (Z₁ (θ (ψ n))) (δ (θ (ψ n))) :=
    fun {ψ} hψ z hz hzC => by
      obtain ⟨r, hr, hev⟩ := hfar₁ z hzC
      obtain ⟨r', hr', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hQ₁o.mem_nhds hz)
      exact ⟨min r r', lt_min hr hr', (hψ.eventually hev).mono fun n hn => subset_inter
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hsub)
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hn)⟩
  have hexh₂ : ∀ {ψ : ℕ → ℕ}, Tendsto ψ atTop atTop → ∀ z ∈ Q₂, z ∉ C₂ → ∃ r > 0,
      ∀ᶠ n in atTop, closedBall z r ⊆ Q₂ ∩ farFrom (Z₂ (θ (ψ n))) (δ (θ (ψ n))) :=
    fun {ψ} hψ z hz hzC => by
      obtain ⟨r, hr, hev⟩ := hfar₂ z hzC
      obtain ⟨r', hr', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hQ₂o.mem_nhds hz)
      exact ⟨min r r', lt_min hr hr', (hψ.eventually hev).mono fun n hn => subset_inter
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hsub)
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hn)⟩
  -- the limits in the three regions
  obtain ⟨χ₃, B₃, w₃, hχ₃, hB₃, hw₃, hl₃, hwA₃⟩ := exists_subseq_limit_on_part (he i l hil)
    (isOpen_upperDomain.inter hQ₁o) (hinf (t₀ := 1) (isOpen_upperDomain.inter hQ₁o)
      ⟨Or.inr one_pos, hmid (by simpa using hε1)⟩) (hF₁ l i) (i := ())
    (fun p hp => hF₁eq () p hp.2 hp.1.2) (O := fun n => Q₁ ∩ farFrom (Z₁ (θ n)) (δ (θ n)))
    (fun n => hQ₁o.inter (isOpen_farFrom _ _)) (fun n => volume_frontier_strip_farFrom _ _ _)
    (v := fun n => cornerForm 1 (f (θ n)))
    (fun n => (hf (θ n)).upper.congr_inter ((isOpen_upperDomain.inter hQ₁o).inter
      (hQ₁o.inter (isOpen_farFrom _ _))) (fun z hz => ⟨hz.1.1.1, hz.1.2⟩) fun _ _ => rfl)
    hC₁ (fun z hz hzC => hexh₁ tendsto_id z hz.1.2 hzC) fun n => (hf (θ n)).strip_le
  obtain ⟨χ₁, B₁, w₁, hχ₁, hB₁, hw₁, hl₁, hwA₁⟩ := exists_subseq_limit_on_part (he i j hij)
    (isOpen_lowerDomain.inter hQ₁o) (hinf (t₀ := -1) (isOpen_lowerDomain.inter hQ₁o)
      ⟨Or.inr (show (-1 : ℝ) < 0 by norm_num), hmid (by simpa using hε1)⟩) (hF₁ j i) (i := ())
    (fun p hp => hF₁eq () p hp.2 hp.1.2)
    (O := fun n => Q₁ ∩ farFrom (Z₁ (θ (χ₃ n))) (δ (θ (χ₃ n))))
    (fun n => hQ₁o.inter (isOpen_farFrom _ _)) (fun n => volume_frontier_strip_farFrom _ _ _)
    (v := fun n => cornerForm 1 (f (θ (χ₃ n))))
    (fun n => (hf _).lower.congr_inter ((isOpen_lowerDomain.inter hQ₁o).inter
      (hQ₁o.inter (isOpen_farFrom _ _))) (fun z hz => ⟨hz.1.1.1, hz.1.2⟩) fun _ _ => rfl)
    hC₁ (fun z hz hzC => hexh₁ hχ₃.tendsto_atTop z hz.1.2 hzC) fun n => (hf _).strip_le
  obtain ⟨χ₂, B₂, w₂, hχ₂, hB₂, hw₂, hl₂, hwA₂⟩ := exists_subseq_limit_on_part (he j l hjl) hQ₂o
    (hinf (t₀ := -c - 1) hQ₂o (show -c - 1 < -c from sub_lt_self _ zero_lt_one)) (hF₂ l j) (i := ())
        hF₂'
    (O := fun n => Q₂ ∩ farFrom (Z₂ (θ (χ₃ (χ₁ n)))) (δ (θ (χ₃ (χ₁ n)))))
    (fun n => hQ₂o.inter (isOpen_farFrom _ _)) (fun n => volume_frontier_corner_farFrom _ _ _)
    (v := fun n => cornerForm (-I) (f (θ (χ₃ (χ₁ n)))))
    (fun n => (hf _).corner.congr_inter (hQ₂o.inter (hQ₂o.inter (isOpen_farFrom _ _)))
      (fun z hz => hz.1.2) fun _ _ => rfl)
    hC₂ (fun z hz hzC => hexh₂ (hχ₃.comp hχ₁).tendsto_atTop z hz.1 hzC) fun n => (hf _).corner_le
  set φ : ℕ → ℕ := fun n => θ (χ₃ (χ₁ (χ₂ n))) with hφ
  have hφm : StrictMono φ := hθm.comp (hχ₃.comp (hχ₁.comp hχ₂))
  have hL₃ : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (f (φ n))) (e ∘ w₃) atTop
      (((upperDomain ∩ Q₁) ∩ S) \ B₃) := fun V hV z hz => (hl₃ V hV z hz).imp fun _ ht =>
    ⟨ht.1, (hχ₁.comp hχ₂).tendsto_atTop.eventually ht.2⟩
  have hL₁ : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (f (φ n))) (e ∘ w₁) atTop
      (((lowerDomain ∩ Q₁) ∩ S) \ B₁) := fun V hV z hz => (hl₁ V hV z hz).imp fun _ ht =>
    ⟨ht.1, hχ₂.tendsto_atTop.eventually ht.2⟩
  -- the map of the disc
  have hec := (he i j hij).isClosedEmbedding.continuous
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_map_of_limits hec (he i j hij).isClosedEmbedding.injective
    (f := fun n => f (φ n)) hc hB₁ hB₂ hB₃ hw₁.contMDiffOn.continuousOn
    hw₂.contMDiffOn.continuousOn hw₃.contMDiffOn.continuousOn (fun z hz => hL₁.tendsto_at hz)
    (fun z hz => hl₂.tendsto_at hz) fun z hz => hL₃.tendsto_at hz
  have hsolve : ∀ {Tz To : Set (SymmetricProductSpace D.Surface D.d)} {r : ℂ} {O : Set (ℝ × ℝ)}
      {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      IsStripSolution Tz To (fun p => J (discChart r (p.1 + p.2 * I))) O w →
      EqOn (cornerForm r g) w (O ∩ S) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A →
      IsStripSolution Tz To (fun p => J (discChart r (p.1 + p.2 * I))) O (cornerForm r g) ∧
        ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm r g) z‖ ^ 2) ≠ ⊤ := by
    intro Tz To r O w hw heq hwA
    refine ⟨hw.congr_inter hw.isOpen inter_subset_left heq, ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top (le_of_eq_of_le (setLIntegral_congr_fun
        ((measurableSet_Ioo.prod MeasurableSet.univ).inter hw.isOpen.measurableSet)
          fun z hz => ?_) hwA)⟩
    have hev : e ∘ cornerForm r g =ᶠ[𝓝 z] e ∘ w := by
      filter_upwards [hw.isOpen.mem_nhds hz.2, (isOpen_Ioo.prod isOpen_univ).mem_nhds hz.1]
        with p hp hpΩ using congrArg e (heq ⟨hp, Ioo_subset_Icc_self hpΩ.1, mem_univ _⟩)
    simp only [hev.fderiv_eq]
  obtain ⟨hs₁, hA₁⟩ := hsolve hw₁ hg₁ hwA₁
  obtain ⟨hs₂, hA₂⟩ := hsolve hw₂ hg₂ hwA₂
  obtain ⟨hs₃, hA₃⟩ := hsolve hw₃ hg₃ hwA₃
  obtain ⟨x', y', v', c₀, U, hU, hUg⟩ := exists_triangle_of_cornerForm Δ hij hjl hil hfam he hc hε
    hε1 hεc hs₁ hs₂ hs₃ hA₁ hA₂ hA₃
  have hUval : ∀ {r : ℂ} {p : ℝ × ℝ}, ‖r‖ = 1 → p ∈ S →
      discChart r (p.1 + p.2 * I) ∉ triangleVertices →
      cornerForm r (diskExtension U) p = cornerForm r g p := fun {r p} hr hp hv => by
    have hz := mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem hp))
    rw [cornerForm, diskExtension, dif_pos hz]
    exact hUg ⟨_, hz⟩ hv
  have hv₁ : ∀ p ∈ Q₁ ∩ S, discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := fun p hp => by
    rw [discChart, one_mul]
    refine stripMap_notMem_vertices (re_coord_mem hp.2) fun h => (hε.trans hp.1).ne' ?_
    rw [dist_eq_zero]
    exact Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)
  have hv₂ : ∀ p ∈ Q₂ ∩ S, discChart (-I) (p.1 + p.2 * I) ∉ triangleVertices := fun p hp =>
    cornerChart_notMem_vertices hp.2
      (fun h => by have : p.2 < -c := hp.1; rw [h] at this; simp at this; exact hc.not_ge this.le)
      fun h => by have : p.2 < -c := hp.1; rw [h] at this; simp at this; exact hc.not_ge this.le
  refine hG ⟨φ, x', y', v', c₀, U, (B₁ ∪ B₃) ∪ C₁, B₂ ∪ C₂, hφm, hU, (hB₁.union hB₃).union hC₁,
    hB₂.union hC₂, fun V hV z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := fun h => (hε.trans hz.1.1).ne' (by rw [h, dist_self])
    have key : ∀ {R B : Set (ℝ × ℝ)} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
        IsOpen R → z ∈ R → B.Finite → z ∉ B → EqOn (cornerForm 1 g) w ((R ∩ Q₁) ∩ S) →
        TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (f (φ n))) (e ∘ w) atTop
          (((R ∩ Q₁) ∩ S) \ B) →
        ∃ t ∈ 𝓝[(Q₁ ∩ S) \ ((B₁ ∪ B₃) ∪ C₁)] z, ∀ᶠ n in atTop, ∀ p ∈ t,
          ((e ∘ cornerForm 1 (diskExtension U)) p, (e ∘ cornerForm 1 (f (φ n))) p) ∈ V := by
      intro R B w hR hzR hB hzB heq hl
      obtain ⟨t, ht, hev⟩ := hl V hV z ⟨⟨⟨hzR, hz.1.1⟩, hz.1.2⟩, hzB⟩
      refine ⟨t ∩ ((R ∩ Q₁) ∩ S), inter_mem (nhdsWithin_le_of_mem ?_ ht) ?_,
        hev.mono fun n hn p hp => ?_⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hR.mem_nhds hzR),
          mem_nhdsWithin_of_mem_nhds (hB.isClosed.isOpen_compl.mem_nhds hzB)] with p hp hpR hpB
        exact ⟨⟨⟨hpR, hp.1.1⟩, hp.1.2⟩, hpB⟩
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hR.mem_nhds hzR)]
          with p hp hpR using ⟨⟨hpR, hp.1.1⟩, hp.1.2⟩
      · have h := hn p hp.1
        rwa [Function.comp_apply, ← heq hp.2, ← hUval norm_one hp.2.2 (hv₁ p ⟨hp.2.1.2, hp.2.2⟩)]
          at h
    rcases mem_upperDomain_or_lowerDomain hz.1.2 hz0 with hu | hl
    · exact key isOpen_upperDomain hu hB₃ (fun h => hz.2 (Or.inl (Or.inr h))) hg₃ hL₃
    · exact key isOpen_lowerDomain hl hB₁ (fun h => hz.2 (Or.inl (Or.inl h))) hg₁ hL₁
  · refine (hl₂.mono fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩).congr_right fun z hz => ?_
    rw [Function.comp_apply, Function.comp_apply, ← hg₂ hz.1,
      hUval (by simp) hz.1.2 (hv₂ z hz.1)]
  · exact (hfar₁ z fun h => hz (Or.inr h)).imp fun r h =>
      ⟨h.1, (hχ₃.comp (hχ₁.comp hχ₂)).tendsto_atTop.eventually h.2⟩
  · exact (hfar₂ z fun h => hz (Or.inr h)).imp fun r h =>
      ⟨h.1, (hχ₃.comp (hχ₁.comp hχ₂)).tendsto_atTop.eventually h.2⟩

end FurtherProofs.NeckTriangles

end
