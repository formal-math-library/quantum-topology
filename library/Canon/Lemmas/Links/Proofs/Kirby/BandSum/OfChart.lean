import Canon.Bridge.Proofs.Knot.Link
import Canon.Kirby.BandSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# The band of a band sum in a chart

A band sum `Canon.IsBandSum` is given in a chart `φ` of space, in which the two summands are the
sides `x = -1` and `x = 1` of the flat rectangle `[-1, 1] × [-2, 2] × {0}`. If the sum stays between
the two sides, the image of this rectangle is a band `Kirby.IsBand`, and the sum is a band sum along
it in the sense of `Kirby.IsBandSum`.

## Main definitions

* `Published.Links.BandSum.chartBand φ`: the flat rectangle of a chart as a map of the unit square.
* `Published.Links.BandSum.StaysBetween φ S`: in the cube of the chart the set `S` lies between the
  sides and touches them at their ends only.

## Main results

* `Published.Links.BandSum.isBandSum_chartBand`: the band sum along the flat rectangle.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff Manifold Real

namespace Published.Links.BandSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A knot of period `2π` as a closed curve of period one. -/
def loop (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  K 0 (2 * π * t)

/-- The curve of a knot has the same image as the knot. -/
theorem range_loop (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    range (loop K) = K.carrier := by
  have hp : Surjective fun t : ℝ ↦ 2 * π * t :=
    fun y ↦ ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  rw [show loop K = K 0 ∘ fun t ↦ 2 * π * t from rfl, hp.range_comp, Knot.Link.carrier,
    iUnion_eq_const fun a : Fin 1 ↦ by rw [Fin.fin_one_eq_zero a]]

/-- The points of the curve of a knot are points of the knot. -/
theorem loop_mem (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    loop K t ∈ K.carrier :=
  range_loop K ▸ mem_range_self t

/-- The flat rectangle `[-1, 1] × [-2, 2] × {0}` of a chart as a map of the unit square. -/
def chartBand (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  φ !₂[2 * p.1 - 1, 4 * p.2 - 2, 0]

/-- In the cube of the chart `φ` the set `S` lies between the sides `x = -1` and `x = 1` of the
band, and it touches them at their four ends only. -/
def StaysBetween (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ q ∈ bandCube, φ q ∈ S → |q 0| < 1 ∨ |q 0| = 1 ∧ |q 1| = 2

/-- A closed curve that meets the cube of a chart in a straight side leaves the cube at the two
ends of the side. -/
theorem end_mem_closure {φ : E3 → E3} (hφ : IsBandChart φ) {δ : ℝ → E3} (hδ : ContDiff ℝ ∞ δ)
    (hd : ∀ t, deriv δ t ≠ 0) {a : ℝ} (hpre : φ ⁻¹' range δ ∩ bandCube = bandSide a) {y : ℝ}
    (hy : |y| = 2) : φ !₂[a, y, 0] ∈ closure (range δ \ φ '' bandCube) := by
  have hmem : (!₂[a, y, 0] : E3) ∈ bandSide a := ⟨by simp, by simp [hy], by simp⟩
  obtain ⟨t₀, ht₀⟩ := (hpre.symm ▸ hmem : (!₂[a, y, 0] : E3) ∈ φ ⁻¹' range δ ∩ bandCube).1
  by_contra hcl
  obtain ⟨A, hA, -, hinv⟩ := hφ.exists_strictFDeriv !₂[a, y, 0]
  have hev : ∀ᶠ t in 𝓝 t₀, invFun φ (δ t) ∈ bandSide a := by
    have hn : ∀ᶠ x in 𝓝 (δ t₀), x ∈ (closure (range δ \ φ '' bandCube))ᶜ := by
      rw [ht₀]
      exact isClosed_closure.isOpen_compl.mem_nhds hcl
    filter_upwards [hδ.continuous.continuousAt.eventually hn] with t ht
    obtain ⟨q, hq, e⟩ : δ t ∈ φ '' bandCube :=
      by_contra fun h ↦ ht (subset_closure ⟨mem_range_self t, h⟩)
    rw [← e, leftInverse_invFun hφ.injective q]
    exact hpre ▸ ⟨⟨t, e.symm⟩, hq⟩
  -- the coordinates of the curve in the chart are stationary
  have hder : HasDerivAt (fun t ↦ invFun φ (δ t)) (A.symm (deriv δ t₀)) t₀ :=
    (ht₀ ▸ hinv.hasFDerivAt).comp_hasDerivAt t₀ (hδ.differentiable (by simp) t₀).hasDerivAt
  have hk (k : Fin 3) : HasDerivAt (fun t ↦ invFun φ (δ t) k) (A.symm (deriv δ t₀) k) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t₀ hder
  have h₀ : invFun φ (δ t₀) = !₂[a, y, 0] := by rw [ht₀, leftInverse_invFun hφ.injective]
  have hzero : A.symm (deriv δ t₀) = 0 := by
    ext k
    have hext : IsLocalExtr (fun t ↦ invFun φ (δ t) k) t₀ := by
      fin_cases k
      · exact .inl (hev.mono fun t ht ↦ by simp [h₀, ht.1])
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 hy with rfl | rfl
        · exact .inr (hev.mono fun t ht ↦ by simpa [h₀] using (abs_le.1 ht.2.1).2)
        · exact .inl (hev.mono fun t ht ↦ by simpa [h₀] using (abs_le.1 ht.2.1).1)
      · exact .inl (hev.mono fun t ht ↦ by simp [h₀, ht.2.2])
    exact hext.hasDerivAt_eq_zero (hk k)
  exact hd t₀ (A.symm.map_eq_zero_iff.1 hzero)

/-- The coordinates of a point of the unit square in the flat rectangle of a chart. -/
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ Icc (0 : ℝ × ℝ) 1 ↔ |2 * p.1 - 1| ≤ 1 ∧ |4 * p.2 - 2| ≤ 2 := by
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
    abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The points of the unit square are those of the flat rectangle. -/
theorem mem_image_chartBand {φ : E3 → E3} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 2) :
    φ !₂[x, y, 0] ∈ chartBand φ '' Icc 0 1 :=
  ⟨((x + 1) / 2, (y + 2) / 4), mem_unitSquare_iff.2 ⟨by ring_nf; exact hx, by ring_nf; exact hy⟩,
    by simp only [chartBand]; ring_nf⟩

/-- The flat rectangle of a chart lies in the cube. -/
theorem chartBand_mem_cube {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (!₂[2 * p.1 - 1, 4 * p.2 - 2, 0] : E3) ∈ bandCube := fun i ↦ by
  obtain ⟨h₁, h₂⟩ := mem_unitSquare_iff.1 hp
  fin_cases i
  · simpa using h₁.trans (by norm_num)
  · simpa using h₂
  · simp

/-- The flat rectangle of a chart is smoothly embedded. -/
theorem contDiff_chartBand {φ : E3 → E3} (hφ : IsBandChart φ) : ContDiff ℝ ∞ (chartBand φ) :=
  hφ.smooth.comp (contDiff_euclidean.2 fun k ↦ by
    fin_cases k
    exacts [(contDiff_const.mul contDiff_fst).sub contDiff_const,
      (contDiff_const.mul contDiff_snd).sub contDiff_const, contDiff_const])

/-- The differential of the flat rectangle of a chart is injective. -/
theorem injective_fderiv_chartBand {φ : E3 → E3} (hφ : IsBandChart φ) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (chartBand φ) p) := by
  let L : ℝ × ℝ →L[ℝ] E3 :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      ((4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hl : HasFDerivAt (fun p : ℝ × ℝ ↦ (!₂[2 * p.1 - 1, 4 * p.2 - 2, 0] : E3)) L p := by
    have e : (fun p : ℝ × ℝ ↦ (!₂[2 * p.1 - 1, 4 * p.2 - 2, 0] : E3)) = fun p ↦
        L p + !₂[-1, -2, 0] := by
      funext p
      ext k
      fin_cases k <;> simp [L] <;> ring
    rw [e]
    exact L.hasFDerivAt.add_const _
  have hc : HasFDerivAt (chartBand φ) _ p :=
    (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp p hl
  rw [hc.fderiv]
  refine (hφ.deriv_injective _).comp fun v w e ↦ ?_
  have h₀ := congrArg (fun v : E3 ↦ v 0) e
  have h₁ := congrArg (fun v : E3 ↦ v 1) e
  simp [L] at h₀ h₁
  exact Prod.ext h₀ h₁

/-- **A band sum in a chart is a band sum.** Let the chart `φ` and framings present a knot `K` as
a band sum of `K₁` and `K₂` in the sense of `Canon.IsBandSum`. If `K` stays between the sides of the
band, then it is a band sum in the sense of `Kirby.IsBandSum`, along the flat rectangle of the
chart. -/
theorem isBandSum_chartBand {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u₁ u₂ u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (H : Canon.IsBandSum φ (loop K₁) u₁ (loop K₂) u₂ (loop K) u)
    (hK : StaysBetween φ K.carrier) : Kirby.IsBandSum (chartBand φ) K₁ K₂ K := by
  have hφ := H.chart
  have hside {J : Knot.Link (𝓡 3) E3 1} {a : ℝ} (hJ : φ ⁻¹' range (loop J) ∩ bandCube = bandSide a)
      {q : E3} (hq : q ∈ bandCube) : φ q ∈ J.carrier ↔ q 0 = a ∧ q 2 = 0 := by
    rw [← range_loop]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : q ∈ bandSide a := by rw [← hJ]; exact ⟨h, hq⟩
      exact ⟨this.1, this.2.2⟩
    · exact (hJ.symm ▸ (⟨h.1, hq 1, h.2⟩ : q ∈ bandSide a) :
        q ∈ φ ⁻¹' range (loop J) ∩ bandCube).1
  -- outside the open side the summands belong to the sum
  have hclosed : IsClosed K.carrier := range_loop K ▸ H.loop.isClosed_range
  have hsub {J : Knot.Link (𝓡 3) E3 1} {v : ℝ → E3} {a : ℝ}
      (hJ : φ ⁻¹' range (loop J) ∩ bandCube = bandSide a) (hl : IsFramedLoop (loop J) v)
      (hout : range (loop J) \ φ '' bandCube ⊆ K.carrier) :
      J.carrier \ chartBand φ '' {p | p.1 = (a + 1) / 2 ∧ p.2 ∈ Ioo 0 1} ⊆ K.carrier := by
    rintro x ⟨hx, hn⟩
    by_cases hc : x ∈ φ '' bandCube
    · obtain ⟨q, hq, rfl⟩ := hc
      obtain ⟨h₀, h₂⟩ := (hside hJ hq).1 hx
      have e : q = !₂[a, q 1, 0] := by ext k; fin_cases k <;> simp [h₀, h₂]
      rw [e] at hn ⊢
      rcases (hq 1).eq_or_lt with h₁ | h₁
      · exact closure_minimal hout hclosed (end_mem_closure hφ hl.smooth hl.deriv_ne_zero hJ h₁)
      · obtain ⟨h₃, h₄⟩ := abs_lt.1 h₁
        refine absurd ⟨((a + 1) / 2, (q 1 + 2) / 4), ⟨rfl, ?_, ?_⟩, ?_⟩ hn
        · simp only; linarith
        · simp only; linarith
        · simp only [chartBand]; ring_nf
    · exact hout ⟨range_loop J ▸ hx, hc⟩
  have hout : (range (loop K₁) ∪ range (loop K₂)) \ φ '' bandCube ⊆ K.carrier := by
    rw [← H.outside, range_loop]
    exact sdiff_subset
  refine ⟨⟨(contDiff_chartBand hφ).contMDiff, fun p _ q _ e ↦ ?_, fun p _ ↦ ?_, fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩, ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · have e' := hφ.injective e
    have h₀ := congrArg (fun v : E3 ↦ v 0) e'
    have h₁ := congrArg (fun v : E3 ↦ v 1) e'
    simp at h₀ h₁
    exact Prod.ext h₀ h₁
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_chartBand hφ p
  · rw [chartBand, hside H.side₁ (chartBand_mem_cube hp)]
    simp
  · rw [chartBand, hside H.side₂ (chartBand_mem_cube hp)]
    simp
    constructor <;> intro h <;> linarith
  · simpa only [range_loop] using H.disjoint
  · by_cases hc : x ∈ φ '' bandCube
    · obtain ⟨q, hq, rfl⟩ := hc
      have h₂ : q 2 = 0 := H.inside ⟨by rwa [mem_preimage, range_loop], hq⟩
      have h₀ : |q 0| ≤ 1 := (hK q hq hx).elim le_of_lt fun h ↦ h.1.le
      refine .inl (.inr ?_)
      rw [show q = !₂[q 0, q 1, 0] by ext k; fin_cases k <;> simp [h₂]]
      exact mem_image_chartBand h₀ (hq 1)
    · have : x ∈ (range (loop K₁) ∪ range (loop K₂)) \ φ '' bandCube :=
        H.outside ▸ ⟨by rwa [range_loop], hc⟩
      rw [range_loop, range_loop] at this
      exact this.1.imp .inl id
  · simpa using hsub H.side₁ H.loop₁ fun x hx ↦ hout ⟨.inl hx.1, hx.2⟩
  · simpa using hsub H.side₂ H.loop₂ fun x hx ↦ hout ⟨.inr hx.1, hx.2⟩
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    have hp : p ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hp₁ with h | h <;> simp [Prod.le_def, h, hp₂.1.le, hp₂.2.le]
    rcases hK _ (chartBand_mem_cube hp) hx with h | h
    · rcases hp₁ with h' | h' <;> norm_num [h'] at h
    · have := h.2
      simp [abs_eq] at this
      rcases this with h | h <;> linarith [hp₂.1, hp₂.2]

end Published.Links.BandSum
