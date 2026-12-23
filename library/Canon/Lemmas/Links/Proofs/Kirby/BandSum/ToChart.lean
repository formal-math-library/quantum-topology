import Canon.Bridge.Proofs.Kirby.SlideFramings
import Canon.Lemmas.Links.Proofs.Kirby.BandSum.Directions

/-!
# Framings for a band sum in a chart of the band

A band sum of two closed curves along an embedded square is one in the sense of `Canon.IsBandSum`:
there are a chart of space that makes the square flat and framings of the three curves that are
vertical in the chart and agree elsewhere.

## Main results

* `Published.Links.BandSum.exists_field`: the framings.
* `Published.Links.BandSum.lt_one_or_end`: the sum stays between the sides of the band.
-/

noncomputable section

open Set Filter Function Canon Kirby
open scoped Topology ContDiff

namespace Published.Links.BandSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit field of a band chart is smooth. -/
theorem contDiff_vertical {φ : E3 → E3} (hφ : IsBandChart φ) : ContDiff ℝ ∞ hφ.vertical := by
  have h : ContDiff ℝ ∞ fun q ↦ fderiv ℝ φ q (EuclideanSpace.single 2 1) :=
    (hφ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h.norm ℝ hφ.vertical_ne).inv fun q ↦ norm_ne_zero_iff.2 (hφ.vertical_ne q)).smul h

/-- The vertical unit vector of a band chart is not tangent to the plane of the band. -/
theorem vertical_ne_smul {φ : E3 → E3} (hφ : IsBandChart φ) (q : E3) {v : E3} (hv : v 2 = 0)
    (r : ℝ) : hφ.vertical q ≠ r • fderiv ℝ φ q v := by
  intro h
  rw [IsBandChart.vertical, ← map_smul, ← map_smul] at h
  have := congrArg (fun w : E3 ↦ w 2) (hφ.deriv_injective q h)
  simp [hv, hφ.vertical_ne q] at this

/-- A curve that stays in the plane of the band near a parameter, with the vertical unit vectors of
the chart along it. -/
theorem framing_of_flat {φ : E3 → E3} (hφ : IsBandChart φ) {c f : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    {t : ℝ} (h : ∀ᶠ s in 𝓝 t, ∃ q : E3, q 2 = 0 ∧ c s = φ q ∧ f s = hφ.vertical q) :
    ContDiffAt ℝ ∞ f t ∧ ∀ r : ℝ, f t ≠ r • deriv c t := by
  obtain ⟨q, hq, hcq, hfq⟩ := h.self_of_nhds
  have hp : ContDiffAt ℝ ∞ (fun s ↦ invFun φ (c s)) t :=
    (hcq ▸ hφ.contDiffAt_invFun q).comp t hc.contDiffAt
  have hpt : invFun φ (c t) = q := by rw [hcq, leftInverse_invFun hφ.injective]
  refine ⟨((contDiff_vertical hφ).contDiffAt.comp t hp).congr_of_eventuallyEq ?_, fun r ↦ ?_⟩
  · filter_upwards [h] with s ⟨q', _, h₁, h₂⟩
    rw [h₂, comp_apply, h₁, leftInverse_invFun hφ.injective]
  · have hd : HasDerivAt (fun s ↦ invFun φ (c s)) (deriv (fun s ↦ invFun φ (c s)) t) t :=
      (hp.differentiableAt (by simp)).hasDerivAt
    have h₂ : deriv (fun s ↦ invFun φ (c s)) t 2 = 0 := by
      have h₃ : HasDerivAt (fun s ↦ invFun φ (c s) 2) (deriv (fun s ↦ invFun φ (c s)) t 2) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
      refine h₃.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [h] with s ⟨q', h₀, h₁, _⟩
      rw [h₁, leftInverse_invFun hφ.injective, h₀]
    have h₄ : deriv c t = fderiv ℝ φ q (deriv (fun s ↦ invFun φ (c s)) t) := by
      have hq' : HasFDerivAt φ (fderiv ℝ φ q) (invFun φ (c t)) := by
        rw [hpt]
        exact (hφ.smooth.differentiable (by simp) q).hasFDerivAt
      refine ((hq'.comp_hasDerivAt t hd).congr_of_eventuallyEq ?_).deriv
      filter_upwards [h] with s ⟨q', _, h₁, _⟩
      simp [h₁, leftInverse_invFun hφ.injective q']
    rw [hfq, h₄]
    exact vertical_ne_smul hφ q h₂ r

/-- A framing in another parameter. -/
theorem isFraming_of_reparam {γ v : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (g : CircleReparam)
    (h : IsFraming (fun t ↦ γ (g.toFun t)) fun t ↦ v (g.toFun t)) : IsFraming γ v where
  smooth := by
    have := h.smooth.comp g.symm.smooth
    refine (funext fun t ↦ ?_ : _ ∘ _ = v) ▸ this
    exact congrArg v (g.toFun_symm t)
  periodic t := by
    have := h.periodic (g.symm.toFun t)
    simp only [g.map_add_one] at this
    rwa [show g.toFun (g.symm.toFun t) = t from g.toFun_symm t] at this
  ne_smul_deriv t r e := by
    refine h.ne_smul_deriv (g.symm.toFun t) (r * (deriv g.toFun (g.symm.toFun t))⁻¹) ?_
    have hd : deriv (fun t ↦ γ (g.toFun t)) (g.symm.toFun t) =
        deriv g.toFun (g.symm.toFun t) • deriv γ (g.toFun (g.symm.toFun t)) :=
      ((hγ.differentiable (by simp) _).hasDerivAt.scomp _ (g.differentiable _).hasDerivAt).deriv
    rw [hd, mul_smul, inv_smul_smul₀ (g.deriv_pos _).ne',
      show g.toFun (g.symm.toFun t) = t from g.toFun_symm t, e]

/-- A framing of a closed curve that is the vertical unit field of a chart along a straight side. -/
theorem exists_sideFraming {φ : E3 → E3} (hφ : IsBandChart φ) {a : ℝ → E3} (ha : IsEmbeddedLoop a)
    {x m k δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100)
    (h : ∀ t ∈ Icc (-δ) (1 / 4 + δ), a t = φ !₂[x, m * t + k, 0]) :
    ∃ v, IsFraming a v ∧
      ∀ t ∈ Icc (-(δ / 2)) (1 / 4 + δ / 2), v t = hφ.vertical !₂[x, m * t + k, 0] := by
  have hlin : ContDiff ℝ ∞ fun t : ℝ ↦ (!₂[x, m * t + k, 0] : E3) :=
    contDiff_euclidean.2 fun k ↦ by
      fin_cases k
      exacts [contDiff_const, (contDiff_const.mul contDiff_id).add contDiff_const, contDiff_const]
  obtain ⟨v, hv, hvI, -⟩ := exists_framing_eqOn ha.smooth ha.periodic ha.deriv_ne_zero ha.eq_imp
    ((contDiff_vertical hφ).comp hlin) (lo := -(δ / 2)) (hi := 1 / 4 + δ / 2) (by linarith) (z := 0)
    fun t ht ↦ (LinearIndependent.pair_iff' (ha.deriv_ne_zero t)).2 fun r e ↦ by
      refine (framing_of_flat hφ ha.smooth (f := fun t ↦ hφ.vertical !₂[x, m * t + k, 0])
        (t := t) ?_).2 r e.symm
      filter_upwards [Ioo_mem_nhds (show -δ < t by linarith [ht.1])
        (show t < 1 / 4 + δ by linarith [ht.2])] with s hs
      exact ⟨_, by simp, h s (Ioo_subset_Icc_self hs), rfl⟩
  exact ⟨v, hv, hvI⟩

open Classical in
/-- A vector field at the points of three curves: vertical in the cube of the chart, and outside it
the given fields along the first two curves. -/
def bandField {φ : E3 → E3} (hφ : IsBandChart φ) (a v d w : ℝ → E3) (x : E3) : E3 :=
  if x ∈ φ '' bandCube then hφ.vertical (invFun φ x)
  else if x ∈ range a then v (invFun a x) else w (invFun d x)

/-- A parameter can be moved into a given period. -/
theorem exists_add_int_mem_Ioc (t u : ℝ) : ∃ n : ℤ, t + n ∈ Ioc u (u + 1) :=
  ⟨-⌈t - (u + 1)⌉, by push_cast; constructor <;>
    linarith [Int.le_ceil (t - (u + 1)), Int.ceil_lt_add_one (t - (u + 1))]⟩

/-- A band sum runs along the first summand, along the second one, or in the flat rectangle. -/
theorem sum_cases {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} {S : Set E3} (B : BandSides γ β C b S)
    (hC : Periodic C 1) {x : E3} (hx : x ∈ range C) :
    (∃ s ∈ Icc (1 / 4 : ℝ) 1, x = γ (B.ga.toFun s)) ∨
      (∃ s ∈ Icc (1 / 4 : ℝ) 1, x = β (B.gb.toFun s)) ∨
      ∃ y z : ℝ, |y| ≤ 1 ∧ |z| ≤ 2 ∧ x = B.ψ !₂[y, z, 0] := by
  obtain ⟨θ, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := B.g.surjective θ
  obtain ⟨n, hn⟩ := exists_add_int_mem_Ioc t (1 / 30)
  rw [← show C (B.g.toFun (t + n)) = C (B.g.toFun t) by
    rw [B.g.map_add_int]; simpa using hC.int_mul n _]
  rcases le_or_gt (t + n) (13 / 30) with h₁ | h₁
  · exact .inl ⟨_, ⟨by linarith [hn.1], by linarith⟩, B.sum_left _ ⟨hn.1.le, h₁⟩⟩
  rcases le_or_gt (t + n) (16 / 30) with h₂ | h₂
  · exact .inr (.inr (B.sum_middle _ (.inl ⟨h₁.le, h₂⟩)))
  rcases le_or_gt (t + n) (14 / 15) with h₃ | h₃
  · exact .inr (.inl ⟨_, ⟨by linarith, by linarith⟩, B.sum_right _ ⟨h₂.le, h₃⟩⟩)
  · exact .inr (.inr (B.sum_middle _ (.inr ⟨h₃.le, by linarith [hn.2]⟩)))

/-- **The field of a band sum.** There is a field of vectors at the points of two closed curves and
their band sum, vertical in the cube of the chart, that makes it a band sum in the sense of
`Canon.IsBandSum`. -/
theorem exists_field {γ β C : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (B : BandSides γ β C b S) (hB : BandCurves γ β C b) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ q ∈ bandCube, F (B.ψ q) = B.chart.vertical q) ∧
      Canon.IsBandSum B.ψ γ (fun t ↦ F (γ t)) β (fun t ↦ F (β t)) C fun t ↦ F (C t) := by
  have hψ := B.chart
  set δ := B.δ
  have hδ : 0 < δ := B.δ_pos
  have hδ' : δ ≤ 1 / 100 := B.δ_le
  set a : ℝ → E3 := fun t ↦ γ (B.ga.toFun t)
  set d : ℝ → E3 := fun t ↦ β (B.gb.toFun t)
  set c : ℝ → E3 := fun t ↦ C (B.g.toFun t)
  have ha : IsEmbeddedLoop a := hB.left.reparam _
  have hd : IsEmbeddedLoop d := hB.right.reparam _
  have hc : IsEmbeddedLoop c := hB.sum.reparam _
  obtain ⟨v, hv, hvI⟩ := exists_sideFraming hψ ha (x := -1) (m := 16) (k := -2) hδ hδ'
    fun t ht ↦ by rw [← sub_eq_add_neg]; exact B.side_a t ht
  obtain ⟨w, hw, hwI⟩ := exists_sideFraming hψ hd (x := 1) (m := -16) (k := 2) hδ hδ'
    fun t ht ↦ by rw [neg_mul, neg_add_eq_sub]; exact B.side_b t ht
  set F := bandField hψ a v d w with hF
  have hFcube {q : E3} (hq : q ∈ bandCube) : F (B.ψ q) = hψ.vertical q := by
    rw [hF, bandField, if_pos ⟨q, hq, rfl⟩, leftInverse_invFun hψ.injective]
  have hinv {f u : ℝ → E3} (hf : IsEmbeddedLoop f) (hu : Periodic u 1) (t : ℝ) :
      u (invFun f (f t)) = u t := by
    obtain ⟨n, hn⟩ := hf.eq_imp t (invFun f (f t)) (invFun_eq ⟨t, rfl⟩).symm
    rw [hn]
    simpa using hu.int_mul n t
  -- along the summands the field is their framing
  have hFa (t : ℝ) : F (a t) = v t := by
    by_cases h : a t ∈ B.ψ '' bandCube
    · obtain ⟨q, hq, e⟩ := h
      obtain ⟨h₀, h₂, n, hn, h₁⟩ := B.box_a t q (.inl hq) e
      obtain ⟨h₃, h₄⟩ := abs_le.1 (hq 1)
      rw [← e, hFcube hq, ← show v (t + n) = v t by simpa using hv.periodic.int_mul n t,
        hvI _ ⟨by linarith, by linarith⟩]
      congr 1
      ext k
      fin_cases k <;> simp [h₀, h₁, h₂]
      ring
    · rw [hF, bandField, if_neg h, if_pos (mem_range_self t), hinv ha hv.periodic]
  have hFd (t : ℝ) : F (d t) = w t := by
    by_cases h : d t ∈ B.ψ '' bandCube
    · obtain ⟨q, hq, e⟩ := h
      obtain ⟨h₀, h₂, n, hn, h₁⟩ := B.box_b t q (.inl hq) e
      obtain ⟨h₃, h₄⟩ := abs_le.1 (hq 1)
      rw [← e, hFcube hq, ← show w (t + n) = w t by simpa using hw.periodic.int_mul n t,
        hwI _ ⟨by linarith, by linarith⟩]
      congr 1
      ext k
      fin_cases k <;> simp [h₀, h₁, h₂]
      ring
    · rw [hF, bandField, if_neg h, if_neg fun ⟨s, hs⟩ ↦ hB.ne _ _ hs, hinv hd hw.periodic]
  -- along the sum
  have hflatA {s : ℝ} (hs : s ∈ Icc (-(δ / 2)) (1 / 4 + δ / 2)) :
      ∃ q : E3, q 2 = 0 ∧ a s = B.ψ q ∧ F (a s) = hψ.vertical q :=
    ⟨!₂[-1, 16 * s - 2, 0], by simp, B.side_a s ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      rw [hFa, hvI s hs, sub_eq_add_neg]⟩
  have hflatD {s : ℝ} (hs : s ∈ Icc (-(δ / 2)) (1 / 4 + δ / 2)) :
      ∃ q : E3, q 2 = 0 ∧ d s = B.ψ q ∧ F (d s) = hψ.vertical q :=
    ⟨!₂[1, 2 - 16 * s, 0], by simp, B.side_b s ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      rw [hFd, hwI s hs, neg_mul, neg_add_eq_sub]⟩
  have hflat {s : ℝ} (hs : s ∈ Icc (13 / 30 : ℝ) (16 / 30) ∪ Icc (14 / 15 : ℝ) (31 / 30)) :
      ∃ q : E3, q 2 = 0 ∧ c s = B.ψ q ∧ F (c s) = hψ.vertical q := by
    obtain ⟨x, y, hx, hy, e⟩ := B.sum_middle s hs
    refine ⟨!₂[x, y, 0], by simp, e, ?_⟩
    rw [show c s = _ from e, hFcube fun i ↦ ?_]
    fin_cases i
    exacts [by simpa using hx.trans one_le_two, by simpa using hy, by simp]
  have hleft {s : ℝ} (hs : s ∈ Icc (1 / 30 : ℝ) (13 / 30)) : c s = a (15 / 8 * s + 3 / 16) :=
    B.sum_left s hs
  have hright {s : ℝ} (hs : s ∈ Icc (16 / 30 : ℝ) (14 / 15)) : c s = d (15 / 8 * s - 3 / 4) :=
    B.sum_right s hs
  have hgood' (t : ℝ) (ht : t ∈ Ioc (1 / 30 : ℝ) (31 / 30)) :
      ContDiffAt ℝ ∞ (fun t ↦ F (c t)) t ∧ ∀ r : ℝ, F (c t) ≠ r • deriv c t := by
    -- where the sum runs along a summand in another parameter
    have houter {f u : ℝ → E3} (hf : IsEmbeddedLoop f) (hu : IsFraming f u)
        (hFu : ∀ s, F (f s) = u s) {k : ℝ} (h : ∀ᶠ s in 𝓝 t, c s = f (15 / 8 * s + k)) :
        ContDiffAt ℝ ∞ (fun t ↦ F (c t)) t ∧ ∀ r : ℝ, F (c t) ≠ r • deriv c t := by
      have hl : ContDiff ℝ ∞ fun s : ℝ ↦ 15 / 8 * s + k :=
        (contDiff_const.mul contDiff_id).add contDiff_const
      have hd : deriv c t = (15 / 8 : ℝ) • deriv f (15 / 8 * t + k) := by
        refine (((hf.smooth.differentiable (by simp) _).hasDerivAt.scomp t
          (((hasDerivAt_id' t).const_mul (15 / 8 : ℝ)).add_const k)).congr_of_eventuallyEq
            h).deriv.trans ?_
        rw [mul_one]
      refine ⟨((hu.smooth.comp hl).contDiffAt).congr_of_eventuallyEq ?_, fun r ↦ ?_⟩
      · filter_upwards [h] with s hs
        rw [hs, hFu]
        rfl
      · rw [h.self_of_nhds, hFu, hd, smul_smul]
        exact hu.ne_smul_deriv _ _
    have hperA (s : ℝ) : a (s + 1) = a s := ha.periodic s
    have hperD (s : ℝ) : d (s + 1) = d s := hd.periodic s
    have hperC (s : ℝ) : c (s + 1) = c s := hc.periodic s
    rcases lt_or_ge t (13 / 30) with h₁ | h₁
    · exact houter ha hv hFa (k := 3 / 16) <| by
        filter_upwards [Ioo_mem_nhds ht.1 h₁] with s hs
        exact hleft (Ioo_subset_Icc_self hs)
    rcases le_or_gt t (16 / 30) with h₂ | h₂
    · refine framing_of_flat hψ hc.smooth ?_
      filter_upwards [Ioo_mem_nhds (show 13 / 30 - 4 * δ / 15 < t by linarith)
        (show t < 16 / 30 + 4 * δ / 15 by linarith)] with s hs
      rcases lt_or_ge s (13 / 30) with h₃ | h₃
      · rw [hleft ⟨by linarith [hs.1], h₃.le⟩,
          show 15 / 8 * s + 3 / 16 = 15 / 8 * s - 13 / 16 + 1 by ring, hperA]
        exact hflatA ⟨by linarith [hs.1], by linarith⟩
      rcases le_or_gt s (16 / 30) with h₄ | h₄
      · exact hflat (.inl ⟨h₃, h₄⟩)
      · rw [hright ⟨h₄.le, by linarith [hs.2]⟩]
        exact hflatD ⟨by linarith, by linarith [hs.2]⟩
    rcases lt_or_ge t (14 / 15) with h₃ | h₃
    · exact houter hd hw hFd (k := -(3 / 4)) <| by
        filter_upwards [Ioo_mem_nhds h₂ h₃] with s hs
        exact hright (Ioo_subset_Icc_self hs)
    · refine framing_of_flat hψ hc.smooth ?_
      filter_upwards [Ioo_mem_nhds (show 14 / 15 - 4 * δ / 15 < t by linarith)
        (show t < 31 / 30 + 4 * δ / 15 by linarith [ht.2])] with s hs
      rcases lt_or_ge s (14 / 15) with h₄ | h₄
      · rw [hright ⟨by linarith [hs.1], h₄.le⟩,
          show 15 / 8 * s - 3 / 4 = 15 / 8 * s - 7 / 4 + 1 by ring, hperD]
        exact hflatD ⟨by linarith [hs.1], by linarith⟩
      rcases le_or_gt s (31 / 30) with h₅ | h₅
      · exact hflat (.inr ⟨h₄, h₅⟩)
      · rw [← sub_add_cancel s 1, hperC, hleft ⟨by linarith, by linarith [hs.2]⟩]
        exact hflatA ⟨by linarith, by linarith [hs.2]⟩
  have hgood (t : ℝ) : ContDiffAt ℝ ∞ (fun t ↦ F (c t)) t ∧ ∀ r : ℝ, F (c t) ≠ r • deriv c t := by
    obtain ⟨n, hn⟩ := exists_add_int_mem_Ioc t (1 / 30)
    obtain ⟨h₁, h₂⟩ := hgood' _ ⟨hn.1, by linarith [hn.2]⟩
    have hcn (s : ℝ) : c (s + n) = c s := by simpa using hc.periodic.int_mul n s
    refine ⟨?_, fun r ↦ ?_⟩
    · have e : (fun t ↦ F (c t)) ∘ (fun s ↦ s + (n : ℝ)) = fun t ↦ F (c t) :=
        funext fun s ↦ congrArg F (hcn s)
      exact e ▸ h₁.comp t (contDiffAt_id.add contDiffAt_const)
    · rw [← hcn t, ← deriv_add_int hc.periodic t n]
      exact h₂ r
  have hFc : IsFraming c fun t ↦ F (c t) :=
    ⟨contDiff_iff_contDiffAt.2 fun t ↦ (hgood t).1, fun t ↦ congrArg F (hc.periodic t),
      fun t ↦ (hgood t).2⟩
  have hloop {f : ℝ → E3} (hf : IsEmbeddedLoop f) (g : CircleReparam) {u : ℝ → E3}
      (hu : IsFraming (fun t ↦ f (g.toFun t)) u) (h : ∀ t, F (f (g.toFun t)) = u t) :
      IsFramedLoop f fun t ↦ F (f t) :=
    ⟨⟨hf.smooth.continuous, hf.periodic, hf.eq_imp⟩, hf.smooth, hf.deriv_ne_zero,
      isFraming_of_reparam hf.smooth g ((funext h : (fun t ↦ F (f (g.toFun t))) = u) ▸ hu)⟩
  have hra : range a = range γ := B.ga.surjective.range_comp γ
  have hrd : range d = range β := B.gb.surjective.range_comp β
  have hrc : range c = range C := B.g.surjective.range_comp C
  refine ⟨F, fun q hq ↦ hFcube hq, hψ, hloop hB.left B.ga hv hFa, hloop hB.right B.gb hw hFd,
    hloop hB.sum B.g hFc fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ fun q hq ↦ ?_
    · rintro q ⟨hq, hc⟩
      obtain ⟨t, ht⟩ := hra ▸ hq
      obtain ⟨h₀, h₂, -⟩ := B.box_a t q (.inl hc) ht.symm
      exact ⟨h₀, hc 1, h₂⟩
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hq.2.1
      refine ⟨hra ▸ ⟨(q 1 + 2) / 16, ?_⟩, fun i ↦ ?_⟩
      · refine (B.side_a _ ⟨by linarith, by linarith⟩).trans (congrArg B.ψ ?_)
        ext k
        fin_cases k <;> simp [hq.1, hq.2.2]
        ring
      · fin_cases i
        exacts [by simp [hq.1], hq.2.1, by simp [hq.2.2]]
  · refine Subset.antisymm ?_ fun q hq ↦ ?_
    · rintro q ⟨hq, hc⟩
      obtain ⟨t, ht⟩ := hrd ▸ hq
      obtain ⟨h₀, h₂, -⟩ := B.box_b t q (.inl hc) ht.symm
      exact ⟨h₀, hc 1, h₂⟩
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hq.2.1
      refine ⟨hrd ▸ ⟨(2 - q 1) / 16, ?_⟩, fun i ↦ ?_⟩
      · refine (B.side_b _ ⟨by linarith, by linarith⟩).trans (congrArg B.ψ ?_)
        ext k
        fin_cases k <;> simp [hq.1, hq.2.2]
        ring
      · fin_cases i
        exacts [by simp [hq.1], hq.2.1, by simp [hq.2.2]]
  · rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hB.ne s t ht.symm
  · rintro q ⟨hq, hcube⟩
    rcases sum_cases B hB.sum.periodic hq with ⟨s, -, e⟩ | ⟨s, -, e⟩ | ⟨y, z, -, -, e⟩
    · exact (B.box_a s q (.inl hcube) e).2.1
    · exact (B.box_b s q (.inl hcube) e).2.1
    · simp [hψ.injective e]
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hn⟩
      refine ⟨?_, hn⟩
      rcases sum_cases B hB.sum.periodic hx with ⟨s, -, e⟩ | ⟨s, -, e⟩ | ⟨y, z, hy, hz, e⟩
      · exact .inl ⟨_, e.symm⟩
      · exact .inr ⟨_, e.symm⟩
      · refine absurd ⟨_, fun i ↦ ?_, e.symm⟩ hn
        fin_cases i
        exacts [by simpa using hy.trans one_le_two, by simpa using hz, by simp]
    · rintro x ⟨hx, hn⟩
      refine ⟨hrc ▸ ?_, hn⟩
      rcases hx with hx | hx
      · obtain ⟨s, rfl⟩ := hra ▸ hx
        obtain ⟨n, hs⟩ := exists_add_int_mem_Ioc s 0
        rw [← show a (s + n) = a s by simpa using ha.periodic.int_mul n s] at hn ⊢
        rcases le_or_gt (s + n) (1 / 4) with h | h
        · refine absurd ⟨_, fun i ↦ ?_, (B.side_a _ ⟨by linarith [hs.1], by linarith⟩).symm⟩ hn
          fin_cases i
          exacts [by simp, by simpa [abs_le] using ⟨by linarith [hs.1], by linarith⟩, by simp]
        · refine ⟨8 / 15 * (s + n - 3 / 16), ?_⟩
          rw [hleft ⟨by linarith, by linarith [hs.2]⟩]
          ring_nf
      · obtain ⟨s, rfl⟩ := hrd ▸ hx
        obtain ⟨n, hs⟩ := exists_add_int_mem_Ioc s 0
        rw [← show d (s + n) = d s by simpa using hd.periodic.int_mul n s] at hn ⊢
        rcases le_or_gt (s + n) (1 / 4) with h | h
        · refine absurd ⟨_, fun i ↦ ?_, (B.side_b _ ⟨by linarith [hs.1], by linarith⟩).symm⟩ hn
          fin_cases i
          exacts [by simp, by simpa [abs_le] using ⟨by linarith, by linarith [hs.1]⟩, by simp]
        · refine ⟨8 / 15 * (s + n + 3 / 4), ?_⟩
          rw [hright ⟨by linarith, by linarith [hs.2]⟩]
          ring_nf
  · rintro t q hq e
    rw [← e, hFcube hq.1]
  · rintro t q hq e
    rw [← e, hFcube hq.1]
  · rintro t q hq e
    rw [← e, hFcube hq.1]
  · exact fun t s _ e ↦ congrArg F e
  · exact fun t s _ e ↦ congrArg F e

/-- An embedded arc inside another one maps inner points to inner points. -/
theorem mem_image_Ioo_of_arc {ℓ σ : ℝ → E3} {a b : ℝ} (hab : a < b) (hℓ : ContinuousOn ℓ (Icc a b))
    (hℓi : InjOn ℓ (Icc a b)) (hσ : ContinuousOn σ (Icc 0 1)) (hσi : InjOn σ (Icc 0 1))
    (h : ∀ z ∈ Icc a b, ℓ z ∈ σ '' Icc 0 1) {z : ℝ} (hz : z ∈ Ioo a b) : ℓ z ∈ σ '' Ioo 0 1 := by
  have hemb : Topology.IsEmbedding ((Icc (0 : ℝ) 1).domRestrict σ) :=
    (hσ.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hσi)).isEmbedding
  choose! f hf hfe using h
  have hfc : ContinuousOn f (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hg : Continuous fun z : Icc a b ↦ (⟨f z, hf z z.2⟩ : Icc (0 : ℝ) 1) :=
      hemb.continuous_iff.2 (by
        convert hℓ.domRestrict using 1
        funext z
        exact hfe z z.2)
    exact continuous_subtype_val.comp hg
  have hfi : InjOn f (Icc a b) := fun x hx y hy e ↦
    hℓi hx hy (by rw [← hfe x hx, ← hfe y hy, e])
  have hz' := Ioo_subset_Icc_self hz
  refine ⟨f z, ?_, hfe z hz'⟩
  rcases hfc.strictMonoOn_of_injOn_Icc' hab.le hfi with h | h
  · exact ⟨(hf a (left_mem_Icc.2 hab.le)).1.trans_lt (h (left_mem_Icc.2 hab.le) hz' hz.1),
      (h hz' (right_mem_Icc.2 hab.le) hz.2).trans_le (hf b (right_mem_Icc.2 hab.le)).2⟩
  · exact ⟨(hf b (right_mem_Icc.2 hab.le)).1.trans_lt (h hz' (right_mem_Icc.2 hab.le) hz.2),
      (h (left_mem_Icc.2 hab.le) hz' hz.1).trans_le (hf a (left_mem_Icc.2 hab.le)).2⟩

/-- In the cube of the chart a band sum that avoids the open edges of the band on the two summands
lies between the sides, and it touches them at their four ends only. -/
theorem lt_one_or_end {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} {S : Set E3} (B : BandSides γ β C b S)
    (hB : BandCurves γ β C b) (hav : ∀ x y : ℝ, x = 0 ∨ x = 1 → y ∈ Ioo 0 1 → b (x, y) ∉ range C)
    {q : E3} (hq : q ∈ bandCube) (hqC : B.ψ q ∈ range C) : |q 0| < 1 ∨ |q 0| = 1 ∧ |q 1| = 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hq 1)
  have hmem {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      ((x, y) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
    rcases hx with rfl | rfl <;> simp [Prod.le_def, hy.1, hy.2]
  -- a point of the sum on a side of the band
  have hside {x a : ℝ} (hx : x = 0 ∨ x = 1) (ha : |a| ≤ 1) {J : ℝ → E3}
      (hJ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range J ↔ p.1 = x)
      (h : ∀ z ∈ Icc (-2 : ℝ) 2, B.ψ !₂[a, z, 0] ∈ range J) {z : ℝ} (hz : |z| ≤ 2)
      (hC : B.ψ !₂[a, z, 0] ∈ range C) : |z| = 2 := by
    by_contra hne
    obtain ⟨y, hy, e⟩ := mem_image_Ioo_of_arc (ℓ := fun z ↦ B.ψ !₂[a, z, 0])
      (σ := fun y ↦ b (x, y)) (by norm_num)
      (B.chart.smooth.continuous.comp (by fun_prop)).continuousOn
      (fun z _ w _ e ↦ by simpa using congrArg (fun v : E3 ↦ v 1) (B.chart.injective e))
      (hB.smooth.continuous.comp (by fun_prop)).continuousOn
      (fun y hy z hz e ↦ congrArg Prod.snd (hB.injOn (hmem hx hy) (hmem hx hz) e))
      (fun z hz ↦ by
        obtain ⟨p, hp, e⟩ := B.square_mem a z ha (abs_le.2 hz)
        have hp₁ := (hJ p hp).1 (e ▸ h z hz)
        exact ⟨p.2, ⟨hp.1.2, hp.2.2⟩, by rw [← hp₁]; exact e⟩)
      (abs_lt.1 (lt_of_le_of_ne hz hne))
    exact hav x y hx hy (mem_of_eq_of_mem e hC)
  have hend {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) 1) {n : ℤ} (h₀ : 0 ≤ s + n) (h₁ : s + n ≤ 1 / 4) :
      s + n = 0 ∨ s + n = 1 / 4 := by
    have h₂ : (-2 : ℝ) < n := by linarith [hs.2]
    have h₃ : (n : ℝ) < 1 := by linarith [hs.1]
    have h₂' : -2 < n := by exact_mod_cast h₂
    have h₃' : n < 1 := by exact_mod_cast h₃
    rcases (by omega : n = -1 ∨ n = 0) with rfl | rfl <;> push_cast at *
    · exact .inl (by linarith [hs.2])
    · exact .inr (by linarith [hs.1])
  rcases sum_cases B hB.sum.periodic hqC with ⟨s, hs, e⟩ | ⟨s, hs, e⟩ | ⟨y, z, hy, hz, e⟩
  · obtain ⟨h₀, -, n, -, hn⟩ := B.box_a s q (.inl hq) e
    refine .inr ⟨by simp [h₀], ?_⟩
    rcases hend hs (n := n) (by linarith) (by linarith) with h | h <;> norm_num [hn, h]
  · obtain ⟨h₀, -, n, -, hn⟩ := B.box_b s q (.inl hq) e
    refine .inr ⟨by simp [h₀], ?_⟩
    rcases hend hs (n := n) (by linarith) (by linarith) with h | h <;> norm_num [hn, h]
  · rw [e] at hqC
    rw [B.chart.injective e]
    refine hy.lt_or_eq.imp (by simpa using ·) fun h ↦ ⟨by simpa using h, ?_⟩
    rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · have hJ (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) : B.ψ !₂[1, z, 0] ∈ range β := by
        refine ⟨B.gb.toFun ((2 - z) / 16), (B.side_b _ ⟨?_, ?_⟩).trans ?_⟩
        · linarith [hz.2, B.δ_pos]
        · linarith [hz.1, B.δ_pos]
        · ring_nf
      simpa using hside (.inr rfl) (by norm_num) hB.mem_right hJ hz hqC
    · have hJ (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) : B.ψ !₂[-1, z, 0] ∈ range γ := by
        refine ⟨B.ga.toFun ((z + 2) / 16), (B.side_a _ ⟨?_, ?_⟩).trans ?_⟩
        · linarith [hz.1, B.δ_pos]
        · linarith [hz.2, B.δ_pos]
        · ring_nf
      simpa using hside (.inl rfl) (by norm_num) hB.mem_left hJ hz hqC

end Published.Links.BandSum
