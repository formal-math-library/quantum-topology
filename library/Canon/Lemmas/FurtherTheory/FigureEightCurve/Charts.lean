/-
The complex structure and the two functions on the elliptic curve of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Surface
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The complex structure and the two functions

Off the roots of the polynomial the first affine coordinate of a piece is a chart, at a root the
second one.  The square of the eigenvalue of the meridian is the coordinate `x`, the eigenvalue of
the longitude is `L (x, w) = (A x + (x² - 1) w) / (2 x²)`, the same function on both pieces.

## Main results

* `FurtherTheory.FigureEightCurve.meridianSq`, `FurtherTheory.FigureEightCurve.longitude`: the functions.
* `FurtherTheory.FigureEightCurve.meromorphicNFAt_meridianSq`,
  `FurtherTheory.FigureEightCurve.meromorphicNFAt_longitude`: they are meromorphic in normal form.
* `FurtherTheory.FigureEightCurve.exists_finite_injOn`: they separate all but finitely many points.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ComplexConjugate OnePoint

namespace FurtherTheory.FigureEightCurve

open Canon.Models.RiemannSphereOnePoint

/-- The exchange of the pieces, applied on the second one. -/
def pieceMap (k : Bool) (r : Surface) : Surface := bif k then flip r else r

/-- The two affine pieces. -/
def piece (k : Bool) : Set Surface := {r | proj (pieceMap k r) ≠ ∞}

/-- The coordinates on a piece. -/
def coords (k : Bool) (r : Surface) : ℂ × ℂ := affine (pieceMap k r)

/-- A chart is compatible when it is an affine coordinate of a piece whose coordinates are
holomorphic in it. -/
def IsCompatibleChart (e : OpenPartialHomeomorph Surface ℂ) : Prop :=
  ∃ k, e.source ⊆ piece k ∧
    ((∀ r ∈ e.source, e r = (coords k r).1) ∨ ∀ r ∈ e.source, e r = (coords k r).2) ∧
    DifferentiableOn ℂ (fun z => coords k (e.symm z)) e.target

open Classical in
/-- A local inverse of a coordinate gives a chart. -/
theorem exists_chart_of_section {c₀ : ℂ × ℂ} (hc₀ : c₀.2 ^ 2 = poly c₀.1) (p : ℂ × ℂ → ℂ)
    (hp : (∀ c, p c = c.1) ∨ ∀ c, p c = c.2) (N : Set (ℂ × ℂ)) (T : Set ℂ) (σ : ℂ → ℂ × ℂ)
    (hN : IsOpen N) (hT : IsOpen T) (hN₀ : c₀ ∈ N) (hσ : DifferentiableOn ℂ σ T)
    (hσmem : ∀ z ∈ T, σ z ∈ N ∧ (σ z).2 ^ 2 = poly (σ z).1 ∧ p (σ z) = z)
    (huniq : ∀ c ∈ N, c.2 ^ 2 = poly c.1 → p c ∈ T ∧ σ (p c) = c) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, e.source ⊆ {r | proj r ≠ ∞} ∧
      ((∀ r ∈ e.source, e r = (affine r).1) ∨ ∀ r ∈ e.source, e r = (affine r).2) ∧
      DifferentiableOn ℂ (fun z => affine (e.symm z)) e.target ∧ point c₀ hc₀ ∈ e.source := by
  let sec : ℂ → Surface := fun z =>
    if h : z ∈ T then point (σ z) (hσmem z h).2.1 else point c₀ hc₀
  have hsec : ∀ z ∈ T, (sec z).1 = emb (σ z) ∧ proj (sec z) ≠ ∞ ∧ affine (sec z) = σ z := by
    intro z hz
    simp only [sec, dif_pos hz]
    exact ⟨rfl, OnePoint.coe_ne_infty _, affine_point _ _⟩
  have hpc : Continuous p := by
    rcases hp with h | h <;> rw [show p = _ from funext h] <;> fun_prop
  have hspec : ∀ r : Surface, proj r ≠ ∞ →
      (affine r).2 ^ 2 = poly (affine r).1 ∧ r.1 = emb (affine r) := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := exists_point hr
    rw [affine_point]
    exact ⟨hc, rfl⟩
  let e : OpenPartialHomeomorph Surface ℂ :=
    { toFun := fun r => p (affine r)
      invFun := sec
      source := {r | proj r ≠ ∞} ∩ affine ⁻¹' N
      target := T
      map_source' := fun r hr => (huniq _ hr.2 (hspec r hr.1).1).1
      map_target' := fun z hz =>
        ⟨(hsec z hz).2.1, by rw [mem_preimage, (hsec z hz).2.2]; exact (hσmem z hz).1⟩
      left_inv' := fun r hr => by
        obtain ⟨h1, h2⟩ := huniq _ hr.2 (hspec r hr.1).1
        exact Subtype.ext ((hsec _ h1).1.trans (by rw [h2]; exact (hspec r hr.1).2.symm))
      right_inv' := fun z hz => by rw [(hsec z hz).2.2]; exact (hσmem z hz).2.2
      open_source := continuousOn_affine.isOpen_inter_preimage isOpen_finite hN
      open_target := hT
      continuousOn_toFun :=
        hpc.comp_continuousOn (continuousOn_affine.mono inter_subset_left)
      continuousOn_invFun := by
        refine (IsInducing.subtypeVal (t := carrier)).continuousOn_iff.2 ?_
        exact (continuous_emb.comp_continuousOn hσ.continuousOn).congr fun z hz => (hsec z hz).1 }
  refine ⟨e, inter_subset_left, hp.imp (fun h r _ => h _) (fun h r _ => h _), ?_, ?_⟩
  · exact hσ.congr fun z hz => (hsec z hz).2.2
  · refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rwa [mem_preimage, affine_point]

/-- Every finite point has a chart by an affine coordinate. -/
theorem exists_chart_finite {r₀ : Surface} (h : proj r₀ ≠ ∞) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, e.source ⊆ {r | proj r ≠ ∞} ∧
      ((∀ r ∈ e.source, e r = (affine r).1) ∨ ∀ r ∈ e.source, e r = (affine r).2) ∧
      DifferentiableOn ℂ (fun z => affine (e.symm z)) e.target ∧ r₀ ∈ e.source := by
  obtain ⟨⟨x₀, y₀⟩, hc, rfl⟩ := exists_point h
  by_cases hy : y₀ = 0
  · have hx : poly x₀ = 0 := by simpa [hy] using hc.symm
    have hs : HasStrictDerivAt poly (deriv poly x₀) x₀ :=
      (differentiable_poly.analyticAt x₀).hasStrictDerivAt
    let F := (hs.hasStrictFDerivAt_equiv (deriv_poly_ne_zero hx)).toOpenPartialHomeomorph
    have hF : (F : ℂ → ℂ) = poly := rfl
    let U := F.source ∩ {x | deriv poly x ≠ 0}
    have hdc : Continuous (deriv poly) :=
      (differentiable_poly.contDiff (n := 1)).continuous_deriv le_rfl
    have hU : IsOpen U := F.open_source.inter (isOpen_ne_fun hdc continuous_const)
    let V := F.target ∩ F.symm ⁻¹' U
    refine exists_chart_of_section hc Prod.snd (Or.inr fun _ => rfl) (U ×ˢ univ)
      ((fun z : ℂ => z ^ 2) ⁻¹' V) (fun z => (F.symm (z ^ 2), z)) (hU.prod isOpen_univ)
      ((F.isOpen_inter_preimage_symm hU).preimage (by fun_prop)) ?_ ?_ ?_ ?_
    · exact ⟨⟨(hs.hasStrictFDerivAt_equiv
        (deriv_poly_ne_zero hx)).mem_toOpenPartialHomeomorph_source, deriv_poly_ne_zero hx⟩,
        mem_univ _⟩
    · intro z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.prodMk ?_ differentiableAt_id
      have h1 : HasDerivAt F.symm (deriv poly (F.symm (z ^ 2)))⁻¹ (z ^ 2) :=
        F.hasDerivAt_symm hz.1 hz.2.2 (by rw [hF]; exact (differentiable_poly _).hasDerivAt)
      exact h1.differentiableAt.comp z (differentiableAt_id.pow 2)
    · intro z hz
      refine ⟨⟨hz.2, mem_univ _⟩, ?_, rfl⟩
      have := F.right_inv hz.1
      rw [hF] at this
      exact this.symm
    · rintro ⟨x, y⟩ ⟨hxU, -⟩ hy2
      simp only at hy2 ⊢
      have h1 : F x = y ^ 2 := hy2.symm
      have h2 : F.symm (y ^ 2) = x := h1 ▸ F.left_inv hxU.1
      exact ⟨⟨show y ^ 2 ∈ F.target by rw [← h1]; exact F.map_source hxU.1,
        by rw [mem_preimage, h2]; exact hxU⟩, by rw [h2]⟩
  · simp only at hc
    let U : Set ℂ := {x | poly x / y₀ ^ 2 ∈ Complex.slitPlane}
    have hpc := differentiable_poly.continuous
    have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (by fun_prop)
    let s : ℂ → ℂ := fun x => y₀ * (poly x / y₀ ^ 2) ^ (1 / 2 : ℂ)
    have hs2 : ∀ x, s x ^ 2 = poly x := fun x => by
      simp only [s, mul_pow]
      rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, Complex.cpow_nat_inv_pow _ two_ne_zero]
      field_simp
    have hsd : ∀ x ∈ U, DifferentiableAt ℂ s x := fun x hx =>
      (((differentiable_poly x).div_const _).cpow_const hx).const_mul y₀
    have hs0 : ∀ x ∈ U, s x ≠ 0 := fun x hx h0 => by
      have h1 := hs2 x
      rw [h0, zero_pow two_ne_zero] at h1
      have h2 : poly x / y₀ ^ 2 ∈ Complex.slitPlane := hx
      rw [← h1, zero_div] at h2
      exact Complex.zero_notMem_slitPlane h2
    have hsc : ContinuousOn s U := fun x hx => (hsd x hx).continuousAt.continuousWithinAt
    let N : Set (ℂ × ℂ) := (U ×ˢ univ) ∩ (fun p : ℂ × ℂ => (p.2 / s p.1).re) ⁻¹' Ioi 0
    have hN : IsOpen N := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (hU.prod isOpen_univ) isOpen_Ioi
      exact Complex.continuous_re.comp_continuousOn (continuous_snd.continuousOn.div₀
        (hsc.comp continuous_fst.continuousOn fun p hp => hp.1) fun p hp => hs0 _ hp.1)
    have hone : poly x₀ / y₀ ^ 2 = 1 := by rw [← hc]; exact div_self (pow_ne_zero 2 hy)
    refine exists_chart_of_section hc Prod.fst (Or.inl fun _ => rfl) N U (fun x => (x, s x))
      hN hU ⟨⟨?_, mem_univ _⟩, ?_⟩
      (fun x hx => (differentiableAt_id.prodMk (hsd x hx)).differentiableWithinAt)
      (fun x hx => ⟨⟨⟨hx, mem_univ _⟩, by simp [hs0 x hx]⟩, hs2 x, rfl⟩) ?_
    · show poly x₀ / y₀ ^ 2 ∈ Complex.slitPlane
      rw [hone]
      exact Complex.one_mem_slitPlane
    · simp [s, hone, hy]
    · rintro ⟨x, y⟩ ⟨⟨hxU, -⟩, hpos⟩ hy2
      simp only [mem_preimage, mem_Ioi] at hpos hy2 ⊢
      refine ⟨hxU, Prod.ext rfl ?_⟩
      have h2 : y ^ 2 = s x ^ 2 := by rw [hs2 x]; exact hy2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact h3.symm
      · rw [h3, neg_div, div_self (hs0 x hxU)] at hpos
        norm_num at hpos

/-- Every point has a compatible chart. -/
theorem exists_compatibleChart (r₀ : Surface) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, IsCompatibleChart e ∧ r₀ ∈ e.source := by
  rcases finite_or_finite_flip r₀ with h | h <;> obtain ⟨e, h1, h2, h3, h4⟩ := exists_chart_finite h
  · exact ⟨e, ⟨false, h1, h2, h3⟩, h4⟩
  · refine ⟨flip.toOpenPartialHomeomorph ≫ₕ e, ⟨true, fun r hr => h1 hr.2, ?_, ?_⟩,
      mem_univ _, h4⟩
    · exact h2.imp (fun h r hr => h _ hr.2) fun h r hr => h _ hr.2
    · refine (h3.mono inter_subset_left).congr fun z _ => ?_
      show affine (flip (flip.symm (e.symm z))) = affine (e.symm z)
      rw [Homeomorph.apply_symm_apply]

/-- The atlas of compatible charts. -/
instance chartedSpace : ChartedSpace ℂ Surface where
  atlas := {e | IsCompatibleChart e}
  chartAt r := (exists_compatibleChart r).choose
  mem_chart_source r := (exists_compatibleChart r).choose_spec.2
  chart_mem_atlas r := (exists_compatibleChart r).choose_spec.1

/-- Where two pieces meet the coordinates are glued. -/
theorem coords_of_ne {k k' : Bool} (hk : k ≠ k') {r : Surface} (h : r ∈ piece k)
    (h' : r ∈ piece k') : (coords k r).1 ≠ 0 ∧ coords k' r = glue (coords k r) := by
  cases k <;> cases k' <;> try exact absurd rfl hk
  · exact affine_flip h h'
  · refine (affine_flip (r := flip r) h ?_).imp id fun e => ?_
    · rwa [flip_flip]
    · rw [flip_flip] at e
      exact e

/-- In a compatible chart the coordinates of both pieces are holomorphic. -/
theorem differentiableOn_coords_symm {e : OpenPartialHomeomorph Surface ℂ}
    (he : IsCompatibleChart e) (k' : Bool) :
    DifferentiableOn ℂ (fun z => coords k' (e.symm z)) (e.target ∩ e.symm ⁻¹' piece k') := by
  obtain ⟨k, hsub, -, hd⟩ := he
  by_cases hk : k = k'
  · subst hk; exact hd.mono inter_subset_left
  intro z hz
  have hz0 : (coords k (e.symm z)).1 ≠ 0 := (coords_of_ne hk (hsub (e.map_target hz.1)) hz.2).1
  have hd1 := (hd.mono inter_subset_left).fst z hz
  have hd2 := (hd.mono inter_subset_left).snd z hz
  refine DifferentiableWithinAt.congr ((hd1.inv hz0).prodMk
    (hd2.neg.div (hd1.pow 2) (pow_ne_zero _ hz0))) (fun w hw => ?_) ?_
  · exact (coords_of_ne hk (hsub (e.map_target hw.1)) hw.2).2
  · exact (coords_of_ne hk (hsub (e.map_target hz.1)) hz.2).2

/-- The changes of charts are holomorphic. -/
instance isManifold : IsManifold 𝓘(ℂ) ⊤ Surface := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨k', hsub', hc', -⟩ := he'
  have hd : DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    have hd := (differentiableOn_coords_symm he k').mono
      (s := (e.symm ≫ₕ e').source) fun z hz => ⟨hz.1, hsub' hz.2⟩
    rcases hc' with h | h
    · exact hd.fst.congr fun z hz => h _ hz.2
    · exact hd.snd.congr fun z hz => h _ hz.2
  simpa using hd.contDiffOn (e.symm ≫ₕ e').open_source

/-- A piece is open. -/
theorem isOpen_piece (k : Bool) : IsOpen (piece k) := by
  cases k
  · exact isOpen_finite
  · exact isOpen_finite.preimage flip.continuous

/-- The coordinates of a piece in the preferred chart are analytic. -/
theorem analyticAt_coords {k : Bool} {r : Surface} (h : r ∈ piece k) :
    AnalyticAt ℂ (fun z => (coords k ((chartAt ℂ r).symm z)).1) (chartAt ℂ r r) ∧
      AnalyticAt ℂ (fun z => (coords k ((chartAt ℂ r).symm z)).2) (chartAt ℂ r r) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ r r), (chartAt ℂ r).symm z ∈ piece k := by
  have hd := differentiableOn_coords_symm (chart_mem_atlas ℂ r) k
  have hopen := (chartAt ℂ r).isOpen_inter_preimage_symm (isOpen_piece k)
  have hmem : chartAt ℂ r r ∈ (chartAt ℂ r).target ∩ (chartAt ℂ r).symm ⁻¹' piece k :=
    ⟨mem_chart_target ℂ r, by simpa using h⟩
  exact ⟨hd.fst.analyticAt (hopen.mem_nhds hmem), hd.snd.analyticAt (hopen.mem_nhds hmem),
    Filter.mem_of_superset (hopen.mem_nhds hmem) inter_subset_right⟩

/-! ### The two functions -/

/-- The square of the eigenvalue of the meridian, with value `0` at its poles. -/
def meridianSq (r : Surface) : ℂ := TopologicalRecursion.SphereCurve.coord (proj r)

/-- The numerator of the eigenvalue of the longitude. -/
def longitudePoly (x : ℂ) : ℂ := x ^ 4 - x ^ 3 - 2 * x ^ 2 - x + 1

/-- The eigenvalue of the longitude in affine coordinates. -/
def longitudeValue (c : ℂ × ℂ) : ℂ :=
  (longitudePoly c.1 + (c.1 ^ 2 - 1) * c.2) / (2 * c.1 ^ 2)

open Classical in
/-- The eigenvalue of the longitude. -/
def longitude (r : Surface) : ℂ :=
  if proj r = ∞ then longitudeValue (coords true r) else longitudeValue (coords false r)

/-- The eigenvalue of the longitude agrees on the two pieces. -/
theorem longitudeValue_glue {c : ℂ × ℂ} (h : c.1 ≠ 0) :
    longitudeValue (glue c) = longitudeValue c := by
  simp only [longitudeValue, longitudePoly, glue, inv_pow]
  field_simp
  ring

/-- Conjugate points have inverse eigenvalues of the longitude. -/
theorem longitudeValue_mul_neg {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    longitudeValue c * longitudeValue (c.1, -c.2) = 1 := by
  simp only [longitudeValue, longitudePoly]
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ h))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ h)))]
  rw [poly] at hc
  linear_combination -(c.1 ^ 2 - 1) ^ 2 * hc

/-- On each piece the longitude is `L` of the coordinates. -/
theorem longitude_eq {k : Bool} {r : Surface} (h : r ∈ piece k) :
    longitude r = longitudeValue (coords k r) := by
  unfold longitude
  split_ifs with h' <;> cases k
  · exact absurd h' h
  · rfl
  · rfl
  · obtain ⟨h0, e⟩ := coords_of_ne (k := false) (k' := true) (by simp) h' h
    rw [e, longitudeValue_glue h0]

/-- The square of the meridian at the point `(s, w)` is `s`. -/
theorem meridianSq_point (c : ℂ × ℂ) (hc : c.2 ^ 2 = poly c.1) : meridianSq (point c hc) = c.1 := rfl

/-- The longitude at the point `(s, w)` is `L (s, w)`. -/
theorem longitude_point (c : ℂ × ℂ) (hc : c.2 ^ 2 = poly c.1) :
    longitude (point c hc) = longitudeValue c := by
  rw [longitude_eq (k := false) (r := point c hc) (OnePoint.coe_ne_infty _)]
  exact congrArg longitudeValue (affine_point c hc)

/-- The square of the eigenvalue of the meridian is meromorphic in normal form. -/
theorem meromorphicNFAt_meridianSq (r : Surface) :
    MeromorphicNFAt (meridianSq ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) := by
  rcases finite_or_finite_flip r with h | h
  · obtain ⟨h1, -, h3⟩ := analyticAt_coords (k := false) h
    refine (h1.congr ?_).meromorphicNFAt
    filter_upwards [h3] with z hz
    obtain ⟨c, hc, e⟩ := exists_point (r := (chartAt ℂ r).symm z) hz
    show (affine ((chartAt ℂ r).symm z)).1 = meridianSq _
    rw [← e, affine_point, meridianSq_point]
  · obtain ⟨h1, -, h3⟩ := analyticAt_coords (k := true) h
    refine (meromorphicNFAt_congr ?_).2 (meromorphicNFAt_inv.2 h1.meromorphicNFAt)
    filter_upwards [h3] with z hz
    obtain ⟨c, hc, e⟩ := exists_point (r := flip ((chartAt ℂ r).symm z)) hz
    show TopologicalRecursion.SphereCurve.coord (proj ((chartAt ℂ r).symm z)) =
      ((affine (flip ((chartAt ℂ r).symm z))).1)⁻¹
    rw [← flip_flip ((chartAt ℂ r).symm z), proj_flip, flip_flip, ← e, affine_point, proj_point]
    by_cases h0 : c.1 = 0
    · rw [h0, sphereInv_zero, inv_zero]
      rfl
    · rw [sphereInv_coe_of_ne h0]
      rfl

/-- The eigenvalue of the longitude is meromorphic in normal form. -/
theorem meromorphicNFAt_longitude (r : Surface) :
    MeromorphicNFAt (longitude ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) := by
  obtain ⟨k, hk⟩ : ∃ k, r ∈ piece k :=
    (finite_or_finite_flip r).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨hs, hw, h3⟩ := analyticAt_coords hk
  set s := fun z => (coords k ((chartAt ℂ r).symm z)).1
  set w := fun z => (coords k ((chartAt ℂ r).symm z)).2
  set z₀ := chartAt ℂ r r
  have heq : longitude ∘ (chartAt ℂ r).symm =ᶠ[𝓝 z₀] fun z => longitudeValue (s z, w z) := by
    filter_upwards [h3] with z hz
    exact longitude_eq hz
  have hP : AnalyticAt ℂ (fun z => longitudePoly (s z)) z₀ := by
    unfold longitudePoly
    fun_prop
  have hden : AnalyticAt ℂ (fun z => 2 * s z ^ 2) z₀ := by fun_prop
  set N := fun z => longitudePoly (s z) + (s z ^ 2 - 1) * w z
  have hN : AnalyticAt ℂ N z₀ := hP.fun_add (((hs.fun_pow 2).fun_sub analyticAt_const).fun_mul hw)
  refine (meromorphicNFAt_congr heq).2 ?_
  by_cases h0 : s z₀ = 0
  · have hz : (coords k ((chartAt ℂ r).symm z₀)).2 ^ 2 = poly (s z₀) := by
      obtain ⟨c, hc, e⟩ := exists_point (r := pieceMap k ((chartAt ℂ r).symm z₀)) h3.self_of_nhds
      simp only [s, coords, ← e, affine_point]
      exact hc
    have hw0 : w z₀ = 1 ∨ w z₀ = -1 := by
      refine sq_eq_one_iff.1 (hz.trans ?_)
      simp [h0, poly]
    have hsq : ∀ᶠ z in 𝓝 z₀, w z ^ 2 = poly (s z) := by
      filter_upwards [h3] with z hz
      obtain ⟨c, hc, e⟩ := exists_point (r := pieceMap k ((chartAt ℂ r).symm z)) hz
      simp only [s, w, coords, ← e, affine_point]
      exact hc
    rcases hw0 with h1 | h1
    · set M := fun z => longitudePoly (s z) - (s z ^ 2 - 1) * w z
      have hM : AnalyticAt ℂ M z₀ :=
        hP.fun_sub (((hs.fun_pow 2).fun_sub analyticAt_const).fun_mul hw)
      have hM0 : M z₀ ≠ 0 := by simp [M, h0, h1, longitudePoly]
      refine ((hden.fun_div hM hM0).congr ?_).meromorphicNFAt
      filter_upwards [hM.continuousAt.eventually_ne hM0, hsq] with z hz0 hzsq
      by_cases hs0 : s z = 0
      · simp [longitudeValue, hs0]
      · have h2 := longitudeValue_mul_neg (c := (s z, w z)) hs0 hzsq
        rw [eq_inv_of_mul_eq_one_left h2, longitudeValue, inv_div]
        simp only [M]
        ring
    · have hN0 : N z₀ ≠ 0 := by simp [N, h0, h1, longitudePoly]
      refine (meromorphicNFAt_congr ?_).2 (meromorphicNFAt_inv.2 (hden.fun_div hN hN0).meromorphicNFAt)
      filter_upwards with z
      simp [longitudeValue, N, inv_div]
  · exact ((hN.fun_div hden (mul_ne_zero two_ne_zero (pow_ne_zero _ h0))).congr
      (Eventually.of_forall fun z => rfl)).meromorphicNFAt

/-- The eigenvalues separate all but finitely many points. -/
theorem exists_finite_injOn :
    ∃ s : Set Surface, s.Finite ∧ InjOn (fun r => (longitude r, meridianSq r)) sᶜ := by
  have hS : {z : ℂ | z ^ 2 = 1 ∨ z = 0}.Finite := by
    refine Set.Finite.subset (((Polynomial.X ^ 2 - 1 : Polynomial ℂ).roots.toFinset.finite_toSet).union
      (finite_singleton (0 : ℂ))) fun z hz => ?_
    rcases hz with h | h
    · refine Or.inl ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots']
      refine ⟨Polynomial.X_pow_sub_C_ne_zero (by norm_num) (1 : ℂ), ?_⟩
      simp [Polynomial.IsRoot, h]
    · exact Or.inr h
  have hfib : ∀ x : OnePoint ℂ, (proj ⁻¹' {x}).Finite := by
    have hc : ∀ z : ℂ, (proj ⁻¹' {(z : OnePoint ℂ)}).Finite := by
      intro z
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (poly z) two_pos
      refine (Set.toFinite {point (z, w) hw, point (z, -w) ((neg_sq w).trans hw)}).subset
        fun r hr => ?_
      obtain ⟨⟨a, b⟩, hc, rfl⟩ := exists_point (r := r) (by
        rw [show proj r = z from hr]
        exact OnePoint.coe_ne_infty _)
      have ha : a = z := OnePoint.coe_injective (show ((a : ℂ) : OnePoint ℂ) = z from hr)
      subst ha
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans hw.symm) with e | e
      · exact Or.inl (point_congr (c := (a, b)) (c' := (a, w)) (Prod.ext rfl e) hc)
      · exact Or.inr (point_congr (c := (a, b)) (c' := (a, -w)) (Prod.ext rfl e) hc)
    intro x
    induction x using OnePoint.rec with
    | coe z => exact hc z
    | infty =>
      refine ((hc 0).preimage flip.injective.injOn).subset fun r hr => ?_
      show proj (flip r) = _
      rw [proj_flip, show proj r = ∞ from hr, sphereInv_infty]
  refine ⟨proj ⁻¹' insert ∞ ((↑) '' {z : ℂ | z ^ 2 = 1 ∨ z = 0}), ?_, ?_⟩
  · exact Set.Finite.preimage' ((hS.image _).insert _) fun x _ => hfib x
  · intro a ha b hb e
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, not_or] at ha hb
    obtain ⟨⟨s, w⟩, hc, rfl⟩ := exists_point ha.1
    obtain ⟨⟨s', w'⟩, hc', rfl⟩ := exists_point hb.1
    simp only [Prod.mk.injEq, meridianSq_point, longitude_point] at e
    obtain ⟨e1, rfl⟩ := e
    have hs : s ^ 2 ≠ 1 ∧ s ≠ 0 :=
      ⟨fun h => ha.2 ⟨s, Or.inl h, rfl⟩, fun h => ha.2 ⟨s, Or.inr h, rfl⟩⟩
    simp only [longitudeValue] at e1
    rw [div_left_inj' (mul_ne_zero two_ne_zero (pow_ne_zero _ hs.2)), add_right_inj] at e1
    exact point_congr (c := (s, w)) (c' := (s, w')) (Prod.ext rfl (mul_left_cancel₀ (sub_ne_zero.2 hs.1) e1)) hc

end FurtherTheory.FigureEightCurve

end
