/-
The compact Riemann surface of the eigenvalue curve of the figure-eight knot.
-/
import Canon.Lemmas.TopologicalRecursion.SphereCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The surface of the eigenvalue curve of the figure-eight knot

The non-abelian eigenvalue pairs `(l, m)` of the figure-eight knot are the images of the curve
`w ^ 2 = (m ^ 4 + m ^ 2 + 1) (m ^ 4 - 3 m ^ 2 + 1)`, of genus `3`.  As the polynomial is
palindromic, two copies of the affine curve, glued along `m ≠ 0` by `(m, w) ↦ (1/m, -w/m ^ 4)`,
give its compactification.  It is realised in `OnePoint ℂ × ℂ × ℂ`.

## Main results

* `Knot.FigureEightSurface.Surface`: the compact connected Riemann surface.
* `Knot.FigureEightSurface.differentiableOn_coords_symm`: the affine coordinates are holomorphic in
  every chart.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ComplexConjugate OnePoint

namespace Knot.FigureEightSurface

open Canon.Models.RiemannSphereOnePoint

/-- The polynomial of the curve. -/
def poly (s : ℂ) : ℂ := (s ^ 4 + s ^ 2 + 1) * (s ^ 4 - 3 * s ^ 2 + 1)

/-- The polynomial is differentiable. -/
theorem differentiable_poly : Differentiable ℂ poly := by unfold poly; fun_prop

/-- The derivative of the polynomial. -/
theorem hasDerivAt_poly (s : ℂ) :
    HasDerivAt poly ((4 * s ^ 3 + 2 * s) * (s ^ 4 - 3 * s ^ 2 + 1) +
      (s ^ 4 + s ^ 2 + 1) * (4 * s ^ 3 - 6 * s)) s := by
  unfold poly
  have h1 : HasDerivAt (fun s : ℂ => s ^ 4 + s ^ 2 + 1) (4 * s ^ 3 + 2 * s) s := by
    simpa using (((hasDerivAt_id' s).fun_pow 4).fun_add ((hasDerivAt_id' s).fun_pow 2)).add_const 1
  have h2 : HasDerivAt (fun s : ℂ => s ^ 4 - 3 * s ^ 2 + 1) (4 * s ^ 3 - 6 * s) s := by
    refine ((((hasDerivAt_id' s).fun_pow 4).fun_sub
      (((hasDerivAt_id' s).fun_pow 2).const_mul 3)).add_const 1).congr_deriv ?_
    norm_num
    ring
  exact h1.mul h2

/-- Its roots are simple. -/
theorem deriv_poly_ne_zero {s : ℂ} (h : poly s = 0) : deriv poly s ≠ 0 := by
  rw [(hasDerivAt_poly s).deriv]
  intro h'
  rcases mul_eq_zero.1 h with ha | hb
  · rw [ha, zero_mul, add_zero] at h'
    have hs : s ≠ 0 := by rintro rfl; norm_num at ha
    have hb : s ^ 4 - 3 * s ^ 2 + 1 = -4 * s ^ 2 := by linear_combination ha
    rw [hb] at h'
    have h2 : 2 * s ^ 2 + 1 = 0 := by
      have e : (-8 * s ^ 3) * (2 * s ^ 2 + 1) = 0 := by linear_combination h'
      exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs))
    have e : (3 : ℂ) = 0 := by linear_combination 4 * ha - (2 * s ^ 2 + 1) * h2
    norm_num at e
  · rw [hb, mul_zero, zero_add] at h'
    have hs : s ≠ 0 := by rintro rfl; norm_num at hb
    have ha : s ^ 4 + s ^ 2 + 1 = 4 * s ^ 2 := by linear_combination hb
    rw [ha] at h'
    have h2 : 2 * s ^ 2 - 3 = 0 := by
      have e : (8 * s ^ 3) * (2 * s ^ 2 - 3) = 0 := by linear_combination h'
      exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs))
    have e : (5 : ℂ) = 0 := by linear_combination (2 * s ^ 2 - 3) * h2 - 4 * hb
    norm_num at e

/-- The point of the other affine piece: `(1/s, -w/s⁴)`. -/
def glue (c : ℂ × ℂ) : ℂ × ℂ := (c.1⁻¹, -c.2 / c.1 ^ 4)

/-- The gluing is an involution. -/
theorem glue_glue {c : ℂ × ℂ} (h : c.1 ≠ 0) : glue (glue c) = c := by
  refine Prod.ext (inv_inv _) ?_
  simp only [glue, inv_pow]
  field_simp

/-- The polynomial is palindromic. -/
theorem sq_glue {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    (glue c).2 ^ 2 = poly (glue c).1 := by
  simp only [glue, div_pow, neg_sq, hc, poly]
  field_simp
  ring

/-- The space in which the curve is realised. -/
abbrev Ambient : Type := OnePoint ℂ × ℂ × ℂ

/-- The point with affine coordinates `(s, w)`. -/
def emb (c : ℂ × ℂ) : Ambient :=
  ((c.1 : OnePoint ℂ), c.2 / ((1 + Complex.normSq c.1 ^ 4 : ℝ) : ℂ),
    c.2 * conj c.1 ^ 4 / ((1 + Complex.normSq c.1 ^ 4 : ℝ) : ℂ))

/-- The exchange of the affine pieces on the ambient space. -/
def flipAmbient (r : Ambient) : Ambient := (sphereInv r.1, -r.2.2, -r.2.1)

/-- The exchange of the pieces is an involution. -/
theorem flipAmbient_flipAmbient (r : Ambient) : flipAmbient (flipAmbient r) = r := by
  simp [flipAmbient, sphereInv_sphereInv]

/-- The exchange of the pieces is continuous. -/
theorem continuous_flipAmbient : Continuous flipAmbient :=
  (continuous_sphereInv.comp continuous_fst).prodMk
    ((by fun_prop : Continuous fun r : Ambient => -r.2.2).prodMk (by fun_prop))

/-- The denominator of the embedding does not vanish. -/
theorem one_add_normSq_ne_zero (s : ℂ) : ((1 + Complex.normSq s ^ 4 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by positivity)

/-- The embedding of an affine piece is continuous. -/
theorem continuous_emb : Continuous emb := by
  have hn : Continuous fun c : ℂ × ℂ => ((1 + Complex.normSq c.1 ^ 4 : ℝ) : ℂ) := by fun_prop
  exact (OnePoint.continuous_coe.comp continuous_fst).prodMk
    ((continuous_snd.div₀ hn fun c => one_add_normSq_ne_zero _).prodMk
      ((continuous_snd.mul ((Complex.continuous_conj.comp continuous_fst).pow 4)).div₀ hn
        fun c => one_add_normSq_ne_zero _))

/-- The two pieces agree where they meet. -/
theorem emb_glue {c : ℂ × ℂ} (h : c.1 ≠ 0) : emb (glue c) = flipAmbient (emb c) := by
  have hcj : conj c.1 ≠ 0 := (map_ne_zero _).2 h
  have hn : 1 + (conj c.1 * c.1) ^ 4 ≠ 0 := by
    simpa [Complex.normSq_eq_conj_mul_self] using one_add_normSq_ne_zero c.1
  have e : ((1 + Complex.normSq c.1⁻¹ ^ 4 : ℝ) : ℂ) =
      (1 + (conj c.1 * c.1) ^ 4) / (conj c.1 * c.1) ^ 4 := by
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, map_inv₀]
    field_simp
    ring
  have e' : ((1 + Complex.normSq c.1 ^ 4 : ℝ) : ℂ) = 1 + (conj c.1 * c.1) ^ 4 := by
    simp [Complex.normSq_eq_conj_mul_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (sphereInv_coe_of_ne h).symm
  · simp only [emb, glue, flipAmbient, e, e']
    field_simp
  · simp only [emb, glue, flipAmbient]
    rw [e, e', map_inv₀]
    field_simp

/-- The curve as a subset of the ambient space. -/
def carrier : Set Ambient :=
  {r | ∃ c : ℂ × ℂ, c.2 ^ 2 = poly c.1 ∧ (emb c = r ∨ flipAmbient (emb c) = r)}

/-- The compactified curve. -/
abbrev Surface : Type := ↥carrier

/-- The projection to the sphere. -/
def proj (r : Surface) : OnePoint ℂ := (Subtype.val r : Ambient).1

/-- The projection to the sphere is continuous. -/
theorem continuous_proj : Continuous proj := continuous_fst.comp continuous_subtype_val

/-- The exchange of the pieces keeps the curve. -/
theorem flipAmbient_mem {r : Ambient} (hr : r ∈ carrier) : flipAmbient r ∈ carrier := by
  obtain ⟨c, hc, h⟩ := hr
  refine ⟨c, hc, h.symm.imp (fun h => ?_) fun h => congrArg flipAmbient h⟩
  rw [← h, flipAmbient_flipAmbient]

/-- The exchange of the pieces. -/
def flip : Surface ≃ₜ Surface where
  toFun r := ⟨flipAmbient r.1, flipAmbient_mem r.2⟩
  invFun r := ⟨flipAmbient r.1, flipAmbient_mem r.2⟩
  left_inv _ := Subtype.ext (flipAmbient_flipAmbient _)
  right_inv _ := Subtype.ext (flipAmbient_flipAmbient _)
  continuous_toFun := (continuous_flipAmbient.comp continuous_subtype_val).subtype_mk
    fun r => flipAmbient_mem r.2
  continuous_invFun := (continuous_flipAmbient.comp continuous_subtype_val).subtype_mk
    fun r => flipAmbient_mem r.2

/-- The exchange of the pieces inverts the projection. -/
theorem proj_flip (r : Surface) : proj (flip r) = sphereInv (proj r) := rfl

/-- The exchange of the pieces is an involution of the surface. -/
theorem flip_flip (r : Surface) : flip (flip r) = r :=
  Subtype.ext (flipAmbient_flipAmbient _)

/-- The point with affine coordinates `(s, w)` on the curve. -/
def point (c : ℂ × ℂ) (h : c.2 ^ 2 = poly c.1) : Surface := ⟨emb c, c, h, Or.inl rfl⟩

/-- The projection of the point `(s, w)` is `s`. -/
@[simp] theorem proj_point (c : ℂ × ℂ) (h : c.2 ^ 2 = poly c.1) : proj (point c h) = c.1 := rfl

/-- The affine coordinates. -/
def affine (r : Surface) : ℂ × ℂ :=
  (chartZero (proj r), (Subtype.val r : Ambient).2.1 *
    ((1 + Complex.normSq (chartZero (proj r)) ^ 4 : ℝ) : ℂ))

/-- The affine coordinates of the point `(s, w)` are `(s, w)`. -/
@[simp] theorem affine_point (c : ℂ × ℂ) (h : c.2 ^ 2 = poly c.1) : affine (point c h) = c := by
  refine Prod.ext (chartZero_coe _) ?_
  show (emb c).2.1 * _ = _
  rw [proj_point, chartZero_coe]
  exact div_mul_cancel₀ _ (one_add_normSq_ne_zero _)

/-- The point depends only on its coordinates. -/
theorem point_congr {c c' : ℂ × ℂ} (h : c = c') (hc : c.2 ^ 2 = poly c.1) :
    point c hc = point c' (h ▸ hc) := by
  subst h
  rfl

/-- The exchange of the pieces is the gluing. -/
theorem flip_point {c : ℂ × ℂ} (h : c.1 ≠ 0) (hc : c.2 ^ 2 = poly c.1) :
    flip (point c hc) = point (glue c) (sq_glue h hc) :=
  Subtype.ext (emb_glue h).symm

/-- A finite point is given by its coordinates. -/
theorem exists_point {r : Surface} (h : proj r ≠ ∞) : ∃ c hc, point c hc = r := by
  obtain ⟨c, hc, h' | h'⟩ := r.2
  · exact ⟨c, hc, Subtype.ext h'⟩
  · have e : r = flip (point c hc) := Subtype.ext h'.symm
    by_cases h0 : c.1 = 0
    · refine absurd ?_ h
      rw [e, proj_flip, proj_point, h0, sphereInv_zero]
    · exact ⟨glue c, sq_glue h0 hc, by rw [e, flip_point h0]⟩

/-- The two pieces cover the curve. -/
theorem finite_or_finite_flip (r : Surface) : proj r ≠ ∞ ∨ proj (flip r) ≠ ∞ := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [proj_flip, not_not.1 h, sphereInv_infty]
  exact OnePoint.coe_ne_infty _

/-- On both pieces the second coordinates are glued to the first. -/
theorem affine_flip {r : Surface} (h : proj r ≠ ∞) (h' : proj (flip r) ≠ ∞) :
    (affine r).1 ≠ 0 ∧ affine (flip r) = glue (affine r) := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  have h0 : c.1 ≠ 0 := fun h0 => h' (by rw [proj_flip, proj_point, h0, sphereInv_zero])
  rw [affine_point, flip_point h0, affine_point]
  exact ⟨h0, rfl⟩

/-- The finite points are open. -/
theorem isOpen_finite : IsOpen {r : Surface | proj r ≠ ∞} :=
  (OnePoint.isClosed_infty (X := ℂ)).isOpen_compl.preimage continuous_proj

/-- The affine coordinates are continuous at the finite points. -/
theorem continuousOn_affine : ContinuousOn affine {r : Surface | proj r ≠ ∞} := by
  have h1 : ContinuousOn (fun r : Surface => chartZero (proj r)) {r : Surface | proj r ≠ ∞} := by
    refine chartZero.continuousOn.comp continuous_proj.continuousOn fun r hr => ?_
    rw [chartZero_source]
    exact OnePoint.ne_infty_iff_exists.1 hr
  refine h1.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.mul
    ?_)
  exact (by fun_prop : Continuous fun s : ℂ => ((1 + Complex.normSq s ^ 4 : ℝ) : ℂ))
    |>.comp_continuousOn h1

/-- Every point has coordinates with `‖s‖ ≤ 1` in one of the pieces. -/
theorem exists_small (r : Surface) :
    ∃ c hc, ‖(c : ℂ × ℂ).1‖ ≤ 1 ∧ (point c hc = r ∨ flip (point c hc) = r) := by
  have key : ∀ c hc, ∃ c' hc', ‖(c' : ℂ × ℂ).1‖ ≤ 1 ∧
      (point c' hc' = point c hc ∨ flip (point c' hc') = point c hc) := by
    intro c hc
    rcases le_or_gt ‖c.1‖ 1 with h | h
    · exact ⟨c, hc, h, Or.inl rfl⟩
    · have h0 : c.1 ≠ 0 := by
        intro e
        rw [e, norm_zero] at h
        linarith
      refine ⟨glue c, sq_glue h0 hc, ?_, Or.inr ?_⟩
      · rw [glue, norm_inv]
        exact inv_le_one_of_one_le₀ h.le
      · rw [← flip_point h0 hc, flip_flip]
  rcases finite_or_finite_flip r with h | h <;> obtain ⟨c, hc, e⟩ := exists_point h
  · obtain ⟨c', hc', hn, he⟩ := key c hc
    exact ⟨c', hc', hn, e ▸ he⟩
  · obtain ⟨c', hc', hn, he⟩ := key c hc
    refine ⟨c', hc', hn, ?_⟩
    rw [e] at he
    rcases he with he | he
    · exact Or.inr (by rw [he, flip_flip])
    · exact Or.inl (by rw [← flip_flip (point c' hc'), he, flip_flip])

/-- The surface is compact. -/
instance : CompactSpace Surface := by
  set K := {c : ℂ × ℂ | ‖c.1‖ ≤ 1 ∧ c.2 ^ 2 = poly c.1}
  have hK : IsCompact K := by
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      differentiable_poly.continuous.continuousOn
    have h1 : IsClosed {c : ℂ × ℂ | ‖c.1‖ ≤ 1} :=
      isClosed_le continuous_fst.norm continuous_const
    have h2 : IsClosed {c : ℂ × ℂ | c.2 ^ 2 = poly c.1} :=
      isClosed_eq (continuous_snd.pow 2) (differentiable_poly.continuous.comp continuous_fst)
    refine Metric.isCompact_of_isClosed_isBounded (h1.inter h2) ?_
    refine Metric.isBounded_closedBall.subset (s := K) (t := Metric.closedBall (0 : ℂ × ℂ) (|b| + 1)) ?_
    rintro c ⟨h1, h2⟩
    have h3 : ‖c.2‖ ^ 2 ≤ |b| := by
      rw [← norm_pow, h2]
      exact (hb _ (by simpa using h1)).trans (le_abs_self b)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (h1.trans (by simp)) (by nlinarith [norm_nonneg c.2, abs_nonneg b])
  have hc : carrier = emb '' K ∪ (flipAmbient ∘ emb) '' K := by
    refine Subset.antisymm (fun r hr => ?_) ?_
    · obtain ⟨c, hc, hn, h | h⟩ := exists_small ⟨r, hr⟩
      · exact Or.inl ⟨c, ⟨hn, hc⟩, congrArg Subtype.val h⟩
      · exact Or.inr ⟨c, ⟨hn, hc⟩, congrArg Subtype.val h⟩
    · rintro r (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨c, hc.2, Or.inl rfl⟩
      · exact ⟨c, hc.2, Or.inr rfl⟩
  exact isCompact_iff_compactSpace.1 (hc ▸ (hK.image continuous_emb).union
    (hK.image (continuous_flipAmbient.comp continuous_emb)))

/-- The projection is open. -/
theorem isOpenMap_proj : IsOpenMap proj := by
  have hfin : ∀ r : Surface, proj r ≠ ∞ → 𝓝 (proj r) ≤ Filter.map proj (𝓝 r) := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := exists_point hr
    choose root hroot using fun s => IsAlgClosed.exists_pow_nat_eq (k := ℂ) (poly s) two_pos
    set w : ℂ → ℂ := fun s => if ‖root s - c.2‖ ≤ ‖-root s - c.2‖ then root s else -root s
    have hw : ∀ s, w s ^ 2 = poly s ∧ ‖w s - c.2‖ ^ 2 ≤ ‖poly s - poly c.1‖ := by
      intro s
      have h1 : w s = root s ∨ w s = -root s := by
        simp only [w]
        split <;> simp
      have h2 : w s ^ 2 = poly s := by rcases h1 with e | e <;> simp [e, hroot s]
      refine ⟨h2, ?_⟩
      have h3 : ‖w s - c.2‖ ≤ ‖w s + c.2‖ := by
        simp only [w]
        split
        · rename_i h
          rwa [← norm_neg (root s + c.2), show -(root s + c.2) = -root s - c.2 by ring]
        · rename_i h
          refine (le_of_lt (not_le.1 h)).trans (le_of_eq ?_)
          rw [← norm_neg (-root s + c.2)]
          ring_nf
      rw [← h2, ← hc, show w s ^ 2 - c.2 ^ 2 = (w s - c.2) * (w s + c.2) by ring, norm_mul, sq]
      exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    have hw0 : Tendsto w (𝓝 c.1) (𝓝 c.2) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have hp : Tendsto (fun s => √‖poly s - poly c.1‖) (𝓝 c.1) (𝓝 0) := by
        have : ContinuousAt (fun s => √‖poly s - poly c.1‖) c.1 :=
          (differentiable_poly.continuous.sub continuous_const).norm.sqrt.continuousAt
        simpa [ContinuousAt] using this
      exact squeeze_zero (fun s => norm_nonneg _) (fun s => Real.le_sqrt_of_sq_le (hw s).2) hp
    set g : ℂ → Surface := fun s => point (s, w s) (hw s).1
    have hg : Tendsto g (𝓝 c.1) (𝓝 (point c hc)) := by
      rw [(IsInducing.subtypeVal (t := carrier)).tendsto_nhds_iff]
      exact (continuous_emb.tendsto c).comp (tendsto_id.prodMk_nhds hw0)
    rw [proj_point, OnePoint.nhds_coe_eq]
    exact (le_of_eq (by rw [Filter.map_map]; rfl)).trans (Filter.map_mono hg)
  refine isOpenMap_iff_nhds_le.2 fun r => ?_
  rcases finite_or_finite_flip r with h | h
  · exact hfin r h
  · have h1 := Filter.map_mono (m := sphereInv) (hfin _ h)
    rw [show sphereInv = ⇑sphereInvHomeomorph from rfl, sphereInvHomeomorph.map_nhds_eq,
      Filter.map_map] at h1
    rw [← flip.map_nhds_eq r, Filter.map_map] at h1
    simpa [Function.comp_def, proj_flip, sphereInvHomeomorph, sphereInv_sphereInv] using h1

/-- The point `(s, 0)` over a root `s`: the only one there. -/
theorem exists_branchPoint : ∃ s : ℂ, poly s = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) (-3 : ℂ) two_pos
  refine ⟨(-1 + r) / 2, ?_⟩
  have e : ((-1 + r) / 2) ^ 2 + (-1 + r) / 2 + 1 = 0 := by linear_combination hr / 4
  generalize (-1 + r) / 2 = s at e
  rw [poly, show s ^ 4 + s ^ 2 + 1 = (s ^ 2 + s + 1) * (s ^ 2 - s + 1) by ring, e]
  ring

/-- The surface is connected: both sheets meet over a branch point. -/
instance : ConnectedSpace Surface := by
  obtain ⟨s, hs⟩ := exists_branchPoint
  have h0 : ((s, 0) : ℂ × ℂ).2 ^ 2 = poly ((s, 0) : ℂ × ℂ).1 := by simp [hs]
  have : Nonempty Surface := ⟨point (s, 0) h0⟩
  refine connectedSpace_iff_clopen.2 ⟨inferInstance, fun U hU => ?_⟩
  have himg : ∀ V : Set Surface, IsClopen V → V.Nonempty → point (s, 0) h0 ∈ V := by
    intro V hV hne
    have h1 : proj '' V = univ :=
      IsClopen.eq_univ ⟨(hV.isClosed.isCompact.image continuous_proj).isClosed,
        isOpenMap_proj _ hV.isOpen⟩ (hne.image _)
    obtain ⟨r, hr, e⟩ := h1.symm ▸ mem_univ ((s : ℂ) : OnePoint ℂ)
    obtain ⟨c, hc, rfl⟩ := exists_point (r := r) (e ▸ OnePoint.coe_ne_infty s)
    have e1 : c.1 = s := OnePoint.coe_injective e
    have e2 : c = (s, 0) := Prod.ext e1 (by simpa [e1, hs] using hc)
    subst e2
    exact hr
  by_contra h
  push Not at h
  exact (himg Uᶜ hU.compl (by simpa [nonempty_compl] using h.2)) (himg U hU h.1)

end Knot.FigureEightSurface

end
