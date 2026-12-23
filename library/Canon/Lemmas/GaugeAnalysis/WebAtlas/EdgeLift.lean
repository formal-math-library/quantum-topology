/-
Maps into space that fold along an edge of a web, and their lifts to the coordinates of the edge.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Canon.Lemmas.GaugeAnalysis.WebAtlas.NormalField

/-!
# Folding along an edge

The squaring map keeps the coordinate `0` and squares the transverse complex coordinate: it is
the quotient of space by the half turn about the axis.  A map into space is adapted at a point
over an edge when, in the coordinates of any frame, it is the squaring map after a local
diffeomorphism.  This holds when the transverse coordinate of the map is, up to a factor, the
square of a function with surjective derivative, and then two such maps differ by a smooth change
of coordinates.

## Main results

* `GaugeAnalysis.WebAtlas.sq_eq_iff`, `GaugeAnalysis.WebAtlas.isOpenMap_sq`: the squaring map.
* `GaugeAnalysis.WebAtlas.adapted_of_square`: a criterion for adapted maps.
-/

open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel Complex

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- Space as the product of the line of the coordinate `0` and the transverse complex plane. -/
def split : E3 ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, ⟨x 1, x 2⟩)
      invFun := fun p => pt p.1 p.2.re p.2.im
      left_inv := fun x => coord_ext fun k => by fin_cases k <;> rfl
      right_inv := fun p => rfl
      map_add' := fun x y => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun t x => Prod.ext (by simp) (Complex.ext (by simp) (by simp)) }

theorem split_apply (x : E3) : split x = (x 0, ⟨x 1, x 2⟩) := rfl

theorem split_axisPoint (t : ℝ) : split (axisPoint t) = (t, 0) := rfl

/-- The squaring map of the transverse plane. -/
def sq (x : E3) : E3 := split.symm ((split x).1, (split x).2 ^ 2)

theorem contDiff_sq : ContDiff ℝ ∞ sq :=
  split.symm.contDiff.comp
    ((contDiff_fst.comp split.contDiff).prodMk ((contDiff_snd.comp split.contDiff).pow 2))

theorem sq_axisPoint (t : ℝ) : sq (axisPoint t) = axisPoint t := by
  rw [sq, split_axisPoint, zero_pow two_ne_zero]
  rfl

theorem isOpenMap_sq : IsOpenMap sq :=
  split.symm.toHomeomorph.isOpenMap.comp
    ((IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap).comp
      split.toHomeomorph.isOpenMap)

/-- The free points of the half turn are those off the axis. -/
theorem isFree_pair {x : E3} :
    IsFree ({1, 2} : Finset (Fin 3)) x ↔ (split x).2 ≠ 0 := by
  rw [isFree_iff, split_apply, Ne, Complex.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, imp_true_iff,
    true_and, and_true, Complex.zero_re, Complex.zero_im, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, imp_false]
  tauto

/-- The fibres of the squaring map are the orbits of the half turn. -/
theorem sq_eq_iff (x y : E3) :
    sq x = sq y ↔ ∃ s ∈ signGroup ({1, 2} : Finset (Fin 3)), y = signAct s x := by
  rw [sq, sq, split.symm.injective.eq_iff, Prod.mk_inj, pow_two, pow_two, mul_self_eq_mul_self_iff]
  constructor
  · rintro ⟨h0, h | h⟩
    · exact ⟨1, one_mem_signGroup _, by rw [signAct_one]; exact split.injective (Prod.ext h0.symm h.symm)⟩
    · refine ⟨![1, -1, -1], ⟨fun k hk => ?_, by decide⟩, coord_ext fun k => ?_⟩
      · fin_cases k <;> simp_all
      · rw [split_apply, split_apply] at h h0
        have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.im h
        simp only [Complex.neg_re, Complex.neg_im] at h1 h2
        fin_cases k <;> simp <;> linarith
  · rintro ⟨s, hs, rfl⟩
    have h0 : s 0 = 1 := hs.1 0 (by decide)
    have h12 := hs.2
    rw [Fin.prod_univ_three, h0, one_mul] at h12
    refine ⟨by simp [split_apply, h0], ?_⟩
    rcases Int.units_eq_one_or (s 1) with e | e <;> rw [e] at h12
    · rw [one_mul] at h12
      exact Or.inl (Complex.ext (by simp [split_apply, e]) (by simp [split_apply, h12]))
    · rw [neg_one_mul, neg_eq_iff_eq_neg] at h12
      exact Or.inr (Complex.ext (by simp [split_apply, e]) (by simp [split_apply, h12]))

/-- The squaring map is a local diffeomorphism off the axis. -/
theorem isDiffeoAt_sq {x : E3} (hx : IsFree ({1, 2} : Finset (Fin 3)) x) : IsDiffeoAt sq x := by
  refine ⟨SmoothNear.of_contDiff contDiff_sq,
    bijective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩
  have hs := (split : E3 →L[ℝ] ℝ × ℂ).hasFDerivAt (x := x)
  have h : HasFDerivAt sq _ x := (split.symm : ℝ × ℂ →L[ℝ] E3).hasFDerivAt.comp x
    (hs.fst.prodMk (hs.snd.pow 2))
  rw [h.fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, smul_apply,
    smul_eq_mul, mul_eq_zero] at hv
  exact split.injective (Prod.ext hv.1 (by simpa [isFree_pair.1 hx] using hv.2))

variable {K : Web}

/-- The map `c` folds along the web at `x`: in the coordinates of each frame it is the squaring
map after a local diffeomorphism. -/
def Adapted (S : Scaffold K) (c : E3 → E3) (x : E3) : Prop :=
  ∀ G : EdgeFrame K, c x ∈ G.chart.source → ∃ ψ : E3 → E3, IsDiffeoAt ψ x ∧
    ψ x = axisPoint (G.chart (c x) 0) ∧ ∀ᶠ r in 𝓝 x, S.flatCoord G (c r) = sq (ψ r)

/-- A map that sends a line onto the web with non-zero velocity, and whose transverse coordinate
is a factor times the square of a function with surjective derivative, is adapted. -/
theorem adapted_of_square {S : Scaffold K} {c : E3 → E3} {x : E3} (hc : SmoothNear c x)
    (hK : c x ∈ K.carrier) {v w : E3} (hw : w ≠ 0)
    (hv : HasDerivAt (fun s : ℝ => c (x + s • v)) w 0)
    (hline : ∀ᶠ s : ℝ in 𝓝 0, c (x + s • v) ∈ K.carrier)
    {η k : E3 → ℂ} (hη : SmoothNear η x) (hk : SmoothNear k x) (h0 : η x = 0)
    (hsurj : Function.Surjective (fderiv ℝ η x)) (hk0 : k x ≠ 0) {u : E3 → ℂ}
    (hu : ∀ᶠ r in 𝓝 x, u (c r) = k r * η r ^ 2)
    (hsame : ∀ G : EdgeFrame K, c x ∈ G.chart.source →
      SameCoord (normalCoord G S.field) u (c x)) : Adapted S c x := by
  intro G hG
  obtain ⟨z, hzs, hz0, hz⟩ := hsame G hG
  have hcx : ContinuousAt c x := hc.contDiffAt.continuousAt
  have hzc : SmoothNear (fun r => z (c r)) x := SmoothNear.comp hzs hc
  -- absorb the factor and the conjugation
  obtain ⟨η', k', hη', hk', h0', hsurj', hk0', hform⟩ : ∃ η' k' : E3 → ℂ, SmoothNear η' x ∧
      SmoothNear k' x ∧ η' x = 0 ∧ Function.Surjective (fderiv ℝ η' x) ∧ k' x ≠ 0 ∧
      ∀ᶠ r in 𝓝 x, normalCoord G S.field (c r) = k' r * η' r ^ 2 := by
    rcases hz with hz | hz
    · refine ⟨η, fun r => z (c r) * k r, hη, by filter_upwards [hzc, hk] with r a b using a.mul b,
        h0, hsurj, mul_ne_zero hz0 hk0, ?_⟩
      filter_upwards [hcx.eventually hz, hu] with r a b
      rw [a, b, mul_assoc]
    · refine ⟨fun r => conj (η r), fun r => z (c r) * conj (k r), hη.map conjCLE.contDiff, ?_,
        by simp [h0], ?_, mul_ne_zero hz0 (by simpa using hk0), ?_⟩
      · filter_upwards [hzc, hk] with r a b using a.mul (conjCLE.contDiff.contDiffAt.comp r b)
      · have hd : HasFDerivAt (fun r => conj (η r)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ η x)) x :=
          (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hη.differentiableAt.hasFDerivAt
        rw [hd.fderiv]
        exact conjCLE.surjective.comp hsurj
      · filter_upwards [hcx.eventually hz, hu] with r a b
        rw [a, b, map_mul, map_pow, mul_assoc]
  obtain ⟨d, hd, hd0, hdk⟩ := exists_smooth_sqrt hk' hk0'
  obtain ⟨hflat, hval, -⟩ := Scaffold.isDiffeoAt_flatCoord (S := S) hG hK
  let σ : E3 → ℝ := fun r => S.flatCoord G (c r) 0
  have hσ : SmoothNear σ x :=
    (SmoothNear.comp hflat.smooth hc).map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hprod : SmoothNear (fun r => d r * η' r) x := by
    filter_upwards [hd, hη'] with r a b using a.mul b
  refine ⟨fun r => split.symm (σ r, d r * η' r), ?_, ?_, ?_⟩
  swap
  · simp only [σ, h0', mul_zero, hval]
    rfl
  swap
  · filter_upwards [hform, hdk] with r a b
    rw [sq, split.apply_symm_apply, mul_pow, b, ← a]
    rfl
  -- the line
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hlx : x + (0 : ℝ) • v = x := by simp
  have hlt : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa [hlx] using hl.continuousAt.tendsto
  have hDη : fderiv ℝ η' x v = 0 := by
    have e : (fun s : ℝ => η' (x + s • v)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hline, hlt.eventually hform,
        hlt.eventually (hk'.contDiffAt.continuousAt.eventually_ne hk0'),
        hlt.eventually (hcx.eventually (Scaffold.field_props (S := S) hG hK).2.2.1)]
        with s hsK hs hks hsV
      have : normalCoord G S.field (c (x + s • v)) = 0 :=
        Complex.ext (by simp [normalCoord, hsV hsK]) (by simp [normalCoord, hsV hsK])
      rw [this, eq_comm, mul_eq_zero] at hs
      exact pow_eq_zero_iff two_ne_zero |>.1 (hs.resolve_left hks)
    exact ((show HasFDerivAt η' _ (x + (0 : ℝ) • v) from
      hlx.symm ▸ hη'.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl).unique
      ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq e)
  have hDσ : fderiv ℝ σ x v ≠ 0 := by
    have e : (fun s : ℝ => σ (x + s • v)) =ᶠ[𝓝 0] fun s => G.chart (c (x + s • v)) 0 := by
      filter_upwards [hline] with s hs
      simp [σ, Scaffold.flatCoord, nearest_eq_self hs]
    have h1 := (show HasFDerivAt σ _ (x + (0 : ℝ) • v) from
      hlx.symm ▸ hσ.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((show HasFDerivAt G.chart _ (c (x + (0 : ℝ) • v)) from
        hlx.symm ▸ (G.isDiffeoAt_chart hG).differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hv)
    have h3 := h1.unique (h2.congr_of_eventuallyEq e)
    rw [hlx] at h3
    rw [h3]
    simpa [hlx] using G.coord_velocity_ne_zero hv hline (by simpa [hlx] using hG) hw
  have hp : HasFDerivAt (fun r => d r * η' r) (d x • fderiv ℝ η' x) x :=
    (hd.differentiableAt.hasFDerivAt.mul hη'.differentiableAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by simp [h0'])
  have hψ : HasFDerivAt (fun r => split.symm (σ r, d r * η' r)) _ x :=
    (split.symm : ℝ × ℂ →L[ℝ] E3).hasFDerivAt.comp x
      (hσ.differentiableAt.hasFDerivAt.prodMk hp)
  refine ⟨?_, bijective_of_surjective fun y => ?_⟩
  · filter_upwards [hσ, hprod] with r a b using split.symm.contDiff.contDiffAt.comp r (a.prodMk b)
  obtain ⟨u₀, hu₀⟩ := hsurj' ((split y).2 / d x)
  refine ⟨u₀ + (((split y).1 - fderiv ℝ σ x u₀) / fderiv ℝ σ x v) • v, ?_⟩
  rw [hψ.fderiv]
  apply split.injective
  simp [hDη, hu₀, div_mul_cancel₀ _ hDσ, mul_div_cancel₀ _ hd0]

end GaugeAnalysis.WebAtlas

end
