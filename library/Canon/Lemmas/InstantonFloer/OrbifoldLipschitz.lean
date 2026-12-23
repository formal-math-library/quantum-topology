/-
Almost complex structures for which a surface is a complex curve, lifted to double covers branched
along the surface.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure

/-!
# Almost complex structures on the orbifold of a surface

Let `J` be an almost complex structure on `ℝ × S³` for which the surface `S` is a complex curve.  On
the double covers branched along `S` it is in general not smooth, but locally Lipschitz.

## Main definitions and results

* `IsOrbifoldLipschitz S J`: the field `J` is locally Lipschitz on the orbifold of `S`.
* `IsOrbifoldComplex S J`: the almost complex structures of the orbifold.
* `IsAlmostComplex.isOrbifoldComplex`: almost complex structures for which `S` is a complex curve
  are almost complex structures of the orbifold.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace ComplexConjugate NNReal
open Set Filter Metric Matrix

noncomputable section

namespace SingularInstanton

open FurtherProofs.SingularCube (frameComponents frameComponents_sum frameComponents_add
  frameComponents_smul liftVector_add liftVector_smul surfaceDeriv_eq_sum)

/-- The field `J` of endomorphisms of the tangent spaces of `ℝ × S³` is locally Lipschitz on the
orbifold with singular set `S`, and carries the tangent planes of `S` into themselves: every
point has a neighbourhood `U` with a defining function `ζ` of `S` such that `J` lifts to a
locally Lipschitz field `L` of linear maps over the double cover `w² = ζ(t, x)` of `U`.  The
derivatives of such a field are bounded near `S`, as the oriented operators require.  At a point
with `w = 0` the tangent vectors of the double cover are the lifts of the vectors `c` tangent
to `S`, with any `z`, so that the condition asks there that `J c` be tangent to `S` too. -/
def IsOrbifoldLipschitz (S : Set (ℝ × ℍ[ℝ])) (J : Gram4) : Prop :=
  ∀ t₀ x₀, ‖x₀‖ = 1 → ∃ (U : Set (ℝ × ℍ[ℝ])) (ζ : ℝ → ℍ[ℝ] → ℂ)
      (L : ℝ × ℍ[ℝ] × ℂ → ((ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ))),
    (t₀, x₀) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧
      LocallyLipschitzOn (doubleCover U ζ) L ∧
      ∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ →
        ∀ (c : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) c →
          ∃ z' : ℂ, 2 * w * z' = surfaceDeriv ζ (t, x) ((J t x).mulVec c) ∧
            L (t, x, w) (liftVector x c z) = liftVector x ((J t x).mulVec c) z'

/-- The field `J` of endomorphisms of the tangent spaces of `ℝ × S³` is an almost complex structure
of the orbifold with singular set `S`: its entries are smooth off `S`, its square is `-1`, it
induces the orientation of `ℝ × S³` off `S`, and it is locally Lipschitz on the orbifold. -/
structure IsOrbifoldComplex (S : Set (ℝ × ℍ[ℝ])) (J : Gram4) : Prop where
  contDiffOn : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν)
    {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S}
  mul_self : ∀ t x, ‖x‖ = 1 → J t x * J t x = -1
  isPositive : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → IsPositive (J t x)
  isOrbifoldLipschitz : IsOrbifoldLipschitz S J

/-- The field `J` on the vectors of a double cover, with the last coordinate turned and changed by
the given multiples of the components. -/
def coverLift (J : Gram4) (q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ)) :
    (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => liftVector q.1.2.1
        ((J q.1.1 (‖q.1.2.1‖⁻¹ • q.1.2.1)).mulVec (frameComponents q.1.2.1 ξ.1 ξ.2.1))
        (Complex.I * ξ.2.2 + ∑ ν, frameComponents q.1.2.1 ξ.1 ξ.2.1 ν • q.2 ν)
      map_add' := fun ξ η => by
        rw [← liftVector_add, ← mulVec_add, ← frameComponents_add]
        congr 1
        simp only [Prod.fst_add, Prod.snd_add, frameComponents_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun r ξ => by
        rw [RingHom.id_apply, ← liftVector_smul, ← mulVec_smul, ← frameComponents_smul]
        congr 1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, frameComponents_smul, Pi.smul_apply,
          smul_add, Finset.smul_sum, smul_smul, mul_smul_comm] }

/-- The lifts of a smooth field depend smoothly on the point and on the multiples. -/
theorem contDiffOn_coverLift {J : Gram4} {V : Set (ℝ × ℍ[ℝ])}
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) V) :
    ContDiffOn ℝ 1 (coverLift J) {q | (q.1.1, q.1.2.1) ∈ V} := by
  rw [contDiffOn_clm_apply]
  intro ξ
  have hx : ContDiff ℝ 1 fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) => q.1.2.1 := by fun_prop
  have hu (k : Fin 3) : ContDiff ℝ 1 fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) =>
      q.1.2.1 * imUnit k := hx.mul contDiff_const
  have hc (ν : Fin 4) : ContDiff ℝ 1 fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) =>
      frameComponents q.1.2.1 ξ.1 ξ.2.1 ν := by
    refine Fin.cases contDiff_const (fun k => ?_) ν
    exact (hu k).inner ℝ contDiff_const
  have hJ' (μ ν : Fin 4) : ContDiffOn ℝ 1 (fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) =>
      J q.1.1 (‖q.1.2.1‖⁻¹ • q.1.2.1) μ ν) {q | (q.1.1, q.1.2.1) ∈ V} :=
    ((hJ μ ν).of_le (by simp)).comp ((contDiff_fst.comp contDiff_fst).prodMk hx).contDiffOn
      fun q hq => hq
  have hm (μ : Fin 4) : ContDiffOn ℝ 1 (fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) =>
      (J q.1.1 (‖q.1.2.1‖⁻¹ • q.1.2.1)).mulVec (frameComponents q.1.2.1 ξ.1 ξ.2.1) μ)
      {q | (q.1.1, q.1.2.1) ∈ V} := by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun ν _ => (hJ' μ ν).mul (hc ν).contDiffOn
  have he (ν : Fin 4) : ContDiff ℝ 1 fun q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) => q.2 ν := by fun_prop
  exact (hm 0).prodMk ((ContDiffOn.sum fun k _ => (hm k.succ).smul (hu k).contDiffOn).prodMk
    (contDiff_const.add (ContDiff.sum fun ν _ => (hc ν).smul (he ν))).contDiffOn)

/-- A smooth function of a function that is Lipschitz near a point of a set is Lipschitz there. -/
theorem exists_lipschitzOnWith_comp {X Y Z : Type*} [PseudoEMetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set X}
    {x : X} {f : X → Y} {B : Y → Z} (hB : ContDiffAt ℝ 1 B (f x)) (hx : x ∈ s)
    (hf : ∃ K, ∃ u ∈ 𝓝[s] x, LipschitzOnWith K f u) :
    ∃ K, ∃ u ∈ 𝓝[s] x, LipschitzOnWith K (B ∘ f) u := by
  obtain ⟨K, u, hu, h⟩ := hf
  obtain ⟨L, v, hv, h'⟩ := hB.exists_lipschitzOnWith
  have h1 : ContinuousWithinAt f s x :=
    (h.continuousOn x (mem_of_mem_nhdsWithin hx hu)).mono_of_mem_nhdsWithin hu
  exact ⟨L * K, u ∩ f ⁻¹' v, inter_mem hu (h1 hv), h'.comp (h.mono inter_subset_left)
    fun y hy => hy.2⟩

/-- Division by the root of the number that bounds a function gives a Lipschitz function. -/
theorem norm_div_sub_div_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {C d : ℝ}
    {e e' : V} {w w' : ℂ} (hC : 0 ≤ C) (he : ‖e‖ ≤ C * ‖w ^ 2‖) (he' : ‖e'‖ ≤ C * ‖w' ^ 2‖)
    (hee : ‖e - e'‖ ≤ C * (‖w ^ 2 - w' ^ 2‖ + ‖w' ^ 2‖ * d)) (hd : 0 ≤ d) (hw' : ‖w'‖ ≤ 1)
    (h : ‖w'‖ ≤ ‖w‖) : ‖(2 * w)⁻¹ • e - (2 * w')⁻¹ • e'‖ ≤ C * (2 * ‖w - w'‖ + d) := by
  obtain rfl | hw0 := eq_or_ne w 0
  · have h1 : w' = 0 := norm_eq_zero.1 (le_antisymm (h.trans norm_zero.le) (norm_nonneg _))
    simp only [h1, mul_zero, _root_.inv_zero, zero_smul, sub_zero, norm_zero, zero_add]
    positivity
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : (2 * w)⁻¹ • e - (2 * w')⁻¹ • e' =
      (2 * w)⁻¹ • (e - e') + ((2 * w)⁻¹ - (2 * w')⁻¹) • e' := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖(2 * w)⁻¹ • (e - e')‖ ≤ C * (‖w - w'‖ + d / 2) := by
    have h3 : ‖w ^ 2 - w' ^ 2‖ ≤ 2 * ‖w‖ * ‖w - w'‖ := by
      rw [sq_sub_sq, norm_mul]
      gcongr
      exact (norm_add_le _ _).trans (by linarith)
    have h4 : ‖w' ^ 2‖ ≤ ‖w‖ := by
      rw [norm_pow, pow_two]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans h
    rw [norm_smul, norm_inv, norm_mul, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
    refine hee.trans ?_
    calc C * (‖w ^ 2 - w' ^ 2‖ + ‖w' ^ 2‖ * d) ≤ C * (2 * ‖w‖ * ‖w - w'‖ + ‖w‖ * d) := by gcongr
      _ = 2 * ‖w‖ * (C * (‖w - w'‖ + d / 2)) := by ring
  have h5 : ‖((2 * w)⁻¹ - (2 * w')⁻¹) • e'‖ ≤ C * ‖w - w'‖ := by
    obtain rfl | hw0' := eq_or_ne w' 0
    · have h6 : e' = 0 := norm_le_zero_iff.1 (he'.trans (by simp))
      rw [h6, smul_zero, norm_zero]
      positivity
    have hwp' : 0 < ‖w'‖ := norm_pos_iff.2 hw0'
    have h6 : (2 * w)⁻¹ - (2 * w')⁻¹ = (w' - w) / (2 * w * w') := by
      field_simp
    rw [h6, norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_sub_rev w' w,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [norm_pow] at he'
    calc ‖w - w'‖ * ‖e'‖ ≤ ‖w - w'‖ * (C * ‖w'‖ ^ 2) := by gcongr
      _ = ‖w - w'‖ * C * (‖w'‖ * ‖w'‖) := by ring
      _ ≤ ‖w - w'‖ * C * (2 * ‖w‖ * ‖w'‖) := by
          gcongr
          linarith
      _ = C * ‖w - w'‖ * (2 * ‖w‖ * ‖w'‖) := by ring
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add h2 h5).trans ?_)
  have : C * (2 * ‖w - w'‖ + d) - (C * (‖w - w'‖ + d / 2) + C * ‖w - w'‖) = C * d / 2 := by ring
  have h7 : 0 ≤ C * d := mul_nonneg hC hd
  linarith

/-- **Lifts to a double cover** of a smooth field of endomorphisms that is complex linear on the
differential of the equation of the surface, at the points of the surface. -/
theorem exists_lift_of_surfaceDeriv {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {J : Gram4}
    (hζ : IsSurfaceFunctionOn S U ζ)
    (hJ : ∀ μ ν, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => J p.1 (‖p.2‖⁻¹ • p.2) μ ν) (overCylinder U))
    (h : ∀ p ∈ S ∩ U, ‖p.2‖ = 1 → ∀ c,
      surfaceDeriv ζ p ((J p.1 p.2).mulVec c) = Complex.I * surfaceDeriv ζ p c) :
    ∃ L : ℝ × ℍ[ℝ] × ℂ → ((ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ)),
      LocallyLipschitzOn (doubleCover U ζ) L ∧
      ∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover U ζ →
        ∀ (c : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) c →
          ∃ z' : ℂ, 2 * w * z' = surfaceDeriv ζ (t, x) ((J t x).mulVec c) ∧
            L (t, x, w) (liftVector x c z) = liftVector x ((J t x).mulVec c) z' := by
  let E (p : ℝ × ℍ[ℝ]) (ν : Fin 4) : ℂ :=
    surfaceDeriv ζ (toCylinder p)
        ((J (toCylinder p).1 (toCylinder p).2).mulVec (Pi.single ν 1)) -
      Complex.I * surfaceDeriv ζ (toCylinder p) (Pi.single ν 1)
  let M (q : ℝ × ℍ[ℝ] × ℂ) : Fin 4 → ℂ := (2 * q.2.2)⁻¹ • E (q.1, q.2.1)
  have hO := isOpen_overCylinder hζ.1
  have hE : ContDiffOn ℝ ∞ E (overCylinder U) := by
    refine contDiffOn_pi.2 fun ν => ?_
    refine (contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (contDiffOn_pi.2 fun μ => ?_)).sub
      (contDiffOn_const.mul (contDiffOn_surfaceDeriv hζ.1 hζ.2.1 contDiffOn_const))
    simp only [mulVec_single_one, Matrix.col_apply]
    exact hJ μ ν
  have hsum {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (c : Fin 4 → ℝ) : ∑ ν, c ν • E (t, x) ν =
      surfaceDeriv ζ (t, x) ((J t x).mulVec c) - Complex.I * surfaceDeriv ζ (t, x) c := by
    have h1 (ν : Fin 4) : E (t, x) ν = surfaceDeriv ζ (t, x) ((J t x).mulVec (Pi.single ν 1)) -
        Complex.I * surfaceDeriv ζ (t, x) (Pi.single ν 1) := by
      simp only [E, toCylinder_of_norm_eq_one (p := (t, x)) hx]
    have h2 : surfaceDeriv ζ (t, x) ((J t x).mulVec c) =
        ∑ ν, c ν • surfaceDeriv ζ (t, x) ((J t x).mulVec (Pi.single ν 1)) := by
      simp_rw [surfaceDeriv_eq_sum ζ (t, x) ((J t x).mulVec _), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun ν _ => mul_comm _ _
    simp_rw [h1, smul_sub, Finset.sum_sub_distrib]
    rw [← h2, surfaceDeriv_eq_sum ζ (t, x) c, Finset.mul_sum]
    simp only [mul_smul_comm]
  have hES {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hU : (t, x) ∈ U) (h0 : ζ t x = 0) :
      E (t, x) = 0 := by
    have hS := (hζ.2.2.1 t x hx hU).1 h0
    funext ν
    simp only [E, toCylinder_of_norm_eq_one (p := (t, x)) hx, h (t, x) ⟨hS, hU⟩ hx, sub_self,
      Pi.zero_apply]
  have hET {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) : E (toCylinder p) = E p := by
    simp only [E, toCylinder_of_norm_eq_one (norm_toCylinder hp)]
  have hM : ∀ q ∈ doubleCover U ζ, ∃ K, ∃ u ∈ 𝓝[doubleCover U ζ] q, LipschitzOnWith K M u := by
    rintro ⟨t, x, w⟩ ⟨hx, hU, hw⟩
    have hxU : (t, x) ∈ overCylinder U :=
      ⟨fun h0 => by simp [show x = 0 from h0] at hx, by
        rwa [toCylinder_of_norm_eq_one (p := (t, x)) hx]⟩
    have hEx := hE.contDiffAt (hO.mem_nhds hxU)
    obtain rfl | hw0 := eq_or_ne w 0
    · have hg := hζ.2.1.contDiffAt (hO.mem_nhds hxU)
      have hz : ζ t x = 0 := by simpa using hw.symm
      have hsurj : Function.Surjective
          (fderiv ℝ (fun p : ℝ × ℍ[ℝ] => ζ p.1 (‖p.2‖⁻¹ • p.2)) (t, x)) := fun z => by
        obtain ⟨c, hc⟩ := hζ.2.2.2 (t, x) ⟨(hζ.2.2.1 t x hx hU).1 hz, hU⟩ z
        exact ⟨_, (surfaceDeriv_eq_fderiv (p := (t, x)) hx
          (hg.differentiableAt (by simp)) c).symm.trans hc⟩
      have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
      obtain ⟨C, hC, hCO⟩ := exists_norm_sub_le_of_zeros (hg.of_le h2) (hEx.of_le h2) hsurj
        (by simpa [hx] using hz) (by
          filter_upwards [hO.mem_nhds hxU] with p hp h0
          exact (hET hp.1).symm.trans (hES (norm_toCylinder hp.1) hp.2 h0))
      obtain ⟨O, hO', hCO⟩ := eventually_smallSets.1 hCO
      have hCO := hCO O subset_rfl
      refine ⟨⟨3 * C, by positivity⟩, doubleCover U ζ ∩
        {q | (q.1, q.2.1) ∈ O ∧ ‖q.2.2‖ ≤ 1}, inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (inter_mem ?_ ?_)), ?_⟩
      · exact (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt hO'
      · have h1 : Continuous fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖ := by fun_prop
        exact (h1.tendsto (t, x, 0)).eventually_le_const (by simp)
      · have key {q q' : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover U ζ ∩
            {q | (q.1, q.2.1) ∈ O ∧ ‖q.2.2‖ ≤ 1}) (hq' : q' ∈ doubleCover U ζ ∩
            {q | (q.1, q.2.1) ∈ O ∧ ‖q.2.2‖ ≤ 1}) (hqq : ‖q'.2.2‖ ≤ ‖q.2.2‖) :
            dist (M q) (M q') ≤ 3 * C * dist q q' := by
          have h3 {q : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover U ζ) :
              ζ q.1 (‖q.2.1‖⁻¹ • q.2.1) = q.2.2 ^ 2 := by
            rw [hq.1, inv_one, one_smul]
            exact hq.2.2.symm
          have h4 := hCO _ hq.2.1 _ hq'.2.1
          have h5 := hCO _ hq'.2.1 _ hq.2.1
          simp only [h3 hq.1, h3 hq'.1] at h4 h5
          rw [dist_eq_norm, dist_eq_norm]
          refine (norm_div_sub_div_le hC h4.1 h5.1 h4.2 (norm_nonneg _) hq'.2.2 hqq).trans ?_
          have h6 : ‖q.2.2 - q'.2.2‖ ≤ ‖q - q'‖ := (norm_snd_le (q - q').2).trans (norm_snd_le _)
          have h7 : ‖(q.1, q.2.1) - (q'.1, q'.2.1)‖ ≤ ‖q - q'‖ :=
            max_le (norm_fst_le (q - q')) ((norm_fst_le (q - q').2).trans (norm_snd_le _))
          nlinarith
        refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_
        obtain h3 | h3 := le_total ‖q'.2.2‖ ‖q.2.2‖
        · exact key hq hq' h3
        · rw [dist_comm (M q), dist_comm q]
          exact key hq' hq h3
    · have h1 : ContDiffAt ℝ 1 M (t, x, w) := by
        have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℍ[ℝ] × ℂ => (2 * q.2.2)⁻¹) (t, x, w) :=
          ContDiffAt.inv (by fun_prop) (by simpa using hw0)
        have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℍ[ℝ] × ℂ => E (q.1, q.2.1)) (t, x, w) :=
          ContDiffAt.comp (t, x, w) (g := E) (f := fun q : ℝ × ℍ[ℝ] × ℂ => (q.1, q.2.1))
            (hEx.of_le (by simp)) (by fun_prop)
        exact contDiffAt_pi.2 fun ν => h2.mul (contDiffAt_pi.1 h3 ν)
      obtain ⟨K, u, hu, hK⟩ := h1.exists_lipschitzOnWith
      exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hK⟩
  refine ⟨fun q => coverLift J (q, M q), fun q hq => ?_, ?_⟩
  · have hq0 : (q.1, q.2.1) ∈ overCylinder U := ⟨fun h0 : q.2.1 = 0 => by simpa [h0] using hq.1, by
      rw [toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq.1]
      exact hq.2.1⟩
    have ho : IsOpen {q : (ℝ × ℍ[ℝ] × ℂ) × (Fin 4 → ℂ) | (q.1.1, q.1.2.1) ∈ overCylinder U} :=
      hO.preimage (by fun_prop)
    obtain ⟨K, u, hu, hK⟩ := hM q hq
    exact exists_lipschitzOnWith_comp (f := fun q => (q, M q)) (B := coverLift J)
      ((contDiffOn_coverLift hJ).contDiffAt (ho.mem_nhds hq0)) hq
      ⟨_, u, hu, LipschitzOnWith.prodMk (LipschitzWith.id.lipschitzOnWith) hK⟩
  · rintro t x w ⟨hx, hU, hw⟩ c z hz
    refine ⟨Complex.I * z + ∑ ν, c ν • M (t, x, w) ν, ?_, ?_⟩
    · have h1 : ∑ ν, c ν • M (t, x, w) ν = (2 * w)⁻¹ *
          (surfaceDeriv ζ (t, x) ((J t x).mulVec c) - Complex.I * surfaceDeriv ζ (t, x) c) := by
        rw [← hsum hx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => (mul_smul_comm _ _ _).symm
      obtain rfl | hw0 := eq_or_ne w 0
      · have h2 := h (t, x) ⟨(hζ.2.2.1 t x hx hU).1 (by simpa using hw.symm), hU⟩ hx c
        rw [h2, ← hz]
        simp
      · rw [h1, mul_add, mul_inv_cancel_left₀ (by simpa using hw0), ← hz]
        ring
    · have h1 : frameComponents x (c 0) (∑ k : Fin 3, c k.succ • (x * imUnit k)) = c :=
        frameComponents_sum hx c
      show liftVector x ((J t (‖x‖⁻¹ • x)).mulVec (frameComponents x (c 0)
        (∑ k : Fin 3, c k.succ • (x * imUnit k)))) (Complex.I * z + ∑ ν,
          frameComponents x (c 0) (∑ k : Fin 3, c k.succ • (x * imUnit k)) ν • M (t, x, w) ν) = _
      rw [h1, hx, _root_.inv_one, one_smul]

/-- **An almost complex structure** on `ℝ × S³` for which the surface is a complex curve is locally
Lipschitz on the orbifold. -/
theorem IsAlmostComplex.isOrbifoldLipschitz {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}
    (hJ : IsAlmostComplex S J) : IsOrbifoldLipschitz S J := by
  intro t x hx
  have hs (U : Set (ℝ × ℍ[ℝ])) (μ ν : Fin 4) := (hJ.contDiffOn μ ν).mono
    fun p (hp : p ∈ overCylinder U) => hp.1
  by_cases h : (t, x) ∈ S
  · obtain ⟨U, ζ, hU, hζ⟩ := hJ.isSurface.2 t x hx
    obtain ⟨U', ζ', hU', hζ', h'⟩ := exists_surfaceFunction_complex hζ hJ.isSurface.1 hJ.contDiffOn
      hJ.mul_self (hJ.tangent U ζ hζ) ⟨h, hU⟩
    obtain ⟨L, hL⟩ := exists_lift_of_surfaceDeriv hζ' (hs _) fun p hp _ => h' p hp
    exact ⟨U', ζ', L, hU', hζ', hL⟩
  · obtain ⟨U, hU, hSU, hζ⟩ := hJ.isSurface.exists_isSurfaceFunctionOn_one hx h
    obtain ⟨L, hL⟩ := exists_lift_of_surfaceDeriv hζ (hs _) fun p hp => by simp [hSU] at hp
    exact ⟨U, _, L, hU, hζ, hL⟩

/-- **An almost complex structure** on `ℝ × S³` for which the surface is a complex curve is one of
the orbifold. -/
theorem IsAlmostComplex.isOrbifoldComplex {S : Set (ℝ × ℍ[ℝ])} {J : Gram4}
    (hJ : IsAlmostComplex S J) : IsOrbifoldComplex S J :=
  ⟨fun μ ν => (hJ.contDiffOn μ ν).mono fun _ hp => hp.1, hJ.mul_self,
    fun t x hx _ => hJ.isPositive t x hx, hJ.isOrbifoldLipschitz⟩

end SingularInstanton
