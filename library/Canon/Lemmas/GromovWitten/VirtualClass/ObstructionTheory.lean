/-
The obstruction theory of maps to the sphere with poles of given orders.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.VirtualClass.PolarParts
import Canon.Lemmas.GromovWitten.VirtualClass.PrincipalForm
import Canon.Lemmas.GromovWitten.VirtualClass.Roots

/-!
# The obstruction theory of polar maps

Let `f` be a map of a nodal curve `C` to the sphere with poles of the orders `μ k` at the marked
points `x k` and no other poles.  The vector fields of the sphere that vanish at `∞` are the
sections of `O(1)`, and the sections of `f^* O(1)` are the functions on `C` with poles of these
orders at most.  By their polar parts they are, up to the constants, the kernel of the linear map
`GromovWitten.principalForm` to the dual of `H⁰(C, ω)`.  The cokernel of this map is
`H¹(C, f^* O(1))`, which is by `GromovWitten.FixedMaps.serreDuality` the dual of the space of the
differentials with values in `f^* O(-1)`.  This is the obstruction theory of the maps with poles of
given orders, relative to the stack of the nodal curves with marked points, which is smooth.

The charts of the stable maps at the vertices of a graph have the polar parts of such maps as their
vectors, see `GromovWitten.stableVertex`.  The stable maps are the zeros of the residues with the
regular differentials, and the derivative of the residues along the fibres is the linear map, up to
an isomorphism.  All stable maps without branch point at `∞` have simple poles, see
`GromovWitten.exists_isQuotientMap_residueChart`.

## Main definitions

* `GromovWitten.PolarMap.constantSections`, `GromovWitten.PolarMap.sectionPolarParts`,
  `GromovWitten.PolarMap.toRegularForms`: the maps to and from the cohomology.

## Main results

* `GromovWitten.PolarMap.exact_obstruction`: the exact sequence.
* `GromovWitten.PolarMap.exists_hasFDerivAt_principalForm`: the derivative of the residues in the
  charts.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

section Curve

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve n} {z : Fin n → C.carrier → ℂ}
  {a : ∀ k, Fin (μ k) → ℂ}

/-- The coefficients of the polar part of a function are residues. -/
private theorem residue_eq_of_tendsto {h : C.carrier → ℂ} {k : Fin n} {l : ℂ}
    (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1)
    (hd : ∀ y ∉ range C.mark, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y)
    (hl : Tendsto (fun y => h y - principalParts a z k y) (𝓝[≠] C.mark k) (𝓝 l)) (j : Fin (μ k)) :
    residue (fun w => h ((chartAt ℂ (C.mark k)).symm w) *
      (z k ∘ (chartAt ℂ (C.mark k)).symm) w ^ j.1 * deriv (z k ∘ (chartAt ℂ (C.mark k)).symm) w)
        (chartAt ℂ (C.mark k) (C.mark k)) = a k j := by
  obtain ⟨G, hG, hGh⟩ := exists_eq_add_of_tendsto (mem_of_superset
    (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range C.mark)) fun y hy => hd y hy.2)
      (meromorphicAt_principalParts_mark hz a k) hl
  exact residue_mul_pow_mul_deriv_eq (hz k) hG hGh j

/-- **Bounded functions** on a connected nodal curve are constant. -/
private theorem exists_eq_const (hC : ConnectedSpace C.Glued) {h : C.carrier → ℂ}
    (hd : ∀ y ∉ range C.mark, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y)
    (hn : ∀ k, h (C.node k).1 = h (C.node k).2)
    (hL : ∀ x ∈ range C.mark, ∃ l, Tendsto h (𝓝[≠] x) (𝓝 l)) :
    ∃ c, ∀ y ∉ range C.mark, h y = c := by
  classical
  choose! L hL using hL
  set f : C.carrier → ℂ := fun y => if y ∈ range C.mark then L y else h y
  have hfh : ∀ y ∉ range C.mark, f y = h y := fun y hy => if_neg hy
  have hoff : ∀ y ∉ range C.mark, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun y hy =>
    (hd y hy).congr_of_eventuallyEq (by
      filter_upwards [(finite_range C.mark).isClosed.isOpen_compl.mem_nhds hy] with x hx
        using hfh x hx)
  have hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun y => by
    by_cases hy : y ∈ range C.mark
    · have hev : ∀ᶠ x in 𝓝[≠] y, x ∉ range C.mark := mem_of_superset
        (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range C.mark)) fun _ h => h.2
      refine mdifferentiableAt_of_eventually (continuousAt_iff_punctured_nhds.2 ?_)
        (hev.mono hoff)
      rw [show f y = L y from if_pos hy]
      exact (hL y hy).congr' (hev.mono fun x hx => (hfh x hx).symm)
    · exact hoff y hy
  obtain ⟨⟨x⟩, hconst⟩ := (connectedSpace_glued_iff C).1 hC
  refine ⟨f x, fun y hy => ?_⟩
  have h1 := hconst (fun z => decide (f z = f x))
    (hfd.isLocallyConstant.comp fun v => decide (v = f x)).continuous ?_ y x
  · rw [← hfh y hy]
    simpa using h1
  · rintro _ ⟨k, rfl⟩ a ha b hb
    have h2 : f (C.node k).1 = f (C.node k).2 := by
      rw [hfh _ fun ⟨j, hj⟩ => mark_notMem_branches j (.inl ⟨k, hj.symm⟩),
        hfh _ fun ⟨j, hj⟩ => mark_notMem_branches j (.inr ⟨k, hj.symm⟩), hn]
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h2]

end Curve

namespace PolarMap

variable {n : ℕ} {μ : Fin n → ℕ} (P : PolarMap μ)

private theorem toFun_mark (k : Fin n) : P.toFun (P.curve.mark k) = ∞ :=
  (P.toFun_eq_infty_iff _).2 ⟨k, rfl⟩

/-- Next to a pole the map is not `0` or `∞`. -/
private theorem eventually_eq_coe (k : Fin n) :
    ∀ᶠ y in 𝓝[≠] P.curve.mark k, ∃ z : ℂ, z ≠ 0 ∧ P.toFun y = z := by
  filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range P.curve.mark),
    mem_nhdsWithin_of_mem_nhds (eventually_ne_framePole P.mdifferentiable.continuous (b := true)
      (y := P.curve.mark k) (by simp [P.toFun_mark, framePole]))] with y h1 h2
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun h => h1.2 ((P.toFun_eq_infty_iff y).1 h)
  exact ⟨z, fun h => h2 (hz.symm.trans (congrArg _ h)), hz.symm⟩

/-- Next to a pole the map is a quotient. -/
private theorem exists_eq_div (k : Fin n) : ∃ U : ℂ → ℂ,
    AnalyticAt ℂ U (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ∧
      U (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] chartAt ℂ (P.curve.mark k) (P.curve.mark k), U z ≠ 0 ∧
          P.toFun ((chartAt ℂ (P.curve.mark k)).symm z) =
            (U z / (z - chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ^ μ k : ℂ) := by
  have h : RiemannSurface.order _ _ = (((μ k : ℕ) : ℤ) : WithTop ℤ) := P.order_mark k
  obtain ⟨g, hg, hg0, hgz⟩ := (meromorphicOrderAt_eq_int_iff
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (h.trans_ne (by
      exact_mod_cast (P.order_pos k).ne')))).1 h
  refine ⟨_, hg.inv hg0, inv_ne_zero hg0, ?_⟩
  filter_upwards [hgz, (tendsto_chartAt_symm_punctured (P.curve.mark k)).eventually
    (P.eventually_eq_coe k), mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hg0)]
    with z hz ⟨w, hw, hzw⟩ h0
  have h1 : chartInfty (w : OnePoint ℂ) = w⁻¹ := frameCoord_coe hw true
  rw [Function.comp_apply, hzw, h1, smul_eq_mul, zpow_natCast] at hz
  refine ⟨inv_ne_zero h0, hzw.trans (congrArg _ ?_)⟩
  rw [← inv_inv w, hz, mul_inv, mul_comm]
  rfl

section Sections

variable {P}

/-- Next to a pole a section of `f^* O(1)` is a quotient. -/
private theorem exists_section_eq_div {v : Bool → P.curve.carrier → ℂ}
    (hv : v ∈ lineSections P.curve.node P.toFun 1) (k : Fin n) : ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ∧
        ∀ᶠ z in 𝓝[≠] chartAt ℂ (P.curve.mark k) (P.curve.mark k),
          v false ((chartAt ℂ (P.curve.mark k)).symm z) =
            G z / (z - chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ^ μ k := by
  obtain ⟨U, hU, -, hUz⟩ := P.exists_eq_div k
  have h1 : AnalyticAt ℂ (v true ∘ (chartAt ℂ (P.curve.mark k)).symm)
      (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) := by
    refine analyticAt_chart (mem_chart_source ℂ _) ?_
    filter_upwards [eventually_ne_framePole P.mdifferentiable.continuous (b := true)
      (y := P.curve.mark k) (by simp [P.toFun_mark, framePole])] with y hy using (hv.1 true y).1 hy
  refine ⟨_, hU.mul h1, ?_⟩
  filter_upwards [hUz, self_mem_nhdsWithin] with z hz hzc
  rw [hv.2.1 _ _ (div_ne_zero hz.1 (pow_ne_zero _ (sub_ne_zero.2 hzc))) hz.2, zpow_one,
    Pi.mul_apply, div_mul_eq_mul_div]
  rfl

/-- A section of `f^* O(1)` is given by its values off the poles of `f`. -/
theorem lineSections_ext {v w : lineSections P.curve.node P.toFun 1}
    (h : ∀ y, P.toFun y ≠ ∞ → v.1 false y = w.1 false y) : v = w := by
  have hz : ∀ y (z : ℂ), z ≠ 0 → P.toFun y = z → v.1 true y = w.1 true y := fun y z hz hy => by
    have h1 := h y (hy ▸ OnePoint.coe_ne_infty z)
    rw [v.2.2.1 y z hz hy, w.2.2.1 y z hz hy, zpow_one] at h1
    exact mul_left_cancel₀ hz h1
  refine Subtype.ext (funext fun b => funext fun y => ?_)
  by_cases hb : P.toFun y = framePole b
  · rw [(v.2.1 b y).2 hb, (w.2.1 b y).2 hb]
  cases b
  · exact h y hb
  by_cases hy : P.toFun y = ∞
  · obtain ⟨k, rfl⟩ := (P.toFun_eq_infty_iff y).1 hy
    have := (tendsto_chartAt_symm_punctured (P.curve.mark k)).neBot
    have h1 : v.1 true =ᶠ[𝓝[≠] P.curve.mark k] w.1 true := by
      filter_upwards [P.eventually_eq_coe k] with y ⟨z, h1, h2⟩ using hz y z h1 h2
    exact ((((v.2.1 true _).1 hb).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((w.2.1 true _).1 hb).continuousAt).1 h1).self_of_nhds
  · obtain ⟨z, hy'⟩ := OnePoint.ne_infty_iff_exists.1 hy
    exact hz y z (fun h => hb (hy'.symm.trans (congrArg _ h))) hy'.symm

end Sections

/-- The **constant functions** as sections of `f^* O(1)`, which are functions with poles at the
poles of `f`. -/
def constantSections : ℂ →ₗ[ℂ] lineSections P.curve.node P.toFun 1 :=
  LinearMap.toSpanSingleton ℂ _ ⟨endSection P.toFun univ 1 false, by
    classical
    have h := endSection_mem P.mdifferentiable isClopen_univ 1 false
    exact ⟨h.1, h.2.1, fun b k => by simp [endSection, P.toFun_node k]⟩⟩

theorem constantSections_apply (c : ℂ) {y : P.curve.carrier} (hy : P.toFun y ≠ ∞) :
    (P.constantSections c).1 false y = c := by
  have h : endSection P.toFun univ 1 false false y = 1 := by simp [endSection, framePole, hy]
  exact (congrArg (c * ·) h).trans (mul_one c)

variable {P} {z : Fin n → P.curve.carrier → ℂ}
  (hz : ∀ k, RiemannSurface.order (z k) (P.curve.mark k) = 1)

include hz in
private theorem meromorphicAt_section_mul (v : lineSections P.curve.node P.toFun 1) (k : Fin n)
    (j : ℕ) : _root_.MeromorphicAt (fun w => v.1 false ((chartAt ℂ (P.curve.mark k)).symm w) *
      (z k ∘ (chartAt ℂ (P.curve.mark k)).symm) w ^ j *
        deriv (z k ∘ (chartAt ℂ (P.curve.mark k)).symm) w)
          (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) := by
  obtain ⟨G, hG, hGv⟩ := exists_section_eq_div v.2 k
  have h1 : _root_.MeromorphicAt (z k ∘ (chartAt ℂ (P.curve.mark k)).symm) _ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero ((hz k).trans_ne one_ne_zero)
  exact (((hG.meromorphicAt.div (by fun_prop)).congr (hGv.mono fun w hw => hw.symm)).mul
    (h1.pow j)).mul h1.deriv

/-- The **polar parts** of the sections of `f^* O(1)` at the poles of `f`: the coefficients are the
residues of the products with the differentials `z ^ j dz`. -/
def sectionPolarParts : lineSections P.curve.node P.toFun 1 →ₗ[ℂ] ∀ k, Fin (μ k) → ℂ where
  toFun v k j := residue (fun w => v.1 false ((chartAt ℂ (P.curve.mark k)).symm w) *
    (z k ∘ (chartAt ℂ (P.curve.mark k)).symm) w ^ j.1 *
      deriv (z k ∘ (chartAt ℂ (P.curve.mark k)).symm) w)
        (chartAt ℂ (P.curve.mark k) (P.curve.mark k))
  map_add' v w := funext fun k => funext fun j => by
    refine Eq.trans (congrArg (residue · _) (funext fun z => ?_))
      (residue_add (meromorphicAt_section_mul hz v k j) (meromorphicAt_section_mul hz w k j))
    exact (congrArg (· * _) (add_mul _ _ _)).trans (add_mul _ _ _)
  map_smul' c v := funext fun k => funext fun j => by
    refine Eq.trans (congrArg (residue · _) (funext fun z => ?_))
      (residue_const_mul (meromorphicAt_section_mul hz v k j) (c := c))
    exact (congrArg (· * _) (mul_assoc _ _ _)).trans (mul_assoc _ _ _)

theorem exists_tendsto_sub_sectionPolarParts (v : lineSections P.curve.node P.toFun 1) (k : Fin n) :
    ∃ l, Tendsto (fun y => v.1 false y - principalParts (sectionPolarParts hz v) z k y)
      (𝓝[≠] P.curve.mark k) (𝓝 l) := by
  obtain ⟨G, hG, hGv⟩ := exists_section_eq_div v.2 k
  obtain ⟨b, H, hH, h⟩ := exists_eq_sum_inv_pow_add (hz k) hG hGv
  have hb : sectionPolarParts hz v k = b :=
    funext fun j => residue_mul_pow_mul_deriv_eq (hz k) hH h j
  refine ⟨_, (hH.continuousAt.tendsto.comp ((tendsto_chartAt_punctured (P.curve.mark k)).mono_right
    nhdsWithin_le_nhds)).congr' ?_⟩
  filter_upwards [(tendsto_chartAt_punctured (P.curve.mark k)).eventually h,
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (P.curve.mark k)).open_source.mem_nhds
      (mem_chart_source ℂ _))] with y h1 h2
  rw [Function.comp_apply, (chartAt ℂ (P.curve.mark k)).left_inv h2] at h1
  rw [h1, principalParts, hb, Function.comp_apply, add_sub_cancel_left]

/-- **The sections without poles** are the constant functions. -/
theorem exact_constantSections (hP : ConnectedSpace P.curve.Glued) :
    Function.Exact P.constantSections (sectionPolarParts hz) := by
  intro v
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := exists_eq_const hP (h := v.1 false)
      (fun y hy => (v.2.1 false y).1 fun h => hy ((P.toFun_eq_infty_iff y).1 h)) (v.2.2.2 false) (by
        rintro _ ⟨k, rfl⟩
        have h := exists_tendsto_sub_sectionPolarParts hz v k
        simpa [hv, principalParts] using h)
    exact ⟨c, lineSections_ext fun y hy => (P.constantSections_apply c hy).trans
      (hc y fun h => hy ((P.toFun_eq_infty_iff y).2 h)).symm⟩
  · rintro ⟨c, rfl⟩
    refine funext fun k => funext fun j => residue_eq_of_tendsto (a := 0) (l := c) hz (fun y hy =>
      ((P.constantSections c).2.1 false y).1 fun h => hy ((P.toFun_eq_infty_iff y).1 h)) ?_ j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [P.eventually_eq_coe k] with y ⟨w, _, hw⟩
    rw [P.constantSections_apply c (hw ▸ OnePoint.coe_ne_infty w)]
    simp [principalParts]

/-- **The polar parts of the sections** are those that are orthogonal to the regular
differentials. -/
theorem exact_sectionPolarParts :
    Function.Exact (sectionPolarParts hz) (principalForm (μ := μ) hz) := by
  classical
  intro a
  rw [principalForm_eq_zero_iff]
  constructor
  · rintro ⟨h, hd, hnh, hr⟩
    have hb : ∀ y ∈ branches P.curve.node, y ∉ range P.curve.mark := fun y hy ⟨k, hk⟩ =>
      mark_notMem_branches k (hk ▸ hy)
    -- the section in the two frames
    set v : Bool → P.curve.carrier → ℂ := fun b y =>
      if b then frameCoord true (P.toFun y) * h y else h y
    have hv : ∀ k, ∃ c, Tendsto (v true) (𝓝[≠] P.curve.mark k) (𝓝 c) := fun k => by
      obtain ⟨l, hl⟩ := hr k
      obtain ⟨U, hU, hU0, hUz⟩ := P.exists_eq_div k
      obtain ⟨G, hG, hGh⟩ := exists_eq_add_of_tendsto (mem_of_superset
        (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range P.curve.mark)) fun y hy => hd y hy.2)
          (meromorphicAt_principalParts_mark hz a k) hl
      obtain ⟨p, hp, hpz⟩ := exists_sum_inv_pow_eq_div (hz k) (a k)
      set c := chartAt ℂ (P.curve.mark k) (P.curve.mark k)
      have h1 : AnalyticAt ℂ (fun w => (p w + (w - c) ^ μ k * G w) / U w) c :=
        (hp.add ((by fun_prop : AnalyticAt ℂ (fun w => (w - c) ^ μ k) c).mul hG)).div hU hU0
      refine ⟨_, (h1.continuousAt.tendsto.comp ((tendsto_chartAt_punctured
        (P.curve.mark k)).mono_right nhdsWithin_le_nhds)).congr' ?_⟩
      filter_upwards [(tendsto_chartAt_punctured (P.curve.mark k)).eventually (hUz.and (hGh.and
        (hpz.and self_mem_nhdsWithin))), mem_nhdsWithin_of_mem_nhds
          ((chartAt ℂ (P.curve.mark k)).open_source.mem_nhds (mem_chart_source ℂ _))]
        with y ⟨h1, h2, h3, h4⟩ hys
      rw [Function.comp_apply, (chartAt ℂ (P.curve.mark k)).left_inv hys] at h3
      rw [(chartAt ℂ (P.curve.mark k)).left_inv hys] at h1 h2
      have h5 := pow_ne_zero (μ k) (sub_ne_zero.2 h4)
      have h6 := h1.1
      simp only [v, if_true, h1.2, h2, principalParts, h3, frameCoord_coe (div_ne_zero h6 h5),
        Function.comp_apply]
      field_simp
    set L : P.curve.carrier → ℂ := fun y =>
      if y ∈ range P.curve.mark then limUnder (𝓝[≠] y) (v true) else v (frameAt P.toFun y) y
    obtain ⟨w, hw, hwv⟩ := exists_mem_polarSections (node := P.curve.node) (l := 1) (v := v)
      (L := L) P.mdifferentiable P.toFun_node (finite_range P.curve.mark) finite_empty
      (fun b y hy hyb => by
        rw [union_empty] at hy
        cases b
        · exact hd y hy
        · exact (mdifferentiableAt_frameCoord P.mdifferentiable hyb).mul (hd y hy))
      (fun y z hz hy => by
        simp only [v, hy, frameCoord_coe hz, if_true, Bool.false_eq_true, if_false, zpow_one]
        rw [mul_inv_cancel_left₀ hz])
      (fun x hx => hx.elim)
      (by
        rintro _ ⟨⟨k, rfl⟩, -⟩
        rw [show frameAt P.toFun (P.curve.mark k) = true by simp [frameAt, P.toFun_mark],
          show L (P.curve.mark k) = _ from if_pos ⟨k, rfl⟩]
        exact tendsto_nhds_limUnder (hv k))
      (fun y hy => if_neg hy) fun k => by
        rw [show L (P.curve.node k).1 = _ from if_neg (hb _ (.inl ⟨k, rfl⟩)),
          show L (P.curve.node k).2 = _ from if_neg (hb _ (.inr ⟨k, rfl⟩)),
          frameAt_congr (P.toFun_node k)]
        simp only [v, P.toFun_node k, hnh k]
    have hw' : w ∈ lineSections P.curve.node P.toFun 1 := by
      rw [lineSections_eq_inf (S := ∅) (T := ∅) P.mdifferentiable.continuous (disjoint_empty _)]
      exact ⟨hw, hw⟩
    have hwh : ∀ y ∉ range P.curve.mark, w false y = h y := fun y hy =>
      hwv false y hy fun h => hy ((P.toFun_eq_infty_iff y).1 h)
    refine ⟨⟨w, hw'⟩, funext fun k => funext fun j => ?_⟩
    obtain ⟨l, hl⟩ := hr k
    refine Eq.trans (residue_congr ?_) (residue_eq_of_tendsto hz hd hl j)
    filter_upwards [eventually_chartAt_symm_notMem (finite_range P.curve.mark) (P.curve.mark k)]
      with y hy
    rw [← hwh _ hy]
  · rintro ⟨v, rfl⟩
    exact ⟨v.1 false, fun y hy => (v.2.1 false y).1 fun h => hy ((P.toFun_eq_infty_iff y).1 h),
      v.2.2.2 false, exists_tendsto_sub_sectionPolarParts hz v⟩

/-- **Differentials with values in `f^* O(-1)`** are regular differentials. -/
theorem mem_regularOneForms {θ : Bool → atlas ℂ P.curve.carrier → ℂ → ℂ}
    (hθ : θ ∈ lineForms P.curve.node P.toFun (-1)) : θ false ∈ regularOneForms P.curve.node := by
  have hnode : ∀ k, P.toFun (P.curve.node k).1 ≠ framePole false := fun k h => by
    obtain ⟨j, hj⟩ := (P.toFun_eq_infty_iff _).1 h
    exact P.curve.mark_ne_branch j (k, false) hj
  have hφ := P.mdifferentiable.continuous
  refine ⟨fun e e' => ⟨fun z hz => ?_, fun z hz => (hθ.1 false e e).2.1 fun h => hz ⟨h.1, fun h' =>
    h.2 (.inl h')⟩, (hθ.1 false e e').2.2⟩, fun k => hθ.2.2 false k (hnode k)⟩
  by_cases hy : P.toFun (e.1.symm z) = framePole false
  · have hy' : P.toFun (e.1.symm z) ≠ framePole true := by simp [hy, framePole]
    have h1 := differentiableAt_comp_symm (mdifferentiableAt_frameCoord P.mdifferentiable hy') e
      (e.1.map_target hz.1)
    rw [e.1.right_inv hz.1] at h1
    refine ((h1.mul (analyticAt_of_mem_lineForms hφ hθ ⟨hz.1, not_or.2 ⟨hz.2, hy'⟩⟩
      ).differentiableAt).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [e.1.open_target.mem_nhds hz.1,
      (e.1.continuousAt_symm hz.1).eventually (eventually_ne_framePole hφ hy')] with w hw hw0
    by_cases hwy : P.toFun (e.1.symm w) = ∞
    · have h2 : frameCoord true ∞ = 0 := frameCoord_framePole true
      rw [Pi.mul_apply, Function.comp_apply, hwy, h2, zero_mul]
      exact (hθ.1 false e e).2.1 fun h => h.2 (.inr hwy)
    · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hwy
      have hc0 : c ≠ 0 := fun h => hw0 (by rw [← hc, h]; rfl)
      rw [Pi.mul_apply, Function.comp_apply, hθ.2.1 e w hw c hc0 hc.symm, ← hc, frameCoord_coe hc0,
        zpow_neg_one]
      rfl
  · exact ((analyticAt_of_mem_lineForms hφ hθ ⟨hz.1, not_or.2 ⟨hz.2, hy⟩⟩)
      ).differentiableAt.differentiableWithinAt

/-- The regular differentials with values in `f^* O(-1)` as regular differentials. -/
def toRegularForms : lineForms P.curve.node P.toFun (-1) →ₗ[ℂ] regularOneForms P.curve.node where
  toFun θ := ⟨θ.1 false, P.mem_regularOneForms θ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toRegularForms_injective : Function.Injective P.toRegularForms := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext ?_
  refine eq_zero_off_finite_of_mem_lineForms P.mdifferentiable.continuous θ.2
    (finite_range P.curve.mark) fun b e z hz hzD => ?_
  have h0 : θ.1 false e z = 0 := congrFun (congrFun (congrArg Subtype.val hθ) e) z
  cases b
  · exact h0
  by_cases hy : P.toFun (e.1.symm z) = framePole true
  · exact (θ.2.1 true e e).2.1 fun h => h.2 (.inr hy)
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hzD ((P.toFun_eq_infty_iff _).1 h)
  have hc0 : c ≠ 0 := fun h => hy (by rw [← hc, h]; rfl)
  rw [θ.2.2.1 e z hz c hc0 hc.symm] at h0
  exact (mul_eq_zero.1 h0).resolve_left (zpow_ne_zero _ hc0)

/-- **The regular differentials that vanish at the poles**, of the order of the pole at least, have
values in `f^* O(-1)`. -/
theorem exists_toRegularForms_eq {ω : regularOneForms P.curve.node}
    (h0 : ∀ k, ∃ W : ℂ → ℂ, AnalyticAt ℂ W (chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ∧
      ∀ᶠ w in 𝓝 (chartAt ℂ (P.curve.mark k) (P.curve.mark k)), ω.1 (chartMem (P.curve.mark k)) w =
        (w - chartAt ℂ (P.curve.mark k) (P.curve.mark k)) ^ μ k * W w) :
    ∃ θ, P.toRegularForms θ = ω := by
  classical
  set φ := P.toFun
  have hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := P.mdifferentiable
  have hfin : (branches P.curve.node).Finite := (finite_range _).union (finite_range _)
  set Q : Finset P.curve.carrier := Finset.univ.image P.curve.mark
  have hQ : (Q : Set P.curve.carrier) = range P.curve.mark := by simp [Q]
  have hQb : Disjoint (Q : Set P.curve.carrier) (branches P.curve.node) := by
    rw [hQ, disjoint_left]
    exact forall_mem_range.2 mark_notMem_branches
  have hφQ : ∀ y, y ∈ Q ↔ φ y = ∞ := fun y => by
    rw [← Finset.mem_coe, hQ]
    exact (P.toFun_eq_infty_iff y).symm
  -- the constant function `1` as a section of `f^* O(1)`
  set s := endSection φ univ 1 false
  obtain ⟨hs, hs', -⟩ := endSection_mem hφ isClopen_univ 1 false
  have hs1 : ∀ y ∉ Q, s false y = 1 := fun y hy => by
    simp [s, endSection, framePole, (hφQ y).not.1 hy]
  have hsf : IsLineFrame φ 1 s Q := by
    refine ⟨fun b y hy hb => ⟨(hs b y).1 hb, ?_⟩, hs', fun y hy => ⟨_,
      AnalyticAt.mul (by fun_prop) (analyticAt_comp_symm (chartMem y) (mem_chart_target ℂ y)
        (f := s (frameAt φ y)) ?_), .of_forall fun _ => rfl⟩⟩
    · cases b
      · simp [hs1 y hy]
      · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 ((hφQ y).not.1 hy)
        have hz0 : z ≠ 0 := fun h => hb (hz.symm.trans (congrArg _ h))
        simp [s, endSection, ← hz, frameCoord_coe hz0, hz0, framePole]
    · rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
      exact (eventually_ne_framePole hφ.continuous (ne_framePole_frameAt φ y)).mono fun x hx =>
        (hs _ x).1 hx
  set A : Finset P.curve.carrier := hfin.toFinset ∪ Q
  have hA : (A : Set P.curve.carrier) = branches P.curve.node ∪ range P.curve.mark := by
    rw [Finset.coe_union, hfin.coe_toFinset, hQ]
  have hA' : branches P.curve.node ∪ Q ⊆ A := by rw [hA, hQ]
  set η := toPoleForms P.curve.node (finite_range P.curve.mark) ω
  have hηω : ∀ (e : atlas ℂ P.curve.carrier), ∀ z ∈ e.1.target, e.1.symm z ∉ (A : Set _) →
      η.1 e z = ω.1 e z := fun e z _ hzA => toPoleForms_apply _ ω (hA ▸ hzA)
  have hη : η.1 ∈ simplePoleForms A := by
    refine ⟨by rw [branches_empty, empty_union, hA]; exact η.2.1, fun k => k.elim, fun x _ => ?_⟩
    exact (exists_hasSimpleResidue ω.2 x).imp fun r => hasSimpleResidue_congr A.finite_toSet hηω
  obtain ⟨θ, hθ⟩ : ∃ θ, hsf.toForms hφ P.toFun_node hQb hA' θ = ⟨η.1, hη⟩ := by
    refine hsf.exists_toForms_eq hφ P.toFun_node hQb hA' (fun x hx hxb => ?_) fun k => ?_
    · rw [← Finset.mem_coe, hA] at hx
      obtain ⟨k, rfl⟩ := hx.resolve_left hxb
      obtain ⟨W, hW, hWω⟩ := h0 k
      obtain ⟨U, hU, -, hUz⟩ := P.exists_eq_div k
      have h1 := ((continuous_sub_right (chartAt ℂ (P.curve.mark k) (P.curve.mark k))).tendsto' _ 0
        (sub_self _)).mul (hU.mul hW).continuousAt.tendsto |>.mono_left
          (nhdsWithin_le_nhds (s := {chartAt ℂ (P.curve.mark k) (P.curve.mark k)}ᶜ))
      rw [zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [hUz, mem_nhdsWithin_of_mem_nhds hWω, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (P.curve.mark k)).open_target.mem_nhds
          (mem_chart_target ℂ _)), eventually_chartAt_symm_notMem A.finite_toSet (P.curve.mark k)]
        with w hw hwW hwc hwt hwA
      have h2 := pow_ne_zero (μ k) (sub_ne_zero.2 hwc)
      have h3 := div_ne_zero hw.1 h2
      have h4 : s true ((chartAt ℂ (P.curve.mark k)).symm w) = chartInfty (P.toFun _) :=
        (if_pos ⟨mem_univ _, fun h => h3 (OnePoint.coe_injective (hw.2.symm.trans h))⟩).trans
          ((if_neg (by decide)).trans (pow_one _))
      have h5 : chartInfty _ = _ := frameCoord_coe h3 true
      rw [show frameAt φ (P.curve.mark k) = true from decide_eq_true (P.toFun_mark k), h4,
        hηω _ w hwt hwA, hw.2, h5, hwW]
      simp only [if_true, Pi.mul_apply]
      field_simp
    · have hk : ∀ y ∈ branches P.curve.node, frameAt φ y = false := fun y hy => by
        simp [frameAt, (hφQ y).not.1 (disjoint_right.1 hQb hy)]
      rw [hk _ (.inl ⟨k, rfl⟩)]
      refine (ω.2.2 k).imp fun r => And.imp ?_ ?_ <;>
        refine hasSimpleResidue_congr A.finite_toSet fun e z hz hzA => ?_
      all_goals
        rw [hηω e z hz hzA, hs1 _ fun h => hzA (hA' (.inr h)), inv_one, one_mul]
  refine ⟨θ, regularOneForms_ext_of_finite A.finite_toSet fun x hx => ?_⟩
  have hx' : (chartMem x).1.symm (chartAt ℂ x x) ∉ (A : Set _) := by
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have hxQ := fun h => hx' (hA' (.inr h))
  have h1 := congrFun (congrFun (congrArg Subtype.val hθ) (chartMem x)) (chartAt ℂ x x)
  rw [hsf.toForms_apply _ _ _ _ _ hx', lineProduct_apply hsf.eq_zpow_mul θ.2
    (mem_chart_target ℂ x) (b := false) ((hφQ _).not.1 hxQ),
    hηω _ _ (mem_chart_target ℂ x) hx', hs1 _ hxQ, one_mul] at h1
  exact congrArg (· * _) h1

/-- **The regular differentials that are orthogonal to all polar parts** are those with values in
`f^* O(-1)`. -/
theorem exact_toRegularForms :
    Function.Exact P.toRegularForms (principalForm (μ := μ) hz).flip := by
  classical
  refine fun ω => ⟨fun hω => P.exists_toRegularForms_eq fun k => ?_, ?_⟩
  · have ha := analyticAt_chartMem_mark ω.2 k
    set c := chartAt ℂ (P.curve.mark k) (P.curve.mark k)
    refine (natCast_le_analyticOrderAt ha).1 (not_lt.1 fun hlt => ?_)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    obtain ⟨g, hg, hg0, hgω⟩ := (ha.analyticOrderAt_eq_natCast).1 hr.symm
    have hrμ : r < μ k := by
      rw [← hr] at hlt
      exact_mod_cast hlt
    obtain ⟨b, H, hH, hb⟩ := exists_eq_sum_inv_pow_add (m := μ k) (hz k)
      (by fun_prop : AnalyticAt ℂ (fun w => (w - c) ^ (μ k - (r + 1))) c)
        (F := fun w => (w - c) ^ (μ k - (r + 1)) / (w - c) ^ μ k) (.of_forall fun _ => rfl)
    have h1 : residueAt (fun e w => principalParts (Pi.single k b) z k (e.1.symm w) * ω.1 e w)
        (P.curve.mark k) = 0 := by
      have h2 := LinearMap.congr_fun hω (Pi.single k b)
      rw [LinearMap.flip_apply, principalForm_apply, Finset.sum_eq_single k (fun i _ hi => ?_)
        fun h => absurd (Finset.mem_univ k) h] at h2
      · exact h2
      have h2 : ∀ y, principalParts (Pi.single k b) z i y = 0 := fun y => by
        simp [principalParts, Pi.single_eq_of_ne hi]
      simp only [h2, zero_mul]
      exact residue_eq_zero_of_analyticAt analyticAt_const
    have h3 := hH.mul ha
    have h4 := residue_add ((meromorphicAt_principalParts_mark hz (Pi.single k b) k).mul
      ha.meromorphicAt) h3.meromorphicAt
    rw [residue_eq_zero_of_analyticAt h3, add_zero] at h4
    refine hg0 ((residue_div_sub hg).symm.trans ((residue_congr ?_).trans (h4.trans h1)))
    filter_upwards [hb, mem_nhdsWithin_of_mem_nhds hgω, self_mem_nhdsWithin] with w h5 h6 hwc
    have h0 : w - c ≠ 0 := sub_ne_zero.2 hwc
    have h7 : principalParts (Pi.single k b) z k ((chartAt ℂ (P.curve.mark k)).symm w) + H w =
        (w - c) ^ (μ k - (r + 1)) / (w - c) ^ μ k := by
      rw [h5, principalParts, Pi.single_eq_same]
      rfl
    rw [Pi.mul_apply, Pi.mul_apply, ← add_mul, Function.comp_apply, h7, h6, smul_eq_mul,
      pow_sub₀ _ h0 hrμ, pow_succ]
    have := pow_ne_zero (μ k) h0
    have := pow_ne_zero r h0
    field_simp
  · rintro ⟨θ, rfl⟩
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.flip_apply, principalForm_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨p, hp, hpz⟩ := exists_sum_inv_pow_eq_div (hz k) (a k)
    obtain ⟨U, hU, hU0, hUz⟩ := P.exists_eq_div k
    have hθ := analyticAt_of_mem_lineForms P.mdifferentiable.continuous θ.2 (b := true)
      (e := chartMem (P.curve.mark k)) (z := chartAt ℂ (P.curve.mark k) (P.curve.mark k))
      ⟨mem_chart_target ℂ _, by
        rw [mem_preimage, (chartAt ℂ (P.curve.mark k)).left_inv (mem_chart_source ℂ _)]
        refine not_or.2 ⟨mark_notMem_branches k, ?_⟩
        simp [P.toFun_mark, framePole]⟩
    refine (residue_congr ?_).trans (residue_eq_zero_of_analyticAt ((hp.mul hθ).div hU hU0))
    filter_upwards [hUz, hpz, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ (P.curve.mark k)).open_target.mem_nhds (mem_chart_target ℂ _))]
      with w hw hpw hwc hwt
    have h0 := pow_ne_zero (μ k) (sub_ne_zero.2 hwc)
    have h1 := θ.2.2.1 (chartMem (P.curve.mark k)) w hwt _ (div_ne_zero hw.1 h0) hw.2
    rw [zpow_neg_one, inv_div] at h1
    refine (congr_arg₂ (· * ·) hpw h1).trans ?_
    have := hw.1
    simp only [Pi.div_apply, Pi.mul_apply]
    field_simp

/-- **The linear forms that vanish on the differentials with values in `f^* O(-1)`** are those of
polar parts. -/
theorem exact_principalForm :
    Function.Exact (principalForm (μ := μ) hz) P.toRegularForms.dualMap := by
  have h : principalForm (μ := μ) hz = (principalForm (μ := μ) hz).flip.dualMap ∘ₗ
      Dual.eval ℂ (∀ k, Fin (μ k) → ℂ) := rfl
  rw [h]
  refine (bijective_dual_eval ℂ _).2.comp_exact_iff_exact.2 (LinearMap.exact_iff.2 ?_)
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.exact_iff.1 (exact_toRegularForms hz)]

/-- **The obstruction theory** at a map `f` of a connected nodal curve `C` to the sphere with poles
of the orders `μ k` at the points `x k`.  The sequence
`0 → ℂ → H⁰(C, f^* O(1)) → ⨁ O(μ k x k) / O → H⁰(C, ω)^* → H¹(C, f^* O(1)) → 0`
is exact; its last term is the dual of the space of the differentials with values in `f^* O(-1)`. -/
theorem exact_obstruction (hP : ConnectedSpace P.curve.Glued) :
    Function.Injective P.constantSections ∧
      Function.Exact P.constantSections (sectionPolarParts hz) ∧
        Function.Exact (sectionPolarParts hz) (principalForm (μ := μ) hz) ∧
          Function.Exact (principalForm (μ := μ) hz) P.toRegularForms.dualMap ∧
            Function.Surjective P.toRegularForms.dualMap := by
  refine ⟨fun c c' h => ?_, exact_constantSections hz hP, exact_sectionPolarParts hz,
    exact_principalForm hz, LinearMap.dualMap_surjective_of_injective P.toRegularForms_injective⟩
  obtain ⟨⟨x⟩, -⟩ := (connectedSpace_glued_iff _).1 hP
  obtain ⟨y, -, hy⟩ := exists_mem_connectedComponent_notMem (finite_range P.curve.mark) x
  have hy' : P.toFun y ≠ ∞ := (P.toFun_eq_infty_iff y).not.2 hy
  rw [← P.constantSections_apply c hy', h, P.constantSections_apply c' hy']

/-- **The obstruction theory in the charts**: the vectors `v` describe polar parts at the points
`x k` by tangent vectors and polynomials.  Where no tangent vector is zero, the derivative `D` of
their residues has the kernel `H⁰(C, f^* O(1))`, up to the constants, and the cokernel
`H¹(C, f^* O(1))`. -/
theorem exists_hasFDerivAt_principalForm (hP : ConnectedSpace P.curve.Glued)
    {v : ∀ k, ℂ × (Fin (μ k - 1) → ℂ)} (hv : ∀ k, (v k).1 ≠ 0) :
    ∃ (S : lineSections P.curve.node P.toFun 1 →ₗ[ℂ] ∀ k, ℂ × (Fin (μ k - 1) → ℂ))
      (D : (∀ k, ℂ × (Fin (μ k - 1) → ℂ)) →ₗ[ℂ] Dual ℂ (regularOneForms P.curve.node)),
      (∀ ω, HasFDerivAt (fun v => principalForm (μ := μ) hz (polarCoordinates v) ω)
        (D.flip ω).toContinuousLinearMap v) ∧
      Function.Exact P.constantSections S ∧ Function.Exact S D ∧
        Function.Exact D P.toRegularForms.dualMap := by
  obtain ⟨M, hM⟩ := exists_hasStrictFDerivAt_polarCoordinates P.order_pos hv
  refine ⟨M.symm.toLinearMap ∘ₗ sectionPolarParts hz, principalForm (μ := μ) hz ∘ₗ M.toLinearMap,
    fun ω => ?_, ?_, fun x => ?_, ?_⟩
  · have h := ((principalForm (μ := μ) hz).flip ω).toContinuousLinearMap.hasFDerivAt.comp v
      hM.hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  · exact M.symm.injective.comp_exact_iff_exact.2 (exact_constantSections hz hP)
  · refine (exact_sectionPolarParts hz (M x)).trans (exists_congr fun y => ?_)
    exact M.toEquiv.symm_apply_eq.symm
  · exact M.surjective.comp_exact_iff_exact.2 (exact_principalForm hz)

end PolarMap

/-- **The residues in the charts of the stable curves** are those of the coefficients. -/
theorem polarForm_eq_principalForm {g n N : ℕ} {μ k : Fin n → ℕ} {C : StableNodalCurve g n}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates N z)
    (hμ : ∀ i, 0 < μ i) (v : (polarBundle g μ k).fibre C) : polarForm hz C v =
      principalForm (C := toNodalCurve C) (μ := μ) (hz.order_mark C) (polarCoordinates v) :=
  LinearMap.ext fun ω => congrArg (polarPairing C · ω.1) (polarParts_eq_principalParts hμ v (z C))

end GromovWitten
