/-
The deck transformations of peripheral loops fix a cusp of the universal cover.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.FundamentalGroup.Peripheral
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Peripheral loops and cusps

A peripheral subgroup of the fundamental group of a punctured surface is carried by a punctured
closed disc that is closed in the surface. The disc lifts along the exponential map from a half
plane to the universal cover, and far to the left the lift runs into a cusp. A loop in the disc
moves the lift by a deck transformation, which therefore fixes that cusp.

## Main results

* `FurtherNotions.exists_smul_eq_of_isPeripheralSubgroup`: the deck transformation of an element of a
  peripheral subgroup fixes a cusp.
-/

open Filter Topology Set Metric
open scoped unitInterval Real

noncomputable section

namespace FurtherNotions

/-- The closed half plane over the punctured closed disc. -/
def leftPlane : Set ℂ := {w | w.re ≤ 0}

namespace LeftPlane

/-- The points of the half plane have no positive real part. -/
theorem mem_iff {w : ℂ} : w ∈ leftPlane ↔ w.re ≤ 0 := Iff.rfl

instance : ContractibleSpace leftPlane :=
  (convex_halfSpace_re_le 0).contractibleSpace ⟨0, by simp⟩

instance : LocallyPathConnectedSpace leftPlane :=
  (convex_halfSpace_re_le 0).locallyPathConnectedSpace

/-- The exponential map from the half plane to the punctured closed disc. -/
def exp (w : leftPlane) : ↥(closedBall (0 : ℂ) 1 \ {0}) :=
  ⟨Complex.exp w, mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; exact w.2), Complex.exp_ne_zero _⟩

/-- The exponential map from the half plane to the punctured closed disc is continuous. -/
theorem continuous_exp : Continuous exp :=
  (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _

/-- The end of the half plane far to the left. -/
def leftEnd : Filter leftPlane := comap (fun w : leftPlane => (w : ℂ).re) atBot

instance : leftEnd.NeBot := comap_neBot fun t ht => by
  obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
  exact ⟨⟨(min r 0 : ℝ), mem_iff.2 (by simp)⟩, hr _ (by simp)⟩

/-- The end far to the left has a basis of connected sets. -/
theorem exists_isPreconnected_leftEnd (s : Set leftPlane) (hs : s ∈ leftEnd) :
    ∃ t ∈ leftEnd, t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
  obtain ⟨r, hr⟩ := mem_atBot_sets.1 ht
  refine ⟨{w | (w : ℂ).re < min r 0}, preimage_mem_comap (Iio_mem_atBot _),
    fun w hw => hts (hr _ (hw.le.trans (min_le_left _ _))), ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (convex_halfSpace_re_lt (min r 0)).isPreconnected
  ext w
  exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h => ⟨⟨w, mem_iff.2 (lt_min_iff.1 h).2.le⟩, h, rfl⟩⟩

/-- Far to the left the exponential map leaves the compact sets of the punctured disc. -/
theorem tendsto_exp : Tendsto exp leftEnd (cocompact _) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  let r (z : ↥(closedBall (0 : ℂ) 1 \ {0})) : ℝ := ‖(z : ℂ)‖
  have h0 : (0 : ℝ) ∉ r '' K := fun ⟨z, _, hz⟩ => z.2.2 (norm_eq_zero.1 hz)
  have hcl : IsClosed (r '' K) := (hK.image continuous_subtype_val.norm).isClosed
  have hlim : Tendsto (fun w => r (exp w)) leftEnd (𝓝 0) := by
    simp only [r, exp, Complex.norm_exp]
    exact Real.tendsto_exp_atBot.comp tendsto_comap
  filter_upwards [hlim (hcl.isOpen_compl.mem_nhds h0)] with w hw hwK using hw ⟨_, hwK, rfl⟩

/-- The translation of the half plane by `2 π i k`. -/
def shift (k : ℤ) (w : leftPlane) : leftPlane :=
  ⟨w + k * (2 * π * Complex.I), by simpa [mem_iff] using mem_iff.1 w.2⟩

/-- The translations of the half plane are continuous. -/
theorem continuous_shift (k : ℤ) : Continuous (shift k) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

/-- The exponential map is invariant under the translations by the multiples of `2 π i`. -/
theorem exp_shift (k : ℤ) (w : leftPlane) : exp (shift k w) = exp w := Subtype.ext (by
  show Complex.exp (w + k * (2 * π * Complex.I)) = Complex.exp w
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

/-- The translations keep the end far to the left. -/
theorem tendsto_shift (k : ℤ) : Tendsto (shift k) leftEnd leftEnd :=
  tendsto_comap_iff.2 ((tendsto_comap (f := fun w : leftPlane => (w : ℂ).re)).congr fun w => by
    simp [shift])

end LeftPlane

open LeftPlane

variable {S : Type*} [TopologicalSpace S] {G C ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- A deck transformation fixes a cusp if it carries the start of a lift `u` of a loop `l` to its
end, where `l` runs in a punctured closed disc that is closed in the surface. -/
theorem exists_smul_eq_of_lift (T : FareySet.IdealTriangulation G p cusp ι)
    {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S} (hf : IsClosedEmbedding f) {a : range f} (l : Path a a)
    {u : C(I, E)} (hu : ∀ t, p (u t) = l t) {g : G} (hg : g • u 0 = u 1) : ∃ c : C, g • c = c := by
  -- the loop in the half plane
  let m (t : I) : ↥(closedBall (0 : ℂ) 1 \ {0}) := hf.isEmbedding.toHomeomorph.symm (l t)
  have hm : Continuous m := (Homeomorph.continuous _).comp l.continuous
  have hfm (t : I) : f (m t) = l t :=
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply (l t))
  obtain ⟨w, hw, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => ⟨m t, (m t).2.2⟩, (continuous_subtype_val.comp hm).subtype_mk _⟩
    (Complex.log (m 0)) (Subtype.ext (Complex.exp_log (m 0).2.2).symm)
  have hexp (t : I) : Complex.exp (w t) = m t := congrArg Subtype.val (congrFun hw t)
  let v (t : I) : leftPlane := ⟨w t, mem_iff.2 (by
    rw [← Real.exp_le_one_iff, ← Complex.norm_exp, hexp]
    exact mem_closedBall_zero_iff.1 (m t).2.1)⟩
  have hv : Continuous v := w.continuous.subtype_mk _
  have hvm (t : I) : LeftPlane.exp (v t) = m t := Subtype.ext (hexp t)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v 1 = shift k (v 0) := by
    have h : m 1 = m 0 := congrArg hf.isEmbedding.toHomeomorph.symm (l.target.trans l.source.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hexp 1).trans ((congrArg Subtype.val h).trans (hexp 0).symm))
    exact ⟨k, Subtype.ext hk⟩
  -- the lift of the half plane
  have hcov := T.isQuotientCoveringMap.isCoveringMap
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun w => f (LeftPlane.exp w), hf.continuous.comp continuous_exp⟩ (v 0) (u 0)
    (by rw [hu]; exact (hfm 0).symm.trans (congrArg f (hvm 0).symm))
  have hpL (w : leftPlane) : p (L w) = f (LeftPlane.exp w) := congrFun hL w
  have hLu : L ∘ v = u := hcov.eq_of_comp_eq (L.continuous.comp hv) u.continuous
    (funext fun t => by simp [hpL, hvm, hfm, hu]) 0 hL0
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  have hgL : (fun w => g • L w) = L ∘ shift k :=
    hcov.eq_of_comp_eq (L.continuous.const_smul g) (L.continuous.comp (continuous_shift k))
      (funext fun w => by simp [T.isQuotientCoveringMap.map_smul, hpL, exp_shift]) (v 0) (by
        rw [Function.comp_apply, ← hk, hL0, hg]
        exact (congrFun hLu 1).symm)
  -- the cusp
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp exists_isPreconnected_leftEnd L.continuous
    ((hf.tendsto_cocompact.comp tendsto_exp).congr fun w => (hpL w).symm)
  exact ⟨c, T.eq_of_tendsto_cusp (T.tendsto_smul_cusp g hc) (hgL ▸ hc.comp (tendsto_shift k))⟩

/-- **The deck transformation of a peripheral element fixes a cusp.** -/
theorem exists_smul_eq_of_isPeripheralSubgroup (T : FareySet.IdealTriangulation G p cusp ι) {x : S}
    (e : p ⁻¹' {x}) {P : Subgroup (FundamentalGroup S x)} (hP : Hyperbolic.IsPeripheralSubgroup x P)
    {γ : FundamentalGroup S x} (hγ : γ ∈ P) :
    ∃ c : C, (T.isQuotientCoveringMap.fundamentalGroupToMulOpposite e γ).unop • c = c := by
  obtain ⟨f, hf, a, δ, rfl⟩ := hP
  obtain ⟨l, rfl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hγ
  have hp := T.isQuotientCoveringMap
  let l' : Path (a : S) a := l.map continuous_subtype_val
  let e₁ : p ⁻¹' {(a : S)} := hp.isCoveringMap.monodromy (.mk δ.symm) e
  let e₂ : p ⁻¹' {(a : S)} := hp.isCoveringMap.monodromy (.mk l') e₁
  set g : G := (hp.fundamentalGroupToMulOpposite e (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (δ.symm.trans (l'.trans δ))))).unop
  have hg : hp.toPermFiber x g e = hp.isCoveringMap.monodromy (.mk δ) e₂ := by
    refine Subtype.ext ((hp.toPermFiber_apply_apply_coe ..).trans
      (hp.unop_fundamentalGroupToMulOpposite_smul.trans ?_))
    show (hp.isCoveringMap.monodromy (.mk (δ.symm.trans (l'.trans δ))) e).1 = _
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply]
  have he : g • e₁.1 = e₂.1 := by
    have h := hp.monodromy_toPermFiber (γ := .mk δ.symm) (e := e) (g := g)
    rw [hg, ← IsCoveringMap.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflTransSymm δ).symm⟩,
      Path.Homotopic.Quotient.mk_refl, IsCoveringMap.monodromy_refl] at h
    exact (hp.toPermFiber_apply_apply_coe ..).symm.trans (congrArg Subtype.val h.symm)
  exact exists_smul_eq_of_lift T hf l (u := hp.isCoveringMap.liftPath l' e₁ (by
    rw [e₁.2]; exact l'.source)) (congrFun (hp.isCoveringMap.liftPath_lifts ..)) (by
    rw [hp.isCoveringMap.liftPath_zero]
    exact he)

end FurtherNotions

end
