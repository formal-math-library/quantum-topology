/-
Generic conformal factors on contact submanifolds.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Piece
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-!
# Generic functions give nondegenerate Reeb flows

For all functions `G` outside a meagre set, no closed orbit of the Reeb flow of `exp G • form`
has a linearised return map fixing a non-zero vector of the kernel of the form.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.exists_nondegenerate`.
-/

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric

/-- A set whose points have neighbourhoods projecting into closed sets with empty interior has
meagre projection. -/
theorem isMeagre_image_fst {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] {s : Set (X × Y)}
    (h : ∀ p ∈ s, ∃ N : Set X, IsClosed N ∧ interior N = ∅ ∧ ∀ᶠ q in 𝓝 p, q ∈ s → q.1 ∈ N) :
    IsMeagre (Prod.fst '' s) := by
  choose! N hN hNi hev using h
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := s) (f := fun p => {q | q.1 ∈ N p}) fun p hp =>
      mem_nhdsWithin_iff_eventually.2 (hev p hp)
  have := htc.to_subtype
  refine (isMeagre_iUnion fun p : t => ((hN p (hts p.2)).isNowhereDense_iff.2
    (hNi p (hts p.2))).isMeagre).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (hcov hq)
  exact mem_iUnion.2 ⟨⟨p, hp⟩, hpq⟩

namespace ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) {z : E} {T : ℝ}

/-- The point `z` is a closed orbit point of least period `T`. -/
def IsSimpleOrbit (G : SmoothFun E) (z : E) (T : ℝ) : Prop :=
  z ∈ C.carrier ∧ 0 < T ∧ C.flow G T z = z ∧ ∀ s ∈ Ioo 0 T, C.flow G s z ≠ z

/-- A vector field in the kernel of the form extending a vector. -/
def frame (e : E) (z : E) : E := C.P z e - C.form z (C.P z e) • C.base z

theorem contDiff_frame (e : E) : ContDiff ℝ ∞ (C.frame e) :=
  (C.contDiff_P.clm_apply contDiff_const).sub
    ((C.contDiff_form.clm_apply (C.contDiff_P.clm_apply contDiff_const)).smul C.contDiff_base)

theorem inKernel_frame (hz : z ∈ C.carrier) (e : E) : C.InKernel z (C.frame e z) :=
  ⟨C.tangent_sub (C.tangent_P hz e) (C.tangent_smul _ (C.tangent_base hz)),
    by simp [frame, (C.base_spec hz).1]⟩

theorem frame_eq {e : E} (he : C.InKernel z e) : C.frame e z = e := by
  rw [frame, show C.P z e = e from he.1, he.2, zero_smul, sub_zero]

theorem flow_return_shift (G : SmoothFun E) (hp : C.flow G T z = z) (s : ℝ) :
    C.flow G T (C.flow G s z) = C.flow G s z := by
  rw [← C.flow_add, add_comm, C.flow_add, hp]

theorem flowDeriv_return_shift (G : SmoothFun E) (hp : C.flow G T z = z) (s : ℝ) (v : E) :
    C.flowDeriv G T (C.flow G s z) (C.flowDeriv G s z v) =
      C.flowDeriv G s z (C.flowDeriv G T z v) := by
  rw [← ContinuousLinearMap.comp_apply, ← C.flowDeriv_add, add_comm T s, C.flowDeriv_add, hp]
  rfl

/-- The functions with an eigenvalue `l = ±1` of a simple closed orbit form a meagre set. -/
theorem isMeagre_eigen {l : ℝ} (hl : l ≠ 0) :
    IsMeagre (Prod.fst '' {q : SmoothFun E × E × ℝ × E | C.IsSimpleOrbit q.1 q.2.1 q.2.2.1 ∧
      C.InKernel q.2.1 q.2.2.2 ∧ q.2.2.2 ≠ 0 ∧
      C.flowDeriv q.1 q.2.2.1 q.2.1 q.2.2.2 = l • q.2.2.2}) := by
  refine isMeagre_image_fst ?_
  rintro ⟨G₀, z₀, T₀, v₀⟩ ⟨⟨hz₀, hT, hp, hmin⟩, hv, hv0, heig⟩
  obtain ⟨e₂, he₂, hw⟩ := C.exists_curv_ne hz₀ hv hv0
  set f₁ := C.frame v₀
  set f₂ := C.frame e₂
  have hf₁ : Continuous f₁ := (C.contDiff_frame v₀).continuous
  have hf₂ : Continuous f₂ := (C.contDiff_frame e₂).continuous
  let r : E × ℝ × (E →L[ℝ] E) → E := fun x =>
    x.2.2 (f₁ x.1 + x.2.1 • f₂ x.1) - l • (f₁ x.1 + x.2.1 • f₂ x.1)
  let eq : E × ℝ × (E →L[ℝ] E) → ℝ × ℝ := fun x =>
    (C.curv z₀ (r x) v₀, C.curv z₀ (r x) e₂)
  have hr : ContDiff ℝ ∞ r := by
    have hv' : ContDiff ℝ ∞ fun x : E × ℝ × (E →L[ℝ] E) => f₁ x.1 + x.2.1 • f₂ x.1 :=
      ((C.contDiff_frame v₀).comp contDiff_fst).add
        (contDiff_snd.fst.smul ((C.contDiff_frame e₂).comp contDiff_fst))
    exact (contDiff_snd.snd.clm_apply hv').sub (contDiff_const.smul hv')
  have heq : ContDiff ℝ ∞ eq :=
    (((C.curv z₀).flip v₀).contDiff.comp hr).prodMk (((C.curv z₀).flip e₂).contDiff.comp hr)
  let D : (E →L[ℝ] E) →L[ℝ] ℝ × ℝ :=
    (((C.curv z₀).flip v₀).comp (ContinuousLinearMap.apply ℝ E v₀)).prod
      (((C.curv z₀).flip e₂).comp (ContinuousLinearMap.apply ℝ E v₀))
  have hD : HasFDerivAt (fun M => eq (z₀, 0, M)) D
      ((C.flowDeriv G₀ T₀ z₀).comp (C.P z₀)) := by
    refine (D.hasFDerivAt.sub_const
      (C.curv z₀ (l • v₀) v₀, C.curv z₀ (l • v₀) e₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun M => ?_)
    simp [eq, r, D, f₁, f₂, C.frame_eq hv, C.frame_eq he₂]
  refine Exists.elim (C.exists_piece G₀ hz₀ hT hp hmin
    (U := ℝ) (J₂ := ℝ × ℝ) (by simp) heq 0 hD hv he₂ hw ![e₂, v₀ + e₂]
    (fun i => by fin_cases i <;> [exact he₂; exact C.inKernel_add hv he₂]) ?_)
    fun N ⟨hN, hNi, hev⟩ => ?_
  · intro δ hδ ⟨j₁, j₂⟩
    have h0 := hδ 0 v₀ hv
    have h1 := hδ 1 v₀ hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heig] at h0 h1
    set c := 2 * Real.exp (G₀ z₀) * l * C.curv z₀ v₀ e₂ ^ 2
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero _)) hl) (pow_ne_zero _ hw)
    refine ⟨![(j₁ + j₂) / c, -j₂ / c], ?_⟩
    simp only [Fin.sum_univ_two, D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, h0, h1, map_add, map_smul,
      smul_apply, add_apply, smul_eq_mul, C.curv_self, C.curv_swap z₀ e₂ v₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, c]
    constructor <;> field_simp <;> ring
  refine ⟨N, hN, hNi, ?_⟩
  -- shift onto the section
  let zs : (SmoothFun E × E × ℝ × E) × ℝ → E := fun x => C.flow x.1.1 x.2 x.1.2.1
  let vs : (SmoothFun E × E × ℝ × E) × ℝ → E := fun x =>
    C.flowDeriv x.1.1 x.2 x.1.2.1 x.1.2.2.2
  have hGzs : Continuous fun x : (SmoothFun E × E × ℝ × E) × ℝ => (x.1.1, x.1.2.1, x.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hzs : Continuous zs := C.continuous_flow_all.comp hGzs
  have hvs : Continuous vs := (C.continuous_flowDeriv_all.comp hGzs).clm_apply
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hcur : ∀ {a b : (SmoothFun E × E × ℝ × E) × ℝ → E}, Continuous a → Continuous b →
      Continuous fun x => C.curv (zs x) (a x) (b x) := fun ha hb =>
    ((C.contDiff_curv.continuous.comp hzs).clm_apply ha).clm_apply hb
  let num := fun x => C.curv (zs x) (f₁ (zs x)) (vs x)
  let den := fun x => C.curv (zs x) (vs x) (f₂ (zs x))
  let wid := fun x => C.curv (zs x) (f₁ (zs x)) (f₂ (zs x))
  have hnum : Continuous num := hcur (hf₁.comp hzs) hvs
  have hden : Continuous den := hcur hvs (hf₂.comp hzs)
  have hwid : Continuous wid := hcur (hf₁.comp hzs) (hf₂.comp hzs)
  set x₀ : (SmoothFun E × E × ℝ × E) × ℝ := ((G₀, z₀, T₀, v₀), 0)
  have hx : num x₀ = 0 ∧ den x₀ ≠ 0 ∧ wid x₀ ≠ 0 := by
    simp [num, den, wid, zs, vs, x₀, C.flow_zero, C.flowDeriv_zero, f₁, f₂, C.frame_eq hv,
      C.frame_eq he₂, C.curv_self, hw]
  have hlim : Tendsto (fun x => (x.1.1, zs x, x.1.2.2.1, num x / den x)) (𝓝 x₀)
      (𝓝 (G₀, z₀, T₀, 0)) := by
    have h : ContinuousAt (fun x => (x.1.1, zs x, x.1.2.2.1, num x / den x)) x₀ :=
      continuousAt_fst.fst.prodMk (hzs.continuousAt.prodMk (continuousAt_fst.snd.snd.fst.prodMk
        (hnum.continuousAt.div hden.continuousAt hx.2.1)))
    have e : zs x₀ = z₀ := by simp [zs, x₀, C.flow_zero]
    simpa [e, hx.1, x₀] using h.tendsto
  have hall := (hlim.eventually hev).and ((hden.continuousAt.eventually_ne hx.2.1).and
    (hwid.continuousAt.eventually_ne hx.2.2))
  obtain ⟨Q, hQ, Δ, hΔ, hQΔ⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hΔ
  have hsec : ∀ᶠ q : SmoothFun E × E × ℝ × E in 𝓝 (G₀, z₀, T₀, v₀),
      ∃ s, |s| ≤ δ / 2 ∧ C.form z₀ (C.P z₀ (C.flow q.1 s q.2.1 - z₀)) = 0 :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
      (G₀, z₀, T₀, v₀)).eventually (C.exists_section_time G₀ hz₀ (half_pos hδ))
  filter_upwards [hQ, hsec] with q hqQ ⟨s, hs, hs0⟩ ⟨⟨hqS, _, hqp, _⟩, hqv, _, hqe⟩
  obtain ⟨h1, hd, hwd⟩ := hQΔ (mk_mem_prod hqQ
    (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hs] : s ∈ Metric.ball 0 δ)))
  have hz' : zs (q, s) ∈ C.carrier := C.flow_mem q.1 hqS s
  refine h1 hz' hs0 (C.flow_return_shift q.1 hqp s) ?_
  have hk₁ := C.inKernel_frame hz' v₀
  have hk₂ := C.inKernel_frame hz' e₂
  have hv' : C.InKernel (zs (q, s)) (vs (q, s)) := C.inKernel_flow q.1 hqS hqv s
  have hA : C.flowDeriv q.1 q.2.2.1 (zs (q, s)) (vs (q, s)) = l • vs (q, s) := by
    show _ = l • C.flowDeriv q.1 s q.2.1 q.2.2.2
    rw [← map_smul, ← hqe]
    exact C.flowDeriv_return_shift q.1 hqp s _
  have hdec : f₁ (zs (q, s)) + (num (q, s) / den (q, s)) • f₂ (zs (q, s)) =
      (wid (q, s) / den (q, s)) • vs (q, s) := by
    conv_rhs => rw [C.eq_smul_add_smul hz' hk₁ hk₂ hwd hv']
    rw [smul_add, smul_smul, smul_smul]
    have e₁ : wid (q, s) / den (q, s) * (den (q, s) / wid (q, s)) = 1 := by
      field_simp [hd, hwd]
    have e₂ : wid (q, s) / den (q, s) * (num (q, s) / wid (q, s)) = num (q, s) / den (q, s) := by
      field_simp [hd, hwd]
    simp only [num, den, wid, f₁, f₂] at e₁ e₂ ⊢
    rw [e₁, e₂, one_smul]
  have hz0 : r (zs (q, s), num (q, s) / den (q, s),
      (C.flowDeriv q.1 q.2.2.1 (zs (q, s))).comp (C.P (zs (q, s)))) = 0 := by
    simp only [r, hdec, ContinuousLinearMap.comp_apply, map_smul,
      show C.P (zs (q, s)) (vs (q, s)) = vs (q, s) from hv'.1, hA]
    rw [smul_comm, sub_self]
  simp [eq, hz0]

/-- The functions with an exceptional trace of a simple closed orbit form a meagre set. -/
theorem isMeagre_trace (t : ℝ) :
    IsMeagre (Prod.fst '' {q : SmoothFun E × E × ℝ | C.IsSimpleOrbit q.1 q.2.1 q.2.2 ∧
      (∃ v, C.InKernel q.2.1 v ∧ v ≠ 0) ∧
      (∀ w, C.InKernel q.2.1 w → w ≠ 0 → ∀ l : ℝ, (l = 1 ∨ l = -1) →
        C.flowDeriv q.1 q.2.2 q.2.1 w ≠ l • w) ∧
      ∀ x y, C.InKernel q.2.1 x → C.InKernel q.2.1 y →
        C.curv q.2.1 (C.flowDeriv q.1 q.2.2 q.2.1 x) y +
            C.curv q.2.1 x (C.flowDeriv q.1 q.2.2 q.2.1 y) = t * C.curv q.2.1 x y}) := by
  refine isMeagre_image_fst ?_
  rintro ⟨G₀, z₀, T₀⟩ ⟨⟨hz₀, hT, hp, hmin⟩, ⟨v, hv, hv0⟩, hne, -⟩
  set A := C.flowDeriv G₀ T₀ z₀
  obtain ⟨e₁, he₁, hw⟩ : ∃ e₁, C.InKernel z₀ e₁ ∧ C.curv z₀ e₁ (A e₁) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨e, he, hve⟩ := C.exists_curv_ne hz₀ hv hv0
    have hev : C.curv z₀ e v ≠ 0 := by rw [C.curv_swap]; simpa using hve
    obtain ⟨a, ha⟩ : ∃ a : ℝ, A v = a • v := ⟨C.curv z₀ (A v) e / C.curv z₀ v e, by
      conv_lhs => rw [C.eq_smul_add_smul hz₀ hv he hve (C.inKernel_return G₀ hz₀ hp hv)]
      simp [A, h v hv]⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, A e = b • e := ⟨C.curv z₀ (A e) v / C.curv z₀ e v, by
      conv_lhs => rw [C.eq_smul_add_smul hz₀ he hv hev (C.inKernel_return G₀ hz₀ hp he)]
      simp [A, h e he]⟩
    have hsum := h (v + e) (C.inKernel_add hv he)
    simp only [map_add, ha, hb, add_apply, map_smul, smul_eq_mul, C.curv_self,
      C.curv_swap z₀ e v] at hsum
    have hab : (b - a) * C.curv z₀ v e = 0 := by linear_combination hsum
    have hbe : b = a := sub_eq_zero.1 ((mul_eq_zero.1 hab).resolve_right hve)
    have hdet := C.curv_return G₀ hz₀ hp hv he
    rw [show C.flowDeriv G₀ T₀ z₀ v = a • v from ha, show C.flowDeriv G₀ T₀ z₀ e = b • e from hb,
      map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hbe, ← mul_assoc] at hdet
    exact hne v hv hv0 a (mul_self_eq_one_iff.1 ((mul_eq_right₀ hve).1 hdet)) ha
  have he₂ := C.inKernel_return G₀ hz₀ hp he₁
  set e₂ := A e₁
  set f₁ := C.frame e₁
  set f₂ := C.frame e₂
  let eq : E × (Fin 0 → ℝ) × (E →L[ℝ] E) → ℝ := fun x =>
    C.curv x.1 (x.2.2 (f₁ x.1)) (f₂ x.1) + C.curv x.1 (f₁ x.1) (x.2.2 (f₂ x.1)) -
      t * C.curv x.1 (f₁ x.1) (f₂ x.1)
  have heq : ContDiff ℝ ∞ eq := by
    have h1 := (C.contDiff_frame e₁).comp (contDiff_fst (𝕜 := ℝ) (E := E)
      (F := (Fin 0 → ℝ) × (E →L[ℝ] E)) (n := ∞))
    have h2 := (C.contDiff_frame e₂).comp (contDiff_fst (𝕜 := ℝ) (E := E)
      (F := (Fin 0 → ℝ) × (E →L[ℝ] E)) (n := ∞))
    have hc := C.contDiff_curv.comp (contDiff_fst (𝕜 := ℝ) (E := E)
      (F := (Fin 0 → ℝ) × (E →L[ℝ] E)) (n := ∞))
    exact (((hc.clm_apply (contDiff_snd.snd.clm_apply h1)).clm_apply h2).add
      ((hc.clm_apply h1).clm_apply (contDiff_snd.snd.clm_apply h2))).sub
      (contDiff_const.mul ((hc.clm_apply h1).clm_apply h2))
  let D : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((C.curv z₀).flip e₂).comp (ContinuousLinearMap.apply ℝ E e₁) +
      (C.curv z₀ e₁).comp (ContinuousLinearMap.apply ℝ E e₂)
  have hD : HasFDerivAt (fun M => eq (z₀, 0, M)) D ((C.flowDeriv G₀ T₀ z₀).comp (C.P z₀)) := by
    refine (D.hasFDerivAt.sub_const (t * C.curv z₀ e₁ e₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun M => ?_)
    simp [eq, D, f₁, f₂, C.frame_eq he₁, C.frame_eq he₂]
  refine Exists.elim (C.exists_piece G₀ hz₀ hT hp hmin
    (U := Fin 0 → ℝ) (J₂ := ℝ) (by simp) heq 0 hD he₁ he₂ hw ![e₁]
    (fun i => by fin_cases i; exact he₁) ?_)
    fun N ⟨hN, hNi, hev⟩ => ?_
  · intro δ hδ j
    have h1 := hδ 0 e₁ he₁
    have h2 := hδ 0 e₂ he₂
    set c := 2 * Real.exp (G₀ z₀) * C.curv z₀ e₁ e₂ ^ 2
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero _)) (pow_ne_zero _ hw)
    refine ⟨![j / c], ?_⟩
    simp only [Matrix.cons_val_fin_one] at h1 h2
    simp only [Fin.sum_univ_one, D, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, h1, h2, map_smul,
      smul_apply, smul_eq_mul, C.curv_self, Matrix.cons_val_fin_one, c,
      show C.flowDeriv G₀ T₀ z₀ e₁ = e₂ from rfl]
    field_simp
    ring
  refine ⟨N, hN, hNi, ?_⟩
  let zs : (SmoothFun E × E × ℝ) × ℝ → E := fun x => C.flow x.1.1 x.2 x.1.2.1
  have hzs : Continuous zs := C.continuous_flow_all.comp
    ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  have hlim : Tendsto (fun x => (x.1.1, zs x, x.1.2.2, (0 : Fin 0 → ℝ))) (𝓝 ((G₀, z₀, T₀), 0))
      (𝓝 (G₀, z₀, T₀, 0)) := by
    have h : ContinuousAt (fun x => (x.1.1, zs x, x.1.2.2, (0 : Fin 0 → ℝ))) ((G₀, z₀, T₀), 0) :=
      continuousAt_fst.fst.prodMk (hzs.continuousAt.prodMk
        (continuousAt_fst.snd.snd.prodMk continuousAt_const))
    simpa [zs, C.flow_zero] using h.tendsto
  obtain ⟨Q, hQ, Δ, hΔ, hQΔ⟩ := mem_nhds_prod_iff.1 (hlim.eventually hev)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hΔ
  have hsec : ∀ᶠ q : SmoothFun E × E × ℝ in 𝓝 (G₀, z₀, T₀),
      ∃ s, |s| ≤ δ / 2 ∧ C.form z₀ (C.P z₀ (C.flow q.1 s q.2.1 - z₀)) = 0 :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
      (G₀, z₀, T₀)).eventually (C.exists_section_time G₀ hz₀ (half_pos hδ))
  filter_upwards [hQ, hsec] with q hqQ ⟨s, hs, hs0⟩ ⟨⟨hqS, _, hqp, _⟩, _, _, htr⟩
  have hz' : zs (q, s) ∈ C.carrier := C.flow_mem q.1 hqS s
  refine hQΔ (mk_mem_prod hqQ
    (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hs] : s ∈ Metric.ball 0 δ)))
    hz' hs0 (C.flow_return_shift q.1 hqp s) ?_
  have hk₁ : C.InKernel (zs (q, s)) (f₁ (zs (q, s))) := C.inKernel_frame hz' e₁
  have hk₂ : C.InKernel (zs (q, s)) (f₂ (zs (q, s))) := C.inKernel_frame hz' e₂
  simp only [eq, ContinuousLinearMap.comp_apply,
    show C.P (zs (q, s)) (f₁ (zs (q, s))) = f₁ (zs (q, s)) from hk₁.1,
    show C.P (zs (q, s)) (f₂ (zs (q, s))) = f₂ (zs (q, s)) from hk₂.1]
  exact sub_eq_zero.2 (C.trace_shift q.1 hqS hqp htr s hk₁ hk₂)

/-- Some function makes all closed Reeb orbits, with all their multiples, nondegenerate. -/
theorem exists_nondegenerate : ∃ G : SmoothFun E, ∀ z ∈ C.carrier, ∀ T : ℝ, T ≠ 0 →
    C.flow G T z = z → ∀ v, C.InKernel z v → C.flowDeriv G T z v = v → v = 0 := by
  have := countable_exceptionalTraces.to_subtype
  have hm := ((C.isMeagre_eigen one_ne_zero).union
    (C.isMeagre_eigen (neg_ne_zero.2 one_ne_zero))).union
    (isMeagre_iUnion fun t : exceptionalTraces => C.isMeagre_trace t)
  have : Nonempty (SmoothFun E) := ⟨⟨0, contDiff_const⟩⟩
  obtain ⟨G, hG⟩ := (dense_of_mem_residual hm).nonempty
  simp only [mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists] at hG
  obtain ⟨⟨hG1, hG2⟩, hG3⟩ := hG
  refine ⟨G, fun z hz T hT hp v hv hfix => ?_⟩
  wlog hpos : 0 < T generalizing T
  · refine this (-T) (neg_ne_zero.2 hT) ((C.periods G z).neg_mem hp) ?_
      (by linarith [lt_of_le_of_ne (not_lt.1 hpos) hT])
    have h := C.flowDeriv_neg_apply G T z v
    rwa [hp, hfix] at h
  by_contra hv0
  obtain ⟨T₀, hT₀, hp₀, hmin, k, rfl⟩ := C.exists_least_period G hz hpos hp
  have hk : k ≠ 0 := fun h => by simp [h] at hpos
  rw [C.flowDeriv_nat_mul G hp₀] at hfix
  have horb : C.IsSimpleOrbit G z T₀ := ⟨hz, hT₀, hp₀, hmin⟩
  rcases C.eigen_or_trace G hz hp₀ hv hv0 hk hfix with
    ⟨w, hw, hw0, l, hl | hl, he⟩ | ⟨hne, t, ht, htr⟩
  · exact hG1 ⟨(G, z, T₀, w), ⟨horb, hw, hw0, hl ▸ he⟩, rfl⟩
  · exact hG2 ⟨(G, z, T₀, w), ⟨horb, hw, hw0, hl ▸ he⟩, rfl⟩
  · exact hG3 ⟨t, ht⟩ ⟨(G, z, T₀), ⟨horb, ⟨v, hv, hv0⟩, hne, htr⟩, rfl⟩

end ContactModel

end GaugeAnalysis.ReebGeneric
