/-
Changes of charts along a knot lift to the blow-ups.
-/
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Changes of charts on the blow-ups along a knot

Let two charts of a four-manifold with boundary have the same set as their axis.  The change of
coordinates takes `(x⁰, R ω)` to a point whose distance from the axis is `R` times a positive smooth
function of `(x⁰, R, ω)`.  So it lifts to a smooth map between the blow-ups along the axes.

## Main result

* `ComparisonTheorems.IteratedEdge.exists_blowUpLift`: the lift near a point of the blow-up.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z₀ : Coord}

/-- A change of coordinates is near each point the restriction of a map smooth everywhere. -/
theorem exists_contDiff_eq_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hz₀ : z₀ ∈ domain φ)
    (hs : param φ z₀ ∈ ψ.source) :
    ∃ (T : Coord → Coord) (V : Set Coord), ContDiff ℝ ∞ T ∧ IsOpen V ∧ z₀ ∈ V ∧
      ∀ z ∈ V, 0 ≤ z 3 →
        (z ∈ domain φ ∧ param φ z ∈ ψ.source) ∧ T z = coords ψ (param φ z) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  obtain ⟨U', hU', hzU', hsub⟩ := mem_nhdsWithin.1 (overlap_mem_nhdsWithin hφ hz₀ hs)
  have hO : (U ∩ U') ∩ {z : Coord | 0 ≤ z 3} ⊆ domain φ ∩ param φ ⁻¹' ψ.source := fun z hz =>
    hsub ⟨hz.1.2, hUe ▸ ⟨hz.1.1, hz.2⟩⟩
  let q : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  obtain ⟨T₁, V₁, hV₁, hzV₁, hT₁, hT₁e⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds q (e := Pi.single 3 1) (by simp [q])
      (a := 0) (f := coords ψ ∘ param φ) ((contDiffOn_coords_param hφ hψ).mono hO)
      ((hU.inter hU').mem_nhds ⟨(hUe ▸ hz₀).1, hzU'⟩)
  obtain ⟨T, hT, hTe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := T₁) (p := z₀)
    (eventually_of_mem (hV₁.mem_nhds hzV₁) fun z hz => hT₁.contDiffAt (hV₁.mem_nhds hz))
  obtain ⟨V₂, hV₂e, hV₂, hzV₂⟩ := eventually_nhds_iff.1 hTe
  refine ⟨T, (U ∩ U') ∩ (V₁ ∩ V₂), hT, (hU.inter hU').inter (hV₁.inter hV₂),
    ⟨⟨(hUe ▸ hz₀).1, hzU'⟩, hzV₁, hzV₂⟩, fun z hz h3 => ⟨hO ⟨hz.1, h3⟩, ?_⟩⟩
  rw [hV₂e z hz.2.2, hT₁e z hz.2.1 h3]
  rfl

/-- Its derivative there is injective. -/
theorem fderiv_change_injective (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hz₀ : z₀ ∈ domain φ)
    (hs : param φ z₀ ∈ ψ.source) {T : Coord → Coord} {V : Set Coord} (hT : ContDiff ℝ ∞ T)
    (hV : IsOpen V) (hzV : z₀ ∈ V)
    (hTe : ∀ z ∈ V, 0 ≤ z 3 →
      (z ∈ domain φ ∧ param φ z ∈ ψ.source) ∧ T z = coords ψ (param φ z)) :
    Function.Injective (fderiv ℝ T z₀) := by
  set O := domain φ ∩ param φ ⁻¹' ψ.source
  set O' := domain ψ ∩ param ψ ⁻¹' φ.source
  have hzO : z₀ ∈ O := ⟨hz₀, hs⟩
  have hmap : MapsTo (coords ψ ∘ param φ) O O' := fun z hz => ⟨coords_mem_domain hz.2, by
    rw [mem_preimage, Function.comp_apply, param_coords hz.2]
    exact param_mem_source hz.1⟩
  have hd : HasFDerivWithinAt (coords ψ ∘ param φ) (fderiv ℝ T z₀) O z₀ := by
    refine ((hT.differentiable (by simp) z₀).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ?_
      (hTe z₀ hzV (nonneg_of_mem_domain hz₀)).2.symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV), self_mem_nhdsWithin] with z hz hzO
    exact (hTe z hz (nonneg_of_mem_domain hzO.1)).2.symm
  have hd' := ((contDiffOn_coords_param hψ hφ).differentiableOn (by simp) _
    (hmap hzO)).hasFDerivWithinAt
  have hid : (fderivWithin ℝ (coords φ ∘ param ψ) O' ((coords ψ ∘ param φ) z₀)).comp
      (fderiv ℝ T z₀) = ContinuousLinearMap.id ℝ Coord :=
    (uniqueDiffOn_overlap hφ ψ z₀ hzO).eq (hd'.comp z₀ hd hmap)
      ((hasFDerivWithinAt_id z₀ _).congr (fun z hz => by
        simp only [Function.comp_apply, id, param_coords hz.2, coords_param hz.1])
        (by simp only [Function.comp_apply, id, param_coords hs, coords_param hz₀]))
  exact Function.LeftInverse.injective fun v => DFunLike.congr_fun hid v

/-- The Euclidean length of an offset from the axis. -/
def offsetNorm (w : Fin 3 → ℝ) : ℝ :=
  √(∑ a, w a ^ 2)

/-- An offset other than zero has a positive length. -/
theorem offsetNorm_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < offsetNorm w := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) fun h => hw ?_)
  funext a
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (w b)).1 h.symm a
    (Finset.mem_univ a)

/-- The length is smooth away from zero. -/
theorem contDiffAt_offsetNorm {w : Fin 3 → ℝ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ offsetNorm w :=
  ContDiffAt.sqrt (by fun_prop) fun h =>
    (offsetNorm_pos hw).ne' (by rw [offsetNorm, h, Real.sqrt_zero])

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The point of the blow-up over `(x, R w)` for an offset `w` other than zero. -/
theorem mem_knotBlowUp_of_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) (h2 : 0 ≤ w 2) {x R : ℝ} (hR : 0 ≤ R)
    (hmem : Fin.cons x (R • w) ∈ domain ψ) :
    (x, R * offsetNorm w, (offsetNorm w)⁻¹ • w) ∈ knotBlowUp ψ ∧
      knotBlowDown (x, R * offsetNorm w, (offsetNorm w)⁻¹ • w) = Fin.cons x (R • w) := by
  have hn := offsetNorm_pos hw
  have hd : knotBlowDown (x, R * offsetNorm w, (offsetNorm w)⁻¹ • w) = Fin.cons x (R • w) := by
    funext μ
    refine Fin.cases rfl (fun a => ?_) μ
    have : R * offsetNorm w * ((offsetNorm w)⁻¹ * w a) = R * w a := by
      rw [mul_assoc, mul_inv_cancel_left₀ hn.ne']
    fin_cases a <;> exact this
  refine ⟨⟨mul_nonneg hR hn.le, ?_, mul_nonneg (inv_nonneg.2 hn.le) h2, by rwa [hd]⟩, hd⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  rw [offsetNorm, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  refine inv_mul_cancel₀ fun h => hn.ne' ?_
  rw [offsetNorm, h, Real.sqrt_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {β : E → Coord} {p₀ : E}

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- A map into the domain of a chart lifts to the blow-up of another one, once the offset of its
values from the axis is a function `r ≥ 0` times an offset `w` other than zero. -/
theorem exists_lift_of_smul_eq (hβ : ContDiff ℝ ∞ β) (hβS : MapsTo β S (domain φ))
    {T : Coord → Coord} {V : Set Coord} (hT : ContDiff ℝ ∞ T) (hV : IsOpen V) (hpV : β p₀ ∈ V)
    (hTe : ∀ z ∈ V, 0 ≤ z 3 →
      (z ∈ domain φ ∧ param φ z ∈ ψ.source) ∧ T z = coords ψ (param φ z)) {r : E → ℝ}
    {w : E → Fin 3 → ℝ} (hr : ContDiff ℝ ∞ r) (hw : ContDiff ℝ ∞ w) (hw₀ : w p₀ ≠ 0)
    (hev : ∀ᶠ p in 𝓝[S] p₀, 0 ≤ r p ∧ 0 ≤ w p 2 ∧ r p • w p = Fin.tail (T (β p))) :
    ∃ (τ : E → ℝ × ℝ × (Fin 3 → ℝ)) (U : Set E), IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧
      ∀ p ∈ U ∩ S, param φ (β p) ∈ ψ.source ∧ τ p ∈ knotBlowUp ψ ∧
        knotBlowDown (τ p) = coords ψ (param φ (β p)) := by
  obtain ⟨U, hU, hpU, hUe⟩ := mem_nhdsWithin.1 hev
  refine ⟨fun p => (T (β p) 0, r p * offsetNorm (w p), (offsetNorm (w p))⁻¹ • w p),
    U ∩ (β ⁻¹' V ∩ {p | w p ≠ 0}), hU.inter ((hV.preimage hβ.continuous).inter
      (isOpen_ne_fun hw.continuous continuous_const)), ⟨hpU, hpV, hw₀⟩, fun p hp => ?_,
    fun p hp => ?_⟩
  · have hn : ContDiffAt ℝ ∞ (fun p => offsetNorm (w p)) p :=
      (contDiffAt_offsetNorm hp.2.2).comp p hw.contDiffAt
    exact (((contDiff_apply ℝ ℝ (0 : Fin 4)).comp (hT.comp hβ)).contDiffAt.prodMk
      ((hr.contDiffAt.mul hn).prodMk ((hn.inv (offsetNorm_pos hp.2.2).ne').smul
        hw.contDiffAt))).contDiffWithinAt
  · obtain ⟨⟨hpφ, hpψ⟩, e⟩ := hTe _ hp.1.2.1 (nonneg_of_mem_domain (hβS hp.2))
    obtain ⟨h0, h2, h3⟩ := hUe ⟨hp.1.1, hp.2⟩
    have e' : (Fin.cons (T (β p) 0) (r p • w p) : Coord) = coords ψ (param φ (β p)) := by
      rw [h3, ← e]
      exact Fin.cons_self_tail _
    obtain ⟨h4, h5⟩ := mem_knotBlowUp_of_ne_zero (ψ := ψ) hp.1.2.2 h2 h0
      (e' ▸ coords_mem_domain hpψ)
    exact ⟨hpψ, h4, h5.trans e'⟩

/-- Away from the axis every map lifts. -/
theorem exists_lift_of_tail_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hβ : ContDiff ℝ ∞ β)
    (hβS : MapsTo β S (domain φ)) (hp₀ : p₀ ∈ S) (hs : param φ (β p₀) ∈ ψ.source)
    (h0 : Fin.tail (coords ψ (param φ (β p₀))) ≠ 0) :
    ∃ (τ : E → ℝ × ℝ × (Fin 3 → ℝ)) (U : Set E), IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧
      ∀ p ∈ U ∩ S, param φ (β p) ∈ ψ.source ∧ τ p ∈ knotBlowUp ψ ∧
        knotBlowDown (τ p) = coords ψ (param φ (β p)) := by
  obtain ⟨T, V, hT, hV, hzV, hTe⟩ := exists_contDiff_eq_change hφ hψ (hβS hp₀) hs
  refine exists_lift_of_smul_eq hβ hβS hT hV hzV hTe (r := fun _ => 1)
    (w := fun p => Fin.tail (T (β p))) contDiff_const
    (contDiff_pi.2 fun a : Fin 3 => (contDiff_apply ℝ ℝ a.succ).comp (hT.comp hβ)) ?_ ?_
  · rwa [(hTe _ hzV (nonneg_of_mem_domain (hβS hp₀))).2]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hV.preimage hβ.continuous).mem_nhds hzV)] with p hp hpV
    obtain ⟨⟨-, hpψ⟩, e⟩ := hTe _ hpV (nonneg_of_mem_domain (hβS hp))
    refine ⟨zero_le_one, ?_, one_smul _ _⟩
    show 0 ≤ T (β p) 3
    rw [e]
    exact nonneg_of_mem_domain (coords_mem_domain hpψ)

/-- **The lift.**  Let two charts have the same axis where both are defined.  Near every point of
the blow-up of the first one there is a smooth map to the blow-up of the other one over the change
of coordinates. -/
theorem exists_blowUpLift (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hax : ∀ z ∈ domain φ, param φ z ∈ ψ.source →
      (Fin.tail (coords ψ (param φ z)) = 0 ↔ Fin.tail z = 0))
    {p₀ : ℝ × ℝ × (Fin 3 → ℝ)} (hp₀ : p₀ ∈ knotBlowUp φ)
    (hs : param φ (knotBlowDown p₀) ∈ ψ.source) :
    ∃ (τ : ℝ × ℝ × (Fin 3 → ℝ) → ℝ × ℝ × (Fin 3 → ℝ)) (U : Set (ℝ × ℝ × (Fin 3 → ℝ))),
      IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ ∀ p ∈ U ∩ knotBlowUp φ,
        param φ (knotBlowDown p) ∈ ψ.source ∧ τ p ∈ knotBlowUp ψ ∧
          knotBlowDown (τ p) = coords ψ (param φ (knotBlowDown p)) := by
  have hβ : ContDiff ℝ ∞ knotBlowDown := by
    refine contDiff_pi.2 fun μ => ?_
    fin_cases μ <;> simp [knotBlowDown] <;> fun_prop
  have hβS : MapsTo knotBlowDown (knotBlowUp φ) (domain φ) := fun p hp => hp.2.2.2
  have htail : ∀ p : ℝ × ℝ × (Fin 3 → ℝ), Fin.tail (knotBlowDown p) = p.2.1 • p.2.2 := fun p =>
    funext fun a => by fin_cases a <;> rfl
  have hω : p₀.2.2 ≠ 0 := fun h => by simpa [h] using hp₀.2.1
  by_cases hR : p₀.2.1 = 0
  swap
  · refine exists_lift_of_tail_ne_zero hφ hψ hβ hβS hp₀ hs fun h => ?_
    rw [hax _ hp₀.2.2.2 hs, htail] at h
    exact (smul_ne_zero hR hω) h
  obtain ⟨T, V, hT, hV, hzV, hTe⟩ := exists_contDiff_eq_change hφ hψ hp₀.2.2.2 hs
  set f : Coord → Fin 3 → ℝ := fun z => Fin.tail (T z)
  have hfs : ContDiff ℝ ∞ f := contDiff_pi.2 fun a => (contDiff_apply ℝ ℝ a.succ).comp hT
  obtain ⟨H, Q, hH, hQ, hQ₀, hHe, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun q : Coord × Coord => f q.2) (a := knotBlowDown p₀)
    (.of_forall fun q => (hfs.comp contDiff_snd).contDiffAt)
  -- the foot on the axis and the direction of a point
  set foot : ℝ × ℝ × (Fin 3 → ℝ) → Coord := fun p => Fin.cons p.1 0
  set dir : ℝ × ℝ × (Fin 3 → ℝ) → Coord := fun p => Fin.cons 0 p.2.2
  have hfoot : ContDiff ℝ ∞ foot :=
    contDiff_pi.2 (Fin.cases contDiff_fst fun a => contDiff_const)
  have hdir : ContDiff ℝ ∞ dir := contDiff_pi.2
    (Fin.cases contDiff_const fun a => (contDiff_apply ℝ ℝ a).comp contDiff_snd.snd)
  have hsum : ∀ p, foot p + p.2.1 • dir p = knotBlowDown p := fun p => funext <|
    Fin.cases (by simp [foot, dir, knotBlowDown]) fun a =>
      (zero_add (p.2.1 * p.2.2 a)).trans (congrFun (htail p) a).symm
  have hfoot₀ : foot p₀ = knotBlowDown p₀ := by rw [← hsum, hR, zero_smul, add_zero]
  have hw : ContDiff ℝ ∞ fun p => H (foot p, p.2.1, dir p) :=
    hH.comp (hfoot.prodMk (contDiff_snd.fst.prodMk hdir))
  set N : Set (ℝ × ℝ × (Fin 3 → ℝ)) := {p | knotBlowDown p ∈ V ∧ foot p ∈ V ∧
    (foot p, foot p) ∈ Q ∧ (foot p, knotBlowDown p) ∈ Q}
  have hN : IsOpen N := (hV.preimage hβ.continuous).inter ((hV.preimage hfoot.continuous).inter
    ((hQ.preimage (hfoot.continuous.prodMk hfoot.continuous)).inter
      (hQ.preimage (hfoot.continuous.prodMk hβ.continuous))))
  have hpN : p₀ ∈ N := ⟨hzV, by rwa [hfoot₀], by rwa [hfoot₀], by rwa [hfoot₀]⟩
  have key : ∀ p ∈ N, 0 ≤ knotBlowDown p 3 →
      p.2.1 • H (foot p, p.2.1, dir p) = f (knotBlowDown p) ∧ 0 ≤ f (knotBlowDown p) 2 := by
    intro p hp h3
    obtain ⟨⟨-, hpψ⟩, e⟩ := hTe _ hp.1 h3
    obtain ⟨⟨h4, h5⟩, e'⟩ := hTe (foot p) hp.2.1 le_rfl
    have h0 : f (foot p) = 0 := (congrArg Fin.tail e').trans ((hax _ h4 h5).2 rfl)
    refine ⟨?_, ?_⟩
    · have := hHe (foot p) p.2.1 (dir p) hp.2.2.1 (by rw [hsum]; exact hp.2.2.2)
      rwa [hsum, h0, sub_zero] at this
    · show 0 ≤ T (knotBlowDown p) 3
      rw [e]
      exact nonneg_of_mem_domain (coords_mem_domain hpψ)
  refine exists_lift_of_smul_eq hβ hβS hT hV hzV hTe (r := fun p => p.2.1) contDiff_snd.fst hw
    (fun h => ?_) ?_
  · -- the axis and the direction would both be mapped to the axis
    have hinj := fderiv_change_injective hφ hψ hp₀.2.2.2 hs hT hV hzV hTe
    set L := fderiv ℝ T (knotBlowDown p₀)
    have hLf : ∀ v, fderiv ℝ f (knotBlowDown p₀) v = Fin.tail (L v) := fun v => by
      rw [(hasFDerivAt_pi'.2 fun a => ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => ℝ) a.succ).hasFDerivAt.comp (knotBlowDown p₀)
          (hT.differentiable (by simp) _).hasFDerivAt) : HasFDerivAt f
            (ContinuousLinearMap.pi fun a => (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin 4 => ℝ) a.succ).comp L) (knotBlowDown p₀)).fderiv]
      rfl
    change H (foot p₀, p₀.2.1, dir p₀) = 0 at h
    rw [hR, hH0 _ _ hpN.2.2.1, hfoot₀, hLf] at h
    set e₀ : Coord := Fin.cons 1 0
    have h2 : Fin.tail (L e₀) = 0 := by
      have hline : ∀ t : ℝ, knotBlowDown p₀ + t • e₀ = foot (p₀.1 + t, p₀.2) := fun t => by
        rw [← hfoot₀]
        funext μ
        refine Fin.cases ?_ (fun a => ?_) μ <;> simp [foot, e₀]
      have hcont : Continuous fun t : ℝ => foot (p₀.1 + t, p₀.2) :=
        hfoot.continuous.comp (by fun_prop)
      rw [← hLf]
      refine ((hfs.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt e₀).unique
        ((hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [(hV.preimage hcont).mem_nhds (x := 0) (by
        rw [mem_preimage, add_zero]; exact hpN.2.1)] with t ht
      obtain ⟨⟨h4, h5⟩, e⟩ := hTe _ ht le_rfl
      rw [hline]
      exact (congrArg Fin.tail e).trans ((hax _ h4 h5).2 rfl)
    have h3 : L e₀ 0 • dir p₀ - L (dir p₀) 0 • e₀ = 0 := hinj <| by
      rw [map_sub, map_smul, map_smul, map_zero, ← Fin.cons_self_tail (L (dir p₀)),
        ← Fin.cons_self_tail (L e₀), h, h2]
      funext μ
      refine Fin.cases ?_ (fun a => ?_) μ <;> simp [mul_comm]
    have h4 : L e₀ 0 = 0 := by
      have : L e₀ 0 • p₀.2.2 = 0 := by
        funext a
        simpa [dir, e₀] using congrFun h3 a.succ
      exact (smul_eq_zero.1 this).resolve_right hω
    have h5 : e₀ = 0 := hinj <| by
      rw [map_zero, ← Fin.cons_self_tail (L e₀), h2, h4]
      funext μ
      exact Fin.cases rfl (fun _ => rfl) μ
    exact one_ne_zero (congrFun h5 0)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hpN)] with p hp hpN
    refine ⟨hp.1, ?_, (key p hpN (nonneg_of_mem_domain hp.2.2.2)).1⟩
    have hc : Continuous fun t : ℝ => (p.1, p.2.1 + t, p.2.2) := by fun_prop
    have hlim := (((continuous_apply (2 : Fin 3)).comp hw.continuous).comp hc).tendsto' 0 _ rfl
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [Function.comp_apply, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds ((hN.preimage hc).mem_nhds
      (show (p.1, p.2.1 + 0, p.2.2) ∈ N by rwa [add_zero])), self_mem_nhdsWithin]
      with t htN (ht : 0 < t)
    have hpos : 0 < p.2.1 + t := add_pos_of_nonneg_of_pos hp.1 ht
    obtain ⟨h1, h2⟩ := key _ htN (mul_nonneg hpos.le hp.2.2.1)
    rw [← h1] at h2
    exact nonneg_of_mul_nonneg_right h2 hpos

end ComparisonTheorems.IteratedEdge

end
