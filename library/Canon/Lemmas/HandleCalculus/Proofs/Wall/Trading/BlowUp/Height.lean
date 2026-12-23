/-
The height and the cut on a blown-up manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Box
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Orbits
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# The height and the cut on a blown-up manifold

In the chart the height and the cut are one affine function, so along the blended field both rise
except at the centre of the first chart upstairs, where the height has index two.  Off the chart
nothing changes.

## Main results

* `HandleCalculus.Wall.BlowUp.rate_pos`: the rise in the chart.
* `HandleCalculus.Wall.BlowUp.isLinearZero_saddle`: the new saddle.
* `HandleCalculus.Wall.BlowUp.isPseudoGradient_blowUp`: the lifted field and cut.
* `HandleCalculus.Wall.BlowUp.exists_isLinearZero_blowUp`: all zeros upstairs are linear.
-/

open Set Function Filter Topology Canon Canon.FlowHandle
open Kirby (toR4)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall.BlowUp

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace P] [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P]
  {Ψ : C2 → M} {π : P → M} {bA bB : C2 → P} {X : M → E4} {Y : P → E4}
  {f h : M → ℝ} {Γ : E3 → M} {x₀ : E3} {δ η : ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function affine in the chart, differentiated through it. -/
theorem differential_affine (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) {g : M → ℝ}
    (hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) {C : ℝ}
    (hg : ∀ q : C2, ‖q‖ < 4 → g (Ψ q) = C + δ * (q.2.re + 1)) {q : C2} (hq : ‖q‖ < 4) (v : C2) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) g (Ψ q) (differential 𝓘(ℝ, C2) (𝓡 4) Ψ q v) = δ * v.2.re := by
  have h1 := mfderiv_comp q (hgs.mdifferentiableAt (x := Ψ q) (by simp))
    ((hΨ.localDiffeo q).mdifferentiableAt (by simp))
  have hev : g ∘ Ψ =ᶠ[𝓝 q] fun q => C + δ * (q.2.re + 1) :=
    eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hq) hg
  have hd : HasFDerivAt (fun q : C2 => C + δ * (q.2.re + 1))
      (δ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    (((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.add_const (1 : ℝ)).const_mul
      δ).const_add C
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hd.fderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm

omit [IsManifold (𝓡 4) ∞ M] in
/-- The field rises in the chart. -/
theorem differential_field_pos (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hδ : 0 < δ) {g : M → ℝ}
    (hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) {C : ℝ}
    (hg : ∀ q : C2, ‖q‖ < 4 → g (Ψ q) = C + δ * (q.2.re + 1)) {q : C2} (hq : ‖q‖ < 4) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g (Ψ q) (X (Ψ q)) := by
  obtain ⟨ρ, hρ, e⟩ := hΨ.vertical q hq
  have h1 := differential_affine hΨ hgs hg hq ((0 : ℂ), (1 : ℂ))
  rw [show differential 𝓘(ℝ, C2) (𝓡 4) Ψ q ((0 : ℂ), (1 : ℂ)) = ρ • X (Ψ q) from e, map_smul,
    smul_eq_mul, Complex.one_re, mul_one] at h1
  by_contra! h0
  nlinarith

omit [IsManifold (𝓡 4) ∞ M] in
/-- The field does not vanish in the chart. -/
theorem field_ne_zero_of_chart (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) {q : C2} (hq : ‖q‖ < 4) :
    X (Ψ q) ≠ 0 := fun h0 => by
  obtain ⟨ρ, -, e⟩ := hΨ.vertical q hq
  rw [h0, smul_zero] at e
  have := ((hΨ.localDiffeo q).mfderivToContinuousLinearEquiv (by simp)).injective
    (e.trans (map_zero (mfderiv 𝓘(ℝ, C2) (𝓡 4) Ψ q)).symm)
  exact one_ne_zero (show (1 : ℂ) = 0 from (Prod.ext_iff.1 this).2)

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The rise in the chart**, off the new saddle. -/
theorem rate_pos (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hδ : 0 < δ)
    (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y) {g : M → ℝ}
    (hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) {C : ℝ}
    (hg : ∀ q : C2, ‖q‖ < 4 → g (Ψ q) = C + δ * (q.2.re + 1)) {p : P}
    (hp : π p ∈ Ψ '' {q | rad q < 9}) (hne : p ≠ bB 0) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (g ∘ π) p (Y p) := by
  have hgπ : ∀ x, ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (g ∘ π) x v =
      differential (𝓡 4) 𝓘(ℝ, ℝ) g (π x) (differential (𝓡 4) (𝓡 4) π x v) := fun x v =>
    DFunLike.congr_fun (mfderiv_comp x (hgs.mdifferentiableAt (by simp))
      (hbl.contMDiff.mdifferentiableAt (by simp))) v
  obtain ⟨q, hq, e⟩ := hp
  have hq4 := norm_lt_of_rad_lt hq
  rcases eq_or_ne q 0 with rfl | hq0
  · have hcase : ∀ {β c : C2 → C2} {b : C2 → P}, IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ b →
        ContDiff ℝ ∞ c → (∀ q, π (b q) = Ψ (c q)) →
        (∀ q, rad (c q) ≤ 8 → Y (b q) = mfderiv 𝓘(ℝ, C2) (𝓡 4) b q (β q)) →
        ∀ a, b a = p → 0 < (fderiv ℝ c a (β a)).2.re →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (g ∘ π) p (Y p) := by
      intro β c b hb hc hcomm hlift a ha hpos
      subst ha
      have hca : c a = 0 := hΨ.injective ((hcomm a).symm.trans e.symm)
      have h2 := mfderiv_comp a (hbl.contMDiff.mdifferentiableAt (x := b a) (by simp))
        ((hb a).mdifferentiableAt (by simp))
      rw [show π ∘ b = Ψ ∘ c from funext hcomm,
        mfderiv_comp a ((hΨ.localDiffeo _).mdifferentiableAt (by simp))
          (hc.contMDiff.mdifferentiable (by simp) a), mfderiv_eq_fderiv] at h2
      rw [hgπ, hlift a (by simp [hca, rad]), hcomm a]
      have h3 : differential (𝓡 4) (𝓡 4) π (b a) (mfderiv 𝓘(ℝ, C2) (𝓡 4) b a (β a)) =
          differential 𝓘(ℝ, C2) (𝓡 4) Ψ (c a) (fderiv ℝ c a (β a)) :=
        (DFunLike.congr_fun h2 (β a)).symm
      rw [h3, differential_affine hΨ hgs hg (by simp [hca])]
      exact mul_pos hδ hpos
    rcases hbl.cover (show π p ∈ range Ψ from ⟨0, e⟩) with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine hcase (β := liftA) hbl.localA contDiff_collapse.1 hbl.commA hY.liftA a ha ?_
      rw [fderiv_collapseA]
      exact height_liftA_pos a
    · refine hcase (β := liftB) hbl.localB contDiff_collapse.2 hbl.commB hY.liftB a ha ?_
      rw [fderiv_collapseB]
      exact height_liftB_pos fun h0 => hne (ha.symm.trans (congrArg bB h0))
  · rw [hgπ, hY.push_chart p q hq0 e.symm, ← e, map_add, map_smul, map_smul,
      differential_affine hΨ hgs hg hq4, smul_eq_mul, smul_eq_mul]
    have hX0 := differential_field_pos hΨ hδ hgs hg hq4
    have hr : 0 < δ * (field q).2.re := mul_pos hδ (by simpa [field] using rise_pos hq0)
    obtain ⟨hw0, hw1⟩ := weight_mem q
    rcases hw1.eq_or_lt with h1 | h1
    · rw [h1, sub_self, zero_mul, zero_add, one_mul]
      exact hr
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hX0) (mul_nonneg hw0 hr.le)

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The new saddle** is a linear zero and a non-degenerate critical point of the height. -/
theorem isLinearZero_saddle (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hδ : 0 < δ) (hbl : IsBlowUpAt Ψ π bA bB)
    (hY : IsBlowUpField X Ψ π bA bB Y) :
    IsLinearZero Y (bB 0) 2 ∧ IsNondegenerateCriticalPoint (𝓡 4) (f ∘ π) (bB 0) := by
  set c : ℝ := Real.sqrt (δ / 1024)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = δ / 1024 := Real.sq_sqrt (by positivity)
  let E : E4 ≃L[ℝ] C2 := (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')⁻¹).trans
    (toR4.symm.trans saddle)
  let lin : E4 → E4 := fun x => WithLp.toLp 2 fun l => morseSign 2 l * x l
  have hE : ∀ x, E x = saddle (toR4.symm (c⁻¹ • x)) := fun x => rfl
  have hlin : ∀ x, E (lin x) = saddle (-(toR4.symm (c⁻¹ • x)).1, (toR4.symm (c⁻¹ • x)).2) :=
    fun x => by
      rw [hE]
      refine congrArg saddle ?_
      simp only [Kirby.toR4_symm_apply]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [lin, morseSign]
  set U : Set E4 := {x | toR4.symm (c⁻¹ • x) ∈ (boxDomain : Set C2)}
  have hU : IsOpen U := by
    have hcont : Continuous fun x : E4 => toR4.symm (c⁻¹ • x) :=
      toR4.symm.continuous.comp (continuous_id.const_smul c⁻¹)
    exact (isOpen_lt (continuous_fst.comp hcont).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp hcont).norm continuous_const)
  have h0U : (0 : E4) ∈ U := by simp [U, boxDomain]
  set g : E4 → P := bB ∘ E
  have hgl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g 0 :=
    (E.toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 4) (P := P) (g := bB)
      (hg := hbl.localB (E 0))
  have hg0 : g 0 = bB 0 := by simp [g]
  obtain ⟨Φ, h0Φ, hΦ⟩ := hgl
  set χ := (Φ.toOpenPartialHomeomorph.restrOpen U hU).symm
  have hsrc : ∀ y ∈ χ.source, χ y ∈ Φ.source ∧ χ y ∈ U ∧ g (χ y) = y := fun y hy => by
    have h1 := χ.map_source hy
    exact ⟨h1.1, h1.2, (hΦ h1.1).trans (χ.left_inv hy)⟩
  have hmem : bB 0 ∈ χ.source ∧ χ (bB 0) = 0 := by
    have h1 : (0 : E4) ∈ (Φ.toOpenPartialHomeomorph.restrOpen U hU).source := ⟨h0Φ, h0U⟩
    have h2 : bB 0 = (Φ.toOpenPartialHomeomorph.restrOpen U hU) 0 := hg0.symm.trans (hΦ h0Φ)
    rw [h2]
    exact ⟨(Φ.toOpenPartialHomeomorph.restrOpen U hU).map_source h1,
      (Φ.toOpenPartialHomeomorph.restrOpen U hU).left_inv h1⟩
  have hatlas : χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ P :=
    χ.mem_maximalAtlas_of_contMDiffOn
      (Φ.symm.contMDiffOn.mono fun y hy => (hsrc y hy).2.2 ▸ (hΦ (hsrc y hy).1).symm ▸
        Φ.map_source (hsrc y hy).1)
      (Φ.contMDiffOn.mono fun x hx => hx.1)
  have hfield : ∀ x ∈ U, Y (g x) = differential (𝓡 4) (𝓡 4) g x (lin x) := fun x hx => by
    obtain ⟨h1, h2⟩ := saddle_small hx
    have hd : mfderiv (𝓡 4) (𝓡 4) g x =
        (mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (E x)).comp (mfderiv (𝓡 4) 𝓘(ℝ, C2) E x) :=
      mfderiv_comp x ((hbl.localB _).mdifferentiableAt (by simp))
        E.differentiableAt.mdifferentiableAt
    rw [show g x = bB (E x) from rfl,
      hY.liftB (E x) (by rw [hE]; exact rad_collapseB_saddle hx)]
    refine Eq.trans ?_ (DFunLike.congr_fun hd (lin x)).symm
    show _ = mfderiv 𝓘(ℝ, C2) (𝓡 4) bB (E x) (mfderiv (𝓡 4) 𝓘(ℝ, C2) E x (lin x))
    congr 1
    rw [mfderiv_eq_fderiv, E.fderiv]
    show liftB (E x) = E (lin x)
    rw [hlin, hE, liftB_saddle (by linarith) (by linarith)]
  refine ⟨⟨by norm_num, χ, hatlas, hmem.1, hmem.2, fun y hy l => ?_⟩, ?_⟩
  · obtain ⟨hxΦ, hxU, hxy⟩ := hsrc y hy
    have hev : χ ∘ g =ᶠ[𝓝 (χ y)] id := by
      filter_upwards [(Φ.open_source.inter hU).mem_nhds ⟨hxΦ, hxU⟩] with z hz
      show χ (g z) = z
      rw [hΦ hz.1]
      exact (Φ.toOpenPartialHomeomorph.restrOpen U hU).left_inv ⟨hz.1, hz.2⟩
    have hd : (differential (𝓡 4) (𝓡 4) χ (g (χ y))).comp
        (differential (𝓡 4) (𝓡 4) g (χ y)) = ContinuousLinearMap.id ℝ E4 := by
      refine Eq.trans ?_ ((hev.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)).trans mfderiv_id)
      refine (mfderiv_comp (χ y) ?_ ?_).symm
      · exact ((contMDiffOn_of_mem_maximalAtlas hatlas).contMDiffAt
          (χ.open_source.mem_nhds (hxy.symm ▸ hy))).mdifferentiableAt (by simp)
      · exact IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φ, hxΦ, hΦ⟩ (by simp)
    conv_lhs => rw [← hxy, hfield _ hxU]
    exact congrArg (fun v : E4 => v l) (DFunLike.congr_fun hd (lin (χ y)))
  · refine IsMorseChart.isNondegenerateCriticalPoint (i := 2) (φ := χ)
      ⟨hatlas, hmem.1, hmem.2, fun y hy => ?_⟩
      (((hf.comp hbl.contMDiff).contMDiffAt).of_le (WithTop.coe_le_coe.2 le_top))
    obtain ⟨-, hxU, hxy⟩ := hsrc y hy
    have hv : ∀ x ∈ U, f (π (g x)) =
        f (Γ x₀) + δ * ((collapseB (saddle (toR4.symm (c⁻¹ • x)))).2.re + 1) := fun x hx => by
      rw [show g x = bB (E x) from rfl, hE, hbl.commB, hΨ.height_eq _
        (norm_lt_of_rad_lt ((rad_collapseB_saddle hx).trans_lt (by norm_num)))]
    show f (π y) = f (π (bB 0)) + _
    conv_lhs => rw [← hxy]
    rw [← hg0, hv _ hxU, hv _ h0U, collapseB_saddle, collapseB_saddle]
    simp [Fin.sum_univ_four, morseSign, Kirby.toR4_symm_apply, Complex.normSq_apply]
    field_simp
    rw [hc2]
    ring

variable [T2Space M]

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A zero upstairs is the saddle or is over a zero off the chart. -/
theorem zero_cases (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hδ : 0 < δ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hbl : IsBlowUpAt Ψ π bA bB)
    (hY : IsBlowUpField X Ψ π bA bB Y) {p : P} (hp : Y p = 0) (hne : p ≠ bB 0) :
    π p ∉ Ψ '' {q | rad q < 9} ∧ X (π p) = 0 := by
  have hout : π p ∉ Ψ '' {q | rad q < 9} := fun hin => by
    have := rate_pos hΨ hδ hbl hY hf (C := f (Γ x₀)) hΨ.height_eq hin hne
    rw [hp, map_zero] at this
    exact lt_irrefl _ this
  exact ⟨hout, by rw [← hY.push_off p hout, hp, map_zero]⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near a point over a zero outside, the field upstairs covers the one downstairs. -/
theorem exists_open_push_off (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ)
    (hY : IsBlowUpField X Ψ π bA bB Y) (hπ : Continuous π) {p : P}
    (hout : π p ∉ Ψ '' {q | rad q < 9}) (hX0 : X (π p) = 0) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U,
      differential (𝓡 4) (𝓡 4) π x (Y x) = X (π x) := by
  have hK : IsClosed (Ψ '' {q | rad q ≤ 9}) := by
    refine (IsCompact.image ?_ hΨ.localDiffeo.contMDiff.continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_rad continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : C2)) (r := 3)).subset fun q (hq : rad q ≤ 9) => ?_)
    rw [rad, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  refine ⟨π ⁻¹' (Ψ '' {q | rad q ≤ 9})ᶜ, hK.isOpen_compl.preimage hπ, ?_, fun x hx =>
    hY.push_off x fun ⟨q, hq, e⟩ => hx ⟨q, le_of_lt (show rad q < 9 from hq), e⟩⟩
  rintro ⟨q, hq, e⟩
  rcases (show rad q ≤ 9 from hq).lt_or_eq with h9 | h9
  · exact hout ⟨q, h9, e⟩
  · refine field_ne_zero_of_chart hΨ ?_ (e ▸ hX0)
    rw [rad, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h9
    rw [Prod.norm_def, max_lt_iff]
    constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]

/-- A zero upstairs over a zero outside has its index. -/
theorem isLinearZero_push_iff (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hbl : IsBlowUpAt Ψ π bA bB)
    (hY : IsBlowUpField X Ψ π bA bB Y) {p : P}
    (hout : π p ∉ Ψ '' {q | rad q < 9}) (hX0 : X (π p) = 0) (i : ℕ) :
    IsLinearZero Y p i ↔ IsLinearZero X (π p) i := by
  have hne : π p ≠ Ψ 0 := fun e => hout ⟨0, by simp [rad], e.symm⟩
  obtain ⟨U, hU, hpU, hUY⟩ := exists_open_push_off hΨ hY hbl.contMDiff.continuous hout hX0
  obtain ⟨Φ, hpΦ, hΦ⟩ := hbl.localOff p hne
  have hpt : π p ∈ Φ.target := (hΦ hpΦ).symm ▸ Φ.map_source hpΦ
  have hback : Φ.symm (π p) = p := by rw [hΦ hpΦ]; exact Φ.left_inv hpΦ
  refine ⟨fun hi => hi.map hU hpU ⟨Φ, hpΦ, hΦ⟩ fun x hx => (hUY x hx).symm, fun hi => ?_⟩
  have hres := hi.map (U := Φ.target ∩ Φ.symm ⁻¹' (U ∩ {x | π x ≠ Ψ 0}))
    (Y := Y) (e := Φ.symm)
    (Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target
      (hU.inter (isOpen_ne_fun hbl.contMDiff.continuous continuous_const)))
    ⟨hpt, by rw [mem_preimage, hback]; exact ⟨hpU, hne⟩⟩ ⟨Φ.symm, hpt, fun _ _ => rfl⟩
    fun y hy => ?_
  · rwa [hback] at hres
  obtain ⟨hyt, hyU, hyne⟩ := hy
  have hπy : π (Φ.symm y) = y := (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)
  refine ((hbl.localOff _ hyne).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (hUY _ hyU).trans ?_
  have hev : π ∘ Φ.symm =ᶠ[𝓝 y] id := eventually_of_mem (Φ.open_target.mem_nhds hyt)
    fun z hz => (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  have h2 := mfderiv_comp y (hbl.contMDiff.mdifferentiableAt (x := Φ.symm y) (by simp))
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hyt)).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_id] at h2
  rw [hπy]
  exact DFunLike.congr_fun h2 (X y)

variable [T2Space P]

omit [T2Space P] in
/-- **The height, the field and the cut upstairs.** -/
theorem isPseudoGradient_blowUp (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hh : IsFlowCut X h) (hδ : 0 < δ) (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ)
    (hbl : IsBlowUpAt Ψ π bA bB) (hY : IsBlowUpField X Ψ π bA bB Y) :
    IsMorseFunction (𝓡 4) (f ∘ π) ∧ IsPseudoGradient (f ∘ π) Y ∧ IsFlowCut Y (h ∘ π) ∧
      0 < h (π (bB 0)) ∧ Y (bB 0) = 0 ∧
      ∀ p i, IsLinearZero Y p i ↔
        (p = bB 0 ∧ i = 2) ∨ (π p ∉ Ψ '' {q | rad q < 9} ∧ IsLinearZero X (π p) i) := by
  have hfπ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ∘ π) := hf.1.comp hbl.contMDiff
  obtain ⟨hlin, hnd⟩ := isLinearZero_saddle hf.1 hΨ hδ hbl hY
  have h00 : π (bB 0) = Ψ 0 := by rw [hbl.commB]; simp [collapseB, Prod.mk_zero_zero]
  have hY0 : Y (bB 0) = 0 := hlin.field_eq_zero
  have hC : ∀ q : C2, ‖q‖ < 4 → h (Ψ q) = 0 + δ * (q.2.re + 1) := fun q hq => by
    rw [zero_add, hΨ.cut_eq q hq]
  have hchain : ∀ {g : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      π x ∉ Ψ '' {q | rad q < 9} → differential (𝓡 4) 𝓘(ℝ, ℝ) (g ∘ π) x (Y x) =
        differential (𝓡 4) 𝓘(ℝ, ℝ) g (π x) (X (π x)) := fun {g} hg x hx => by
    rw [← hY.push_off x hx]
    exact DFunLike.congr_fun (mfderiv_comp x (hg.mdifferentiableAt (by simp))
      (hbl.contMDiff.mdifferentiableAt (by simp))) _
  have hcrit : ∀ x, IsCriticalPoint (𝓡 4) (f ∘ π) x → x ≠ bB 0 →
      π x ∉ Ψ '' {q | rad q < 9} ∧ IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ π x ∧
        IsCriticalPoint (𝓡 4) f (π x) := fun x hx hne => by
    have hout : π x ∉ Ψ '' {q | rad q < 9} := fun hin => by
      have := rate_pos hΨ hδ hbl hY hf.1 (C := f (Γ x₀)) hΨ.height_eq hin hne
      rw [differential, hx.2] at this
      exact lt_irrefl _ this
    have hloc := hbl.localOff x fun e => hout ⟨0, by simp [rad], e.symm⟩
    exact ⟨hout, hloc, (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hloc
      (hf.1.mdifferentiableAt (by simp))).1 hx⟩
  refine ⟨⟨hfπ, fun x hx => ?_⟩, ⟨hY.contMDiff, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hh.contMDiff.comp hbl.contMDiff, fun x hx => ?_⟩, ?_, hY0, fun p i => ⟨fun hi => ?_, ?_⟩⟩
  · rcases eq_or_ne x (bB 0) with rfl | hne
    · exact hnd
    · obtain ⟨-, hloc, hc⟩ := hcrit x hx hne
      exact (hf.2 _ hc).comp_isLocalDiffeomorphAt hloc
  · rcases eq_or_ne x (bB 0) with rfl | hne
    · exact hY0
    · obtain ⟨hout, hloc, hc⟩ := hcrit x hx hne
      refine (hloc.mfderivToContinuousLinearEquiv (by simp)).injective ?_
      refine ((hY.push_off x hout).trans (hX.eq_zero _ hc)).trans ?_
      exact (map_zero (hloc.mfderivToContinuousLinearEquiv (by simp))).symm
  · have hne : x ≠ bB 0 := fun e => hx (e ▸ hnd.2.2.1)
    by_cases hin : π x ∈ Ψ '' {q | rad q < 9}
    · exact rate_pos hΨ hδ hbl hY hf.1 (C := f (Γ x₀)) hΨ.height_eq hin hne
    · rw [hchain hf.1 x hin]
      refine hX.pos _ fun hc => hx ?_
      exact (isCriticalPoint_comp_isLocalDiffeomorphAt_iff
        (hbl.localOff x fun e => hin ⟨0, by simp [rad], e.symm⟩)
        (hf.1.mdifferentiableAt (by simp))).2 hc
  · by_cases hin : π x ∈ Ψ '' {q | rad q < 9}
    · refine rate_pos hΨ hδ hbl hY hh.contMDiff (C := 0) hC hin fun e => ?_
      rw [e, comp_apply, h00, hΨ.cut_eq 0 (by simp)] at hx
      simp only [Prod.snd_zero, Complex.zero_re, zero_add, mul_one] at hx
      linarith
    · rw [hchain hh.contMDiff x hin]
      exact hh.pos _ hx
  · rw [h00, hΨ.cut_eq 0 (by simp)]
    simpa using hδ
  · rcases eq_or_ne p (bB 0) with rfl | hne
    · exact .inl ⟨rfl, hi.unique hlin⟩
    · obtain ⟨hout, hX0⟩ := zero_cases hΨ hδ hf.1 hbl hY hi.field_eq_zero hne
      exact .inr ⟨hout, (isLinearZero_push_iff hΨ hbl hY hout hX0 i).1 hi⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hout, hi⟩)
    · exact hlin
    · exact (isLinearZero_push_iff hΨ hbl hY hout hi.field_eq_zero i).2 hi

omit [T2Space P] in
/-- **All zeros upstairs are linear.** -/
theorem exists_isLinearZero_blowUp (hf : IsMorseFunction (𝓡 4) f)
    (hlinX : ∀ x, X x = 0 → ∃ i, IsLinearZero X x i) (hδ : 0 < δ)
    (hΨ : IsBlowUpChart X f h Γ x₀ δ η Ψ) (hbl : IsBlowUpAt Ψ π bA bB)
    (hY : IsBlowUpField X Ψ π bA bB Y) (p : P) (hp : Y p = 0) : ∃ i, IsLinearZero Y p i := by
  rcases eq_or_ne p (bB 0) with rfl | hne
  · exact ⟨2, (isLinearZero_saddle hf.1 hΨ hδ hbl hY).1⟩
  · obtain ⟨hout, hX0⟩ := zero_cases hΨ hδ hf.1 hbl hY hp hne
    obtain ⟨i, hi⟩ := hlinX _ hX0
    exact ⟨i, (isLinearZero_push_iff hΨ hbl hY hout hX0 i).2 hi⟩

end HandleCalculus.Wall.BlowUp

end
