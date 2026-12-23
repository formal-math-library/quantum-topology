/-
The linearised operator between sections.
-/
import Canon.Lemmas.Analysis.AlternatingBilinear
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.GluedForms
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.LinearisationChange

/-!
# The linearised operator between sections

The values of the linearisation on a pair of one-forms with values in the adjoint bundle are, in
all oriented charts and all trivialisations, those of one two-form and two scalars with values
there.

## Main result

* `ComparisonTheorems.IteratedEdge.exists_sectionOperator`: that operator between sections.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Bundle Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

section Values

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {k : ℕ}

/-- A real form times an element of the algebra. -/
def formSMul (f : Coord [⋀^Fin k]→L[ℝ] ℝ) : 𝔸 →L[ℝ] Coord [⋀^Fin k]→L[ℝ] 𝔸 :=
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Coord ℝ 𝔸 (Fin k)).flip f).comp
    (ContinuousLinearMap.smulRightL ℝ ℝ 𝔸 (ContinuousLinearMap.id ℝ ℝ))

/-- Its value on vectors is the value of the real form times the element. -/
theorem formSMul_apply (f : Coord [⋀^Fin k]→L[ℝ] ℝ) (X : 𝔸) (v : Fin k → Coord) :
    formSMul f X v = f v • X := by
  simp [formSMul]

/-- Half the form `dx^κ ∧ dx^l`. -/
def coordForm (κ l : Fin 4) : Coord [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousLinearMap.toTwoForm
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) κ).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l))

/-- The two-form with given components. -/
def twoForm (s : Fin 4 → Fin 4 → 𝔸) : Coord [⋀^Fin 2]→L[ℝ] 𝔸 :=
  ∑ κ, ∑ l, formSMul (coordForm κ l) (s κ l)

/-- Its value on two vectors is the antisymmetrised sum of the components. -/
theorem twoForm_apply (s : Fin 4 → Fin 4 → 𝔸) (v : Fin 2 → Coord) :
    twoForm s v = ∑ κ, ∑ l, (2⁻¹ * (v 0 κ * v 1 l - v 1 κ * v 0 l)) • s κ l := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp [twoForm, coordForm, formSMul_apply, ContinuousLinearMap.toTwoForm_apply_pair,
    ContinuousAlternatingMap.sum_apply]

/-- Its values on the coordinate frame. -/
theorem twoForm_single {s : Fin 4 → Fin 4 → 𝔸} (hs : ∀ μ ν, s ν μ = -s μ ν) (μ ν : Fin 4) :
    twoForm s ![Pi.single μ 1, Pi.single ν 1] = s μ ν := by
  rw [twoForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, sub_smul, Finset.sum_sub_distrib,
    Pi.single_apply]
  simp [hs μ ν, ← add_smul]
  norm_num

/-- The two-form with components moved by a Jacobian is the pulled back one. -/
theorem twoForm_pullTwo (L : Coord →L[ℝ] Coord) (s : Fin 4 → Fin 4 → 𝔸) :
    twoForm (pullTwo (fun μ ν => L (Pi.single μ 1) ν) s) =
      (twoForm s).compContinuousLinearMap L := by
  have hL : ∀ (w : Coord) a, L w a = ∑ κ, w κ * L (Pi.single κ 1) a := fun w a => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum, Finset.sum_apply]
    simp
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, twoForm_apply, twoForm_apply]
  simp only [pullTwo, Finset.smul_sum, smul_smul, Function.comp_apply, hL (v 0), hL (v 1)]
  rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg (· • s a b) ?_
  ring

/-- The form of smooth components is smooth. -/
theorem contDiffOn_twoForm {s : Coord → Fin 4 → Fin 4 → 𝔸} {S : Set Coord}
    (hs : ∀ κ l, ContDiffOn ℝ ∞ (fun x => s x κ l) S) :
    ContDiffOn ℝ ∞ (fun x => twoForm (s x)) S :=
  ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ =>
    (formSMul (𝔸 := 𝔸) (coordForm κ l)).contDiff.comp_contDiffOn (hs κ l)

/-- An element of the algebra as a form of degree zero. -/
def zeroForm : 𝔸 →L[ℝ] Coord [⋀^Fin 0]→L[ℝ] 𝔸 :=
  formSMul (ContinuousAlternatingMap.constOfIsEmpty ℝ Coord (Fin 0) 1)

/-- Its value is the element itself. -/
theorem zeroForm_apply (X : 𝔸) (v : Fin 0 → Coord) : zeroForm X v = X := by
  simp [zeroForm, formSMul_apply]

/-- The values of the linearisation are as smooth as its data and the jets. -/
theorem contDiffOn_jetLinearization_jet {g : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {c : Coord → Fin 4 → ℝ} {A Φ : Coord → Fin 4 → 𝔸} {j : Coord → OneJet 𝔸 × OneJet 𝔸}
    {S : Set Coord}
    (hd : ContDiffOn ℝ ∞ (fun x => Real.sqrt (g x).det) S)
    (hg : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ μ ν) S)
    (hc : ∀ ν, ContDiffOn ℝ ∞ (fun x => c x ν) S) (hA : ∀ ν, ContDiffOn ℝ ∞ (fun x => A x ν) S)
    (hΦ : ∀ ν, ContDiffOn ℝ ∞ (fun x => Φ x ν) S)
    (hj : ∀ ν, ContDiffOn ℝ ∞ (fun x => (j x).1.1 ν) S ∧ ContDiffOn ℝ ∞ (fun x => (j x).2.1 ν) S)
    (hj' : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => (j x).1.2 μ ν) S ∧
      ContDiffOn ℝ ∞ (fun x => (j x).2.2 μ ν) S) :
    (∀ μ ν, ContDiffOn ℝ ∞ (fun x => (jetLinearization (g x) (c x) (A x) (Φ x) (j x)).1 μ ν) S) ∧
      ContDiffOn ℝ ∞ (fun x => (jetLinearization (g x) (c x) (A x) (Φ x) (j x)).2.1) S ∧
      ContDiffOn ℝ ∞ (fun x => (jetLinearization (g x) (c x) (A x) (Φ x) (j x)).2.2) S := by
  have hl : ∀ {f h : Coord → 𝔸}, ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ h S →
      ContDiffOn ℝ ∞ (fun x => f x * h x - h x * f x) S := fun hf hh =>
    (hf.mul hh).sub (hh.mul hf)
  have hdiv : ∀ {i : Coord → OneJet 𝔸}, (∀ ν, ContDiffOn ℝ ∞ (fun x => (i x).1 ν) S) →
      (∀ μ ν, ContDiffOn ℝ ∞ (fun x => (i x).2 μ ν) S) →
      ContDiffOn ℝ ∞ (fun x => divergence (g x)⁻¹ (c x) (A x) (i x)) S := fun h1 h2 =>
    (ContDiffOn.sum fun ν _ => (hc ν).smul (h1 ν)).add
      (ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ =>
        (hg κ l).smul ((h2 κ l).add (hl (hA κ) (h1 l))))
  have hsum : ∀ {f : Fin 4 → Fin 4 → Coord → 𝔸}, (∀ κ l, ContDiffOn ℝ ∞ (f κ l) S) →
      ContDiffOn ℝ ∞ (fun x => ∑ κ, ∑ l, (g x)⁻¹ κ l • f κ l x) S := fun hf =>
    ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ => (hg κ l).smul (hf κ l)
  exact ⟨fun κ l => ((((((hj' κ l).1.sub (hj' l κ).1).add (hl (hA κ) (hj l).1)).sub
      (hl (hA l) (hj κ).1)).sub ((hl (hΦ κ) (hj l).2).sub (hl (hΦ l) (hj κ).2)))).add
        (contDiffOn_starTwo hd hg (fun κ l => (((hj' κ l).2.sub (hj' l κ).2).add
          (hl (hA κ) (hj l).2)).sub (hl (hA l) (hj κ).2) |>.add
            ((hl (hj κ).1 (hΦ l)).sub (hl (hj l).1 (hΦ κ)))) κ l),
    (hdiv (fun ν => (hj ν).2) fun μ ν => (hj' μ ν).2).add (hsum fun κ l => hl (hj κ).1 (hΦ l)),
    ((hdiv (fun ν => (hj ν).1) fun μ ν => (hj' μ ν).1).add
      (hsum fun κ l => hl (hΦ κ) (hj l).2)).neg⟩

end Values

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The components of a one-form with values in the adjoint bundle are smooth where `y > 0`. -/
theorem contDiffOn_component (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) (η : (interiorBundle P).adjointForms 1) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => component φ (η.1 i) z μ) (domain φ ∩ {z | 0 < z 3}) := fun _ hz =>
  (contDiffAt_component hφ hz.1 hz.2 (fun _ hx => contDiffWithinAt_formInChartB (η.2.1 i)
    (hx ▸ hi (param_mem_source hz.1))) μ).contDiffWithinAt

/-- So are those of its jets. -/
theorem contDiffOn_jet (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) (η : (interiorBundle P).adjointForms 1) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (jet (component φ (η.1 i)) z).2 μ ν) (domain φ ∩ {z | 0 < z 3}) :=
  ((contDiffOn_component hφ hi η ν).fderiv_of_isOpen (isOpen_domain_inter_pos φ) le_rfl).clm_apply
    contDiffOn_const

/-- The jets have values in the span of the Lie algebra. -/
theorem jet_mem [FiniteDimensional ℝ 𝔸] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) (η : (interiorBundle P).adjointForms 1) {z : Coord}
    (hz : z ∈ domain φ) (hz3 : 0 < z 3) :
    (∀ ν, (jet (component φ (η.1 i)) z).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      ∀ μ ν, (jet (component φ (η.1 i)) z).2 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  set V := Submodule.span ℝ (Gauge.lieAlgebra G)
  have hv : ∀ w ν, component φ (η.1 i) w ν ∈ V := fun w ν => by
    rw [component]
    split
    · exact η.2.2.1 i _ _
    · exact zero_mem _
  refine ⟨hv z, fun μ ν => ?_⟩
  obtain ⟨pr, hpr⟩ := V.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  set Q : 𝔸 →L[ℝ] 𝔸 := LinearMap.toContinuousLinearMap (V.subtype.comp pr)
  have hQ : ∀ x ∈ V, Q x = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hpr ⟨x, hx⟩)
  have hd := ((contDiffOn_component hφ hi η ν).contDiffAt ((isOpen_domain_inter_pos φ).mem_nhds
    ⟨hz, hz3⟩)).differentiableAt (by simp)
  have h := (Q.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [show Q ∘ (fun w => component φ (η.1 i) w ν) = fun w => component φ (η.1 i) w ν from
    funext fun w => hQ _ (hv w ν)] at h
  rw [show (jet (component φ (η.1 i)) z).2 μ ν = Q (fderiv ℝ (fun w => component φ (η.1 i) w ν) z
    (Pi.single μ 1)) from DFunLike.congr_fun h _]
  exact (pr _).2

/-- **The linearised operator between sections.** -/
theorem exists_sectionOperator [FiniteDimensional ℝ 𝔸] (o : Manifold.Orientation (𝓡∂ 4) W)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P) :
    ∃ D : (interiorBundle P).adjointForms 1 × (interiorBundle P).adjointForms 1 →
        (interiorBundle P).adjointForms 2 × (interiorBundle P).adjointForms 0 ×
          (interiorBundle P).adjointForms 0,
      ∀ η, ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ,
        ∀ h : param φ z ∈ interiorOpens W,
          ((fun μ ν => (D η).1.1 i ⟨param φ z, h⟩ ![frame φ z μ, frame φ z ν],
              (D η).2.1.1 i ⟨param φ z, h⟩ ![], (D η).2.2.1 i ⟨param φ z, h⟩ ![]) : Target 𝔸) =
            linearization g F φ i z
              (jet (component φ (η.1.1 i)) z, jet (component φ (η.2.1 i)) z) := by
  suffices H : ∀ η : (interiorBundle P).adjointForms 1 × (interiorBundle P).adjointForms 1, ∃ v :
      (interiorBundle P).adjointForms 2 × (interiorBundle P).adjointForms 0 ×
        (interiorBundle P).adjointForms 0,
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ,
        ∀ h : param φ z ∈ interiorOpens W,
          ((fun μ ν => v.1.1 i ⟨param φ z, h⟩ ![frame φ z μ, frame φ z ν],
              v.2.1.1 i ⟨param φ z, h⟩ ![], v.2.2.1 i ⟨param φ z, h⟩ ![]) : Target 𝔸) =
            linearization g F φ i z
              (jet (component φ (η.1.1 i)) z, jet (component φ (η.2.1 i)) z) by
    choose D hD using H
    exact ⟨D, hD⟩
  rintro ⟨a, b⟩
  set V : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι → Coord → Target 𝔸 := fun φ i z =>
    linearization g F φ i z (jet (component φ (a.1 i)) z, jet (component φ (b.1 i)) z) with hVdef
  have hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX Y hY => by
    induction hX using Submodule.span_induction with
    | mem X hX => exact Gauge.bracket_mem_span_lieAlgebra hX hY
    | zero => simp
    | add X X' _ _ h h' =>
      rw [show (X + X') * Y - Y * (X + X') = (X * Y - Y * X) + (X' * Y - Y * X') by noncomm_ring]
      exact add_mem h h'
    | smul r X _ h =>
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ r h
  -- smoothness and values
  have hsm : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      (∀ μ ν, ContDiffOn ℝ ∞ (fun z => (V φ i z).1 μ ν) (domain φ ∩ {z | 0 < z 3})) ∧
        ContDiffOn ℝ ∞ (fun z => (V φ i z).2.1) (domain φ ∩ {z | 0 < z 3}) ∧
        ContDiffOn ℝ ∞ (fun z => (V φ i z).2.2) (domain φ ∩ {z | 0 < z 3}) := fun φ hφ i hi =>
    contDiffOn_jetLinearization_jet ((contDiffOn_sqrt_det g hφ).mono inter_subset_left)
      (fun μ ν => (contDiffOn_gram_inv g hφ μ ν).mono inter_subset_left)
      (fun ν => (contDiffOn_divCoeff g hφ ν).mono inter_subset_left)
      (fun ν z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 ν).1.contDiffWithinAt)
      (fun ν z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi hz.1 hz.2 ν).2.contDiffWithinAt)
      (fun ν => ⟨contDiffOn_component hφ.1 hi a ν, contDiffOn_component hφ.1 hi b ν⟩)
      fun μ ν => ⟨contDiffOn_jet hφ.1 hi a μ ν, contDiffOn_jet hφ.1 hi b μ ν⟩
  have hval : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ,
      0 < z 3 → V φ i z ∈ equationValues G := fun φ hφ i hi z hz hz3 =>
    linearization_mem _ hlie _ _ (fun μ => (connectionIn_higgsIn_mem F φ i z μ).1)
      (fun μ => (connectionIn_higgsIn_mem F φ i z μ).2)
      (fun ν => ⟨(jet_mem hφ.1 hi a hz hz3).1 ν, (jet_mem hφ.1 hi b hz hz3).1 ν⟩)
      fun μ ν => ⟨(jet_mem hφ.1 hi a hz hz3).2 μ ν, (jet_mem hφ.1 hi b hz hz3).2 μ ν⟩
  -- the two rules of change
  have hd : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ,
      0 < z 3 → ∀ (η : (interiorBundle P).adjointForms 1) μ,
        DifferentiableAt ℝ (fun w => component φ (η.1 i) w μ) z := fun φ hφ i hi z hz hz3 η μ =>
    ((contDiffOn_component hφ.1 hi η μ).contDiffAt ((isOpen_domain_inter_pos φ).mem_nhds
      ⟨hz, hz3⟩)).differentiableAt (by simp)
  have hchart : ∀ φ ψ, IsOrientedChart o φ → IsOrientedChart o ψ → ∀ i : P.ι,
      φ.source ⊆ P.baseSet i → ψ.source ⊆ P.baseSet i → ∀ z ∈ domain φ, 0 < z 3 →
      param φ z ∈ ψ.source → V φ i z =
        pullTarget (jacobianOf (coords ψ ∘ param φ) z) (V ψ i (coords ψ (param φ z))) :=
    fun φ ψ hφ hψ i _ hi' z hz hz3 hzψ => by
      have hw := hd ψ hψ i hi' _ (coords_mem_domain hzψ)
        ((coords_param_pos_iff hφ.1 hψ.1 hz hzψ).2 hz3)
      exact linearization_chart hφ hψ hz hz3 hzψ g F i (hw a) (hw b)
  have hgauge : ∀ φ, IsOrientedChart o φ → ∀ i j : P.ι, φ.source ⊆ P.baseSet i →
      φ.source ⊆ P.baseSet j → ∀ z ∈ domain φ, 0 < z 3 → V φ j z = conjTarget
        (LinearMap.mulLeftRight ℝ (P.transition j i (param φ z), P.transition i j (param φ z)))
          (V φ i z) := fun φ hφ i j hi hj z hz hz3 =>
    linearization_gauge hφ.1 hz hz3 (hj (param_mem_source hz)) (hi (param_mem_source hz)) g F a b
      (hd φ hφ i hi z hz hz3 a) (hd φ hφ i hi z hz hz3 b)
  -- the two-form and the two scalars
  obtain ⟨τ, hτ⟩ := exists_adjointForm (P := P) o (β := fun φ i z => twoForm (V φ i z).1)
    (fun φ hφ i hi => ⟨contDiffOn_twoForm (hsm φ hφ i hi).1, fun z hz hz3 v => by
      rw [twoForm_apply]
      exact Submodule.sum_mem _ fun κ _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        ((hval φ hφ i hi z hz hz3).1 κ l).2⟩)
    (fun φ ψ hφ hψ i hi hi' z hz hz3 hzψ => by
      rw [hchart φ ψ hφ hψ i hi hi' z hz hz3 hzψ]
      exact twoForm_pullTwo _ _)
    (fun φ hφ i j hi hj z hz hz3 v => by
      rw [hgauge φ hφ i j hi hj z hz hz3, twoForm_apply, twoForm_apply]
      simp [conjTarget, Finset.mul_sum, Finset.sum_mul])
  have hscalar : ∀ pr : Target 𝔸 →ₗ[ℝ] 𝔸, (∀ J v, pr (pullTarget J v) = pr v) →
      (∀ σ v, pr (conjTarget σ v) = σ (pr v)) →
      (∀ v ∈ equationValues G, pr v ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) →
      (∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        ContDiffOn ℝ ∞ (fun z => pr (V φ i z)) (domain φ ∩ {z | 0 < z 3})) →
      ∃ f : (interiorBundle P).adjointForms 0, ∀ φ, IsOrientedChart o φ → ∀ i : P.ι,
        φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ, ∀ h : param φ z ∈ interiorOpens W,
          f.1 i ⟨param φ z, h⟩ ![] = pr (V φ i z) := fun pr hJ hσ hm hs => by
    obtain ⟨f, hf⟩ := exists_adjointForm (P := P) o (β := fun φ i z => zeroForm (pr (V φ i z)))
      (fun φ hφ i hi => ⟨(zeroForm (𝔸 := 𝔸)).contDiff.comp_contDiffOn (hs φ hφ i hi),
        fun z hz hz3 v => by rw [zeroForm_apply]; exact hm _ (hval φ hφ i hi z hz hz3)⟩)
      (fun φ ψ hφ hψ i hi hi' z hz hz3 hzψ => by
        ext v
        rw [hchart φ ψ hφ hψ i hi hi' z hz hz3 hzψ, hJ,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, zeroForm_apply, zeroForm_apply])
      (fun φ hφ i j hi hj z hz hz3 v => by
        rw [hgauge φ hφ i j hi hj z hz hz3, hσ, zeroForm_apply, zeroForm_apply]
        rfl)
    refine ⟨f, fun φ hφ i hi z hz h => ?_⟩
    have := hf φ hφ i hi z hz h ![]
    rw [zeroForm_apply] at this
    rw [← this]
    exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨f₁, hf₁⟩ := hscalar ((LinearMap.fst ℝ 𝔸 𝔸).comp (LinearMap.snd ℝ _ _)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ hv => hv.2.1) fun φ hφ i hi => (hsm φ hφ i hi).2.1
  obtain ⟨f₂, hf₂⟩ := hscalar ((LinearMap.snd ℝ 𝔸 𝔸).comp (LinearMap.snd ℝ _ _)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ hv => hv.2.2) fun φ hφ i hi => (hsm φ hφ i hi).2.2
  refine ⟨(τ, f₁, f₂), fun φ hφ i hi z hz h => Prod.ext (funext₂ fun μ ν => ?_)
    (Prod.ext (hf₁ φ hφ i hi z hz h) (hf₂ φ hφ i hi z hz h))⟩
  have hz3 := (param_mem_interior_iff hφ.1 hz).1 h
  have e : ∀ {X : Type _} (f : Fin 4 → X), (fun a => f (![μ, ν] a)) = ![f μ, f ν] := fun f => by
    funext a; fin_cases a <;> rfl
  have h1 := hτ φ hφ i hi z hz h ![μ, ν]
  rw [e fun μ => (Pi.single μ 1 : Coord), twoForm_single fun κ l =>
    ((hval φ hφ i hi z hz hz3).1 κ l).1] at h1
  rw [← h1]
  exact congrArg (τ.1 i ⟨param φ z, h⟩) (e (frame φ z)).symm

/-- **The expressions of `y L` are those of one operator between sections**, times `y`. -/
theorem exists_sectionOperator_scaled [FiniteDimensional ℝ 𝔸] (o : Manifold.Orientation (𝓡∂ 4) W)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P) :
    ∃ D : (interiorBundle P).adjointForms 1 × (interiorBundle P).adjointForms 1 →
        (interiorBundle P).adjointForms 2 × (interiorBundle P).adjointForms 0 ×
          (interiorBundle P).adjointForms 0,
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        ∀ η (u : Coord → fieldValues G),
        (∀ z, (u z).1 = (component φ (η.1.1 i) z, component φ (η.2.1 i) z)) →
        ∀ z ∈ domain φ, ∀ h : param φ z ∈ interiorOpens W, scaledLinearization g F φ i u z =
          z 3 • (fun μ ν => (D η).1.1 i ⟨param φ z, h⟩ ![frame φ z μ, frame φ z ν],
            (D η).2.1.1 i ⟨param φ z, h⟩ ![], (D η).2.2.1 i ⟨param φ z, h⟩ ![]) := by
  obtain ⟨D, hD⟩ := exists_sectionOperator o g F
  refine ⟨D, fun φ hφ i hi η u hu z hz h => ?_⟩
  have hz3 := (param_mem_interior_iff hφ.1 hz).1 h
  rw [hD η φ hφ i hi z hz h, scaledLinearization, if_pos hz3]
  obtain ⟨pr, hpr⟩ :=
    (fieldValues G).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hn := (isOpen_domain_inter_pos φ).mem_nhds (show z ∈ domain φ ∩ {z | 0 < z 3} from ⟨hz, hz3⟩)
  have hc : ∀ η : (interiorBundle P).adjointForms 1, ContDiffAt ℝ ∞ (component φ (η.1 i)) z :=
    fun η => contDiffAt_pi.2 fun μ => (contDiffOn_component hφ.1 hi η μ).contDiffAt hn
  have hval : (fun w => (u w).1) = fun w => (component φ (η.1.1 i) w, component φ (η.2.1 i) w) :=
    funext hu
  have hd : DifferentiableAt ℝ (fun w => (u w).1) z := hval ▸
    ((hc η.1).differentiableAt (by simp)).prodMk ((hc η.2).differentiableAt (by simp))
  have hud : DifferentiableAt ℝ u z := by
    have : u = fun w => LinearMap.toContinuousLinearMap pr (u w).1 := funext fun w =>
      (LinearMap.congr_fun hpr (u w)).symm
    rw [this]
    exact (LinearMap.toContinuousLinearMap pr).differentiableAt.comp z hd
  have hf : ∀ μ, (fderiv ℝ u z (Pi.single μ 1)).1 =
      (fderiv ℝ (component φ (η.1.1 i)) z (Pi.single μ 1),
        fderiv ℝ (component φ (η.2.1 i)) z (Pi.single μ 1)) := fun μ => by
    have h1 := ((fieldValues G).subtypeL.hasFDerivAt.comp z hud.hasFDerivAt).fderiv
    rw [show (fieldValues G).subtypeL ∘ u = fun w => (u w).1 from rfl, hval,
      (((hc η.1).differentiableAt (by simp)).hasFDerivAt.prodMk
        ((hc η.2).differentiableAt (by simp)).hasFDerivAt).fderiv] at h1
    exact (DFunLike.congr_fun h1 (Pi.single μ 1)).symm
  have hp : ∀ (η : (interiorBundle P).adjointForms 1) μ ν,
      fderiv ℝ (component φ (η.1 i)) z (Pi.single μ 1) ν =
        fderiv ℝ (fun w => component φ (η.1 i) w ν) z (Pi.single μ 1) := fun η μ ν => by
    rw [fderiv_pi fun ν => differentiableAt_pi.1 ((hc η).differentiableAt (by simp)) ν]
    rfl
  have h1 : ((u z).1.1, fun μ => (fderiv ℝ u z (Pi.single μ 1)).1.1) =
      jet (component φ (η.1.1 i)) z := Prod.ext (Prod.ext_iff.1 (hu z)).1
    (funext₂ fun μ ν => (congrFun (Prod.ext_iff.1 (hf μ)).1 ν).trans (hp η.1 μ ν))
  have h2 : ((u z).1.2, fun μ => (fderiv ℝ u z (Pi.single μ 1)).1.2) =
      jet (component φ (η.2.1 i)) z := Prod.ext (Prod.ext_iff.1 (hu z)).2
    (funext₂ fun μ ν => (congrFun (Prod.ext_iff.1 (hf μ)).2 ν).trans (hp η.2 μ ν))
  rw [← h1, ← h2]

end ComparisonTheorems.IteratedEdge

end
