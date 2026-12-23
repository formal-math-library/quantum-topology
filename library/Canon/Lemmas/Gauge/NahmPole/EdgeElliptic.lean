/-
The linearisation at a Nahm pole is elliptic uniformly degenerate.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.Extension
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Coframe
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values
import Canon.Lemmas.Gauge.NahmPole.Symbol
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ellipticity in the edge calculus

In a chart, where `y > 0`, the gauge-fixed linearisation times `y` is the symbol on the edge
derivatives `y ∂ᵤ` plus a zero order part made of `y A`, `y Φ` and `y` times the coefficients of
the divergence.  The symbol is smooth up to `y = 0`; at fields with a Nahm pole the zero order part
is continuous there, and smooth where `y > 0`, so `y L` is an elliptic uniformly degenerate
operator.
-/

open Set
open scoped Manifold ContDiff Bundle Matrix Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : Set E}

/-- The Hodge star is additive. -/
theorem starTwo_add (g : Matrix (Fin 4) (Fin 4) ℝ) (ζ η : Fin 4 → Fin 4 → 𝔸) :
    starTwo g (ζ + η) = starTwo g ζ + starTwo g η := by
  funext α β
  simp only [starTwo, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The Hodge star is homogeneous. -/
theorem starTwo_smul (g : Matrix (Fin 4) (Fin 4) ℝ) (r : ℝ) (ζ : Fin 4 → Fin 4 → 𝔸) :
    starTwo g (r • ζ) = r • starTwo g ζ := by
  funext α β
  simp only [starTwo, Pi.smul_apply, smul_comm _ r, ← Finset.smul_sum]

/-- The linearisation is additive in the jets. -/
theorem linearization_add (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (j j' : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c A φ (j + j') = jetLinearization g c A φ j + jetLinearization g c A φ j' := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp only [jetLinearization, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul]
    rw [add_add_add_comm, ← Pi.add_apply (f := starTwo g _ μ), ← Pi.add_apply (f := starTwo g _),
      ← starTwo_add]
    exact congrArg₂ (· + ·) (by abel) (congrArg (fun s => starTwo g s μ ν)
      (funext₂ fun κ l => by simp only [Pi.add_apply]; abel))
  · simp only [jetLinearization, divergence, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      add_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  · simp only [jetLinearization, divergence, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      add_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

/-- The linearisation is homogeneous in the jets. -/
theorem linearization_smul (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (r : ℝ) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c A φ (r • j) = r • jetLinearization g c A φ j := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp only [jetLinearization, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, ← smul_add]
    rw [show ∀ ζ : Fin 4 → Fin 4 → 𝔸, starTwo g (fun κ l => r • ζ κ l) = r • starTwo g ζ from
      fun ζ => starTwo_smul g r ζ]
    simp only [Pi.smul_apply, ← smul_add]
  · simp only [jetLinearization, divergence, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add, smul_comm _ r, ← Finset.smul_sum]
  · simp only [jetLinearization, divergence, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add, smul_comm _ r, ← Finset.smul_sum,
      smul_neg]

/-- The symbols along the coordinate covectors add up to the principal part. -/
theorem sum_linearisationSymbol_single (g : Matrix (Fin 4) (Fin 4) ℝ)
    (q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    ∑ ρ, linearisationSymbol g (Pi.single ρ 1) (q ρ) =
      ((fun μ ν => (q μ).1 ν - (q ν).1 μ + starTwo g (fun κ l => (q κ).2 l - (q l).2 κ) μ ν),
        ∑ μ, ∑ ν, g⁻¹ μ ν • (q μ).2 ν, -∑ μ, ∑ ν, g⁻¹ μ ν • (q μ).1 ν) := by
  have hS : ∀ ζ : Fin 4 → Fin 4 → Fin 4 → 𝔸, ∑ ρ, starTwo g (ζ ρ) = starTwo g (∑ ρ, ζ ρ) :=
    fun ζ => by simp only [Fin.sum_univ_four, starTwo_add]
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
    let e : Fin 4 → Fin 4 → ℝ := fun ρ => Pi.single ρ 1
    show ∑ ρ, (e ρ μ • (q ρ).1 ν - e ρ ν • (q ρ).1 μ +
      starTwo g (fun κ l => e ρ κ • (q ρ).2 l - e ρ l • (q ρ).2 κ) μ ν) = _
    rw [Finset.sum_add_distrib, ← Finset.sum_apply, ← Finset.sum_apply (a := μ), hS]
    refine congrArg₂ (· + ·) ?_ (congrArg (fun ζ => starTwo g ζ μ ν) (funext₂ fun κ l => ?_))
    · simp [e, Pi.single_apply, Finset.sum_sub_distrib]
    · simp [e, Pi.single_apply, Finset.sum_sub_distrib]
  · rw [Prod.snd_sum, Prod.fst_sum]
    simp only [linearisationSymbol, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  · rw [Prod.snd_sum, Prod.snd_sum]
    simp only [linearisationSymbol, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    simp [Pi.single_apply]

/-- The symbol is linear in the covector. -/
theorem linearisationSymbol_eq_sum (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearisationSymbol g ξ p = ∑ μ, ξ μ • linearisationSymbol g (Pi.single μ 1) p := by
  simp only [← linearisationSymbol_smul]
  rw [sum_linearisationSymbol_single]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp [linearisationSymbol, smul_smul]

/-- Where `y > 0` the linearisation times `y` is the symbol on the edge derivatives plus the zero
order part at `y A`, `y φ`, `y c`. -/
theorem smul_linearization (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (y : ℝ) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    y • jetLinearization g c A φ ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)) =
      ∑ μ, linearisationSymbol g (Pi.single μ 1) (y • q μ) +
        jetLinearization g (y • c) (y • A) (y • φ) ((p.1, 0), (p.2, 0)) := by
  have hsplit : ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)) =
      (((0, fun μ => (q μ).1), (0, fun μ => (q μ).2)) : OneJet 𝔸 × OneJet 𝔸) +
        ((p.1, 0), (p.2, 0)) := by simp
  have hprin : jetLinearization g c A φ ((0, fun μ => (q μ).1), (0, fun μ => (q μ).2)) =
      ∑ μ, linearisationSymbol g (Pi.single μ 1) (q μ) := by
    rw [sum_linearisationSymbol_single]
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
      simp [jetLinearization, divergence]
  simp only [linearisationSymbol_smul, ← Finset.smul_sum]
  rw [hsplit, linearization_add, smul_add, hprin]
  refine congrArg₂ (· + ·) rfl (Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_))
  · simp only [jetLinearization, Prod.smul_fst, Pi.smul_apply, Pi.zero_apply, zero_add, sub_zero, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
    exact congrArg₂ (· + ·) rfl <| (congrFun (congrFun (starTwo_smul g y _) μ) ν).symm.trans <|
      congrArg (fun s => starTwo g s μ ν)
        (funext₂ fun κ l => by simp only [Pi.smul_apply, smul_add, smul_sub])
  · simp only [jetLinearization, divergence, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      Pi.zero_apply, zero_add, smul_add, smul_sub, smul_eq_mul, ← smul_smul, Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc, smul_comm _ y]
  · simp only [jetLinearization, divergence, Prod.smul_snd, Pi.smul_apply,
      Pi.zero_apply, zero_add, smul_add, smul_sub, smul_eq_mul, ← smul_smul, Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc, smul_comm _ y, smul_neg]

section Smooth

variable {k : ℕ∞ω} {g : E → Matrix (Fin 4) (Fin 4) ℝ}

/-- The Hodge star is as smooth as the inverse metric, the density and the two-form. -/
theorem contDiffOn_starTwo {s : E → Fin 4 → Fin 4 → 𝔸}
    (hd : ContDiffOn ℝ k (fun x => Real.sqrt (g x).det) S)
    (hg : ∀ μ ν, ContDiffOn ℝ k (fun x => (g x)⁻¹ μ ν) S)
    (hs : ∀ κ l, ContDiffOn ℝ k (fun x => s x κ l) S) (α β : Fin 4) :
    ContDiffOn ℝ k (fun x => starTwo (g x) (s x) α β) S :=
  (hd.div_const 2).smul (ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ =>
    ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ =>
      ((contDiffOn_const.mul (hg γ κ)).mul (hg δ l)).smul (hs κ l))

/-- The symbol is as smooth as the inverse metric and the density. -/
theorem contDiffOn_linearisationSymbol (hd : ContDiffOn ℝ k (fun x => Real.sqrt (g x).det) S)
    (hg : ∀ μ ν, ContDiffOn ℝ k (fun x => (g x)⁻¹ μ ν) S) (ξ : Fin 4 → ℝ)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    ContDiffOn ℝ k (fun x => linearisationSymbol (g x) ξ p) S := by
  have h : ∀ r : Fin 4 → 𝔸, ContDiffOn ℝ k (fun x => ∑ μ, ∑ ν, ((g x)⁻¹ μ ν * ξ μ) • r ν) S :=
    fun r => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hg μ ν).mul contDiffOn_const).smul contDiffOn_const
  exact (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => contDiffOn_const.add
    (contDiffOn_starTwo (s := fun _ κ l => ξ κ • p.2 l - ξ l • p.2 κ) hd hg
      (fun _ _ => contDiffOn_const) μ ν)).prodMk ((h p.2).prodMk (h p.1).neg)

/-- The values of the linearisation on a jet are as smooth as its data. -/
theorem contDiffOn_jetLinearization {c : E → Fin 4 → ℝ} {A Φ : E → Fin 4 → 𝔸}
    (hd : ContDiffOn ℝ k (fun x => Real.sqrt (g x).det) S)
    (hg : ∀ μ ν, ContDiffOn ℝ k (fun x => (g x)⁻¹ μ ν) S)
    (hc : ∀ ν, ContDiffOn ℝ k (fun x => c x ν) S) (hA : ∀ ν, ContDiffOn ℝ k (fun x => A x ν) S)
    (hΦ : ∀ ν, ContDiffOn ℝ k (fun x => Φ x ν) S) (j : OneJet 𝔸 × OneJet 𝔸) :
    ContDiffOn ℝ k (fun x => jetLinearization (g x) (c x) (A x) (Φ x) j) S := by
  have hl : ∀ {f : E → 𝔸}, ContDiffOn ℝ k f S → ∀ r : 𝔸,
      ContDiffOn ℝ k (fun x => f x * r - r * f x) S ∧
        ContDiffOn ℝ k (fun x => r * f x - f x * r) S := fun hf r =>
    ⟨(hf.mul contDiffOn_const).sub (contDiffOn_const.mul hf),
      (contDiffOn_const.mul hf).sub (hf.mul contDiffOn_const)⟩
  have hdiv : ∀ i : OneJet 𝔸, ContDiffOn ℝ k (fun x => divergence (g x)⁻¹ (c x) (A x) i) S :=
    fun i => (ContDiffOn.sum fun ν _ => (hc ν).smul contDiffOn_const).add
      (ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ =>
        (hg κ l).smul (contDiffOn_const.add (hl (hA κ) _).1))
  have hsum : ∀ {f : Fin 4 → Fin 4 → E → 𝔸}, (∀ κ l, ContDiffOn ℝ k (f κ l) S) →
      ContDiffOn ℝ k (fun x => ∑ κ, ∑ l, (g x)⁻¹ κ l • f κ l x) S := fun hf =>
    ContDiffOn.sum fun κ _ => ContDiffOn.sum fun l _ => (hg κ l).smul (hf κ l)
  exact (contDiffOn_pi.2 fun κ => contDiffOn_pi.2 fun l =>
    (((contDiffOn_const.add (hl (hA κ) _).1).sub (hl (hA l) _).1).sub
      ((hl (hΦ κ) _).1.sub (hl (hΦ l) _).1)).add (contDiffOn_starTwo hd hg (fun κ l =>
        ((contDiffOn_const.add (hl (hA κ) _).1).sub (hl (hA l) _).1).add
          ((hl (hΦ l) _).2.sub (hl (hΦ κ) _).2)) κ l)).prodMk
    (((hdiv _).add (hsum fun κ l => (hl (hΦ l) _).2)).prodMk
      ((hdiv _).add (hsum fun κ l => (hl (hΦ κ) _).1)).neg)

end Smooth

/-- A function on coordinates with given value and partial derivatives at a point. -/
theorem exists_function_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Coord)
    (p : V) (q : Fin 4 → V) : ∃ u : Coord → V, DifferentiableAt ℝ u z ∧ u z = p ∧
      ∀ μ, fderiv ℝ u z (Pi.single μ 1) = q μ := by
  set M : Coord →L[ℝ] V :=
    ∑ μ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight (q μ)
  have h : HasFDerivAt (fun v => p + (M v - M z)) M z := (M.hasFDerivAt.sub_const _).const_add _
  refine ⟨_, h.differentiableAt, by simp, fun μ => ?_⟩
  rw [h.fderiv]
  simp [M, Pi.single_apply]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The components of the fields have values in the span of the Lie algebra. -/
theorem connectionIn_higgsIn_mem (F : Fields P)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord) (μ : Fin 4) :
    F.connectionIn φ i z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      F.higgsIn φ i z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  simp only [Fields.connectionIn, Fields.higgsIn, component]
  split
  next h =>
    refine ⟨?_, F.higgs.2.2.1 i _ _⟩
    by_cases hb : (⟨param φ z, h⟩ : interiorOpens W) ∈ (interiorBundle P).baseSet i
    · exact Submodule.subset_span (F.connection.mem_lieAlgebra i _ hb _)
    · rw [F.connection.form_eq_zero i _ hb]
      exact zero_mem _
  next => exact ⟨zero_mem _, zero_mem _⟩

variable [FiniteDimensional ℝ 𝔸]

/-- In a chart, the coefficients of `y L` as maps between all pairs of one-forms and all values:
they are continuous up to `y = 0` and give `y L` on jets with values in the Lie algebra. -/
theorem IsEdgeElliptic.exists_coefficients {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P} (hell : IsEdgeElliptic g o F)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) :
    ∃ (a : Fin 4 → Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] Target 𝔸)
      (b : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] Target 𝔸),
      (∀ μ, ContinuousOn (a μ) (domain φ)) ∧ ContinuousOn b (domain φ) ∧
        ∀ z ∈ domain φ, 0 < z 3 → ∀ p ∈ fieldValues G,
          ∀ q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸), (∀ μ, q μ ∈ fieldValues G) →
            z 3 • linearization g F φ i z ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)) =
              ∑ μ, a μ z (z 3 • q μ) + b z p := by
  obtain ⟨L, ⟨-, a, b, ha, hb, -, hop, -⟩, hL⟩ := hell φ hφ i hi
  obtain ⟨pr, hpr⟩ := (fieldValues G).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  set Pr := LinearMap.toContinuousLinearMap pr
  have hPr : ∀ x : fieldValues G, Pr x = x := fun x => LinearMap.congr_fun hpr x
  refine ⟨fun μ z => (equationValues G).subtypeL.comp ((a μ z).comp Pr),
    fun z => (equationValues G).subtypeL.comp ((b z).comp Pr),
    fun μ => continuousOn_const.clm_comp ((ha μ).continuousOn.clm_comp continuousOn_const),
    continuousOn_const.clm_comp (hb.continuousOn.clm_comp continuousOn_const),
    fun z hz hy p hp q hq => ?_⟩
  obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet z (⟨p, hp⟩ : fieldValues G)
    fun μ => ⟨q μ, hq μ⟩
  have h := congrArg (Subtype.val (p := (· ∈ equationValues G))) (hop u z hz hy hu)
  rw [hL u z hz hy hu] at h
  simp only [hu0, hu1] at h
  have e : ∀ μ, Pr (q μ) = (⟨q μ, hq μ⟩ : fieldValues G) := fun μ => hPr ⟨q μ, hq μ⟩
  rw [h]
  simp only [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun μ _ => ?_) (by simp [hPr ⟨p, hp⟩])
  simp [e]
  exact congrArg Subtype.val ((a μ z).map_smul (z 3) ⟨q μ, hq μ⟩)

/-- Continuous maps into the values of the equations are as smooth as their expressions. -/
theorem contDiffOn_equationValues {k : ℕ∞ω} {c : E → fieldValues G →L[ℝ] equationValues G}
    (h : ∀ p, ContDiffOn ℝ k (fun x => (c x p : Target 𝔸)) S) : ContDiffOn ℝ k c S := by
  obtain ⟨pr, hpr⟩ :=
    (equationValues G).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact contDiffOn_clm_apply.2 fun p =>
    ((LinearMap.toContinuousLinearMap pr).contDiff.comp_contDiffOn (h p)).congr fun x _ =>
      (LinearMap.congr_fun hpr (c x p)).symm

/-- **The coefficients of `y L`** over a space mapped to the domain of a chart, on which `y A` and
`y Φ` extend continuously to `y = 0`: those of the derivatives are smooth, the other one is
continuous, and smooth where `y > 0`, and the symbol is invertible. -/
theorem exists_edgeCoefficients {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {β : E → Coord} (hβ : ContDiff ℝ ∞ β)
    (hβS : MapsTo β S (domain φ)) {A Φ : E → Fin 4 → 𝔸} (hA : ContinuousOn A S)
    (hΦ : ContinuousOn Φ S) (h : ∀ p ∈ S, 0 < β p 3 →
      A p = β p 3 • F.connectionIn φ i (β p) ∧ Φ p = β p 3 • F.higgsIn φ i (β p)) :
    ∃ (L : (Coord → fieldValues G) → Coord → equationValues G)
      (a : Fin 4 → E → fieldValues G →L[ℝ] equationValues G)
      (b : E → fieldValues G →L[ℝ] equationValues G),
      (∀ μ, ContDiffOn ℝ ∞ (a μ) S) ∧ ContinuousOn b S ∧
      ContDiffOn ℝ ∞ b (S ∩ {p | 0 < β p 3}) ∧
      (∀ u : Coord → fieldValues G, ∀ p ∈ S, 0 < β p 3 →
        (L u (β p) : Target 𝔸) = scaledLinearization g F φ i u (β p) ∧
        L u (β p) = ∑ μ, a μ p (β p 3 • fderiv ℝ u (β p) (Pi.single μ 1)) + b p (u (β p))) ∧
      ∀ p ∈ S, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → Function.Bijective fun v => ∑ μ, ξ μ • a μ p v := by
  set V := Submodule.span ℝ (Gauge.lieAlgebra G)
  obtain ⟨pr', hpr'⟩ :=
    (equationValues G).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨pr, hpr⟩ := V.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  set Q : 𝔸 →L[ℝ] 𝔸 := LinearMap.toContinuousLinearMap (V.subtype.comp pr)
  have hQ : ∀ x, Q x ∈ V := fun x => (pr x).2
  have hQx : ∀ x ∈ V, Q x = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hpr ⟨x, hx⟩)
  let a₀ : Fin 4 → E → fieldValues G →ₗ[ℝ] Target 𝔸 := fun μ p =>
    { toFun := fun v => linearisationSymbol (gram g φ (β p)) (Pi.single μ 1) v.1
      map_add' := fun v v' => linearisationSymbol_add _ _ _ _
      map_smul' := fun r v => linearisationSymbol_smul _ _ _ _ }
  let b₀ : E → fieldValues G →ₗ[ℝ] Target 𝔸 := fun p =>
    { toFun := fun v => jetLinearization (gram g φ (β p))
        (β p 3 • divCoeff (gram g φ) (domain φ) (β p)) (fun ν => Q (A p ν)) (fun ν => Q (Φ p ν))
        ((v.1.1, 0), (v.1.2, 0))
      map_add' := fun v v' => by rw [← linearization_add]; simp
      map_smul' := fun r v => by rw [RingHom.id_apply, ← linearization_smul]; simp }
  let a : Fin 4 → E → fieldValues G →L[ℝ] equationValues G := fun μ p =>
    LinearMap.toContinuousLinearMap ((a₀ μ p).codRestrict (equationValues G) fun v =>
      linearisationSymbol_mem V _ _ v.2)
  let b : E → fieldValues G →L[ℝ] equationValues G := fun p =>
    LinearMap.toContinuousLinearMap ((b₀ p).codRestrict (equationValues G) fun v =>
      linearization_mem V hlie _ _ (fun _ => hQ _) (fun _ => hQ _) v.2
        fun _ _ => ⟨zero_mem _, zero_mem _⟩)
  have hg : ∀ μ ν, ContDiffOn ℝ ∞ (fun p => (gram g φ (β p))⁻¹ μ ν) S := fun μ ν =>
    (contDiffOn_gram_inv g hφ μ ν).comp hβ.contDiffOn hβS
  have hd : ContDiffOn ℝ ∞ (fun p => Real.sqrt (gram g φ (β p)).det) S :=
    (contDiffOn_sqrt_det g hφ).comp hβ.contDiffOn hβS
  have hβ3 : ContDiff ℝ ∞ fun p => β p 3 := (contDiff_apply ℝ ℝ (3 : Fin 4)).comp hβ
  have hc : ∀ ν, ContDiffOn ℝ ∞ (fun p => β p 3 * divCoeff (gram g φ) (domain φ) (β p) ν) S :=
    fun ν => hβ3.contDiffOn.mul ((contDiffOn_divCoeff g hφ ν).comp hβ.contDiffOn hβS)
  -- the regularity of the zero order part is that of `y A` and `y Φ`
  have hb : ∀ {k : ℕ∞ω} {S' : Set E}, k ≤ ∞ → S' ⊆ S → (∀ ν, ContDiffOn ℝ k (fun p => A p ν) S') →
      (∀ ν, ContDiffOn ℝ k (fun p => Φ p ν) S') → ContDiffOn ℝ k b S' := fun hk hS hA hΦ =>
    contDiffOn_equationValues fun v => contDiffOn_jetLinearization ((hd.mono hS).of_le hk)
      (fun μ ν => ((hg μ ν).mono hS).of_le hk) (fun ν => ((hc ν).mono hS).of_le hk)
      (fun ν => Q.contDiff.comp_contDiffOn (hA ν)) (fun ν => Q.contDiff.comp_contDiffOn (hΦ ν)) _
  refine ⟨fun u z => pr' (scaledLinearization g F φ i u z), a, b,
    fun μ => contDiffOn_equationValues fun v => contDiffOn_linearisationSymbol hd hg _ v.1,
    contDiffOn_zero.1 (hb (by simp) Subset.rfl (fun ν => contDiffOn_zero.2 (continuousOn_pi.1 hA ν))
      fun ν => contDiffOn_zero.2 (continuousOn_pi.1 hΦ ν)),
    hb le_rfl inter_subset_left (fun ν => ?_) (fun ν => ?_), fun u p hp hy => ?_,
    fun p hp ξ hξ => ?_⟩
  · refine ContDiffOn.congr (f := fun p => β p 3 • F.connectionIn φ i (β p) ν) (fun p hp => ?_)
      fun p hp => congrFun (h p hp.1 hp.2).1 ν
    exact (hβ3.contDiffAt.smul ((contDiffAt_connectionIn_higgsIn F hφ.1 hi (hβS hp.1) hp.2 ν).1.comp p
      hβ.contDiffAt)).contDiffWithinAt
  · refine ContDiffOn.congr (f := fun p => β p 3 • F.higgsIn φ i (β p) ν) (fun p hp => ?_)
      fun p hp => congrFun (h p hp.1 hp.2).2 ν
    exact (hβ3.contDiffAt.smul ((contDiffAt_connectionIn_higgsIn F hφ.1 hi (hβS hp.1) hp.2 ν).2.comp p
      hβ.contDiffAt)).contDiffWithinAt
  · have key := smul_linearization (gram g φ (β p)) (divCoeff (gram g φ) (domain φ) (β p))
      (F.connectionIn φ i (β p)) (F.higgsIn φ i (β p)) (β p 3) (u (β p)).1
      fun μ => (fderiv ℝ u (β p) (Pi.single μ 1)).1
    have eA : (fun ν => Q (A p ν)) = β p 3 • F.connectionIn φ i (β p) := funext fun ν => by
      rw [(h p hp hy).1]
      exact hQx _ (V.smul_mem _ (connectionIn_higgsIn_mem F φ i _ ν).1)
    have eΦ : (fun ν => Q (Φ p ν)) = β p 3 • F.higgsIn φ i (β p) := funext fun ν => by
      rw [(h p hp hy).2]
      exact hQx _ (V.smul_mem _ (connectionIn_higgsIn_mem F φ i _ ν).2)
    have e : scaledLinearization g F φ i u (β p) = ((∑ μ,
        a μ p (β p 3 • fderiv ℝ u (β p) (Pi.single μ 1)) + b p (u (β p)) : equationValues G) :
          Target 𝔸) := by
      rw [scaledLinearization, if_pos hy, linearization]
      refine key.trans ?_
      simp [a, b, a₀, b₀, eA, eΦ, linearisationSymbol_smul]
      rfl
    have e' := LinearMap.congr_fun hpr' (∑ μ,
      a μ p (β p 3 • fderiv ℝ u (β p) (Pi.single μ 1)) + b p (u (β p)))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply, ← e] at e'
    exact ⟨(congrArg Subtype.val e').trans e.symm, e'⟩
  · have hbij := bijOn_linearisationSymbol (posDef_gram g hφ (hβS hp)) hξ V
    have e : ∀ v : fieldValues G, ((∑ μ, ξ μ • a μ p v : equationValues G) :
        Target 𝔸) = linearisationSymbol (gram g φ (β p)) ξ v.1 := fun v => by
      rw [linearisationSymbol_eq_sum _ ξ]
      simp [a, a₀]
      rfl
    refine ⟨fun v v' hv => Subtype.ext (hbij.injOn v.2 v'.2 ?_), fun w => ?_⟩
    · rw [← e, ← e]
      exact congrArg Subtype.val hv
    · obtain ⟨v, hv, hvw⟩ := hbij.surjOn w.2
      exact ⟨⟨v, hv⟩, Subtype.ext ((e ⟨v, hv⟩).trans hvw)⟩

/-- `y L` is elliptic uniformly degenerate when `y A` and `y Φ` extend continuously to `y = 0`
in every oriented chart and the span of the Lie algebra is closed under commutators. -/
theorem isEdgeElliptic_of_continuousOn {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∃ A Φ : Coord → Fin 4 → 𝔸, ContinuousOn A (domain φ) ∧ ContinuousOn Φ (domain φ) ∧
        ∀ z ∈ domain φ, 0 < z 3 →
          A z = z 3 • F.connectionIn φ i z ∧ Φ z = z 3 • F.higgsIn φ i z) :
    IsEdgeElliptic g o F := fun φ hφ i hi => by
  obtain ⟨A, Φ, hA, hΦ, hAΦ⟩ := h φ hφ i hi
  obtain ⟨L, a, b, ha, hb, hb', hL, hbij⟩ := exists_edgeCoefficients (g := g) (F := F) hlie hφ hi
    contDiff_id (mapsTo_id _) hA hΦ hAΦ
  exact ⟨L, ⟨hφ.1, a, b, ha, contDiffOn_zero.2 hb, hb', fun u z hz hy _ => (hL u z hz hy).2, hbij⟩,
    fun u z hz hy _ => (hL u z hz hy).1.trans (if_pos hy)⟩

/-- **`y L` at fields with a Nahm pole is elliptic uniformly degenerate.** -/
theorem isEdgeElliptic_of_isNahmPole {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hpole : IsNahmPole g o t F) : IsEdgeElliptic g o F :=
  isEdgeElliptic_of_continuousOn hlie fun _ hφ _ hi => exists_continuousOn_eq_smul hpole hφ.1 hi

end KapustinWitten

end
