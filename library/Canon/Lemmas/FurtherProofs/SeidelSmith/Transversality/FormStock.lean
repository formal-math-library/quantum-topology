/-
The stock of paths compatible with a form on a manifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Compatible
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Generic

/-!
# Paths compatible with a form

For a smooth non-degenerate skew form `Ω` on a manifold and a subset `U`, the smooth paths of
complex structures compatible with `Ω` that agree outside `U` with a given one form a Baire space.
Conjugation with the exponentials of fields of endomorphisms that are antisymmetric for `Ω` and
vanish outside `U` moves each of them with the velocities `[Y, J]`, so they are a stock of paths.

## Main definitions and results

* `SeidelSmith.IsSmoothForm Ω`: the forms.
* `SeidelSmith.compatiblePaths Ω U J₀`: the paths.
* `SeidelSmith.IsFormDirection Ω U Y`: the directions, with the velocity `commutatorPath Y J`.
* `SeidelSmith.IsSmoothForm.isPathStock`: they are a stock.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath flatDeriv)
open FloerAnalysis.PathSpace (chartDomain smoothPaths)
open NormedSpace (exp)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The form `Ω` in the chart at `x₀`. -/
def formInChart (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (x₀ : X) (y : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (Ω ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)).bilinearComp
    (flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
    (flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)

/-- The form `Ω` on the tangent spaces is smooth, skew and non-degenerate. -/
structure IsSmoothForm (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  skew : ∀ x v w, Ω x v w = -Ω x w v
  nondegenerate : ∀ x v, (∀ w, Ω x v w = 0) → v = 0
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (formInChart Ω x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target

/-- The smooth paths of complex structures compatible with `Ω` that are `J₀` outside `U`. -/
def compatiblePaths (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (U : Set X)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :=
  smoothPaths (Fin d → ℂ) fun s x =>
    {L | IsCompatible (Ω x) L ∧ (x ∉ U → L = flatPath J₀ s x)}

/-- The smooth fields `Y` of endomorphisms that are antisymmetric for `Ω` and vanish outside
`U`. -/
structure IsFormDirection (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (U : Set X)
    (Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (coefficients Y x₀) (chartDomain (Fin d → ℂ) x₀)
  antisymm : ∀ s x v w, Ω x (flatPath Y s x v) w = -Ω x v (flatPath Y s x w)
  eq_zero : ∀ s, ∀ x ∉ U, flatPath Y s x = 0

/-- The commutator of two fields of endomorphisms. -/
def commutatorPath (Y J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun s x => (Y s x).comp (J s x) - (J s x).comp (Y s x)

/-- The combination of the fields `Y i`, as an endomorphism of the model space. -/
def combination {m : ℕ} (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (a : EuclideanSpace ℝ (Fin m)) (s : ℝ) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ∑ i, a i • flatPath (Y i) s x

/-- The path `J` conjugated by the exponentials of the combinations of the fields `Y i`. -/
def expConjugate (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {m : ℕ}
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (a : EuclideanSpace ℝ (Fin m)) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun s x =>
  ((exp (combination Y a s x)).comp ((flatPath J s x).comp (exp (-combination Y a s x))) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

/-- The value of a conjugate path. -/
theorem flatPath_expConjugate (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {m : ℕ}
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (a : EuclideanSpace ℝ (Fin m)) (s : ℝ)
    (x : X) : flatPath (expConjugate J Y a) s x = (exp (combination Y a s x)).comp
      ((flatPath J s x).comp (exp (-combination Y a s x))) :=
  rfl

/-- At a point of a chart the coefficients of all paths are their values conjugated by the inverse
of the derivative of the inverse of the chart. -/
theorem exists_unit_coefficients [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (x₀ : X) {p : ℝ × (Fin d → ℂ)}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    ∃ u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ,
      (flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm p.2 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = ↑u⁻¹ ∧
      ∀ A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, coefficients A x₀ p =
        u * flatPath A p.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm p.2) * ↑u⁻¹ := by
  let D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm p.2)
  let D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm p.2
  exact ⟨⟨D, D', ContinuousLinearMap.ext (PathSpace.mfderiv_chart_apply_symm x₀ hp),
    ContinuousLinearMap.ext (PathSpace.mfderiv_chart_symm_apply x₀ hp)⟩, rfl, fun A => rfl⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {m : ℕ}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The coefficients of a conjugate path. -/
theorem coefficients_expConjugate (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (a : EuclideanSpace ℝ (Fin m)) (x₀ : X)
    {p : ℝ × (Fin d → ℂ)} (hp : p.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (expConjugate J Y a) x₀ p = (exp (∑ i, a i • coefficients (Y i) x₀ p)).comp
      ((coefficients J x₀ p).comp (exp (-∑ i, a i • coefficients (Y i) x₀ p))) := by
  obtain ⟨u, -, hu⟩ := exists_unit_coefficients x₀ hp
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm p.2
  have hsum : ∑ i, a i • coefficients (Y i) x₀ p = u * combination Y a p.1 x * ↑u⁻¹ := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hu, combination, map_sum]
  rw [hsum, ← neg_mul, ← mul_neg, exp_units_conj, exp_units_conj, hu, hu, flatPath_expConjugate]
  simp only [← ContinuousLinearMap.mul_def, mul_assoc, Units.inv_mul_cancel_left]

/-- The conjugates are a smooth family. -/
theorem contDiffOn_expConjugate
    (hJ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients J x₀) (chartDomain (Fin d → ℂ) x₀))
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀) (chartDomain (Fin d → ℂ) x₀)) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin d → ℂ)) =>
      coefficients (expConjugate J Y b.1) x₀ b.2) (univ ×ˢ chartDomain (Fin d → ℂ) x₀) := by
  have hexp : ContDiff ℝ ∞ (exp : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → _) :=
    contDiff_iff_contDiffAt.2 fun S => (NormedSpace.exp_analytic S).contDiffAt
  have hsum : ContDiffOn ℝ ∞ (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin d → ℂ)) =>
      ∑ i, b.1 i • coefficients (Y i) x₀ b.2) (univ ×ˢ chartDomain (Fin d → ℂ) x₀) :=
    ContDiffOn.sum fun i _ => (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ]
      ℝ).contDiff.comp contDiff_fst).contDiffOn).smul
        ((hY i x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2)
  exact ((hexp.comp_contDiffOn hsum).clm_comp (((hJ x₀).comp contDiff_snd.contDiffOn
    fun b hb => hb.2).clm_comp (hexp.comp_contDiffOn hsum.neg))).congr
      fun b hb => coefficients_expConjugate J Y b.1 x₀ hb.2.2

variable {Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {U : Set X}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The conjugates of a compatible path are compatible. -/
theorem expConjugate_mem (hJ : J ∈ compatiblePaths Ω U J₀) (hY : ∀ i, IsFormDirection Ω U (Y i))
    (a : EuclideanSpace ℝ (Fin m)) : expConjugate J Y a ∈ compatiblePaths Ω U J₀ := by
  refine ⟨fun x₀ => ((contDiffOn_expConjugate hJ.1 (fun i => (hY i).contDiffOn) x₀).comp
    (contDiff_const (c := a).prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩),
    fun s hs x => ?_⟩
  obtain ⟨h1, h2⟩ : IsCompatible (Ω x) (flatPath J s x) ∧
    (x ∉ U → flatPath J s x = flatPath J₀ s x) := hJ.2 s hs x
  refine ⟨h1.exp_conj (S := combination Y a s x) fun v w => ?_, fun hx => ?_⟩
  · simp only [combination, sum_apply, smul_apply, map_sum, map_smul, (hY _).antisymm, smul_neg,
      Finset.sum_neg_distrib]
  · have h0 : combination Y a s x = 0 := by simp [combination, (hY _).eq_zero s x hx]
    rw [← h2 hx]
    show (exp (combination Y a s x)).comp ((flatPath J s x).comp (exp (-combination Y a s x))) = _
    rw [h0, neg_zero, NormedSpace.exp_zero]
    rfl

/-- The conjugates of a compatible path by exponentials move with the commutators. -/
theorem isFamilyThrough_expConjugate (J : compatiblePaths Ω U J₀)
    (hY : ∀ i, IsFormDirection Ω U (Y i)) :
    IsFamilyThrough J (fun i => commutatorPath (Y i) J.1) univ
      fun a => ⟨expConjugate J.1 Y a, expConjugate_mem J.2 hY a⟩ := by
  have hsm := contDiffOn_expConjugate J.2.1 fun i => (hY i).contDiffOn
  refine ⟨isOpen_univ, mem_univ _, Subtype.ext ?_, ?_, hsm, fun s hs x a => ?_⟩
  · funext s x
    show (exp (combination Y 0 s x)).comp
      ((flatPath J.1 s x).comp (exp (-combination Y 0 s x))) = flatPath J.1 s x
    have h0 : combination Y 0 s x = 0 := by simp [combination]
    rw [h0, neg_zero, NormedSpace.exp_zero]
    rfl
  · exact (continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ hsm)).subtype_mk
      _ |>.continuousAt
  · have hline : ∀ r : ℝ, combination Y (r • a) s x = r • combination Y a s x := fun r => by
      simp [combination, Finset.smul_sum, smul_smul]
    simp only [flatPath_expConjugate, hline]
    refine (hasDerivAt_exp_conj (combination Y a s x) (flatPath J.1 s x)).congr_deriv ?_
    show _ = ∑ i, a i • ((flatPath (Y i) s x).comp (flatPath J.1 s x) -
      (flatPath J.1 s x).comp (flatPath (Y i) s x))
    refine ContinuousLinearMap.ext fun v => ?_
    simp [combination, smul_sub, Finset.sum_sub_distrib, map_sum]

/-- **The stock of compatible paths.**  For a form that tames `i` and for which the tangent vectors
of two subsets are isotropic, the compatible paths are a stock. -/
theorem IsSmoothForm.isPathStock (hΩ : IsSmoothForm Ω) (hi : ∀ x, Orientation.IsTamingForm (Ω x))
    {Tα Tβ : Set X}
    (hα : ∀ x ∈ Tα, ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, Ω x v w = 0)
    (hβ : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, Ω x v w = 0) :
    IsPathStock Tα Tβ (compatiblePaths Ω U J₀)
      fun Y : {Y // IsFormDirection Ω U Y} => commutatorPath Y.1 where
  isTamedPath J hJ := by
    have hJ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsCompatible (Ω x) (flatPath J s x) := fun s hs x =>
      (hJ.2 s hs x).1
    refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨fun s hs x v => (hJ' s hs x).sq v,
      hJ.1⟩, fun x => ⟨Ω x, hi x, fun s hs v hv => (hJ' s hs x).pos (hΩ.skew x)
        (hΩ.nondegenerate x) hv, fun hx => hα x hx, fun hx => hβ x hx⟩⟩
  exists_family J {_} Y := ⟨_, _, isFamilyThrough_expConjugate J fun i => (Y i).2⟩

/-- A space whose topology is induced from countably many spaces of continuous functions on compact
spaces is first countable. -/
theorem firstCountableTopology_of_isInducing_pi {Q ι : Type*} [TopologicalSpace Q] [Countable ι]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] {Φ : Q → ∀ i, C(B i, G i)} (hΦ : Topology.IsInducing Φ) :
    FirstCountableTopology Q :=
  hΦ.firstCountableTopology

/-- On a Lindelöf manifold the smooth paths with values in given sets are first countable. -/
theorem firstCountableTopology_smoothPaths [LindelofSpace X]
    {A : ℝ → X → Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))} :
    FirstCountableTopology (smoothPaths (Fin d → ℂ) A) := by
  have h : ∀ x : X, ∃ r > 0, closedBall (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) r ⊆
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  choose r hr0 hr using h
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : X => (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source ∩
      extChartAt 𝓘(ℝ, Fin d → ℂ) x ⁻¹' ball (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (r x))
    fun x => (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  have := ht.to_subtype
  have : ∀ i : t × ℕ, CompactSpace (Icc (0 : ℝ) 1 ×ˢ
      closedBall (extChartAt 𝓘(ℝ, Fin d → ℂ) (i.1 : X) i.1) (r i.1) : Set (ℝ × (Fin d → ℂ))) :=
    fun i => isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine firstCountableTopology_of_isInducing_pi (B := fun i : t × ℕ => (Icc (0 : ℝ) 1 ×ˢ
      closedBall (extChartAt 𝓘(ℝ, Fin d → ℂ) (i.1 : X) i.1) (r i.1) : Set (ℝ × (Fin d → ℂ))))
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × (Fin d → ℂ))
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
    (PathSpace.isInducing_coeffDeriv (t := t) (fun x _ => hr x) fun z => ?_)
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ z)
  exact ⟨x, hx, hz.1, hz.2⟩

/-- On a Lindelöf manifold the compatible paths are a Baire space. -/
theorem baireSpace_compatiblePaths [LindelofSpace X] : BaireSpace (compatiblePaths Ω U J₀) := by
  refine PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ x => ?_
  have hc : ∀ v, Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v := fun v => by fun_prop
  have h1 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v, L (L v) = -v} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v w, Ω x (L v) (L w) = Ω x v w} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v, 0 ≤ Ω x v (L v)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  have h4 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | x ∉ U → L = flatPath J₀ s x} := by
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx]
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext L
  exact ⟨fun h => ⟨⟨⟨h.1.sq, h.1.form_map⟩, h.1.nonneg⟩, h.2⟩,
    fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩

end SeidelSmith
