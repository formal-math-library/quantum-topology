/-
Smooth frames of the vacua of a moving Fuchsian group.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Canon.Lemmas.FurtherProofs.LaszloRoute.CurveVacua
import Canon.Lemmas.FurtherProofs.LaszloRoute.Motions
import Canon.Lemmas.FurtherProofs.LaszloRoute.Scalings
import Canon.Lemmas.FurtherProofs.LaszloRoute.SmoothSections

/-!
# Frames of vacua

Near every parameter of a smooth family of points of Teichmüller space the vacua of the conjugate
surfaces have a smooth frame, all members of which the connection of Tsuchiya, Ueno and Yamada moves
by one number: the values of a basis of the covariantly constant sections.

## Main definitions

* `LaszloRoute.formValue`: the value of a section as a linear form on one module.
* `LaszloRoute.IsVacuumFrame`: the frames.

## Main results

* `LaszloRoute.IsCurveFamily.exists_hasDerivAt_formValue`: the values of the covariantly constant
  sections along a family of curves.
* `LaszloRoute.IsCurveFamily.exists_isVacuumFrame`: frames along a family of curves.
* `LaszloRoute.exists_isVacuumFrame`: frames along a family of points of Teichmüller space.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set UpperHalfPlane
open scoped ContDiff MatrixGroups Topology

namespace LaszloRoute

variable {g : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Over the open set `U` the forms `F i t` are a basis of the vacua of the marking `h t` and depend
smoothly on `t`.  The connection of Tsuchiya, Ueno and Yamada moves all of them by one number,
whichever vector field moves the groups; along each direction some vector field, with a smooth
expansion, moves them by a smooth number. -/
structure IsVacuumFrame {N : ℕ} (hN : 2 ≤ N) (K : ℕ) (U : Set T)
    (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) {d : ℕ}
    (F : Fin d → T → Module.Dual ℂ (vacuumModule hN K)) : Prop where
  isOpen : IsOpen U
  contDiffOn : ∀ i u, ContDiffOn ℝ ∞ (fun t => F i t u) U
  linearIndependent : ∀ t ∈ U, LinearIndependent ℂ fun i => F i t
  span_eq : ∀ t ∈ U, Submodule.span ℂ (range fun i => F i t) = vacuaFibre hN K (h t)
  hasDerivAt : ∀ γ : ℝ → T, ContDiff ℝ ∞ γ → ∀ s, γ s ∈ U → ∀ v (ℓ : LaurentSeries ℂ),
    IsVectorFieldLift (fun τ => h (γ τ)) s v → ℓ.IsExpansionAtZero (fun z => v (Complex.I + z)) →
      ∃ a : ℂ, ∀ i u, HasDerivAt (fun τ => F i (γ τ) u)
        (F i (γ s) (vectorFieldOperator hN K ℓ u) + a * F i (γ s) u) s
  exists_lift : ∀ e : T, ∃ (v : T → ℂ → ℂ) (ℓ : T → LaurentSeries ℂ) (a : T → ℂ),
    IsSeriesFamily ∞ U ℓ ∧ ContDiffOn ℝ ∞ a U ∧ ∀ t ∈ U,
      IsVectorFieldLift (fun τ : ℝ => h (t + τ • e)) 0 (v t) ∧
        (ℓ t).IsExpansionAtZero (fun z => v t (Complex.I + z)) ∧ ∀ i u,
          HasLineDerivAt ℝ (fun t => F i t u)
            (F i t (vectorFieldOperator hN K (ℓ t) u) + a t * F i t u) t e

section Path

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {U : Set ℝ}
  {h : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {d : ℕ}
  {F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)} {t : ℝ}

/-- The vector field of a direction moves the path. -/
theorem IsVacuumFrame.exists_isVectorFieldLift (hF : IsVacuumFrame hN K U h F) (ht : t ∈ U) :
    ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift h t v ∧
      ℓ.IsExpansionAtZero fun s => v (Complex.I + s) := by
  obtain ⟨v, ℓ, _, -, -, h1⟩ := hF.exists_lift 1
  obtain ⟨⟨h2, h3⟩, h4, -⟩ := h1 t ht
  simp only [add_zero, smul_eq_mul, mul_one] at h2 h3
  refine ⟨v t, ℓ t, ⟨h2, fun x z hz => ?_⟩, h4⟩
  have h5 := h3 x z hz
  rw [← sub_self t] at h5
  simpa using h5.comp_sub_const t t

/-- A frame along a path, at one time. -/
theorem IsVacuumFrame.isFrameAt (hF : IsVacuumFrame hN K U h F) (ht : t ∈ U) :
    IsFrameAt hN K h F t := by
  obtain ⟨v, ℓ, hv, hℓ⟩ := hF.exists_isVectorFieldLift ht
  obtain ⟨a, ha⟩ := hF.hasDerivAt id contDiff_id t ht v ℓ hv hℓ
  exact ⟨hF.linearIndependent t ht, (hF.span_eq t ht).ge, v, ℓ, a, hv, hℓ, ha⟩

end Path

variable {M : MarkedSurface} [IsEmpty M.points] {N : ℕ} (hN : 2 ≤ N) {K : ℕ}
  (l : M.points → Weight N K)

/-- The value of a covariantly constant section at a curve with one point, as a linear form on the
module of weight zero. -/
def formValue (c : PointedCurve M 1) :
    flatSections hN l →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K) :=
  (stateEquiv hN l).symm.toLinearMap.dualMap ∘ₗ
    (FarTopology.ConformalBlocks.vacua hN c l).subtype ∘ₗ vacuumValue hN l c

/-- The value of the form. -/
theorem formValue_apply (c : PointedCurve M 1) (Φ : flatSections hN l) (u : vacuumModule hN K) :
    formValue hN l c Φ u = Φ.1 1 c ((stateEquiv hN l).symm u) :=
  rfl

/-- The operators of the connection on the values. -/
theorem formValue_connectionOperator (c : PointedCurve M 1) (Φ : flatSections hN l)
    (ℓ σ : PointIndex M 1 → LaurentSeries ℂ) (u : vacuumModule hN K) :
    Φ.1 1 c (connectionOperator hN l ℓ σ ((stateEquiv hN l).symm u)) =
      formValue hN l c Φ (vectorFieldOperator hN K (ℓ default) u) +
        centralCharge N K / 12 * (σ default * ℓ default).coeff (-1) * formValue hN l c Φ u := by
  have h1 := stateEquiv_connectionOperator hN l ℓ σ ((stateEquiv hN l).symm u)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [← smul_eq_mul, ← map_smul, ← map_add, ← h1, formValue_apply, LinearEquiv.symm_apply_apply]

/-- A section is known from its value at one curve. -/
theorem injective_formValue (c : PointedCurve M 1) : Injective (formValue hN l c) := by
  refine Injective.comp (g := (stateEquiv hN l).symm.toLinearMap.dualMap) ?_
    (Subtype.val_injective.comp (bijective_vacuumValue hN l c).1)
  exact LinearMap.dualMap_injective_of_surjective (stateEquiv hN l).symm.surjective

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → M.surface.carrier}
  {c : PointedCurve M 1}

/-- **The values of the sections are the vacua of the marking.** -/
theorem IsUniformisedBy.range_formValue (hc : IsUniformisedBy c P)
    (hP : IsSmoothUniformisation M.surface h.range P)
    (hcen : h (SurfaceGroupExtension.centre g) = 1) :
    LinearMap.range (formValue hN l c) = vacuaFibre hN K h := by
  ext φ
  rw [hc.mem_vacuaFibre_iff hN l hP hcen]
  constructor
  · rintro ⟨Φ, rfl⟩
    rw [show formValue hN l c Φ ∘ₗ (stateEquiv hN l).toLinearMap = Φ.1 1 c from
      LinearMap.ext fun u => congrArg (Φ.1 1 c) ((stateEquiv hN l).symm_apply_apply u)]
    exact Φ.2.1 1 c
  · intro hφ
    obtain ⟨Φ, hΦ⟩ := (bijective_vacuumValue hN l c).2 ⟨_, hφ⟩
    refine ⟨Φ, LinearMap.ext fun u => ?_⟩
    rw [formValue_apply, ← coe_vacuumValue, hΦ]
    exact congrArg φ ((stateEquiv hN l).apply_symm_apply u)

/-- **The values of a covariantly constant section along a family of curves** move by the operator
of every vector field that moves the groups, up to one number for all sections. -/
theorem IsCurveFamily.exists_hasDerivAt_formValue [FiniteDimensional ℝ T] {U : Set T}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w v : T → ℂ → ℂ}
    {V : Set M.surface.carrier} {σ : M.surface.carrier → ℂ} {c : T → PointedCurve M 1}
    (hc : IsCurveFamily U h t₀ w v P V σ c) (hcs : PointedCurve.IsSmoothFamily c) {γ : ℝ → T}
    (hγ : ContDiff ℝ ∞ γ) {s : ℝ} (hs : γ s ∈ U)
    (hcen : h (γ s) (SurfaceGroupExtension.centre g) = 1) {f : ℂ → ℂ} {ℓ : LaurentSeries ℂ}
    (hf : IsVectorFieldLift (fun τ => h (γ τ)) s f)
    (hℓ : ℓ.IsExpansionAtZero fun z => f (Complex.I + z)) :
    ∃ a : ℂ, ∀ (Φ : flatSections hN l) u, HasDerivAt (fun τ => formValue hN l (c (γ τ)) Φ u)
      (formValue hN l (c (γ s)) Φ (vectorFieldOperator hN K ℓ u) +
        a * formValue hN l (c (γ s)) Φ u) s := by
  obtain ⟨J, _, σ, hs', hJ⟩ := hcs.hasTransportCharts (γ s)
  obtain ⟨X, hX⟩ := hc.exists_isMotion hs hγ hcen hf hℓ
  refine ⟨centralCharge N K / 12 * (σ (γ s) default * ℓ).coeff (-1), fun Φ u => ?_⟩
  rw [← formValue_connectionOperator hN l (c (γ s)) Φ (fun _ => ℓ)]
  exact hasDerivAt_of_mem_flatSections M.isIntegralLagrangian Φ.2 (hcs.isSmoothPath_comp hγ) hX
    (hJ.isNormalised _ hs') _

/-- **Frames of the vacua along a family of curves.** -/
theorem IsCurveFamily.exists_isVacuumFrame [FiniteDimensional ℝ T] {U : Set T}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w v : T → ℂ → ℂ}
    {V : Set M.surface.carrier} {σ : M.surface.carrier → ℂ} {c : T → PointedCurve M 1}
    (hc : IsCurveFamily U h t₀ w v P V σ c) (hcs : PointedCurve.IsSmoothFamily c)
    (hcen : ∀ t ∈ U, h t (SurfaceGroupExtension.centre g) = 1) (hN : 2 ≤ N) (K : ℕ) :
    ∃ (U' : Set T) (d : ℕ) (F : Fin d → T → Module.Dual ℂ (vacuumModule hN K)), t₀ ∈ U' ∧
      U' ⊆ U ∧ IsVacuumFrame hN K U' h F := by
  classical
  let l : M.points → Weight N K := fun _ => zeroWeight hN
  have : FiniteDimensional ℂ (FarTopology.ConformalBlocks.vacua hN (c t₀) l) :=
    finiteDimensional_vacua hN (c t₀) l
  have : FiniteDimensional ℂ (flatSections hN l) :=
    Module.Finite.of_injective _ (bijective_vacuumValue hN l (c t₀)).1
  let B := Module.finBasis ℂ (flatSections hN l)
  obtain ⟨J, ℓ, σ, ht₀, hJ⟩ := hcs.hasTransportCharts t₀
  refine ⟨U ∩ J, _, fun i t => formValue hN l (c t) (B i), ⟨hc.isHalfPlaneFamily.mem, ht₀⟩,
    inter_subset_left, ⟨hc.isHalfPlaneFamily.isOpen.inter hJ.isOpen, fun i u => ?_, fun t ht => ?_,
      fun t ht => ?_, fun γ hγ s hs f ℓ₀ hf hℓ₀ => ?_, fun e => ?_⟩⟩
  · exact (contDiff_flatSections hcs (B i).2 _).contDiffOn
  · exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (injective_formValue hN l (c t)))
  · rw [← (hc.isUniformisedBy t ht.1).range_formValue hN l (hc.isSmoothUniformisation_at ht.1)
      (hcen t ht.1), LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, ← range_comp]
    rfl
  · obtain ⟨a, ha⟩ := hc.exists_hasDerivAt_formValue hN l hcs hγ hs.1 (hcen _ hs.1) hf hℓ₀
    exact ⟨a, fun i => ha (B i)⟩
  · have hex : ∀ t, ∃ f : ℂ → ℂ, t ∈ U ∩ J → IsVectorFieldLift (fun τ : ℝ => h (t + τ • e)) 0 f ∧
        (ℓ t e default).IsExpansionAtZero fun z => f (Complex.I + z) := fun t => by
      by_cases ht : t ∈ U ∩ J
      · obtain ⟨X, hX⟩ := hJ.isMotion t ht.2 e
        obtain ⟨f, hf⟩ := hc.exists_isVectorFieldLift (γ := fun τ : ℝ => t + τ • e) (s := 0)
          (by simpa using ht.1) (by fun_prop) hX
        exact ⟨f, fun _ => hf⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose f hf using hex
    refine ⟨f, fun t => ℓ t e default,
      fun t => centralCharge N K / 12 * (σ t default * ℓ t e default).coeff (-1), ?_, ?_,
      fun t ht => ⟨(hf t ht).1, (hf t ht).2, fun i u => ?_⟩⟩
    · have h1 := (hJ.isMotionSeries e).isSeriesFamily default
      exact ⟨fun k => (h1.1 k).mono inter_subset_right, h1.2⟩
    · exact (contDiffOn_const.mul (((hJ.isSeriesFamily_connection default).mul
        ((hJ.isMotionSeries e).isSeriesFamily default)).1 (-1))).mono inter_subset_right
    · rw [← formValue_connectionOperator hN l (c t) (B i) (ℓ t e)]
      exact hasLineDerivAt_flatSections hcs (B i).2 hJ ht.2 e _

omit [IsEmpty M.points] in
/-- **The vacua of a moving point of Teichmüller space have smooth frames** which their connection
moves by one number. -/
theorem exists_isVacuumFrame [FiniteDimensional ℝ T] (hg : 2 ≤ g) (hN : 2 ≤ N) (K : ℕ)
    {c : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}
    (hc : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (c t))
    (hcs : ∀ᶠ t in 𝓝 t₀, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (c s) x).1 i j) t) :
    ∃ (U : Set T) (d : ℕ) (F : Fin d → T → Module.Dual ℂ (vacuumModule hN K)), t₀ ∈ U ∧
      IsVacuumFrame hN K U (fun t => mirrorMarking (c t)) F := by
  obtain ⟨U, w, hw, hU⟩ := exists_isHalfPlaneFamily hg hc hcs
  obtain ⟨S, P, hP⟩ := exists_smoothUniformisation_range hg (hU t₀ hw.mem)
  obtain ⟨L, hL⟩ := CurveGlueing.exists_isCupLagrangian S.reverse
  let M : MarkedSurface := ⟨S.reverse, ∅, fun p => (Finset.notMem_empty _ p.2).elim, L, hL⟩
  have : IsEmpty M.points := ⟨fun p => Finset.notMem_empty _ p.2⟩
  obtain ⟨U', v, V, σ, C, hU', hC, hCs⟩ := hw.mirror.exists_isCurveFamily (M := M) hP.mirror
  obtain ⟨U'', d, F, ht₀, -, hF⟩ := hC.exists_isVacuumFrame hCs
    (fun t ht => by rw [mirrorMarking, MonoidHom.comp_apply, (hU t (hU' ht)).1, map_one]) hN K
  exact ⟨U'', d, F, ht₀, hF⟩

end LaszloRoute

end
