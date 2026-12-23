/-
The Chern–Simons lines at level zero and the trivial line over the classes on the torus.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.ChernSimons.CircleLevel.CyclePairing
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.ChernSimons.Universal.StableForm
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Moduli

/-!
# Level zero on the torus

At level zero there are universal data whose cochain is zero.  Then every phase is one, the
sections of the lines are constant, lifts and transports keep these constants, and the values
identify every line with `ℂ`.  A trivial line bundle with a constant connection form lives on
every space homeomorphic to the torus.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.IsPhaseFree`: every phase is one.
* `FurtherTheory.ChernSimons.TorusModuli.constLine`: the trivial line with a constant form.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.exists_phaseFree`: such data exist.
* `FurtherTheory.ChernSimons.TorusModuli.exists_valueFamily`: the values, as coordinates.
* `FurtherTheory.ChernSimons.TorusModuli.isParallel_constLine`: the parallel sections.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus SmoothFundamentalCycle)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.SurfaceBundle

section Phase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- Every phase of the cochain is one. -/
abbrev IsPhaseFree (D : UniversalData I G ξ lam) : Prop :=
  ∀ C, D.cochainPhase C = 1

variable {D : UniversalData I G ξ lam} (hD : IsPhaseFree D) {P : SurfaceBundle I G}

include hD

/-- A section of a line is constant. -/
theorem apply_eq_apply {A : P.Connection}
    (σ : D.line (P.field A).surface.orientation (P.field A).connection)
    (F F' : PrincipalBundle.connectionMaps D.connection A.1)
    (y y' : SmoothFundamentalCycle P.surface.orientation 2) :
    σ.1 F y = σ.1 F' y' := by
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := D.exists_path (P.field A).isConnection F' F
  obtain ⟨w, hw⟩ := y'.exists_chainBoundary_eq_sub y
  rw [D.line_apply_eq σ.2 hK h0 h1 hk hkK hw]
  simp only [UniversalData.cylinderPhase, UniversalData.productPhase, hD _, one_mul]

/-- Lifts of gauge transformations keep the values. -/
theorem lift_apply {φ : P.Gauge} {A' A : P.Connection}
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection} (hΨ : IsGaugeLift D P φ Ψ)
    (σ : D.line (P.field A).surface.orientation (P.field A).connection)
    (F' : PrincipalBundle.connectionMaps D.connection A'.1)
    (y' : SmoothFundamentalCycle P.surface.orientation 2)
    (F : PrincipalBundle.connectionMaps D.connection A.1)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    (Ψ σ).1 F' y' = σ.1 F y :=
  (apply_eq_apply hD (Ψ σ) F'
    ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 hΨ.1.mem_connectionMaps⟩ y' y).trans
    (hΨ.apply_eq σ F _ (fun _ => rfl) y)

/-- Transports keep the values. -/
theorem transport_apply {γ : ℝ → P.Connection} {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (hT : IsTransport D P γ a b T)
    (σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection)
    (Fb : PrincipalBundle.connectionMaps D.connection (γ b).1)
    (y' : SmoothFundamentalCycle P.surface.orientation 2)
    (Fa : PrincipalBundle.connectionMaps D.connection (γ a).1)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    (T σ).1 Fb y' = σ.1 Fa y := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hT.1
  have h := hT.2 σ K k hk hK hkK ⟨_, IsFamilyMap.slice hK a⟩ ⟨_, IsFamilyMap.slice hK b⟩
    (fun _ => rfl) (fun _ => rfl) y
  rw [UniversalData.productPhase, hD _, one_mul] at h
  exact ((apply_eq_apply hD (T σ) Fb _ y' y).trans h).trans (apply_eq_apply hD σ _ Fa y y)

/-- The values are coordinates on the lines. -/
theorem exists_valueFamily (P : SurfaceBundle I G) :
    ∃ e : ∀ A : P.Connection,
        D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] ℂ,
      ∀ A σ F y, e A σ = σ.1 F y := by
  choose e he using fun A : P.Connection =>
    (show ∃ e : D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] ℂ,
      ∀ σ F y, e σ = σ.1 F y by
      obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle D (P.field A)
      obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field A)
      have h0 : u.1 F₀ y₀ ≠ 0 := fun h => by simpa [h] using hu F₀ y₀
      exact ⟨LinearEquiv.ofBijective
        { toFun := fun σ => σ.1 F₀ y₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        ⟨fun _ _ h => lineOf_ext_apply (F := F₀) (y := y₀) h,
          fun z => ⟨(z / u.1 F₀ y₀) • u, div_mul_cancel₀ z h0⟩⟩,
        fun σ F y => apply_eq_apply hD σ F₀ F y₀ y⟩)
  exact ⟨e, he⟩

/-- Smooth sections along curves have smooth values. -/
theorem contDiff_value
    {e : ∀ A : P.Connection,
      D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] ℂ}
    (he : ∀ A σ F y, e A σ = σ.1 F y) {γ : ℝ → P.Connection}
    {σ : ∀ t, D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    (hσ : IsSmoothSection D P γ σ) : ContDiff ℝ ∞ fun t => e (γ t) (σ t) := by
  obtain ⟨K, k, hK, hk, hkK⟩ := exists_classifyingFamily (D := D) hσ.1
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ 0))
  convert hσ.2 id contDiff_id K k hk hK hkK (fun t => ⟨_, IsFamilyMap.slice hK t⟩)
    (fun _ _ => rfl) y using 2 with t
  rw [UniversalData.productPhase, hD _, div_one]
  exact he _ _ _ _

/-- The values do not change under lifts. -/
theorem value_lift
    {e : ∀ A : P.Connection,
      D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] ℂ}
    (he : ∀ A σ F y, e A σ = σ.1 F y) {φ : P.Gauge} {A' A : P.Connection}
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection} (hΨ : IsGaugeLift D P φ Ψ)
    (σ : D.line (P.field A).surface.orientation (P.field A).connection) :
    e A' (Ψ σ) = e A σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle D (P.field A')
  rw [he _ _ F' y', he _ _ F y]
  exact lift_apply hD hΨ σ F' y' F y

/-- The values do not change under transports. -/
theorem value_transport
    {e : ∀ A : P.Connection,
      D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] ℂ}
    (he : ∀ A σ F y, e A σ = σ.1 F y) {γ : ℝ → P.Connection} {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (hT : IsTransport D P γ a b T)
    (σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection) :
    e (γ b) (T σ) = e (γ a) σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ a))
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle D (P.field (γ b))
  rw [he _ _ F' y', he _ _ F y]
  exact transport_apply hD hT σ F' y' F y

/-- Every transformation that fixes a connection acts trivially on its line. -/
theorem actsTrivially {φ : P.Gauge} {A : P.Connection} (h : P.IsPullback φ A A) :
    ActsTrivially D P φ A := by
  obtain ⟨Ψ, hΨ, -, -⟩ := exists_isGaugeLift D h
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  have e : Ψ = LinearMap.id :=
    LinearMap.ext fun σ => lineOf_ext_apply (F := F) (y := y) (lift_apply hD hΨ σ F y F y)
  subst e
  exact hΨ

omit hD

omit [IsTopologicalGroup G] in
/-- The Chern–Weil form of the zero invariant form is zero. -/
theorem chernWeilForm_zero {EX HX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (Θ : ∀ x : X, TangentSpace IX x →L[ℝ] GroupLieAlgebra I G) :
    LieGroup.invariantForms.chernWeilForm I IX (0 : LieGroup.invariantForms I G 2) Θ = 0 := by
  have h := LieGroup.chernWeilForm_smul (J := IX) (0 : ℝ) (0 : LieGroup.invariantForms I G 2) Θ
  rwa [zero_smul, zero_smul] at h

/-- **Universal data with zero cochain** exist at level zero, with zero form. -/
theorem exists_phaseFree [T2Space G] [CompactSpace G] (hξ : IsUniversalPrincipalBundle G ξ) :
    ∃ D : UniversalData I G ξ (0 : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4),
      D.form = 0 ∧ IsPhaseFree D := by
  obtain ⟨D₁⟩ := Universal.nonempty_universalData I hξ
    (0 : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4)
  have hlevel : IsFormOfLevel I G ξ (0 : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4)
      (0 : LieGroup.InvariantQuadraticForm I G) := by
    refine ⟨hξ, ?_⟩
    intro X _ _ _ _ _ o EP HP _ _ _ IP P _ _ hP Θ _ Ω hΩ γ _ z hz α hα
    have h0 : Ω = 0 := Manifold.eq_zero_of_pullback_eq_zero P.surjective_proj
      (fun p => hP.surjective_mfderiv_proj p) (hΩ.trans (chernWeilForm_zero Θ))
    obtain ⟨β, hβ⟩ : α.1 ∈ AlgebraicTopology.singularCoboundariesB ℤ BG ℤ 4 :=
      (Submodule.Quotient.mk_eq_zero ((AlgebraicTopology.singularCoboundariesB ℤ BG ℤ 4).submoduleOf
        (AlgebraicTopology.singularCocyclesB ℤ BG ℤ 4))).1 hα
    rw [h0, Manifold.chainIntegral_zero, ← hβ, CircleLevel.sum_singularCochainMap_coboundary γ β
      (CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz), Int.cast_zero]
  have hclass : ∃ γ : C(D₁.B, BG),
      (letI : MulAction G D₁.bundle.E :=
        MulAction.compHom D₁.bundle.E (MulEquiv.inv' G).toMonoidHom
       IsPrincipalBundle.IsClassifyingMap G ξ D₁.bundle.proj γ) ∧
      ∃ α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ 4,
        (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) = 0 ∧
          (0 : Manifold.smoothCocycles D₁.IB D₁.B 3).1 -
            Finsupp.linearCombination ℤ (fun σ : Manifold.SmoothSimplex D₁.IB D₁.B 4 =>
              AlgebraicTopology.singularCochainMap ℤ ℤ 4 γ α.1 σ.toSingular) ∈
            Manifold.smoothCoboundaries D₁.IB D₁.B 3 := by
    obtain ⟨γ, hγ, -⟩ := D₁.cocycle_class
    refine ⟨γ, hγ, 0, rfl, ?_⟩
    convert Submodule.zero_mem _
    ext
    simp
  refine ⟨{ D₁ with
    form := 0
    isFormOfLevel := hlevel
    chernWeilForm := 0
    isSmoothForm := Manifold.isSmoothForm_zero
    pullback_chernWeilForm := (Manifold.pullback_zero _).trans (chernWeilForm_zero _).symm
    cocycle := 0
    cocycle_class := hclass
    cochain := 0
    cochain_boundary := fun C => by simp [Manifold.chainIntegral_zero] }, rfl, fun C => ?_⟩
  simp [UniversalData.cochainPhase]

end Phase

/-- The circle has universal data at level zero with zero form and zero cochain. -/
theorem exists_phaseFree_circle :
    ∃ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (0 : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4),
      D.form = 0 ∧ IsPhaseFree D :=
  exists_phaseFree CircleLevel.isUniversalPrincipalBundle_circle

section Line

variable {M : Type} [TopologicalSpace M] (e : M ≃ₜ FlatTorus 2)

/-- The one-form `c dx₀` of the plane. -/
def coordForm (c : ℝ) : Plane [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
    (c • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ))

/-- The trivial line with the connection form `c dx₀`. -/
abbrev constLine (c : ℝ) :
    letI := charts e
    haveI := isManifold_charts e
    Manifold.HermitianLineConnection (𝓡 2) M :=
  letI := charts e
  haveI := isManifold_charts e
  { Line := fun _ => ℂ
    finrank_line := fun _ => Module.finrank_self ℂ
    Index := Unit
    domain := fun _ => univ
    isOpen_domain := fun _ => isOpen_univ
    exists_mem_domain := fun x => ⟨(), mem_univ x⟩
    frame := fun _ _ => 1
    norm_frame := fun _ _ _ => norm_one
    contMDiffOn_transition := fun _ _ => contMDiffOn_const
    form := fun _ => constForm e (coordForm c)
    contDiffOn_form := fun _ x₀ =>
      (isSmoothForm_constForm e (coordForm c) x₀).mono inter_subset_left
    mfderiv_transition := fun _ _ x _ v => by
      rw [mfderiv_const, sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
      rfl }

/-- The trivial line with a constant form is flat. -/
theorem hasCurvature_constLine (c : ℝ) :
    letI := charts e
    haveI := isManifold_charts e
    (constLine e c).HasCurvature 0 :=
  fun _ x _ => by
    refine (congrFun (extDeriv_constForm e (coordForm c)) x).trans ?_
    simp

/-- The coefficient of a parallel section satisfies `u' = -i c γ₀' u`. -/
theorem isParallel_constLine {c : ℝ} {γ : ℝ → M} (u : ℝ → ℂ) :
    letI := charts e
    haveI := isManifold_charts e
    (constLine e c).IsParallel γ u ↔
      ∀ t, HasDerivAt u (-Complex.I *
        ((c * (@id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) 0 : ℝ) : ℂ) * u t) t := by
  let _ := charts e
  have := isManifold_charts e
  have h : ∀ t, inner ℂ (1 : ℂ) (u t) = u t := fun t => by simp [inner]
  constructor
  · intro hu t
    have := hu t () (mem_univ _)
    simp only [h] at this
    exact this
  · intro hu t _ _
    show HasDerivAt (fun s => inner ℂ (1 : ℂ) (u s))
      (-Complex.I * _ * inner ℂ (1 : ℂ) (u t)) t
    simp only [h]
    exact hu t

end Line

end FurtherTheory.ChernSimons.TorusModuli
