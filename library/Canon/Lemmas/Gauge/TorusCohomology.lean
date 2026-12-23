/-
The cohomology of degree one of the trivial connection on the flat torus.
-/
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Manifold.TorusDeRham

/-!
# The cohomology of degree one of the trivial connection on the flat torus

For a group `G` inside a finite-dimensional algebra and the trivial connection on the flat torus
of dimension `d`, the cohomology of degree one of the covariant derivative complex is the space
of the one-forms `∑ i, c i dxᵢ` with constant coefficients in the Lie algebra: it is isomorphic
to the space of the families of `d` elements of the span of the Lie algebra.

## Main definitions

* `Gauge.torusConstForm d G`: the closed form `∑ i, c i dxᵢ` of the covariant derivative complex
  of the trivial connection, as a linear map of the coefficients.
* `Gauge.torusClass d G`: its cohomology class.
* `Gauge.torusClassEquiv d G`: the linear isomorphism from the coefficients to the cohomology of
  degree one.

## Main results

* `Gauge.torusClass_injective`: a form with constant coefficients is the covariant derivative
  of a function only if it is zero.
* `Gauge.torusClass_surjective`: every closed form is cohomologous to one with constant
  coefficients.
* `Gauge.finrank_twistedCohomology_one_trivial_flatTorus`: the dimension of the cohomology of
  degree one is `d` times the dimension of the span of the Lie algebra.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Manifold

variable {d : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The covariant exterior derivative of the trivial connection is the exterior derivative. -/
theorem Connection.covariantExtDeriv_trivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (Connection.trivial I M G).covariantExtDeriv η = Manifold.extDeriv I η := by
  change Manifold.extDeriv I η + Manifold.wedgeOne I (commutator 𝔸)
    (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) η = _
  rw [Manifold.wedgeOne_zero_left, add_zero]

/-- A form with constant coefficients in the span of the Lie algebra is a smooth form with
values in the Lie algebra. -/
theorem constForm_mem_lieAlgebraForms (c : Fin d → Submodule.span ℝ (lieAlgebra G)) :
    FlatTorus.constForm (fun i => (c i : 𝔸)) ∈ lieAlgebraForms (𝓡 d) (FlatTorus d) G 1 := by
  refine ⟨FlatTorus.isSmoothForm_constForm _, fun q v => ?_⟩
  have hv : v = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [hv]
  refine (FlatTorus.constForm_apply (fun i => (c i : 𝔸)) q (v 0)).symm ▸ ?_
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (c i).2

variable (d G) in
/-- The closed form `∑ i, c i dxᵢ` of the covariant derivative complex of the trivial connection
on the flat torus, as a linear map of its coefficients `c i` in the span of the Lie algebra. -/
def torusConstForm : (Fin d → Submodule.span ℝ (lieAlgebra G)) →ₗ[ℝ]
    LinearMap.ker ((Connection.trivial (𝓡 d) (FlatTorus d) G).covariantExtDerivLinear 1) where
  toFun c := ⟨⟨FlatTorus.constForm (fun i => (c i : 𝔸)), constForm_mem_lieAlgebraForms c⟩, by
    rw [LinearMap.mem_ker]
    change (Connection.trivial (𝓡 d) (FlatTorus d) G).covariantExtDeriv _ = 0
    rw [Connection.covariantExtDeriv_trivial, FlatTorus.extDeriv_constForm]⟩
  map_add' c c' := Subtype.ext (Subtype.ext (FlatTorus.constForm_add _ _))
  map_smul' a c := Subtype.ext (Subtype.ext (FlatTorus.constForm_smul _ _))

variable (d G) in
/-- The cohomology class of the form `∑ i, c i dxᵢ`, as a linear map of its coefficients. -/
def torusClass : (Fin d → Submodule.span ℝ (lieAlgebra G)) →ₗ[ℝ]
    (Connection.trivial (𝓡 d) (FlatTorus d) G).twistedCohomology 1 :=
  (Submodule.mkQ _).comp (torusConstForm d G)

/-- A form with constant coefficients on the flat torus is the covariant derivative of a
function, for the trivial connection, only if its coefficients are zero. -/
theorem torusClass_injective : Function.Injective (torusClass d G) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  have h1 : torusConstForm d G c ∈ ((Connection.trivial (𝓡 d) (FlatTorus d)
      G).coboundaries 1).comap ((lieAlgebraForms (𝓡 d) (FlatTorus d) G 1).subtype ∘ₗ
        (LinearMap.ker ((Connection.trivial (𝓡 d) (FlatTorus d)
          G).covariantExtDerivLinear 1)).subtype) :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hc)
  obtain ⟨ζ, hζ⟩ := h1
  change (Connection.trivial (𝓡 d) (FlatTorus d) G).covariantExtDeriv ζ.1 =
    FlatTorus.constForm (fun i => (c i : 𝔸)) at hζ
  rw [Connection.covariantExtDeriv_trivial] at hζ
  set f : FlatTorus d → 𝔸 := fun q => ζ.1 q ![] with hf
  have hζf : ζ.1 = fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q) := by
    funext q
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    rw [hv]
    rfl
  have hfsm : ContMDiff (𝓡 d) 𝓘(ℝ, 𝔸) ∞ f :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff f).mp (hζf ▸ ζ.2.1)
  have hL : (∑ i, (EuclideanSpace.proj i).smulRight ((c i : 𝔸)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸) = 0 := by
    refine FlatTorus.eq_zero_of_forall_eq_extDeriv hfsm fun q v => ?_
    rw [← hζf, hζ]
    rfl
  refine (Submodule.mem_bot ℝ).mpr (funext fun i => Subtype.ext ?_)
  have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸 =>
    T (EuclideanSpace.single i (1 : ℝ))) hL
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    zero_apply] at h2
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)] at h2
  simpa using h2

/-- On the flat torus every closed form of the covariant derivative complex of the trivial
connection, for a group inside a finite-dimensional algebra, is cohomologous to a form with
constant coefficients. -/
theorem torusClass_surjective [FiniteDimensional ℝ 𝔸] : Function.Surjective (torusClass d G) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  intro x
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hclosed : Manifold.extDeriv (𝓡 d) η.1.1 = 0 := by
    have h := LinearMap.mem_ker.mp η.2
    change (Connection.trivial (𝓡 d) (FlatTorus d) G).covariantExtDeriv η.1.1 = 0 at h
    rwa [Connection.covariantExtDeriv_trivial] at h
  obtain ⟨L, f, hf, hη⟩ := FlatTorus.exists_eq_const_add_extDeriv η.1.2.1 hclosed
  obtain ⟨P₀, hP₀⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (Submodule.span ℝ (lieAlgebra G))
  set P : 𝔸 →L[ℝ] 𝔸 := (Submodule.span ℝ (lieAlgebra G)).subtypeL.comp P₀ with hP
  have hPid : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), P X = X := fun X hX =>
    congrArg Subtype.val (hP₀ ⟨X, hX⟩)
  set c : Fin d → Submodule.span ℝ (lieAlgebra G) :=
    fun i => P₀ (L (EuclideanSpace.single i (1 : ℝ))) with hc
  set f' : FlatTorus d → 𝔸 := fun q => P (f q) with hf'
  have hf'sm : ContMDiff (𝓡 d) 𝓘(ℝ, 𝔸) ∞ f' := P.contMDiff.comp hf
  have hmem : (fun q : FlatTorus d => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 d) q) (Fin 0) (f' q)) ∈ lieAlgebraForms (𝓡 d) (FlatTorus d) G 0 :=
    ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f').mpr hf'sm, fun q _ => (P₀ (f q)).2⟩
  refine ⟨c, ?_⟩
  symm
  refine (Submodule.Quotient.eq _).mpr ⟨⟨_, hmem⟩, ?_⟩
  change (Connection.trivial (𝓡 d) (FlatTorus d) G).covariantExtDeriv _ =
    η.1.1 - FlatTorus.constForm (fun i => (c i : 𝔸))
  rw [Connection.covariantExtDeriv_trivial]
  funext q
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw]
  have hfd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, 𝔸) f q := (hf q).mdifferentiableAt (by simp)
  have hcomp : HasMFDerivAt (𝓡 d) 𝓘(ℝ, 𝔸) f' q (P.comp (mfderiv (𝓡 d) 𝓘(ℝ, 𝔸) f q)) :=
    (P.hasMFDerivAt (x := f q)).comp q hfd.hasMFDerivAt
  have h1 : Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f' q)) q
      ![w 0] = P (Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q)) q
        ![w 0]) := by
    rw [Manifold.extDeriv_constOfIsEmpty_apply f' q hcomp.mdifferentiableAt (w 0),
      Manifold.extDeriv_constOfIsEmpty_apply f q hfd (w 0), hcomp.mfderiv]
    rfl
  have h2 : Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q)) q
      ![w 0] = η.1.1 q ![w 0] - L (w 0) :=
    eq_sub_of_add_eq' (hη q (w 0)).symm
  have h3 : P (L (w 0)) = FlatTorus.constForm (fun i => (c i : 𝔸)) q ![w 0] := by
    refine Eq.trans ?_ (FlatTorus.constForm_apply (fun i => (c i : 𝔸)) q (w 0)).symm
    rw [FlatTorus.clm_apply_eq_sum L (w 0), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [h1, h2, map_sub, hPid _ (η.1.2.2 q ![w 0]), h3]
  rfl

variable (d G) in
/-- The cohomology of degree one of the trivial connection on the flat torus of dimension `d`,
for a group inside a finite-dimensional algebra, is the space of the families of `d` elements of
the span of the Lie algebra: a family `c` is sent to the class of the form `∑ i, c i dxᵢ`. -/
def torusClassEquiv [FiniteDimensional ℝ 𝔸] : (Fin d → Submodule.span ℝ (lieAlgebra G)) ≃ₗ[ℝ]
    (Connection.trivial (𝓡 d) (FlatTorus d) G).twistedCohomology 1 :=
  LinearEquiv.ofBijective (torusClass d G) ⟨torusClass_injective, torusClass_surjective⟩

/-- The dimension of the cohomology of degree one of the trivial connection on the flat torus of
dimension `d` is `d` times the dimension of the span of the Lie algebra. -/
theorem finrank_twistedCohomology_one_trivial_flatTorus [FiniteDimensional ℝ 𝔸] :
    Module.finrank ℝ ((Connection.trivial (𝓡 d) (FlatTorus d) G).twistedCohomology 1) =
      d * Module.finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
  rw [← (torusClassEquiv d G).finrank_eq, Module.finrank_pi_fintype]
  simp

end Gauge

end
