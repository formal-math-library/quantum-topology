/-
Parallel sections of a connection and of its pull-back along a smooth surjection.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Gauge.Stabilizer

/-!
# Parallel sections and coverings

Let `π : N → M` be a smooth map and let the connection `B` on `N` be the pull-back of the
connection `A` on `M`: `B v = A (dπ v)`.  A parallel section `f` of the adjoint bundle for `A`
gives the parallel section `f ∘ π` for `B`.  If `B` is the image `u⁻¹ du` of the trivial
connection under a gauge transformation `u` and `N` is connected, the parallel sections for `B`
are the functions `u⁻¹ Y u` with `Y` constant, and `f ∘ π` takes the same value at two points of
a fibre of `π`: the matrix `Y` commutes with `u y * (u x)⁻¹` whenever `π x = π y`.  For `SU(2)`
two such elements that do not commute force `Y = 0`; when `π` is surjective the cohomology of
degree zero of `A` vanishes.  Conversely, when `π` is a surjective local diffeomorphism, every
`Y` in `su(2)` commuting with these elements gives a parallel section for `A`; if the elements
are all `1` or `-1` the cohomology of degree zero has dimension three.  This applies to the
quotients of the three-sphere by finite groups of unit quaternions.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open SU2Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- If the connection `B` on `N` is the pull-back of the connection `A` on `M` along the smooth
map `π`, every parallel section `f` for `A` gives the parallel section `f ∘ π` for `B`. -/
theorem Connection.comp_mem_parallelFunctions {π : N → M} (hπ : ContMDiff I' I ∞ π)
    {A : Connection I M G} {B : Connection I' N G}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    {f : M → 𝔸} (hf : f ∈ A.parallelFunctions) : f ∘ π ∈ B.parallelFunctions := by
  obtain ⟨hsm, hmem, hd⟩ := (A.mem_parallelFunctions_iff f).mp hf
  refine (B.mem_parallelFunctions_iff _).mpr ⟨hsm.comp hπ, fun x => hmem (π x), fun x v => ?_⟩
  have hcomp : mfderiv I' 𝓘(ℝ, 𝔸) (f ∘ π) x =
      (mfderiv I 𝓘(ℝ, 𝔸) f (π x)).comp (mfderiv I' I π x) :=
    mfderiv_comp x ((hsm (π x)).mdifferentiableAt (by simp))
      ((hπ x).mdifferentiableAt (by simp))
  rw [hcomp, hB]
  exact hd (π x) (mfderiv I' I π x v)

/-- If the connection `B` on `N` is the pull-back of the connection `A` on `M` along the smooth
surjection `π` with surjective differentials, a smooth function `f` on `M` is a parallel section
for `A` as soon as `f ∘ π` is a parallel section for `B`. -/
theorem Connection.mem_parallelFunctions_of_comp {π : N → M} (hπ : ContMDiff I' I ∞ π)
    (hsurj : Function.Surjective π) (hdπ : ∀ x, Function.Surjective (mfderiv I' I π x))
    {A : Connection I M G} {B : Connection I' N G}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    {f : M → 𝔸} (hf : ContMDiff I 𝓘(ℝ, 𝔸) ∞ f) (hfB : f ∘ π ∈ B.parallelFunctions) :
    f ∈ A.parallelFunctions := by
  obtain ⟨-, hmem, hd⟩ := (B.mem_parallelFunctions_iff _).mp hfB
  refine (A.mem_parallelFunctions_iff f).mpr ⟨hf, fun p => ?_, fun p w => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj p
    exact hmem x
  · obtain ⟨x, rfl⟩ := hsurj p
    obtain ⟨v, rfl⟩ := hdπ x w
    have hcomp : mfderiv I' 𝓘(ℝ, 𝔸) (f ∘ π) x =
        (mfderiv I 𝓘(ℝ, 𝔸) f (π x)).comp (mfderiv I' I π x) :=
      mfderiv_comp x ((hf (π x)).mdifferentiableAt (by simp))
        ((hπ x).mdifferentiableAt (by simp))
    have h := hd x v
    rw [hcomp, hB] at h
    exact h

/-- On a connected manifold the parallel sections for the trivial connection are constant. -/
theorem Connection.eq_of_mem_parallelFunctions_trivial [PreconnectedSpace M] {f : M → 𝔸}
    (hf : f ∈ (Connection.trivial I M G).parallelFunctions) (x y : M) : f x = f y := by
  obtain ⟨η, rfl⟩ := hf
  have h : Manifold.extDeriv I η.1.1 + Manifold.wedgeOne I (commutator 𝔸)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) η.1.1 = 0 := LinearMap.mem_ker.mp η.2
  rw [Manifold.wedgeOne_zero_left, add_zero] at h
  exact Manifold.eq_of_extDeriv_eq_zero η.1.2.1 h x y

/-- A matrix of `su(2)` that commutes with two matrices of `SU(2)` which do not commute with each
other is zero. -/
theorem eq_zero_of_mem_su2_of_commute_of_not_commute {Y U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ su2) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (h1 : U * Y = Y * U) (h2 : V * Y = Y * V)
    (hne : U * V ≠ V * U) : Y = 0 := by
  by_contra hY0
  apply hne
  have h1' := (commute_iff_commute_vecPart ⟨U, hU⟩ Y).mp h1
  have h2' := (commute_iff_commute_vecPart ⟨V, hV⟩ Y).mp h2
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hY
  have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hcon
    rw [not_or, not_or, not_not, not_not, not_not] at hcon
    exact hY0 (su2Mat_eq_zero_iff.mpr hcon)
  have key : vecPart U * vecPart V = vecPart V * vecPart U := by
    unfold vecPart at h1' h2' ⊢
    rw [su2Mat_commute_iff] at h1' h2' ⊢
    obtain ⟨e1, e2, e3⟩ := h1'
    obtain ⟨e1', e2', e3'⟩ := h2'
    set p := (U 0 0).im
    set q := (U 0 1).re
    set r := (U 0 1).im
    set p' := (V 0 0).im
    set q' := (V 0 1).re
    set r' := (V 0 1).im
    have a1 : a * (q * r' - r * q') = 0 := by linear_combination q * e2' + r * e3' + p' * e1
    have b1 : b * (q * r' - r * q') = 0 := by linear_combination q' * e1 - q * e1'
    have c1 : c * (q * r' - r * q') = 0 := by linear_combination r' * e1 - r * e1'
    have a2 : a * (r * p' - p * r') = 0 := by linear_combination p' * e2 - p * e2'
    have b2 : b * (r * p' - p * r') = 0 := by linear_combination r * e3' + p * e1' + q' * e2
    have c2 : c * (r * p' - p * r') = 0 := by linear_combination r' * e2 - r * e2'
    have a3 : a * (p * q' - q * p') = 0 := by linear_combination p' * e3 - p * e3'
    have b3 : b * (p * q' - q * p') = 0 := by linear_combination q' * e3 - q * e3'
    have c3 : c * (p * q' - q * p') = 0 := by linear_combination p * e1' + q * e2' + r' * e3
    rcases habc with h | h | h
    · exact ⟨(mul_eq_zero.mp a1).resolve_left h, (mul_eq_zero.mp a2).resolve_left h,
        (mul_eq_zero.mp a3).resolve_left h⟩
    · exact ⟨(mul_eq_zero.mp b1).resolve_left h, (mul_eq_zero.mp b2).resolve_left h,
        (mul_eq_zero.mp b3).resolve_left h⟩
    · exact ⟨(mul_eq_zero.mp c1).resolve_left h, (mul_eq_zero.mp c2).resolve_left h,
        (mul_eq_zero.mp c3).resolve_left h⟩
  have hU' : U = ((U 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + vecPart U :=
    eq_smul_one_add_vecPart ⟨U, hU⟩
  have hV' : V = ((V 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + vecPart V :=
    eq_smul_one_add_vecPart ⟨V, hV⟩
  have hcomm : ∀ (s t : ℝ) (X Z : Matrix (Fin 2) (Fin 2) ℂ), X * Z = Z * X →
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + X) * (t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Z) =
        (t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Z) * (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) + X) := by
    intro s t X Z hXZ
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, hXZ, mul_comm t s]
    abel
  have := hcomm (U 0 0).re (V 0 0).re _ _ key
  rwa [← hU', ← hV'] at this

/-- Let the `SU(2)`-connection `B` on the connected manifold `N` be the pull-back of `A` along
the smooth map `π : N → M`, and let `B` be the image `u⁻¹ du` of the trivial connection under the
gauge transformation `u`.  If `π x₁ = π y₁` and `π x₂ = π y₂` and the matrices `u y₁ * (u x₁)⁻¹`
and `u y₂ * (u x₂)⁻¹` do not commute, every parallel section for `A` vanishes on the image of
`π`. -/
theorem Connection.eq_zero_of_mem_parallelFunctions_of_cover [PreconnectedSpace N]
    {π : N → M} (hπ : ContMDiff I' I ∞ π)
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : Connection I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    (u : GaugeTransformation I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hu : u.Carries (Connection.trivial I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)) B)
    {x₁ y₁ x₂ y₂ : N} (h₁ : π x₁ = π y₁) (h₂ : π x₂ = π y₂)
    (hne : u y₁ * Ring.inverse (u x₁) * (u y₂ * Ring.inverse (u x₂)) ≠
      u y₂ * Ring.inverse (u x₂) * (u y₁ * Ring.inverse (u x₁)))
    {f : M → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ A.parallelFunctions) (x : N) :
    f (π x) = 0 := by
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ Ring.inverse a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha
  have hl : ∀ z, Ring.inverse (u z) * u z = 1 := fun z =>
    Ring.inverse_mul_cancel _ (hG _ (u.mem' z)).1
  have hfB : f ∘ π ∈ B.parallelFunctions := Connection.comp_mem_parallelFunctions hπ hB hf
  set φ := (GaugeTransformation.parallelFunctionsEquiv hG u hu).symm ⟨f ∘ π, hfB⟩ with hφ
  have hφv : ∀ z, φ.1 z = u z * f (π z) * Ring.inverse (u z) := fun z => rfl
  have hconst : ∀ z w, φ.1 z = φ.1 w := Connection.eq_of_mem_parallelFunctions_trivial φ.2
  have hmem : φ.1 x ∈ su2 := by
    have := ((Connection.mem_parallelFunctions_iff _ _).mp φ.2).2.1 x
    rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
  have hcomm : ∀ z w : N, π z = π w →
      u w * Ring.inverse (u z) * φ.1 x = φ.1 x * (u w * Ring.inverse (u z)) := by
    intro z w hzw
    have e1 : u w * Ring.inverse (u z) * φ.1 x = u w * f (π z) * Ring.inverse (u z) := by
      rw [hconst x z, hφv z, mul_assoc (u w), ← mul_assoc (Ring.inverse (u z)),
        ← mul_assoc (Ring.inverse (u z)), hl z, one_mul, ← mul_assoc]
    have e2 : φ.1 x * (u w * Ring.inverse (u z)) = u w * f (π z) * Ring.inverse (u z) := by
      rw [hconst x w, hφv w, ← hzw, mul_assoc (u w * f (π z)), ← mul_assoc (Ring.inverse (u w)),
        hl w, one_mul]
    rw [e1, e2]
  have hzero : φ.1 x = 0 :=
    eq_zero_of_mem_su2_of_commute_of_not_commute hmem
      (mul_mem (u.mem' y₁) (hG _ (u.mem' x₁)).2) (mul_mem (u.mem' y₂) (hG _ (u.mem' x₂)).2)
      (hcomm x₁ y₁ h₁) (hcomm x₂ y₂ h₂) hne
  have hfx : f (π x) = Ring.inverse (u x) * φ.1 x * u x := by
    rw [hφv x, ← mul_assoc, ← mul_assoc, hl x, one_mul, mul_assoc, hl x, mul_one]
  rw [hfx, hzero, mul_zero, zero_mul]

/-- Let the `SU(2)`-connection `B` on the connected manifold `N` be the pull-back of `A` along
the smooth surjection `π : N → M`, and let `B` be the image `u⁻¹ du` of the trivial connection
under the gauge transformation `u`.  If `π x₁ = π y₁` and `π x₂ = π y₂` and the matrices
`u y₁ * (u x₁)⁻¹` and `u y₂ * (u x₂)⁻¹` do not commute, the cohomology of degree zero of `A`
vanishes. -/
theorem Connection.subsingleton_twistedCohomology_zero_of_cover [PreconnectedSpace N]
    {π : N → M} (hπ : ContMDiff I' I ∞ π) (hsurj : Function.Surjective π)
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : Connection I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    (u : GaugeTransformation I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hu : u.Carries (Connection.trivial I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)) B)
    {x₁ y₁ x₂ y₂ : N} (h₁ : π x₁ = π y₁) (h₂ : π x₂ = π y₂)
    (hne : u y₁ * Ring.inverse (u x₁) * (u y₂ * Ring.inverse (u x₂)) ≠
      u y₂ * Ring.inverse (u x₂) * (u y₁ * Ring.inverse (u x₁))) :
    Subsingleton (A.twistedCohomology 0) := by
  rw [Connection.subsingleton_twistedCohomology_zero_iff_function]
  intro f hf hmem hd p
  obtain ⟨x, rfl⟩ := hsurj p
  exact Connection.eq_zero_of_mem_parallelFunctions_of_cover hπ hB u hu h₁ h₂ hne
    ((A.mem_parallelFunctions_iff f).mpr ⟨hf, hmem, hd⟩) x

/-- Let the `SU(2)`-connection `B` on `N` be the pull-back of `A` along the surjective smooth
local diffeomorphism `π : N → M`, and let `B` be the image `u⁻¹ du` of the trivial connection
under the gauge transformation `u`.  Every matrix `Y` of `su(2)` that commutes with the matrices
`u y * (u x)⁻¹`, for `π x = π y`, gives a parallel section `f` for `A`, with
`f (π x) = (u x)⁻¹ * Y * u x`. -/
theorem Connection.exists_mem_parallelFunctions_of_cover {n : WithTop ℕ∞} (hn : ∞ ≤ n)
    {π : N → M} (hπ : IsLocalDiffeomorph I' I n π) (hsurj : Function.Surjective π)
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : Connection I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    (u : GaugeTransformation I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hu : u.Carries (Connection.trivial I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)) B)
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ∈ su2)
    (hcomm : ∀ x y : N, π x = π y →
      u y * Ring.inverse (u x) * Y = Y * (u y * Ring.inverse (u x))) :
    ∃ f ∈ A.parallelFunctions, ∀ x : N, f (π x) = Ring.inverse (u x) * Y * u x := by
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ Ring.inverse a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha
  have hl : ∀ z, Ring.inverse (u z) * u z = 1 := fun z =>
    Ring.inverse_mul_cancel _ (hG _ (u.mem' z)).1
  have hn0 : n ≠ 0 := fun h0 => by
    rw [h0] at hn
    exact absurd hn (by simp)
  have hYpar : (fun _ : N => Y) ∈
      (Connection.trivial I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)).parallelFunctions :=
    Connection.const_mem_parallelFunctions _
      (by rw [span_lieAlgebra_specialUnitaryGroup_two]; exact hY) fun x v => by
        change Y * (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 * Y
        rw [mul_zero, zero_mul]
  set ψ := GaugeTransformation.parallelFunctionsEquiv hG u hu ⟨_, hYpar⟩ with hψ
  have hψv : ∀ z, ψ.1 z = Ring.inverse (u z) * Y * u z := fun z => rfl
  have hfπ : (fun p => ψ.1 (Function.surjInv hsurj p)) ∘ π = ψ.1 := by
    funext x
    change ψ.1 (Function.surjInv hsurj (π x)) = ψ.1 x
    rw [hψv, hψv]
    have hc := hcomm _ _ (Function.surjInv_eq hsurj (π x))
    have e1 : Ring.inverse (u x) * (u x * Ring.inverse (u (Function.surjInv hsurj (π x))) * Y) *
        u (Function.surjInv hsurj (π x)) =
        Ring.inverse (u (Function.surjInv hsurj (π x))) * Y *
          u (Function.surjInv hsurj (π x)) := by
      rw [← mul_assoc, ← mul_assoc, hl x, one_mul]
    have e2 : Ring.inverse (u x) * (Y * (u x * Ring.inverse (u (Function.surjInv hsurj (π x))))) *
        u (Function.surjInv hsurj (π x)) = Ring.inverse (u x) * Y * u x := by
      rw [← mul_assoc Y, ← mul_assoc, mul_assoc, hl, mul_one, ← mul_assoc]
    rw [← e1, hc, e2]
  have hfsm : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun p => ψ.1 (Function.surjInv hsurj p)) := by
    intro p
    obtain ⟨x, rfl⟩ := hsurj p
    have h2 : (hπ x).localInverse (π x) = x :=
      (hπ x).localInverse_left_inv (hπ x).localInverse_mem_target
    have h3 : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (((fun p => ψ.1 (Function.surjInv hsurj p)) ∘ π) ∘ (hπ x).localInverse) (π x) :=
      ContMDiffAt.comp (π x) (by
        rw [h2, hfπ]
        exact ((B.mem_parallelFunctions_iff _).mp ψ.2).1 x)
        ((hπ x).localInverse_contMDiffAt.of_le hn)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(hπ x).localInverse_eventuallyEq_right] with y hy
    have hy' : π ((hπ x).localInverse y) = y := hy
    rw [Function.comp_apply, Function.comp_apply, hy']
  refine ⟨fun p => ψ.1 (Function.surjInv hsurj p),
    Connection.mem_parallelFunctions_of_comp (hπ.contMDiff.of_le hn) hsurj
      (fun x => ((hπ x).mfderivToContinuousLinearEquiv hn0).surjective) hB hfsm
      (by rw [hfπ]; exact ψ.2),
    fun x => ?_⟩
  rw [← hψv]
  exact congrFun hfπ x

/-- Let the `SU(2)`-connection `B` on `N` be the pull-back of `A` along the surjective smooth
local diffeomorphism `π : N → M`, with `M` connected, and let `B` be the image `u⁻¹ du` of the
trivial connection under the gauge transformation `u`.  If the matrices `u y * (u x)⁻¹`, for
`π x = π y`, are all `1` or `-1`, the cohomology of degree zero of `A` has dimension three. -/
theorem Connection.finrank_twistedCohomology_zero_of_cover [Nonempty N] [PreconnectedSpace M]
    {n : WithTop ℕ∞} (hn : ∞ ≤ n)
    {π : N → M} (hπ : IsLocalDiffeomorph I' I n π) (hsurj : Function.Surjective π)
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : Connection I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hB : ∀ (x : N) (v : TangentSpace I' x), B x ![v] = A (π x) ![mfderiv I' I π x v])
    (u : GaugeTransformation I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hu : u.Carries (Connection.trivial I' N (Matrix.specialUnitaryGroup (Fin 2) ℂ)) B)
    (hcen : ∀ x y : N, π x = π y →
      u y * Ring.inverse (u x) = 1 ∨ u y * Ring.inverse (u x) = -1) :
    Module.finrank ℝ (A.twistedCohomology 0) = 3 := by
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ Ring.inverse a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha
  have hl : Ring.inverse (u x₀) * u x₀ = 1 := Ring.inverse_mul_cancel _ (hG _ (u.mem' x₀)).1
  have hmap : A.parallelFunctions.map (LinearMap.proj (π x₀) :
      (M → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) = su2 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      have := ((A.mem_parallelFunctions_iff f).mp hf).2.1 (π x₀)
      rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
    · intro Z hZ
      obtain ⟨w, hw⟩ := (hG _ (u.mem' x₀)).1
      have hinv : Ring.inverse (u x₀) = ((w⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← hw, Ring.inverse_unit]
      have hY : u x₀ * Z * Ring.inverse (u x₀) ∈ su2 := by
        have h1 := units_conj_mem_span_lieAlgebra (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) w
          (hw ▸ u.mem' x₀) (hinv ▸ (hG _ (u.mem' x₀)).2)
          (X := Z) (by rw [span_lieAlgebra_specialUnitaryGroup_two]; exact hZ)
        rw [span_lieAlgebra_specialUnitaryGroup_two] at h1
        rw [hinv]
        change u.toFun x₀ * Z * _ ∈ su2
        rw [← hw]
        exact h1
      obtain ⟨f, hf, hfv⟩ := Connection.exists_mem_parallelFunctions_of_cover hn hπ hsurj hB u hu
        hY
        fun x y hxy => by
          rcases hcen x y hxy with h | h
          · rw [h, one_mul, mul_one]
          · rw [h, neg_one_mul, mul_neg_one]
      refine ⟨f, hf, ?_⟩
      change f (π x₀) = Z
      rw [hfv x₀, ← mul_assoc, ← mul_assoc, hl, one_mul, mul_assoc, hl, mul_one]
  rw [A.finrank_twistedCohomology_zero_eq_finrank_map (π x₀), hmap, SU2Rep.finrank_su2]

end Gauge
