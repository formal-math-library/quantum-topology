/-
Flat connections given by local coordinates.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.MaurerCartanFlat

/-!
# Flat connections from local coordinates

A one-form on the total space of a smooth principal bundle that is locally, over the base, the
logarithmic derivative of an equivariant coordinate with values in the group is a flat connection.

## Main results

* `PrincipalBundle.mem_flatConnections_of_locally`.
* `PrincipalBundle.trivializationForm_mfderiv_eq_zero_of_eventually`: sections with constant
  coordinate are horizontal.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]

omit [IsManifold IQ ∞ Q.E] in
/-- The form of a coordinate vanishes on maps along which the coordinate is constant. -/
theorem trivializationForm_mfderiv_eq_zero_of_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*}
    [TopologicalSpace N] [ChartedSpace K N] {τ : Q.E → G} {s : N → Q.E} {n : N}
    (hτ : MDifferentiableAt IQ I τ (s n)) (hs : ∀ᶠ m in 𝓝 n, τ (s m) = τ (s n))
    (hsn : MDifferentiableAt J IQ s n) (v : TangentSpace J n) :
    trivializationForm I IQ τ (s n) (mfderiv J IQ s n v) = 0 := by
  have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E => (τ (s n))⁻¹ * τ y) (f := s) n
    (((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)).comp (s n) hτ) hsn rfl v
  have e3 : ((fun y : Q.E => (τ (s n))⁻¹ * τ y) ∘ s) =ᶠ[𝓝 n] fun _ => (1 : G) := by
    filter_upwards [hs] with m hm
    rw [Function.comp_apply, hm, inv_mul_cancel]
  rw [e3.mfderiv_eq, mfderiv_const] at e1
  exact e1.symm

/-- A form that is locally the logarithmic derivative of an equivariant coordinate is a flat
connection. -/
theorem mem_flatConnections_of_locally [FiniteDimensional ℝ E] (hQ : Q.IsSmooth IB I IQ)
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (h : ∀ b : B, ∃ (U : Set B) (τ : Q.E → G), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn IQ I ∞ τ (Q.proj ⁻¹' U) ∧ ∀ q, Q.proj q ∈ U →
        Θ q = trivializationForm I IQ τ q ∧ ∀ g : G, τ (op g • q) = τ q * g) :
    Θ ∈ Q.flatConnections I IQ hQ := by
  have hπ := hQ.contMDiff_proj
  refine ⟨⟨fun v₀ => ?_, fun g p v => ?_, fun p ξ => ?_⟩, fun p v w => ?_⟩
  · obtain ⟨U, τ, hU, hb, hτ, hΘ⟩ := h (Q.proj v₀.1)
    have hV : IsOpen (Q.proj ⁻¹' U) := hU.preimage hπ.continuous
    have ht := (LieGroup.contMDiff_maurerCartan I).comp_contMDiffOn
      (hτ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hV.uniqueMDiffOn)
    have hopen : IsOpen (TotalSpace.proj (F := EQ) (E := (TangentSpace IQ : Q.E → Type _)) ⁻¹'
        (Q.proj ⁻¹' U)) := hV.preimage (FiberBundle.continuous_proj EQ _)
    refine (ht.contMDiffAt (hopen.mem_nhds hb)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hb] with v hv
    have hd : MDifferentiableAt IQ I τ v.1 :=
      (hτ.contMDiffAt (hV.mem_nhds hv)).mdifferentiableAt (by simp)
    have e := mfderiv_comp_apply_of_eq (g := fun h : G => (τ v.1)⁻¹ * h) (f := τ) v.1
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) hd rfl v.2
    rw [(hΘ v.1 hv).1]
    refine Eq.trans e ?_
    have e' : mfderivWithin IQ I τ (Q.proj ⁻¹' U) v.1 = mfderiv IQ I τ v.1 :=
      mfderivWithin_of_isOpen hV hv
    show _ = @id E (mfderiv I I (fun h : G => (τ v.1)⁻¹ * h) (τ v.1)
      (mfderivWithin IQ I τ (Q.proj ⁻¹' U) v.1 v.2))
    rw [e']
    rfl
  · obtain ⟨U, τ, hU, hb, hτ, hΘ⟩ := h (Q.proj p)
    have hV : IsOpen (Q.proj ⁻¹' U) := hU.preimage hπ.continuous
    have hbg : Q.proj (op g • p) ∈ U := by rwa [Q.proj_smul]
    have hF : ∀ (c : G) (q : Q.E), Q.proj q ∈ U → MDifferentiableAt IQ I (fun y => c * τ y) q :=
      fun c q hq => (contMDiffAt_const.mul (hτ.contMDiffAt (hV.mem_nhds hq))).mdifferentiableAt
        (by simp)
    have hg : MDifferentiable IQ IQ (fun q : Q.E => op g • q) :=
      (hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    have hc : ContMDiff I I ∞ (fun h : G => g⁻¹ * h * g⁻¹⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E => (τ (op g • p))⁻¹ * τ y)
      (f := fun q : Q.E => op g • q) p (hF _ _ hbg) (hg p) rfl v
    have e2 := mfderiv_comp_apply_of_eq (g := fun h : G => g⁻¹ * h * g⁻¹⁻¹)
      (f := fun y : Q.E => (τ p)⁻¹ * τ y) p (hc.mdifferentiableAt (by simp)) (hF _ p hb)
      (inv_mul_cancel (τ p)) v
    have e3 : ((fun y : Q.E => (τ (op g • p))⁻¹ * τ y) ∘ fun q : Q.E => op g • q) =ᶠ[𝓝 p]
        (fun h : G => g⁻¹ * h * g⁻¹⁻¹) ∘ fun y : Q.E => (τ p)⁻¹ * τ y := by
      filter_upwards [hV.mem_nhds hb] with y hy
      simp only [Function.comp_apply, (hΘ p hb).2, (hΘ y hy).2, mul_inv_rev, inv_inv, mul_assoc]
    rw [e3.mfderiv_eq] at e1
    rw [(hΘ _ hbg).1, (hΘ p hb).1]
    exact e1.symm.trans e2
  · obtain ⟨U, τ, hU, hb, hτ, hΘ⟩ := h (Q.proj p)
    have hV : IsOpen (Q.proj ⁻¹' U) := hU.preimage hπ.continuous
    have ho : MDifferentiable I IQ (fun a : G => op a • p) :=
      (hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
    have e1 := mfderiv_comp_apply_of_eq (g := fun y : Q.E => (τ p)⁻¹ * τ y)
      (f := fun a : G => op a • p) 1 ((contMDiffAt_const.mul
        (hτ.contMDiffAt (hV.mem_nhds hb))).mdifferentiableAt (by simp)) (ho 1) (by simp) ξ
    have e3 : ((fun y : Q.E => (τ p)⁻¹ * τ y) ∘ fun a : G => op a • p) = id := by
      funext a
      simp only [Function.comp_apply, (hΘ p hb).2, inv_mul_cancel_left, id_eq]
    rw [e3, mfderiv_id] at e1
    rw [(hΘ p hb).1]
    exact e1.symm
  · obtain ⟨U, τ, hU, hb, hτ, hΘ⟩ := h (Q.proj p)
    have hV : IsOpen (Q.proj ⁻¹' U) := hU.preimage hπ.continuous
    rw [LieGroup.curvatureForm_congr_of_eventuallyEq (Θ' := trivializationForm I IQ τ)
      (eventually_of_mem (hV.mem_nhds hb) fun q hq => (hΘ q hq).1)]
    exact LieGroup.curvatureForm_logDeriv (eventually_of_mem (hV.mem_nhds hb) fun q hq =>
      hτ.contMDiffAt (hV.mem_nhds hq)) v w

end PrincipalBundle
