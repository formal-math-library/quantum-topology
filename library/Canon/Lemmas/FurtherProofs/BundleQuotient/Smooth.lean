/-
The parameters of the universal family with an invertible determinant are smooth.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Unobstructed
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameLift
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Mathlib.RingTheory.Smooth.Basic

/-!
# The universal family with an invertible determinant is smooth

Torsors under a smooth linearly reductive group lift along square-zero thickenings, and so do the
sections of a frame.  Their components in the blocks are a frame again, because they lift one, and
the determinant stays invertible.  So every family over the reduction that comes from the universal
one lifts to a family that comes from it.

## Main statements

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.isFrame_of_isFrame_mapPair`: sections that lift a
  frame are a frame.
* `BundleQuotient.Setting.IsThetaFrame.exists_lift`: frames with an invertible determinant lift.
* `BundleQuotient.Setting.IsUniversal.formallySmooth`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Vectors of a finite projective module that become a basis after a surjection with kernel in the
Jacobson radical are a basis. -/
theorem Module.Basis.exists_coe_eq_of_surjective {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (hR : Function.Surjective (algebraMap R R'))
    (hI : RingHom.ker (algebraMap R R') ≤ Ideal.jacobson ⊥) {K K' : Type*} [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Module.Projective R K] [AddCommMonoid K'] [Module R' K']
    {a : ℕ} (e : R' ⊗[R] K ≃ₗ[R'] K') (b' : Module.Basis (Fin a) R' K') {x : Fin a → K}
    (hx : ∀ i, e (1 ⊗ₜ x i) = b' i) : ∃ b : Module.Basis (Fin a) R K, ⇑b = x := by
  let π : (Fin a → R) →ₗ[R] K := Fintype.linearCombination R x
  have hπ : π.baseChange R' =
      ((Algebra.TensorProduct.basis R' (Pi.basisFun R (Fin a))).equiv
        b' (Equiv.refl _) ≪≫ₗ e.symm).toLinearMap :=
    (Algebra.TensorProduct.basis R' (Pi.basisFun R (Fin a))).ext fun i ↦ by
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, Module.Basis.equiv_apply,
        Algebra.TensorProduct.basis_apply, Pi.basisFun_apply, LinearMap.baseChange_tmul,
        Fintype.linearCombination_apply_single, one_smul, Equiv.refl_apply]
      exact ((e.symm_apply_eq).2 (hx i).symm).symm
  have hbij : Function.Bijective π := LinearMap.bijective_of_bijective_baseChange hR hI π
    (by rw [hπ]; exact LinearEquiv.bijective _)
  refine ⟨(Pi.basisFun R (Fin a)).map (LinearEquiv.ofBijective π hbij), funext fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply,
    Fintype.linearCombination_apply_single, one_smul]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {m : ℤ} {f : R →ₐ[k] R'}

/-- Sections that are carried to a frame by a thickening are a frame. -/
theorem Hom.isFrame_of_isFrame_mapPair (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hf : Function.Surjective f) (hI : RingHom.ker f ≤ Ideal.jacobson ⊥)
    (hT : Function.Surjective (T.cech c m)) {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : ∀ i, v i ∈ T.sections c m) (hv' : T'.IsFrame c m (h.mapPair ∘ v)) :
    T.IsFrame c m v := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨hfin, hproj⟩ := T.finite_projective_sections hc hT
  obtain ⟨e, he⟩ :=
    Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc hT
  obtain ⟨hinj, hrange⟩ := T'.isFrame_iff.1 hv'
  let b' := (Pi.basisFun R' (Fin a)).map
    (LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange)
  obtain ⟨b, hb⟩ := Module.Basis.exists_coe_eq_of_surjective (R' := R') hf hI
    (K := LinearMap.ker (T.cechBase c m)) e b'
    (x := fun i ↦ ⟨v i, LinearMap.mem_ker.2 ((T.cechBase_apply _).trans (hv i))⟩)
    fun i ↦ Subtype.ext <| by
      rw [he]
      simp [b', baseSMul, ← Algebra.TensorProduct.one_def,
        Fintype.linearCombination_apply_single]
      rfl
  have h := T.isFrame_of_basis b
  rwa [hb] at h

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} {B : Type u} [CommRing B] [Algebra k B]
  {U : TwoChartTorsor H C B} {v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c}

/-- Frames with an invertible determinant lift along thickenings. -/
theorem Setting.IsThetaFrame.exists_lift {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {f : R →ₐ[k] R'} (hf : Function.Surjective f)
    (hI : RingHom.ker f ≤ nilradical R) {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C R'}
    (h : TwoChartTorsor.Hom f T T₀) {v : Fin D.a → T₀.P₀.rows D.c × T₀.P₁.rows D.c}
    (hv : D.IsThetaFrame l T₀ v) : ∃ w, D.IsThetaFrame l T w ∧ h.mapPair ∘ w = v := by
  have hjac := hI.trans Ideal.radical_le_jacobson
  have hT := h.surjective_cech_of_ker_le D.isComatrix hf hjac hv.surjective_cech
  have hT' := TwoChartTorsor.surjective_cech_mono hT (sub_le_self _ zero_le_one)
  obtain ⟨w, hw, hww⟩ := h.exists_frame_lift D.isComatrix hf hjac hT' hv.isFrame
  let w' : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c := fun j ↦ D.component T (D.frameBlock j) (w j)
  have hw' : h.mapPair ∘ w' = v := by
    funext j
    rw [Function.comp_apply, D.mapPair_component, show h.mapPair (w j) = _ from congr_fun hww j]
    exact D.component_eq_self_iff.2 ⟨hv.fst_eq_zero j, hv.snd_eq_zero j⟩
  refine ⟨w', ?_, hw'⟩
  exact
    { surjective_cech := hT
      isFrame := h.isFrame_of_isFrame_mapPair D.isComatrix hf hjac hT'
        (fun j ↦ D.component_mem_sections (hw.mem j) _) (hw' ▸ hv.isFrame)
      fst_eq_zero := fun j i hi ↦ if_neg hi
      snd_eq_zero := fun j i hi ↦ if_neg hi
      isUnit_theta := fun G₀ G₁ hG ↦ by
        have hG' : T₀.IsGram D.σ (h.mapPair ∘ w') _ _ := hG.map h
        obtain ⟨u, hu⟩ := hv.isUnit_theta _ _ (hw' ▸ hG')
        rw [Setting.theta_map] at hu
        obtain ⟨y, hy⟩ := hf ↑u⁻¹
        have hn : IsNilpotent (1 - D.theta l l G₀ * y) := mem_nilradical.1 (hI (by
          rw [RingHom.mem_ker, map_sub, map_one, map_mul, hy, ← hu, Units.mul_inv, sub_self]))
        exact isUnit_of_mul_isUnit_left (y := y) (by simpa using hn.isUnit_one_sub) }

/-- The parameters of the universal family with an invertible determinant are formally smooth. -/
theorem Setting.IsUniversal.formallySmooth [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hU : D.IsUniversal l U v) :
    Algebra.FormallySmooth k B := by
  refine Algebra.FormallySmooth.of_comp_surjective fun R _ _ I hI χ ↦ ?_
  let f := Ideal.Quotient.mkₐ k I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = I := Ideal.mk_ker
  obtain ⟨T₀, ⟨h₀⟩⟩ := U.exists_hom χ
  have hv₀ := hU.isThetaFrame.map h₀
  obtain ⟨T, ⟨h⟩⟩ := T₀.exists_thickening hμ (f := f) hf (by
    change RingHom.ker f ^ 2 = ⊥
    rw [hker, hI])
  obtain ⟨w, hw, hwv⟩ := hv₀.exists_lift hf (fun x hx ↦ mem_nilradical.2
    ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow (hker ▸ hx) 2)⟩) h
  obtain ⟨ψ, ⟨h', hh'⟩, -⟩ := hU.existsUnique R T w hw
  refine ⟨ψ, (hU.existsUnique _ T₀ _ hv₀).unique ⟨h.comp h', fun j ↦ ?_⟩ ⟨h₀, fun _ ↦ rfl⟩⟩
  rw [TwoChartTorsor.Hom.mapPair_comp, hh']
  exact congr_fun hwv j

end BundleQuotient
