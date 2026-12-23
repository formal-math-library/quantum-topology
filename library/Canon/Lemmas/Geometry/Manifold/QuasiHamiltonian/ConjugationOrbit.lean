import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Geometry.Manifold.Slice.Orbit

/-!
# Centralisers in a Lie group

For the conjugation action of a Lie group `G` on itself the differential of the orbit map of `μ`
has the fixed vectors of `Ad μ` as kernel.  The centraliser of `μ` therefore has slices tangent to
`ker (Ad μ - 1)`.

## Main statements

* `LieGroup.orbitMapDeriv_conj_eq_zero_iff`: the kernel of the conjugation orbit map.
* `LieGroup.nonempty_sliceAt_centralizer`: slices of the centraliser.
* `LieGroup.range_mfderiv_param_centralizer`: their tangent space.
-/

open Set Function Module
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] in
/-- Conjugation is a smooth action of a Lie group on itself. -/
theorem contMDiffSMul_conj :
    letI a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
    letI : SMul G G := a.toSMul
    ContMDiffSMul I I ∞ G G :=
  letI a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  letI : SMul G G := a.toSMul
  ⟨((contMDiff_fst (I := I) (J := I)).mul contMDiff_snd).mul contMDiff_fst.inv⟩

omit [FiniteDimensional ℝ E] in
/-- The differential at `1` of `g ↦ g μ g⁻¹` kills exactly the fixed vectors of `Ad μ`. -/
theorem orbitMapDeriv_conj_eq_zero_iff (μ : G) (ξ : GroupLieAlgebra I G) :
    letI a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
    letI : SMul G G := a.toSMul
    Manifold.orbitMapDeriv I I μ (1 : G) ξ = 0 ↔ adjointRep I μ ξ = ξ := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  have : ContMDiffSMul I I ∞ G G := contMDiffSMul_conj
  have h := leftMaurerCartan_mfderiv_generatingVectorField (I := I) (J := I) (Φ := id) (x := μ)
    mdifferentiableAt_id (fun g => rfl) ξ
  rw [mfderiv_id] at h
  constructor
  · intro h0
    have h1 : leftMaurerCartan I μ ![generatingVectorField I I ξ μ] = (0 : E) := by
      rw [leftMaurerCartan_apply,
        show generatingVectorField I I ξ μ = (0 : TangentSpace I μ) from h0, map_zero]
      rfl
    have h2 : adjointRep I μ⁻¹ ξ = ξ := sub_eq_zero.1 (h.symm.trans h1)
    conv_lhs => rw [← h2]
    exact adjointRep_apply_inv μ ξ
  · intro hξ
    have h2 : @id E (adjointRep I μ⁻¹ ξ) - @id E ξ = 0 :=
      sub_eq_zero.2 ((congrArg (adjointRep I μ⁻¹) hξ).symm.trans (adjointRep_inv_apply μ ξ))
    have h3 : mfderiv I I (fun k : G => μ⁻¹ * k) μ (generatingVectorField I I ξ μ) =
        (0 : TangentSpace I (μ⁻¹ * μ)) := h.trans h2
    have hinj := mfderiv_comp_apply_of_eq (I'' := I) (g := fun k : G => μ * k)
      (f := fun k : G => μ⁻¹ * k) μ (mdifferentiableAt_const_mul μ 1)
      (mdifferentiableAt_const_mul μ⁻¹ μ) (inv_mul_cancel μ) (generatingVectorField I I ξ μ)
    rw [show ((fun k : G => μ * k) ∘ fun k : G => μ⁻¹ * k) = id from
      funext fun k => mul_inv_cancel_left μ k, mfderiv_id] at hinj
    refine hinj.trans ?_
    exact (congrArg (mfderiv I I (fun k : G => μ * k) 1) h3).trans (map_zero _)

omit [FiniteDimensional ℝ E] in
/-- The kernel of the conjugation orbit map is `ker (Ad μ - 1)`. -/
theorem ker_orbitMapDeriv_conj (μ : G) :
    letI a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
    letI : SMul G G := a.toSMul
    LinearMap.ker (Manifold.orbitMapDeriv I I μ (1 : G)) =
      LinearMap.ker ((adjointRep I μ : E →L[ℝ] E).toLinearMap - LinearMap.id) := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  ext ξ
  simp only [LinearMap.mem_ker]
  exact (orbitMapDeriv_conj_eq_zero_iff μ ξ).trans sub_eq_zero.symm

variable [I.Boundaryless]

/-- The centraliser of `μ` has slice data at each of its elements, with the dimension of
`ker (Ad μ - 1)`. -/
theorem nonempty_sliceAt_centralizer (μ : G) {k : ℕ}
    (hk : finrank ℝ (LinearMap.ker ((adjointRep I μ : E →L[ℝ] E).toLinearMap - LinearMap.id)) = k)
    {h : G} (hh : h ∈ Subgroup.centralizer ({μ} : Set G)) :
    Nonempty (Manifold.SliceAt I (EuclideanSpace ℝ (Fin k))
      (Subgroup.centralizer ({μ} : Set G) : Set G) h) := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  have : ContMDiffSMul I I ∞ G G := contMDiffSMul_conj
  have hS : ((MulAction.stabilizer G μ : Subgroup G) : Set G) =
      (Subgroup.centralizer ({μ} : Set G) : Set G) := by
    ext g
    rw [SetLike.mem_coe, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      Subgroup.mem_centralizer_singleton_iff]
    show g * μ * g⁻¹ = μ ↔ _
    rw [mul_inv_eq_iff_eq_mul]
  rw [← hS]
  refine Manifold.nonempty_sliceAt_stabilizer (I := I) (J := I) μ ((?_ : _ = _).trans hk) ?_
  · exact congrArg (fun S : Submodule ℝ E => finrank ℝ S) (ker_orbitMapDeriv_conj μ)
  · have h' : h ∈ ((MulAction.stabilizer G μ : Subgroup G) : Set G) := hS ▸ hh
    exact MulAction.mem_stabilizer_iff.1 h'

omit [I.Boundaryless] in
/-- A parametrisation of a slice of the centraliser of `μ` at `1`, of the dimension of
`ker (Ad μ - 1)`, has this kernel as the image of its differential. -/
theorem range_mfderiv_param_centralizer (μ : G) {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (hk : finrank ℝ (LinearMap.ker ((adjointRep I μ : E →L[ℝ] E).toLinearMap - LinearMap.id)) =
      finrank ℝ A)
    (d : Manifold.SliceAt I A (Subgroup.centralizer ({μ} : Set G) : Set G) 1) :
    LinearMap.range (show A →ₗ[ℝ] E from
        (mfderiv 𝓘(ℝ, A) I d.param (d.proj 1)).toLinearMap) =
      LinearMap.ker ((adjointRep I μ : E →L[ℝ] E).toLinearMap - LinearMap.id) := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  have : ContMDiffSMul I I ∞ G G := contMDiffSMul_conj
  obtain ⟨hv, hp1⟩ := d.param_proj 1 ⟨one_mem _, d.mem_U⟩
  have hps : MDifferentiableAt 𝓘(ℝ, A) I d.param (d.proj 1) :=
    (d.contMDiffOn_param.contMDiffAt (d.isOpen_V.mem_nhds hv)).mdifferentiableAt (by simp)
  let P : A →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, A) I d.param (d.proj 1)).toLinearMap
  show LinearMap.range P = _
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [← ker_orbitMapDeriv_conj]
    have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, A)) (I'' := I) (g := fun g : G => g • μ)
      (f := d.param) (d.proj 1) 
      ((Manifold.contMDiff_orbitMap (I := I) (J := I) μ 1).mdifferentiableAt (by simp))
      hps hp1 v
    have hev : ((fun g : G => g • μ) ∘ d.param) =ᶠ[nhds (d.proj 1)] fun _ => μ := by
      filter_upwards [d.isOpen_V.mem_nhds hv] with w hw
      show d.param w * μ * (d.param w)⁻¹ = μ
      rw [mul_inv_eq_iff_eq_mul]
      exact Subgroup.mem_centralizer_singleton_iff.1 (d.proj_param w hw).1.1
    rw [hev.mfderiv_eq, mfderiv_const] at h1
    exact h1.symm
  · refine Eq.trans ?_ hk.symm
    refine LinearMap.finrank_range_of_inj (f := P) fun x y hab => ?_
    have hπ : MDifferentiableAt I 𝓘(ℝ, A) d.proj (d.param (d.proj 1)) := by
      rw [hp1]
      exact (d.contMDiffOn_proj.contMDiffAt (d.isOpen_U.mem_nhds d.mem_U)).mdifferentiableAt
        (by simp)
    have hid : ∀ v : A, mfderiv I 𝓘(ℝ, A) d.proj (d.param (d.proj 1))
        (mfderiv 𝓘(ℝ, A) I d.param (d.proj 1) v) = v := fun v => by
      have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, A)) (g := d.proj) (f := d.param) (d.proj 1)
        hπ hps v
      have hev : (d.proj ∘ d.param) =ᶠ[nhds (d.proj 1)] id := by
        filter_upwards [d.isOpen_V.mem_nhds hv] with w hw
        exact (d.proj_param w hw).2
      rw [hev.mfderiv_eq, mfderiv_id] at h2
      exact h2.symm
    exact (hid x).symm.trans
      ((congrArg (mfderiv I 𝓘(ℝ, A) d.proj (d.param (d.proj 1))) hab).trans (hid y))

end LieGroup

end
