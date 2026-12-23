import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Canon.Lemmas.FormalHom.Sequence

/-!
# Series of endomorphisms commuting with a diagonalisable family

Let `D i` be endomorphisms of a vector space `V` over a field of characteristic zero that are
simultaneously diagonalisable with integral joint weights, and let `z` span the joint eigenspace
of a weight `μ`.  A series `S` of endomorphisms of `V` whose coefficients commute with the `D i`
and which multiplies some series of vectors `u = z + O(ℏ)` by a series of scalars `s` multiplies
`z` itself by `s`, coefficient by coefficient: the projection onto the line of `z` along the
other joint eigenspaces commutes with the coefficients of `S`.  The file also shows that the
tensor product of two simultaneously diagonalisable families is simultaneously diagonalisable.
-/

open PowerSeries
open scoped TensorProduct

namespace FormalHom

variable {K : Type*} [Field K] {ι : Type*} {V : Type*} [AddCommGroup V] [Module K V]

/-- Endomorphisms whose joint eigenspaces of integral weights span the space commute. -/
theorem commute_of_iSup_iInf_eigenspace_eq_top (D : ι → Module.End K V)
    (hdiag : ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) = ⊤) (i j : ι) :
    Commute (D i) (D j) := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) :=
    hdiag ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => (D i * D j) x = (D j * D i) x) hx
    (fun ν y hy => ?_) (by simp) (fun y y' hy hy' => by rw [map_add, map_add, hy, hy'])
  have h : ∀ l, D l y = (ν l : K) • y := fun l =>
    Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hy l)
  rw [Module.End.mul_apply, Module.End.mul_apply, h j, h i, map_smul, map_smul, h i, h j,
    smul_comm]

/-- The joint eigenspaces of integral weights of a family of endomorphisms that is simultaneously
diagonalisable with integral joint weights are independent. -/
theorem iSupIndep_iInf_eigenspace [CharZero K] (D : ι → Module.End K V)
    (hdiag : ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) = ⊤) :
    iSupIndep fun ν : ι → ℤ => ⨅ i, Module.End.eigenspace (D i) (ν i : K) := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo D fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm
      (commute_of_iSup_iInf_eigenspace_eq_top D hdiag j i) φ
  have hinj : Function.Injective fun (ν : ι → ℤ) (i : ι) => (ν i : K) := fun ν ν' h =>
    funext fun i => Int.cast_injective (congrFun h i)
  exact (h.comp hinj).mono fun ν => iInf_mono fun i => Module.End.eigenspace_le_maxGenEigenspace

/-- If the coefficients of a series `S` of endomorphisms commute with a
simultaneously diagonalisable family `D` with integral joint weights, `z` spans the joint
eigenspace of the weight `μ`, and `S` multiplies a series of vectors with constant term `z` by
the series of scalars `s`, then each coefficient of `S` multiplies `z` by the coefficient of
`s`. -/
theorem coeff_apply_eq_of_commute_of_iInf_eigenspace [CharZero K] (D : ι → Module.End K V)
    (hdiag : ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) = ⊤) (μ : ι → ℤ) {z : V}
    (hz : ∀ i, D i z = (μ i : K) • z)
    (hline : ∀ v : V, (∀ i, D i v = (μ i : K) • v) → ∃ a : K, v = a • z)
    (S : PowerSeries (Module.End K V)) (hS : ∀ n i, Commute (coeff n S) (D i))
    {u : Series V} (hu : u.coeff 0 = z) {s : K⟦X⟧} (hSu : Series.endEquiv S u = s • u) (n : ℕ) :
    coeff n S z = coeff n s • z := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero, smul_zero]
  -- the joint eigenspaces, and the sum `W` of those of the weights other than `μ`
  set E : (ι → ℤ) → Submodule K V := fun ν => ⨅ i, Module.End.eigenspace (D i) (ν i : K)
    with hE
  have hmemE : ∀ ν v, v ∈ E ν ↔ ∀ i, D i v = (ν i : K) • v := fun ν v => by
    simp only [hE, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have hEμ : E μ = K ∙ z := by
    refine le_antisymm (fun v hv => ?_) ?_
    · obtain ⟨a, rfl⟩ := hline v ((hmemE μ v).1 hv)
      exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self z)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (hmemE μ z).2 hz
  set W : Submodule K V := ⨆ ν, ⨆ (_ : ν ≠ μ), E ν with hW
  have hc : IsCompl (K ∙ z) W := by
    rw [← hEμ]
    exact ⟨iSupIndep_iInf_eigenspace D hdiag μ,
      codisjoint_iff.2 (by rw [← iSup_split_single E μ]; exact hdiag)⟩
  -- the coefficients of `S` preserve the joint eigenspaces, hence `W`
  have hSE : ∀ m ν v, v ∈ E ν → coeff m S v ∈ E ν := fun m ν v hv =>
    (hmemE ν _).2 fun i => by
      have h := congrArg (fun f : Module.End K V => f v) (hS m i).eq
      simp only [Module.End.mul_apply] at h
      rw [← h, (hmemE ν v).1 hv i, map_smul]
  have hSW : ∀ m v, v ∈ W → coeff m S v ∈ W := by
    intro m v hv
    have hle : W ≤ W.comap (coeff m S) :=
      iSup_le fun ν => iSup_le fun hν w hw =>
        Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν (hSE m ν w hw))
    exact hle hv
  -- the coordinate on `z` along `W`
  let π : V →ₗ[K] K :=
    (LinearEquiv.coord K V z hz0 : (K ∙ z) →ₗ[K] K) ∘ₗ (K ∙ z).projectionOnto W hc
  have hπ : ∀ v, π v • z = ((K ∙ z).projectionOnto W hc v : V) := fun v =>
    LinearEquiv.coord_apply_smul K V z hz0 _
  have hπz : π z = 1 := by
    have h1 : (K ∙ z).projectionOnto W hc z = ⟨z, Submodule.mem_span_singleton_self z⟩ :=
      Submodule.projectionOnto_apply_left hc ⟨z, Submodule.mem_span_singleton_self z⟩
    show LinearEquiv.coord K V z hz0 ((K ∙ z).projectionOnto W hc z) = 1
    rw [h1]
    exact LinearEquiv.coord_self K V z hz0
  have hπW : ∀ w ∈ W, π w = 0 := fun w hw => by
    show LinearEquiv.coord K V z hz0 ((K ∙ z).projectionOnto W hc w) = 0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hc).2 hw, map_zero]
  have hdec : ∀ v, v - π v • z ∈ W := fun v => by
    rw [hπ, ← Submodule.projectionOnto_apply_eq_zero_iff hc, map_sub,
      Submodule.projectionOnto_apply_left, sub_self]
  -- each coefficient of `S` multiplies `z` by a scalar `σ m`, and `π` intertwines
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → K, ∀ m, σ m = π (coeff m S z) := ⟨_, fun _ => rfl⟩
  have hσ : ∀ m, coeff m S z = σ m • z := fun m => by
    obtain ⟨a, ha⟩ := hline _ ((hmemE μ _).1 (hSE m μ z ((hmemE μ z).2 hz)))
    rw [hσdef, ha, map_smul, hπz, smul_eq_mul, mul_one]
  have hπS : ∀ m v, π (coeff m S v) = σ m * π v := fun m v => by
    have h1 : coeff m S v = π v • coeff m S z + coeff m S (v - π v • z) := by
      rw [map_sub, map_smul]
      abel
    rw [h1, map_add, map_smul, hπW _ (hSW m _ (hdec v)), add_zero, smul_eq_mul, mul_comm,
      hσdef]
  -- the equation `S u = s u`, read through `π`, in the domain of power series
  have key : PowerSeries.mk σ * PowerSeries.mk (fun q => π (u.coeff q)) =
      s * PowerSeries.mk (fun q => π (u.coeff q)) := by
    ext m
    have h := congrArg (fun w : Series V => π (w.coeff m)) hSu
    simp only [Series.endEquiv_apply, Series.coeff_ofHom, applySeries_apply, ofSeries_apply,
      Series.coeff_smul_apply, map_sum, map_smul, hπS, smul_eq_mul] at h
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simpa only [PowerSeries.coeff_mk] using h
  have hP : PowerSeries.mk (fun q => π (u.coeff q)) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    rw [PowerSeries.coeff_mk, hu, hπz, map_zero] at h0
    exact one_ne_zero h0
  have hs : PowerSeries.mk σ = s := mul_right_cancel₀ hP key
  rw [hσ n, ← hs, PowerSeries.coeff_mk]

/-- If two families of endomorphisms are simultaneously diagonalisable with
integral joint weights, so is the family of the operators `D i ⊗ 1 + 1 ⊗ D' i` on the tensor
product. -/
theorem iSup_iInf_eigenspace_tensor {V' : Type*} [AddCommGroup V'] [Module K V']
    (D : ι → Module.End K V) (D' : ι → Module.End K V')
    (h : ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) = ⊤)
    (h' : ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D' i) (ν i : K) = ⊤) :
    ⨆ ν : ι → ℤ, ⨅ i,
      Module.End.eigenspace ((D i).rTensor V' + (D' i).lTensor V) (ν i : K) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul v v' =>
    have hv : v ∈ ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D i) (ν i : K) :=
      h ▸ Submodule.mem_top
    have hv' : v' ∈ ⨆ ν : ι → ℤ, ⨅ i, Module.End.eigenspace (D' i) (ν i : K) :=
      h' ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v => v ⊗ₜ[K] v' ∈ ⨆ ν : ι → ℤ, ⨅ i,
      Module.End.eigenspace ((D i).rTensor V' + (D' i).lTensor V) (ν i : K)) hv
      (fun ν v hv => ?_) ?_ fun a b ha hb => ?_
    · refine Submodule.iSup_induction _ (motive := fun v' => v ⊗ₜ[K] v' ∈ ⨆ ν : ι → ℤ, ⨅ i,
        Module.End.eigenspace ((D i).rTensor V' + (D' i).lTensor V) (ν i : K)) hv'
        (fun ν' v' hv' => ?_) ?_ fun a b ha hb => ?_
      · refine Submodule.mem_iSup_of_mem (ν + ν') ((Submodule.mem_iInf _).2 fun i => ?_)
        rw [Module.End.mem_eigenspace_iff, LinearMap.add_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv i),
          Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv' i), Pi.add_apply,
          Int.cast_add, add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ ha hb
    · rw [TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ ha hb

end FormalHom
