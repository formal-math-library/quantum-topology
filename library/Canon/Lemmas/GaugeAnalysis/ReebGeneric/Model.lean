/-
A compact contact manifold inside a Euclidean space, given by a smooth retraction and a one-form.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Calculus
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.SmoothSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Reeb fields of the conformal changes of a contact form

A compact contact three-manifold is presented inside a finite-dimensional inner product space `E`
by its image `S`, a smooth map `proj` of `E` which retracts an open set onto `S` and a one-form
`form` on `E` which restricts to a contact form.  For a smooth function `G` on `E` the Reeb vector
of `exp G • form` extends to a compactly supported smooth field on `E` which is an explicit
expression in the value and differential of `G`.

## Main definitions and results

* `GaugeAnalysis.ReebGeneric.ContactModel`.
* `GaugeAnalysis.ReebGeneric.ContactModel.field`: the Reeb field of `exp G • form`.
* `GaugeAnalysis.ReebGeneric.ContactModel.variation`: its derivative in the direction of a function.
* `GaugeAnalysis.ReebGeneric.ContactModel.eq_zero_of_annihilates`: the pointwise uniqueness.
-/

open Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric

/-- A compact three-dimensional contact submanifold of `E`, given by a retraction and a form. -/
structure ContactModel (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The submanifold. -/
  carrier : Set E
  /-- The retraction. -/
  proj : E → E
  /-- The neighbourhood retracted onto the submanifold. -/
  nhd : Set E
  /-- The one-form. -/
  form : E → E →L[ℝ] ℝ
  isCompact_carrier : IsCompact carrier
  contDiff_proj : ContDiff ℝ ∞ proj
  isOpen_nhd : IsOpen nhd
  subset_nhd : carrier ⊆ nhd
  proj_mem : ∀ z ∈ nhd, proj z ∈ carrier
  proj_eq : ∀ z ∈ carrier, proj z = z
  contDiff_form : ContDiff ℝ ∞ form
  finrank_tangent : ∀ z ∈ carrier, Module.finrank ℝ (fderiv ℝ proj z).range = 3
  eq_zero : ∀ z ∈ carrier, ∀ u, fderiv ℝ proj z u = u → form z u = 0 →
    (∀ v, fderiv ℝ proj z v = v → formDeriv form z u v = 0) → u = 0
  exists_reeb : ∀ z ∈ carrier, ∃ u, fderiv ℝ proj z u = u ∧ form z u = 1 ∧
    ∀ v, fderiv ℝ proj z v = v → formDeriv form z u v = 0

namespace ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) {z : E}

/-- The derivative of the retraction, the projection on the tangent space at points of `S`. -/
def P (z : E) : E →L[ℝ] E := fderiv ℝ C.proj z

/-- The vector `v` is tangent to `S` at `z`. -/
def Tangent (z v : E) : Prop := C.P z v = v

omit [FiniteDimensional ℝ E] in
theorem contDiff_P : ContDiff ℝ ∞ C.P := C.contDiff_proj.fderiv_right (by simp)

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_proj (z : E) : HasFDerivAt C.proj (C.P z) z :=
  (C.contDiff_proj.differentiable (by simp) z).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem mem_nhd_nhds (hz : z ∈ C.carrier) : C.nhd ∈ 𝓝 z :=
  C.isOpen_nhd.mem_nhds (C.subset_nhd hz)

omit [FiniteDimensional ℝ E] in
theorem P_comp_P (hz : z ∈ C.carrier) (v : E) : C.P z (C.P z v) = C.P z v := by
  have h1 : (C.proj ∘ C.proj) =ᶠ[𝓝 z] C.proj :=
    eventually_of_mem (C.mem_nhd_nhds hz) fun y hy => C.proj_eq _ (C.proj_mem y hy)
  have h := (C.hasFDerivAt_proj (C.proj z)).comp z (C.hasFDerivAt_proj z)
  rw [C.proj_eq z hz] at h
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq h1.symm).unique (C.hasFDerivAt_proj z)) v

omit [FiniteDimensional ℝ E] in
theorem tangent_P (hz : z ∈ C.carrier) (v : E) : C.Tangent z (C.P z v) := C.P_comp_P hz v

omit [FiniteDimensional ℝ E] in
theorem tangent_add {u v : E} (hu : C.Tangent z u) (hv : C.Tangent z v) : C.Tangent z (u + v) := by
  simp only [Tangent] at *; rw [map_add, hu, hv]

omit [FiniteDimensional ℝ E] in
theorem tangent_smul {u : E} (r : ℝ) (hu : C.Tangent z u) : C.Tangent z (r • u) := by
  simp only [Tangent] at *; rw [map_smul, hu]

omit [FiniteDimensional ℝ E] in
theorem tangent_sub {u v : E} (hu : C.Tangent z u) (hv : C.Tangent z v) : C.Tangent z (u - v) := by
  simp only [Tangent] at *; rw [map_sub, hu, hv]

/-! ### The inverse of the contact pairing -/

/-- The pairing of tangent vectors by `d(form) + form ⊗ form`. -/
def pairing (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ C.form z - (fderiv ℝ C.form z).flip + (C.form z).smulRight (C.form z)

omit [FiniteDimensional ℝ E] in
theorem pairing_apply (z u v : E) :
    C.pairing z u v = formDeriv C.form z u v + C.form z u * C.form z v := by
  simp [pairing, formDeriv]

/-- The inner product as a bilinear map. -/
def innerBilin : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

omit [FiniteDimensional ℝ E] in
theorem innerBilin_apply (u v : E) : innerBilin u v = ⟪u, v⟫_ℝ := rfl

/-- The pairing on the tangent space, completed to `E` by the inner product on a complement. -/
def fullPairing (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((((C.pairing z).comp (C.P z)).flip).comp (C.P z)).flip +
    ((((innerBilin (E := E)).comp (ContinuousLinearMap.id ℝ E - C.P z)).flip).comp
      (ContinuousLinearMap.id ℝ E - C.P z)).flip

omit [FiniteDimensional ℝ E] in
theorem fullPairing_apply (z u v : E) : C.fullPairing z u v =
    C.pairing z (C.P z u) (C.P z v) + ⟪u - C.P z u, v - C.P z v⟫_ℝ := by
  simp [fullPairing, innerBilin_apply, inner_sub_left, inner_sub_right]

omit [FiniteDimensional ℝ E] in
theorem contDiff_pairing : ContDiff ℝ ∞ C.pairing := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ C.form) := C.contDiff_form.fderiv_right (by simp)
  have hfl : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) := LinearIsometryEquiv.contDiff _
  have h1 : ContDiff ℝ ∞ fun z => (fderiv ℝ C.form z).flip := hfl.comp hd
  have h2 : ContDiff ℝ ∞ fun z => (C.form z).smulRight (C.form z) :=
    C.contDiff_form.smulRight C.contDiff_form
  exact (hd.sub h1).add h2

omit [FiniteDimensional ℝ E] in
theorem contDiff_fullPairing : ContDiff ℝ ∞ C.fullPairing := by
  have hfl : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) := LinearIsometryEquiv.contDiff _
  have hQ : ContDiff ℝ ∞ fun z => ContinuousLinearMap.id ℝ E - C.P z :=
    contDiff_const.sub C.contDiff_P
  exact (hfl.comp ((hfl.comp (C.contDiff_pairing.clm_comp C.contDiff_P)).clm_comp C.contDiff_P)).add
    (hfl.comp ((hfl.comp ((contDiff_const (c := innerBilin (E := E))).clm_comp hQ)).clm_comp hQ))

omit [FiniteDimensional ℝ E] in
/-- The pairing is nondegenerate on tangent vectors. -/
theorem eq_zero_of_pairing (hz : z ∈ C.carrier) {u : E} (hu : C.Tangent z u)
    (h : ∀ v, C.Tangent z v → C.pairing z u v = 0) : u = 0 := by
  have h0 : formDeriv C.form z u u = 0 := sub_self _
  have hf : C.form z u = 0 := by
    have h1 := h u hu
    rw [pairing_apply, h0, zero_add] at h1
    exact mul_self_eq_zero.1 h1
  refine C.eq_zero z hz u hu hf fun v hv => ?_
  have h1 := h v hv
  rwa [pairing_apply, hf, zero_mul, add_zero] at h1

omit [FiniteDimensional ℝ E] in
theorem fullPairing_injective (hz : z ∈ C.carrier) : Function.Injective (C.fullPairing z) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 := DFunLike.congr_fun hu (u - C.P z u)
  rw [fullPairing_apply, map_sub, C.P_comp_P hz, sub_self, map_zero, sub_zero,
    zero_apply, zero_add, inner_self_eq_zero, sub_eq_zero] at h1
  refine C.eq_zero_of_pairing hz h1.symm fun v hv => ?_
  have h2 := DFunLike.congr_fun hu v
  rwa [fullPairing_apply, show C.P z v = v from hv, ← h1, sub_self, inner_zero_left, add_zero,
    zero_apply] at h2

theorem isInvertible_fullPairing (hz : z ∈ C.carrier) : (C.fullPairing z).IsInvertible := by
  have he : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm,
      Module.finrank_linearMap, Module.finrank_self, mul_one]
  exact ⟨(LinearMap.linearEquivOfInjective (C.fullPairing z).toLinearMap
    (C.fullPairing_injective hz) he).toContinuousLinearEquiv, by ext u v; rfl⟩

theorem exists_inverse_cutoff : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ {z | (C.fullPairing z).IsInvertible} ∧
      ∀ z ∈ C.carrier, ∀ᶠ y in 𝓝 z, χ y = 1 := by
  refine exists_cutoff C.isCompact_carrier ?_ fun z hz => C.isInvertible_fullPairing hz
  exact (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).preimage
    C.contDiff_fullPairing.continuous

/-- A cut-off function equal to one near `S`, supported where the pairing is invertible. -/
def cutoff : E → ℝ := C.exists_inverse_cutoff.choose

theorem cutoff_eq_one (hz : z ∈ C.carrier) : C.cutoff z = 1 :=
  (C.exists_inverse_cutoff.choose_spec.2.2.2 z hz).self_of_nhds

/-- At points of `S`, the tangent vector paired with the tangent space as a covector is. -/
def sharp (z : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (C.cutoff z • C.P z).comp ((C.fullPairing z).inverse.comp
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip (C.P z)))

theorem contDiff_sharp : ContDiff ℝ ∞ C.sharp := by
  obtain ⟨hχ, -, hs, -⟩ := C.exists_inverse_cutoff.choose_spec
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport C.cutoff
  · obtain ⟨e, he⟩ := hs hz
    refine (hχ.contDiffAt.smul C.contDiff_P.contDiffAt).clm_comp (ContDiffAt.clm_comp ?_
      ((ContinuousLinearMap.contDiff _).comp C.contDiff_P).contDiffAt)
    have hi : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E →L[ℝ] ℝ) → _)
        (C.fullPairing z) := he ▸ contDiffAt_map_inverse e
    exact hi.comp z C.contDiff_fullPairing.contDiffAt
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => C.sharp z) contDiffAt_const ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    rw [sharp, hy, Pi.zero_apply, zero_smul, ContinuousLinearMap.zero_comp, sharp,
      image_eq_zero_of_notMem_tsupport hz, zero_smul, ContinuousLinearMap.zero_comp]

theorem sharp_eq_zero (hz : z ∉ tsupport C.cutoff) : C.sharp z = 0 := by
  rw [sharp, image_eq_zero_of_notMem_tsupport hz, zero_smul, ContinuousLinearMap.zero_comp]

theorem tangent_sharp (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) : C.Tangent z (C.sharp z η) := by
  rw [sharp, C.cutoff_eq_one hz, one_smul]
  exact C.tangent_P hz _

theorem pairing_sharp (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) {v : E} (hv : C.Tangent z v) :
    C.pairing z (C.sharp z η) v = η v := by
  set u := (C.fullPairing z).inverse (η.comp (C.P z))
  have hu : C.fullPairing z u = η.comp (C.P z) :=
    (C.isInvertible_fullPairing hz).self_apply_inverse _
  have e : C.sharp z η = C.P z u := by
    rw [sharp, C.cutoff_eq_one hz, one_smul]; rfl
  have h := DFunLike.congr_fun hu v
  rw [fullPairing_apply, hv, sub_self, inner_zero_right, add_zero, ContinuousLinearMap.comp_apply,
    hv] at h
  rw [e, h]

/-! ### The Reeb field of `exp G • form` -/

/-- The Reeb vector of `form`. -/
def base (z : E) : E := C.sharp z (C.form z)

theorem contDiff_base : ContDiff ℝ ∞ C.base := C.contDiff_sharp.clm_apply C.contDiff_form

theorem tangent_base (hz : z ∈ C.carrier) : C.Tangent z (C.base z) := C.tangent_sharp hz _

theorem pairing_base (hz : z ∈ C.carrier) {v : E} (hv : C.Tangent z v) :
    C.pairing z (C.base z) v = C.form z v := C.pairing_sharp hz _ hv

theorem base_spec (hz : z ∈ C.carrier) :
    C.form z (C.base z) = 1 ∧ ∀ v, C.Tangent z v → formDeriv C.form z (C.base z) v = 0 := by
  obtain ⟨R, hR, ha, hd⟩ := C.exists_reeb z hz
  suffices C.base z = R by rw [this]; exact ⟨ha, hd⟩
  refine sub_eq_zero.1 (C.eq_zero_of_pairing hz (C.tangent_sub (C.tangent_base hz) hR)
    fun v hv => ?_)
  rw [map_sub, sub_apply, C.pairing_base hz hv, pairing_apply, ha, hd v hv]
  ring

theorem form_sharp (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) :
    C.form z (C.sharp z η) = η (C.base z) := by
  have h := C.pairing_sharp hz η (C.tangent_base hz)
  rw [pairing_apply, formDeriv_swap, (C.base_spec hz).2 _ (C.tangent_sharp hz η),
    (C.base_spec hz).1] at h
  linarith

/-- The Reeb field of `exp G • form`, extended to `E`. -/
def field (G : E → ℝ) (z : E) : E :=
  Real.exp (-G z) •
    (C.base z + C.sharp z (fderiv ℝ G z) - fderiv ℝ G z (C.base z) • C.base z)

/-- The derivative of `C.field` at `G` in the direction of `H`. -/
def variation (G H : E → ℝ) (z : E) : E :=
  -H z • C.field G z +
    Real.exp (-G z) • (C.sharp z (fderiv ℝ H z) - fderiv ℝ H z (C.base z) • C.base z)

/-- The form `exp G • form`. -/
def scaled (G : E → ℝ) (z : E) : E →L[ℝ] ℝ := Real.exp (G z) • C.form z

theorem contDiff_field {G : E → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (C.field G) := by
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  exact hG.neg.exp.smul ((C.contDiff_base.add (C.contDiff_sharp.clm_apply hdG)).sub
    ((hdG.clm_apply C.contDiff_base).smul C.contDiff_base))

theorem field_eq_zero (G : E → ℝ) (hz : z ∉ tsupport C.cutoff) : C.field G z = 0 := by
  simp [field, base, C.sharp_eq_zero hz]

theorem isCompact_tsupport_cutoff : IsCompact (tsupport C.cutoff) :=
  C.exists_inverse_cutoff.choose_spec.2.1

theorem tangent_field (G : E → ℝ) (hz : z ∈ C.carrier) : C.Tangent z (C.field G z) :=
  C.tangent_smul _ (C.tangent_sub (C.tangent_add (C.tangent_base hz) (C.tangent_sharp hz _))
    (C.tangent_smul _ (C.tangent_base hz)))

theorem tangent_variation (G H : E → ℝ) (hz : z ∈ C.carrier) :
    C.Tangent z (C.variation G H z) :=
  C.tangent_add (C.tangent_smul _ (C.tangent_field G hz))
    (C.tangent_smul _ (C.tangent_sub (C.tangent_sharp hz _)
      (C.tangent_smul _ (C.tangent_base hz))))

omit [FiniteDimensional ℝ E] in
/-- The differential of `exp G • form`. -/
theorem formDeriv_scaled {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (z u v : E) :
    formDeriv (C.scaled G) z u v = Real.exp (G z) * (formDeriv C.form z u v +
      fderiv ℝ G z u * C.form z v - fderiv ℝ G z v * C.form z u) := by
  have h := ((hG.differentiable (by simp) z).hasFDerivAt.exp).smul
    (C.contDiff_form.differentiable (by simp) z).hasFDerivAt
  simp only [formDeriv]
  rw [show C.scaled G = (fun y => Real.exp (G y)) • C.form from rfl, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem formDeriv_sharp (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) {v : E} (hv : C.Tangent z v) :
    formDeriv C.form z (C.sharp z η) v = η v - η (C.base z) * C.form z v := by
  have h := C.pairing_sharp hz η hv
  rw [pairing_apply, C.form_sharp hz] at h
  linarith

theorem scaled_field (G : E → ℝ) (hz : z ∈ C.carrier) : C.scaled G z (C.field G z) = 1 := by
  simp only [scaled, field, smul_apply, map_smul, map_add, map_sub, smul_eq_mul,
    C.form_sharp hz, (C.base_spec hz).1]
  rw [Real.exp_neg]
  field_simp
  ring

/-- The horizontal part of the Hamiltonian field of `η`, on tangent vectors. -/
theorem formDeriv_horizontal (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) {v : E} (hv : C.Tangent z v) :
    formDeriv C.form z (C.sharp z η - η (C.base z) • C.base z) v =
      η v - η (C.base z) * C.form z v := by
  have hb := (C.base_spec hz).2 v hv
  have hs := C.formDeriv_sharp hz η hv
  simp only [formDeriv, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at hb hs ⊢
  linear_combination hs - η (C.base z) * hb

theorem form_horizontal (hz : z ∈ C.carrier) (η : E →L[ℝ] ℝ) :
    C.form z (C.sharp z η - η (C.base z) • C.base z) = 0 := by
  simp [C.form_sharp hz, (C.base_spec hz).1]

/-- The horizontal Hamiltonian vector of `η` pairs with that of `η'` skew-symmetrically. -/
theorem horizontal_skew (hz : z ∈ C.carrier) (η η' : E →L[ℝ] ℝ) :
    η (C.sharp z η' - η' (C.base z) • C.base z) =
      -η' (C.sharp z η - η (C.base z) • C.base z) := by
  set y := C.sharp z η' - η' (C.base z) • C.base z
  set x := C.sharp z η - η (C.base z) • C.base z
  have hx : C.Tangent z x :=
    C.tangent_sub (C.tangent_sharp hz _) (C.tangent_smul _ (C.tangent_base hz))
  have hy : C.Tangent z y :=
    C.tangent_sub (C.tangent_sharp hz _) (C.tangent_smul _ (C.tangent_base hz))
  have h1 := C.formDeriv_horizontal hz η hy
  have h2 := C.formDeriv_horizontal hz η' hx
  rw [C.form_horizontal hz, mul_zero, sub_zero] at h1 h2
  rw [← h1, ← h2, formDeriv_swap]

theorem formDeriv_scaled_field {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (hz : z ∈ C.carrier) {v : E}
    (hv : C.Tangent z v) : formDeriv (C.scaled G) z (C.field G z) v = 0 := by
  set η := fderiv ℝ G z with hη
  set Y := C.sharp z η - η (C.base z) • C.base z
  have hY : η Y = 0 := by have := C.horizontal_skew hz η η; linarith
  have e : C.field G z = Real.exp (-G z) • (C.base z + Y) := by
    simp only [field, Y, ← hη]; rw [add_sub_assoc]
  have hb := (C.base_spec hz).2 v hv
  have hh := C.formDeriv_horizontal hz η hv
  have hf : C.form z (C.base z + Y) = 1 := by
    rw [map_add, (C.base_spec hz).1, C.form_horizontal hz, add_zero]
  rw [C.formDeriv_scaled hG, e]
  simp only [formDeriv, map_smul, map_add, add_apply, smul_apply, smul_eq_mul] at hb hh hf ⊢
  rw [hY]
  linear_combination (Real.exp (G z) * Real.exp (-G z)) * hb +
    (Real.exp (G z) * Real.exp (-G z)) * hh - (Real.exp (G z) * Real.exp (-G z) * η v) * hf

theorem scaled_variation (G H : E → ℝ) (hz : z ∈ C.carrier) :
    C.scaled G z (C.variation G H z) = -H z := by
  rw [variation, map_add, map_smul, C.scaled_field G hz, map_smul]
  have h := C.form_horizontal hz (fderiv ℝ H z)
  simp only [scaled, smul_apply, smul_eq_mul, h]
  ring

theorem formDeriv_scaled_variation {G H : E → ℝ} (hG : ContDiff ℝ ∞ G) (hz : z ∈ C.carrier)
    {v : E} (hv : C.Tangent z v) :
    formDeriv (C.scaled G) z (C.variation G H z) v =
      fderiv ℝ H z v - fderiv ℝ H z (C.field G z) * C.scaled G z v := by
  set η := fderiv ℝ G z with hη
  set θ := fderiv ℝ H z with hθ
  set Y := C.sharp z η - η (C.base z) • C.base z
  set X := C.sharp z θ - θ (C.base z) • C.base z
  have hsk : η X = -θ Y := C.horizontal_skew hz η θ
  have eF : C.field G z = Real.exp (-G z) • (C.base z + Y) := by
    simp only [field, Y, ← hη]; rw [add_sub_assoc]
  have hF : formDeriv (C.scaled G) z (C.field G z) v = 0 := C.formDeriv_scaled_field hG hz hv
  have eX : formDeriv (C.scaled G) z (C.variation G H z) v =
      Real.exp (-G z) * formDeriv (C.scaled G) z X v := by
    simp only [variation, X, ← hθ]
    simp only [formDeriv, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hF ⊢
    linear_combination (-H z) * hF
  have hX := C.formDeriv_horizontal hz θ hv
  have hE : Real.exp (-G z) * Real.exp (G z) = 1 := by rw [← Real.exp_add]; simp
  have hfX : C.form z X = 0 := C.form_horizontal hz θ
  rw [eX, C.formDeriv_scaled hG, hfX, hX, hsk, eF, map_smul, map_add]
  simp only [scaled, smul_apply, smul_eq_mul]
  linear_combination θ v * hE

/-- A tangent vector which `exp G • form` kills and which its differential pairs with the tangent
space as a multiple of the form is zero. -/
theorem eq_zero_of_annihilates {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (hz : z ∈ C.carrier) {u : E}
    (hu : C.Tangent z u) (h0 : C.scaled G z u = 0) {c : ℝ}
    (h : ∀ v, C.Tangent z v → formDeriv (C.scaled G) z u v = c * C.scaled G z v) : u = 0 := by
  have he : Real.exp (G z) ≠ 0 := (Real.exp_pos _).ne'
  have hc : c = 0 := by
    have h1 := h _ (C.tangent_field G hz)
    rw [formDeriv_swap, C.formDeriv_scaled_field hG hz hu, C.scaled_field G hz] at h1
    linarith
  have hu0 : C.form z u = 0 := by
    simpa [scaled, he] using h0
  have hk : ∀ v, C.Tangent z v → formDeriv C.form z u v + fderiv ℝ G z u * C.form z v = 0 := by
    intro v hv
    have h1 := h v hv
    rw [C.formDeriv_scaled hG, hc, zero_mul, hu0, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left he
  have hgu : fderiv ℝ G z u = 0 := by
    have h1 := hk _ (C.tangent_base hz)
    rw [formDeriv_swap, (C.base_spec hz).2 u hu, (C.base_spec hz).1] at h1
    linarith
  refine C.eq_zero z hz u hu hu0 fun v hv => ?_
  have h1 := hk v hv
  rwa [hgu, zero_mul, add_zero] at h1

end ContactModel

end GaugeAnalysis.ReebGeneric
