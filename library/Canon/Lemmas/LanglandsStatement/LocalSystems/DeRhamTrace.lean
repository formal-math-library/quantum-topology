import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRhamDuality

/-!
# The top de Rham cohomology of a curve

The top de Rham cohomology of the trivial connection on a curve is a line: the horizontal
regular functionals of the trivial bundle are the constants, so by duality the cokernel of the
differential on first cohomology is one-dimensional. A form with a simple pole at one place
gives a class that the trace does not kill, as its residue is `1`. This is the class by which
derived deformations of a rank one local system pair with the components of the Picard stack.

## Main results

* `CurveField.finrank_deRhamTop`: the top de Rham cohomology is a line.
* `CurveField.simplePole_notMem_range_mapH1`: the class of a simple pole spans it.
* `CurveField.exists_form_residues`: forms with simple poles of prescribed residues with sum zero,
  so that line bundles of degree zero carry connections.
-/

open scoped TensorProduct
open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The trivial connection on the rational functions. -/
noncomputable def trivialConnection : K →ₗ[k] K ⊗[K] Ω[K⁄k] :=
  (TensorProduct.mk K K Ω[K⁄k] 1).restrictScalars k ∘ₗ (D k K).toLinearMap

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The trivial connection satisfies the Leibniz rule. -/
theorem trivialConnection_smul (f v : K) :
    trivialConnection (k := k) (f • v) = f • trivialConnection (k := k) v + v ⊗ₜ D k K f := by
  show (1 : K) ⊗ₜ[K] D k K (f * v) = f • ((1 : K) ⊗ₜ[K] D k K v) + v ⊗ₜ[K] D k K f
  rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul' (r := v), smul_eq_mul (a := v), mul_one]

/-- The trivial connection carries regular functions to regular forms. -/
theorem trivialConnection_mem (x : Place k K) :
    ∀ v ∈ regular x, trivialConnection v ∈ formLattice (regular : Place k K → Submodule k K) x :=
  fun v hv => Submodule.subset_span
    ⟨1, mem_regular.2 (one_mem x.ring), D k K v, D_mem_regularForms (mem_regular.1 hv), rfl⟩

variable [CharZero k]

omit [CharZero k] in
/-- The horizontal regular functionals of the trivial bundle are the constants. -/
theorem finrank_horizontalRegular_trivial :
    finrank k (horizontalRegular (regular : Place k K → Submodule k K) trivialConnection) = 1 := by
  let ev : horizontalRegular (regular : Place k K → Submodule k K) trivialConnection →ₗ[k]
      (k ∙ (1 : K)) := (((LinearMap.applyₗ (1 : K)).restrictScalars k) ∘ₗ
    Submodule.subtype _).codRestrict _ fun s => by
      rw [← H0_regular, H0, Submodule.mem_iInf]
      exact fun x => s.2.1 x 1 (mem_regular.2 (one_mem x.ring))
  have hev : Function.Bijective ev := by
    refine ⟨fun s t h => Subtype.ext (LinearMap.ext_ring (congrArg Subtype.val h)), ?_⟩
    rintro ⟨f, hf⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨⟨c • LinearMap.id, fun x v hv => (regular x).smul_mem c hv, fun v => ?_⟩,
      Subtype.ext rfl⟩
    show twistFunctional (c • LinearMap.id) ((1 : K) ⊗ₜ[K] D k K v) = D k K (c • v)
    rw [map_smul, LinearMap.smul_apply, twistFunctional_tmul, Derivation.map_smul]
    simp
  rw [(LinearEquiv.ofBijective ev hev).finrank_eq, finrank_span_singleton one_ne_zero]

/-- **The top de Rham cohomology of a curve is a line.** -/
theorem finrank_deRhamTop :
    finrank k (H1 (formLattice (regular : Place k K → Submodule k K)) ⧸
      (mapH1 (fun x => trivialConnection_mem (k := k) (K := K) x)).range) = 1 := by
  rw [← Subspace.dual_finrank_eq, ← (LinearEquiv.ofBijective _ (bijective_horizontalPairing
    trivialConnection_smul isLatticeFamily_regular fun x => trivialConnection_mem x)).finrank_eq,
    finrank_horizontalRegular_trivial]

/-- **A simple pole has non-zero class**: the adele with value `π⁻¹ dπ` at one place, `π` a
uniformiser there, and zero elsewhere is not exact. -/
theorem simplePole_notMem_range_mapH1 {x : Place k K} {π : K} (hπ : ord x π = 1)
    (a : adeles (formLattice (regular : Place k K → Submodule k K)))
    (hx : a.1 x = 1 ⊗ₜ (π⁻¹ • D k K π)) (ha : ∀ y ≠ x, a.1 y = 0) :
    (Submodule.Quotient.mk a : H1 _) ∉
      (mapH1 (fun x => trivialConnection_mem (k := k) (K := K) x)).range := by
  intro h
  let s : horizontalRegular (regular : Place k K → Submodule k K) trivialConnection :=
    ⟨LinearMap.id, fun y v hv => hv, fun v => by
      show twistFunctional LinearMap.id ((1 : K) ⊗ₜ[K] D k K v) = D k K v
      rw [twistFunctional_tmul, LinearMap.id_apply, one_smul]⟩
  have h0 : horizontalPairing trivialConnection_smul isLatticeFamily_regular
      (fun x => trivialConnection_mem x) s
      (Submodule.Quotient.mk (Submodule.Quotient.mk a)) = 0 := by
    rw [(Submodule.Quotient.mk_eq_zero _).2 h, map_zero]
  change formPairing (isLatticeFamily_formLattice isLatticeFamily_regular)
    (twistFunctional LinearMap.id) a = 0 at h0
  rw [formPairing_apply, finsum_eq_single _ x fun y hy => by rw [ha y hy, map_zero, map_zero],
    hx, twistFunctional_tmul, LinearMap.id_apply, one_smul, placeResidue_inv_smul_D x hπ] at h0
  exact one_ne_zero h0

/-- **Forms with prescribed residues**: for residues with sum zero there is a form that differs at
each place from the simple pole of that residue by a regular form. -/
theorem exists_form_residues (r : Place k K →₀ k) (hr : (r.sum fun _ c => c) = 0)
    (π : Place k K → K) (hπ : ∀ x, ord x (π x) = 1) :
    ∃ ω : Ω[K⁄k], ∀ x, r x • ((π x)⁻¹ • D k K (π x)) - ω ∈ regularForms x := by
  classical
  have hM := isLatticeFamily_formLattice (isLatticeFamily_regular (k := k) (K := K))
  let a : adeles (formLattice (regular : Place k K → Submodule k K)) :=
    ⟨fun x => 1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))), r.support.finite_toSet.subset fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hx ?_
      simp [h]⟩
  have h0 : (Submodule.Quotient.mk a : H1 _) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => ?_
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := (bijective_dualityPairing hM).2 μ
    obtain ⟨s, rfl⟩ := exists_twistFunctional_eq φ
    have hs := (twistFunctional_mem_dualForms_iff s).1 hφ
    have h1 : s 1 ∈ H0 (regular : Place k K → Submodule k K) := by
      rw [H0, Submodule.mem_iInf]
      exact fun x => hs x 1 (mem_regular.2 (one_mem x.ring))
    rw [H0_regular] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    change formPairing hM (twistFunctional s) a = 0
    rw [formPairing_apply, finsum_eq_sum_of_support_subset _ (s := r.support) fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hx ?_
      simp [a, h]]
    have key : ∀ x ∈ r.support, placeResidue x (twistFunctional s (a.1 x)) = c * r x := by
      intro x _
      show placeResidue x (twistFunctional s (1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))))) = _
      rw [twistFunctional_tmul, ← hc, ← algebraMap_smul K (r x), smul_assoc, one_smul,
        algebraMap_smul, map_smul, map_smul, placeResidue_inv_smul_D x (hπ x), smul_eq_mul,
        smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    rw [Finsupp.sum] at hr
    rw [hr, mul_zero]
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 h0
  refine ⟨TensorProduct.lid K Ω[K⁄k] v, fun x => ?_⟩
  have hbx : TensorProduct.lid K Ω[K⁄k] (b x) ∈ regularForms x := by
    suffices ∀ w ∈ formLattice (regular : Place k K → Submodule k K) x,
        TensorProduct.lid K Ω[K⁄k] w ∈ regularForms x from this _ (mem_boundedAdeles.1 hb x)
    intro w h
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, hf, ω, hω, rfl⟩ := hw
      rw [TensorProduct.lid_tmul]
      exact smul_mem_regularForms (mem_regular.1 hf) hω
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c w _ hw =>
      rw [← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ c hw
  have e : b x + v = 1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))) := congrFun hab x
  have e' := congrArg (TensorProduct.lid K Ω[K⁄k]) e
  rw [map_add, TensorProduct.lid_tmul, one_smul] at e'
  rwa [← e', add_sub_cancel_right]

end CurveField
