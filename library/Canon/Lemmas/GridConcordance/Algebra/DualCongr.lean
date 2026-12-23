/-
Duals of filtered complexes respect filtered chain homotopy equivalence.
-/
import Canon.Lemmas.GridConcordance.Algebra.Equivalence

/-!
# Duals and equivalence

The transpose of a linear map between spans of finitely many generators; it reverses composition,
is additive, and fixes the identity.  The dual of a filtered complex carries the transposed
differential, so equivalent complexes have equivalent duals.

## Main results

* `GridConcordance.FilteredComplex.Equivalent.dual`: duals of equivalent complexes are equivalent.
-/

namespace GridConcordance

variable {α β γ : Type*} [Finite α]

/-- The transpose of a linear map between the spans of finite sets, in the bases dual to the
generators; at the differential of a complex it is `FilteredComplex.dualD`, the differential of
the dual. -/
noncomputable def transposeMap (f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    (β →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y =>
    Finsupp.equivFunOnFinite.symm fun x => f (Finsupp.single x 1) y

/-- The coefficients of the transpose. -/
theorem transposeMap_single_apply (f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) (y : β) (x : α) :
    transposeMap f (Finsupp.single y 1) x = f (Finsupp.single x 1) y := by
  rw [transposeMap, Finsupp.linearCombination_single, one_smul]
  rfl

/-- A generator occurs in the transpose at another exactly when that one occurs in the map at
it. -/
theorem mem_support_transposeMap {f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} {y : β} {x : α} :
    x ∈ (transposeMap f (Finsupp.single y 1)).support ↔ y ∈ (f (Finsupp.single x 1)).support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, transposeMap_single_apply]

/-- The transpose is additive. -/
theorem transposeMap_add (f g : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    transposeMap (f + g) = transposeMap f + transposeMap g := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, Finsupp.add_apply,
    transposeMap_single_apply]

/-- The transpose of a difference is the difference of the transposes. -/
theorem transposeMap_sub (f g : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    transposeMap (f - g) = transposeMap f - transposeMap g := by
  have h := transposeMap_add (f - g) g
  rw [show f - g + g = f from sub_add_cancel f g] at h
  rw [h]
  exact (add_sub_cancel_right (transposeMap (f - g)) (transposeMap g)).symm

/-- The transpose of the identity is the identity. -/
theorem transposeMap_id : transposeMap (LinearMap.id : (α →₀ ZMod 2) →ₗ[ZMod 2] _) =
    LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, transposeMap_single_apply,
    LinearMap.id_apply, Finsupp.single_apply, eq_comm]

/-- The transpose reverses composition. -/
theorem transposeMap_comp [Finite β] (g : (β →₀ ZMod 2) →ₗ[ZMod 2] (γ →₀ ZMod 2))
    (f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)) :
    transposeMap (g ∘ₗ f) = transposeMap f ∘ₗ transposeMap g := by
  classical
  have := Fintype.ofFinite β
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [transposeMap_single_apply, LinearMap.comp_apply]
  conv_lhs => rw [← Finsupp.univ_sum_single (f (Finsupp.single x 1))]
  conv_rhs => rw [← Finsupp.univ_sum_single (transposeMap g (Finsupp.single z 1))]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finsupp.smul_single_one y (f _ y), ← Finsupp.smul_single_one y (transposeMap g _ y),
    map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    transposeMap_single_apply, transposeMap_single_apply, mul_comm]

/-- The transpose of a homotopy is a homotopy for the transposed composite. -/
theorem transposeMap_homotopy [Finite β] {d h : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)}
    {f : (α →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} {g : (β →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)}
    (r : d ∘ₗ h + h ∘ₗ d = g ∘ₗ f - LinearMap.id) :
    transposeMap d ∘ₗ transposeMap h + transposeMap h ∘ₗ transposeMap d =
      transposeMap f ∘ₗ transposeMap g - LinearMap.id := by
  rw [← transposeMap_comp, ← transposeMap_comp, ← transposeMap_comp, add_comm, ← transposeMap_add,
    r, transposeMap_sub, transposeMap_id]

namespace FilteredComplex

/-- The transpose of a map of degree `a` between complexes has degree `a` between the duals. -/
theorem transposeMap_mem_grading {C C' : FilteredComplex} {a : ℤ}
    {f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2)}
    (h : ∀ e, ∀ v ∈ C.grading e, f v ∈ C'.grading (e + a)) :
    ∀ e, ∀ v ∈ C'.dual.grading e, transposeMap f v ∈ C.dual.grading (e + a) :=
  mem_grading_of_forall C'.dual C.dual _ fun y x hx => by
    have := maslov_eq_of_mem_support h (mem_support_transposeMap.1 hx)
    change -C.maslov x = -C'.maslov y + a
    omega

/-- The transpose of a filtered map is filtered between the duals. -/
theorem transposeMap_mem_filtration {C C' : FilteredComplex}
    {f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2)}
    (h : ∀ m, ∀ v ∈ C.filtration m, f v ∈ C'.filtration m) :
    ∀ m, ∀ v ∈ C'.dual.filtration m, transposeMap f v ∈ C.dual.filtration m :=
  mem_filtration_of_forall C'.dual C.dual _ fun y x hx => by
    have := level_le_of_map_mem h (mem_support_transposeMap.1 hx)
    change -C.level x ≤ -C'.level y
    omega

/-- **Duals of equivalent complexes are equivalent.** -/
theorem Equivalent.dual {C C' : FilteredComplex} (e : C.Equivalent C') :
    C.dual.Equivalent C'.dual := by
  obtain ⟨-, -, f, g, h, h', f1, g1, h1, h1', f2, g2, h2, h2', fd, gd, r, r'⟩ := e
  refine ⟨C.dual.isComplex, C'.dual.isComplex, transposeMap g, transposeMap f, transposeMap h, transposeMap h',
    fun j => ?_,
    fun j => ?_,
    transposeMap_mem_grading h1, transposeMap_mem_grading h1', transposeMap_mem_filtration g2,
    transposeMap_mem_filtration f2, transposeMap_mem_filtration h2,
    transposeMap_mem_filtration h2', ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact add_zero j ▸ transposeMap_mem_grading (a := 0) (f := g)
      (fun e w hw => by rw [add_zero]; exact g1 e w hw) j v hv
  · intro v hv
    exact add_zero j ▸ transposeMap_mem_grading (a := 0) (f := f)
      (fun e w hw => by rw [add_zero]; exact f1 e w hw) j v hv
  · exact (transposeMap_comp C.d g).symm.trans
      ((congrArg transposeMap gd.symm).trans (transposeMap_comp g C'.d))
  · exact (transposeMap_comp C'.d f).symm.trans
      ((congrArg transposeMap fd.symm).trans (transposeMap_comp f C.d))
  · exact transposeMap_homotopy r
  · exact transposeMap_homotopy r'

end FilteredComplex

end GridConcordance
