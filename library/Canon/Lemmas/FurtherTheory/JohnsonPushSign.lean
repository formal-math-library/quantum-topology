/-
The sign of the Johnson value of a push in genus two, read in the Heisenberg group.
-/
import Canon.Lemmas.GroupTheory.JohnsonExample
import Canon.Lemmas.LinearAlgebra.ExteriorContraction
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.SurfaceRelator
import Canon.Manifold.HomologyIntersectionForm

/-!
# The sign of a push in genus two

In genus two the homomorphism `a₁ ↦ X`, `a₂ ↦ Y` to the Heisenberg group kills the boundary word.
Its corner reads the determinant of the `a₁`, `a₂` coordinates of commutators, in either of the two
products of a group of loops, and the displacement of `a₂` under a push along `a₁`. These are the
facts by which the sign of the Johnson value of that push is told from the opposite one.

## Main results

* `FurtherTheory.JohnsonPush.det_eq_of_mem`, `FurtherTheory.JohnsonPush.det_eq_of_mem_op`: the
  corner of a product of commutators.
* `FurtherTheory.JohnsonPush.read_push`: a push.
* `FurtherTheory.JohnsonPush.det_contractLeft_wedge`: the contraction of `a₁ ∧ a₂ ∧ b₂`.
* `FurtherTheory.JohnsonPush.form_unique`, `FurtherTheory.JohnsonPush.form_neg_orientation`: the
  intersection form is unique, and the opposite orientation has the negative one.
-/

open scoped commutatorElement Manifold
open CategoryTheory AlgebraicTopology JohnsonExample
open Surface (surfaceRelator)

noncomputable section

namespace FurtherTheory.JohnsonPush

/-- The determinant of the coordinates `φ` and `ψ`, on a product of two vectors. -/
abbrev det {A : Type*} [AddCommGroup A] [Module ℤ A] (φ ψ : Module.Dual ℤ A) :
    ExteriorAlgebra ℤ A →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ CliffordAlgebra.contractLeft ψ ∘ₗ
    CliffordAlgebra.contractLeft φ

/-- The determinant on a product of two vectors. -/
theorem det_ι_mul_ι {A : Type*} [AddCommGroup A] [Module ℤ A] (φ ψ : Module.Dual ℤ A) (x y : A) :
    det φ ψ (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y) = φ x * ψ y - φ y * ψ x :=
  ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft φ ψ x y

/-- A matrix in the corner determines its entry. -/
theorem eq_of_corner_eq {a b : ℤ} (h : corner 0 0 a = corner 0 0 b) : a = b := by
  simpa [corner] using congrArg (fun M : GL (Fin 3) ℤ => (M : Matrix (Fin 3) (Fin 3) ℤ) 0 2) h

/-- The representation `a₁ ↦ X`, `a₂ ↦ Y` of the free group of genus two. -/
def readTwo : FreeGroup (Fin 2 ⊕ Fin 2) →* GL (Fin 3) ℤ :=
  FreeGroup.lift (Sum.elim ![corner 1 0 0, corner 0 1 0] ![1, 1])

/-- It kills the boundary word. -/
theorem readTwo_surfaceRelator : readTwo (surfaceRelator 2) = 1 := by
  simp [readTwo, surfaceRelator, List.ofFn_succ]

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] [Module ℤ A]
  (cls : Additive G →+ A) (μ : G ≃* FreeGroup (Fin 2 ⊕ Fin 2))
  (c : Module.Basis (Fin 2 ⊕ Fin 2) ℤ A)
  (hc : ∀ x, cls (Additive.ofMul (μ.symm (FreeGroup.of x))) = c x)

include hc in
/-- Its entries beside the diagonal are the coordinates of the class. -/
theorem exists_readTwo (p : G) :
    ∃ r, readTwo (μ p) = corner (c.coord (.inl 0) (cls (Additive.ofMul p)))
      (c.coord (.inl 1) (cls (Additive.ofMul p))) r := by
  obtain ⟨w, rfl⟩ := μ.symm.surjective p
  rw [μ.apply_symm_apply]
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp [corner_zero]⟩
  | of x =>
    refine ⟨0, ?_⟩
    rcases x with i | i <;> fin_cases i <;> simp [readTwo, hc, corner_zero]
  | inv_of x ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨c.coord (.inl 0) (cls (Additive.ofMul (μ.symm (FreeGroup.of x)))) *
      c.coord (.inl 1) (cls (Additive.ofMul (μ.symm (FreeGroup.of x)))) - r, ?_⟩
    rw [map_inv readTwo, hr, corner_inv, map_inv μ.symm, ofMul_inv, map_neg cls, map_neg, map_neg]
  | mul a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨_, by rw [map_mul readTwo, hr, hs, corner_mul, map_mul μ.symm, ofMul_mul, map_add cls,
      map_add, map_add]⟩

include hc in
/-- The representation kills the second term of the lower central series. -/
theorem readTwo_eq_one_of_mem {r : G}
    (hr : r ∈ (⊤ : Subgroup G).lowerCentralSeries 2) : readTwo (μ r) = 1 := by
  have h0 : ∀ p ∈ (⊤ : Subgroup G).lowerCentralSeries 1, cls (Additive.ofMul p) = 0 := by
    intro p hp
    rw [Subgroup.top_lowerCentralSeries_one] at hp
    exact congrArg Multiplicative.toAdd
      (Abelianization.commutator_subset_ker (AddMonoidHom.toMultiplicativeRight cls) hp)
  refine (Subgroup.commutator_le (H₃ := (readTwo.comp μ.toMonoidHom).ker)).2 (fun p hp q _ => ?_) hr
  obtain ⟨a, ha⟩ := exists_readTwo cls μ c hc p
  obtain ⟨b, hb⟩ := exists_readTwo cls μ c hc q
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_commutatorElement μ,
    map_commutatorElement, ha, hb, corner_commutator, h0 p hp]
  simp [corner_zero]

include hc in
/-- The corner of a product of commutators is the determinant of their classes. -/
theorem det_eq_of_mem {d : G} {n : ℕ} (y z : Fin n → G)
    (hd : d * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2) :
    readTwo (μ d) = corner 0 0 (det (c.coord (.inl 0)) (c.coord (.inl 1))
      (∑ i, ExteriorAlgebra.ι ℤ (cls (Additive.ofMul (y i))) *
        ExteriorAlgebra.ι ℤ (cls (Additive.ofMul (z i))))) := by
  have h := readTwo_eq_one_of_mem cls μ c hc hd
  rw [map_mul μ, map_inv μ, map_mul, map_inv, mul_inv_eq_one] at h
  rw [h, map_sum]
  simp only [det_ι_mul_ι]
  clear hd h
  induction n with
  | zero => simp [corner_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, map_mul μ, map_mul, ih, Fin.sum_univ_succ]
    obtain ⟨a, ha⟩ := exists_readTwo cls μ c hc (y 0)
    obtain ⟨b, hb⟩ := exists_readTwo cls μ c hc (z 0)
    rw [map_commutatorElement μ, map_commutatorElement, ha, hb, corner_commutator, corner_mul]
    congr 1
    ring

include hc in
/-- In the opposite group the corner is minus the determinant. -/
theorem det_eq_of_mem_op {d : G} {n : ℕ} (y z : Fin n → Gᵐᵒᵖ)
    (hd : MulOpposite.op d * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹ ∈
      (⊤ : Subgroup Gᵐᵒᵖ).lowerCentralSeries 2) :
    readTwo (μ d) = corner 0 0 (-det (c.coord (.inl 0)) (c.coord (.inl 1))
      (∑ i, ExteriorAlgebra.ι ℤ (cls (Additive.ofMul (y i).unop)) *
        ExteriorAlgebra.ι ℤ (cls (Additive.ofMul (z i).unop)))) := by
  let e := (MulEquiv.inv' G).symm.toMonoidHom
  have h1 := Subgroup.lowerCentralSeries_mono 2 le_top
    ((Subgroup.map_lowerCentralSeries _ e 2).le (Subgroup.mem_map_of_mem e hd))
  rw [map_mul e, map_inv e, map_list_prod, List.map_ofFn] at h1
  have h2 := det_eq_of_mem cls μ c hc (d := e (MulOpposite.op d)) (fun i => e (y i))
    (fun i => e (z i)) (by simpa [Function.comp_def, map_commutatorElement] using h1)
  have hed : e (MulOpposite.op d) = d⁻¹ := rfl
  have hez : ∀ u, e u = u.unop⁻¹ := fun u => rfl
  rw [hed, map_inv μ, map_inv, inv_eq_iff_eq_inv] at h2
  simp only [h2, corner_inv, hez, ofMul_inv, map_neg, neg_zero, mul_zero, zero_sub, neg_mul_neg]

/-- A push along `a₁` moves `a₂` by the commutator `⁅a₁, a₂⁆`, seen in the corner. -/
theorem read_push {F : G → G} {ζ : G} (hζ : μ ζ = surfaceRelator 2 ∨ μ ζ = (surfaceRelator 2)⁻¹)
    (hpush : ∀ w, F w * (μ.symm (FreeGroup.of (.inl 0)) * w *
      (μ.symm (FreeGroup.of (.inl 0)))⁻¹)⁻¹ ∈ Subgroup.normalClosure {ζ}) :
    readTwo (μ ((μ.symm (FreeGroup.of (.inl 1)))⁻¹ * F (μ.symm (FreeGroup.of (.inl 1))))) =
      corner 0 0 1 ∧
    readTwo (μ (F (μ.symm (FreeGroup.of (.inl 1))) * (μ.symm (FreeGroup.of (.inl 1)))⁻¹)) =
      corner 0 0 1 ∧
    ∀ x, F x = μ.symm (FreeGroup.of (.inl 1)) →
      readTwo (μ ((μ.symm (FreeGroup.of (.inl 1)))⁻¹ * x)) = corner 0 0 (-1) := by
  have hle : Subgroup.normalClosure {ζ} ≤ (readTwo.comp μ.toMonoidHom).ker := by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rcases hζ with h | h <;> refine MonoidHom.mem_ker.2 ?_
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, readTwo_surfaceRelator]
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, map_inv, readTwo_surfaceRelator,
        inv_one]
  have key : ∀ w, readTwo (μ (F w)) = corner 1 0 0 * readTwo (μ w) * (corner 1 0 0)⁻¹ := fun w => by
    have h := MonoidHom.mem_ker.1 (hle (hpush w))
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul μ, map_inv μ, map_mul, map_inv,
      mul_inv_eq_one, map_mul μ, map_mul μ, map_inv μ, map_mul, map_mul, map_inv,
      μ.apply_symm_apply] at h
    rw [h]
    simp [readTwo]
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [map_mul μ, map_inv μ, map_mul, map_inv, key, μ.apply_symm_apply]
    simp [readTwo, corner_inv, corner_mul]
  · rw [map_mul μ, map_inv μ, map_mul, map_inv, key, μ.apply_symm_apply]
    simp [readTwo, corner_inv, corner_mul]
  · have h := key x
    rw [hx, μ.apply_symm_apply, eq_mul_inv_iff_mul_eq, ← inv_mul_eq_iff_eq_mul] at h
    rw [map_mul μ, map_inv μ, map_mul, map_inv, μ.apply_symm_apply, ← h]
    simp [readTwo, corner_inv, corner_mul]

/-- The determinant of the contraction of `a₁ ∧ a₂ ∧ b₂` is the value on `b₂`. -/
theorem det_contractLeft_wedge (d : Module.Dual ℤ A) :
    det (c.coord (.inl 0)) (c.coord (.inl 1)) (CliffordAlgebra.contractLeft d
      ((exteriorPower.ιMulti ℤ 3 ![c (.inl 0), c (.inl 1), c (.inr 1)] : ⋀[ℤ]^3 A) :
        ExteriorAlgebra ℤ A)) = d (c (.inr 1)) := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ← mul_assoc]
  rw [ExteriorAlgebra.contractLeft_ι_mul_ι_mul_ι, map_add, map_add, map_smul, map_smul, map_smul,
    det_ι_mul_ι, det_ι_mul_ι, det_ι_mul_ι]
  simp [Module.Basis.coord_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {m : ℕ}
  {Q Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}

/-- The intersection form is unique. -/
theorem form_unique (hQ : Manifold.IsHomologyIntersectionForm o Q)
    (hQ' : Manifold.IsHomologyIntersectionForm o Q') : Q' = Q := by
  obtain ⟨⟨z, hz, hsurj⟩, hval⟩ := hQ
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj y
  rw [hval z α β x y hz hα hβ, hQ'.2 z α β x y hz hα hβ]

/-- The forms of the opposite orientation are the negatives. -/
theorem form_neg_orientation (hQ : Manifold.IsHomologyIntersectionForm o Q)
    (hQ' : Manifold.IsHomologyIntersectionForm (-o) Q') : Q' = -Q := by
  obtain ⟨⟨z, hz, hsurj⟩, hval⟩ := hQ
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj y
  have hneg : ∀ {w} {a : singularCochain M ℤ m},
      Manifold.IsHomologyIntersectionForm.IsCapClass z a w →
        Manifold.IsHomologyIntersectionForm.IsCapClass (-z) (-a) w := by
    rintro w a ⟨c, hc, hev⟩
    refine ⟨c, hc, fun φ => (hev φ).trans ?_⟩
    simp [map_neg, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [LinearMap.neg_apply, LinearMap.neg_apply,
    hQ'.2 (-z) (-α) (-β) x y hz.neg_orientation (hneg hα) (hneg hβ), hval z α β x y hz hα hβ,
    Submodule.coe_neg, Submodule.coe_neg]
  simp [map_neg]

end FurtherTheory.JohnsonPush
