/-
The canonical basis of the lattice of a Weyl module and the images of the divided powers.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralKernel
import Canon.Lemmas.Tilting.Ribbon.NegativeKernel
import Canon.Lemmas.Tilting.Ribbon.WeylIntegralForm
import Canon.Lemmas.Tilting.Character.WeylBasis

/-!
# Bases of Weyl modules adapted to the images of the divided powers

Let `C` be a Cartan datum of finite type, `A = ℤ[q, q⁻¹]` and `L = U_A v_y` the lattice of the Weyl
modules of a dominant highest weight `y`.  For natural numbers `m i` let `R ⊆ L` be the span over
`A` of the vectors `F_i^(r) l` with `l` in `L` and `r > m i`.  The canonical basis of `L` consists
of weight vectors, and `R` is spanned by members of it: the products `θ_i^(r) y`, `r ≥ c`, in
Lusztig's form of `f` are spanned by members of the global basis.

## Main results

* `FurtherTheory.TiltingField.exists_adaptedBasis`: the statement for the lattice.
* `FurtherTheory.TiltingField.span_F_apply_eq_span_latticeBasis`: the same for the Weyl module at a
  unit of a commutative ring.
-/

namespace FurtherTheory.TiltingField

open QuantumGroup IntegrableModule Tilting TensorProduct

universe u

variable {I : Type u} [Fintype I] (C : CartanDatum I)

/-- **A basis adapted to the images of the divided powers.**  The lattice `U_A v_y`, `y i = n i`,
has a finite basis of weight vectors over `A = ℤ[q, q⁻¹]` such that, for the given numbers `m i`,
the span of the `F_i^(r) l` with `r > m i` is spanned by the members of the basis outside a
set `S`. -/
theorem exists_adaptedBasis [DecidableEq I] (hC : C.IsFiniteType) (n m : I → ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι)
      (b : Module.Basis ι (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C fun i => (n i : ℤ)))
      (wt : ι → I → ℤ) (S : Set ι),
      (∀ j, (b j).1 ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C)
        (SimpleModule (genericParameter ℚ) (RootDatum.rootLattice C)
          (C.weight fun i => (n i : ℤ))) (C.weight (wt j))) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ) {l | ∃ (i : I) (r : ℕ)
          (l' : WeylModule.IntegralForm C fun i => (n i : ℤ)), m i < r ∧
          l = (⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
            Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l'} =
        Submodule.span (laurentSubalgebra ℤ ℚ) (b '' Sᶜ) := by
  obtain ⟨e, φ, -, hφ⟩ := exists_integralForm_linearEquiv C n hC
  obtain ⟨Bc, hBc⟩ := RootForm.exists_basis_integralForm C n
  have hν : ∀ j : {b : LusztigAlgebraB C //
      b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0},
      ∃ ν : I →₀ ℕ, (j : LusztigAlgebraB C) • RootForm.vector C n ∈ RootForm.weightSpace C n ν :=
    fun j => RootForm.exists_smul_vector_mem_weightSpace C n j.2.1
  choose ν hν using hν
  have := RootForm.finite_canonicalBasis_smul_vector_ne_zero C n hC
  have hB := LusztigAlgebraB.canonicalBasis_eq_globalBasis (RootForm.loopOutput C)
    (LusztigAlgebraB.globalInv C)
  -- the lattice inside `V(λ)`, with its canonical basis
  let ψ : (WeylModule.IntegralForm C fun i => (n i : ℤ)) →ₗ[laurentSubalgebra ℤ ℚ]
      IntegrableModule.RootForm C n := (RootForm.integralForm C n).subtype ∘ₗ φ.toLinearMap
  have hψ : Function.Injective ψ := Subtype.val_injective.comp φ.injective
  have hb (j) : ψ ((Bc.map φ.symm) j) = (j : LusztigAlgebraB C) • RootForm.vector C n := by
    rw [Module.Basis.map_apply, ← hBc]
    exact congrArg Subtype.val (φ.apply_symm_apply (Bc j))
  have heψ (l) : e (ψ l) = l.1 := hφ l
  refine ⟨_, Fintype.ofFinite _, Bc.map φ.symm,
    fun j => (fun i => (n i : ℤ)) - C.toWeight fun i => (ν j i : ℤ),
    {j | ∀ i, (j : LusztigAlgebraB C) ∉ LusztigAlgebraB.lowerForm C i (m i + 1)},
    fun j μ => ?_, Submodule.map_injective_of_injective hψ ?_⟩
  · rw [← heψ, hb, ← map_smul, RootForm.weightSpace_le_weightSpace_weight C n (ν j) (hν j) μ]
    exact e.toLinearMap.map_smul_of_tower _ _
  -- the divided powers of `F_i` act on `V(λ)` as those of `θ_i`
  have hF (i : I) (r : ℕ) (l : WeylModule.IntegralForm C fun i => (n i : ℤ)) (P : LusztigAlgebraB C)
      (hP : ψ l = P • RootForm.vector C n) :
      ψ ((⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l) =
        (dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) r * P) •
          RootForm.vector C n := by
    rw [mul_smul, ← hP, ← negMap_smul C hC, negMap_dividedPower]
    refine e.injective ?_
    rw [heψ, map_smul, heψ]
    rfl
  have hP (l : WeylModule.IntegralForm C fun i => (n i : ℤ)) :
      ∃ P ∈ LusztigAlgebraB.integralForm C, ψ l = P • RootForm.vector C n := by
    have h : ψ l ∈ RootForm.integralForm C n := (φ l).2
    generalize ψ l = z at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, rfl⟩ := hx
      obtain ⟨Q, hQ, rfl⟩ := hy
      exact ⟨P + Q, add_mem hP hQ, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨P, hP, rfl⟩ := hx
      exact ⟨a • P, Subalgebra.smul_mem _ hP a, (smul_assoc _ _ _).symm⟩
  let T : LusztigAlgebraB C →ₗ[laurentSubalgebra ℤ ℚ] IntegrableModule.RootForm C n :=
    { toFun := fun P => P • RootForm.vector C n
      map_add' := fun P Q => add_smul P Q _
      map_smul' := fun a P => smul_assoc a P _ }
  have key (i : I) := congrArg (Submodule.map T)
    (TiltingRibbon.span_dividedPower_mul_eq_span_globalBasis_inter C i (m i + 1))
  simp only [Submodule.map_span] at key
  rw [Submodule.map_span, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨i, r, l, hr, rfl⟩, rfl⟩
    obtain ⟨P, hP, hl⟩ := hP l
    rw [SetLike.mem_coe, hF i r l P hl]
    have h : T (dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) r * P) ∈ _ :=
      (key i).le (Submodule.subset_span ⟨_, ⟨r, P, hr, hP, rfl⟩, rfl⟩)
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨g, ⟨hg, hgi⟩, rfl⟩
    by_cases h0 : g • RootForm.vector C n = 0
    · rw [show T g = 0 from h0]
      exact zero_mem _
    · exact Submodule.subset_span ⟨_, ⟨⟨g, hB ▸ hg, h0⟩, fun h => h i hgi, rfl⟩, hb _⟩
  · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hj
    obtain ⟨i, hi⟩ := hj
    have h : T j ∈ _ := (key i).ge (Submodule.subset_span ⟨_, ⟨hB ▸ j.2.1, hi⟩, rfl⟩)
    rw [SetLike.mem_coe, hb]
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨r, P, hr, hP, rfl⟩, rfl⟩
    have hPv : P • RootForm.vector C n ∈ RootForm.integralForm C n :=
      Submodule.subset_span ⟨P, hP, rfl⟩
    have hl : ψ (φ.symm ⟨_, hPv⟩) = P • RootForm.vector C n :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨_, hPv⟩)
    exact Submodule.subset_span ⟨_, ⟨i, r, φ.symm ⟨_, hPv⟩, hr, rfl⟩, hF i r _ P hl⟩

omit [Fintype I] in
/-- The vector `1 ⊗ l` of the Weyl module at `ζ` lies in the span of the `1 ⊗ l'`, `l'` in a set
`X`, if `l` lies in the span of `X` over `A`. -/
theorem one_tmul_mem_span (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)
    {X : Set (WeylModule.IntegralForm C x)} {l : WeylModule.IntegralForm C x}
    (hl : l ∈ Submodule.span (laurentSubalgebra ℤ ℚ) X) :
    letI := specializationAlgebra B ζ
    ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] l : WeylModule C B ζ x) ∈
      Submodule.span B ((fun l => ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] l : WeylModule C B ζ x)) ''
        X) := by
  let _ := specializationAlgebra B ζ
  induction hl using Submodule.span_induction with
  | mem l hl => exact Submodule.subset_span ⟨l, hl, rfl⟩
  | zero =>
    have h : ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] (0 : WeylModule.IntegralForm C x) :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) = 0 := tmul_zero _ _
    exact h ▸ zero_mem _
  | add l l' _ _ h h' =>
    have e : ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] (l + l') :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) = 1 ⊗ₜ l + 1 ⊗ₜ l' := tmul_add _ _ _
    exact e ▸ add_mem h h'
  | smul a l _ h =>
    have e : ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] (a • l) :
        B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) =
        algebraMap (laurentSubalgebra ℤ ℚ) B a • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] l) := by
      rw [algebraMap_smul, tmul_smul]
    exact e ▸ Submodule.smul_mem _ _ h

omit [Fintype I] in
/-- If the span over `A` of the vectors `F_i^(r) l`, `r > m i`, of the lattice `U_A v_x` is spanned
by the members of a basis with index in a set `S`, then the same holds for the Weyl module at a
unit of a commutative ring. -/
theorem span_F_apply_eq_span_latticeBasis (B : Type*) [CommRing B] (ζ : Bˣ) (x : I → ℤ)
    (m : I → ℕ) {ι : Type*}
    (b : Module.Basis ι (laurentSubalgebra ℤ ℚ) (WeylModule.IntegralForm C x)) {S : Set ι}
    (h : Submodule.span (laurentSubalgebra ℤ ℚ) {l | ∃ (i : I) (r : ℕ)
          (l' : WeylModule.IntegralForm C x), m i < r ∧
          l = (⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
            Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l'} =
        Submodule.span (laurentSubalgebra ℤ ℚ) (b '' S)) :
    Submodule.span B {w | ∃ (i : I) (r : ℕ) (w' : WeylModule C B ζ x), m i < r ∧
        w = WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w'} =
      Submodule.span B (WeylModule.latticeBasis C B ζ x b '' S) := by
  let _ := specializationAlgebra B ζ
  have hb (j) : WeylModule.latticeBasis C B ζ x b j = ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] b j :
      B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) :=
    Algebra.TensorProduct.basis_apply b j
  have hF (i : I) (r : ℕ) (c : B) (l : WeylModule.IntegralForm C x) :
      WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r)
          (c ⊗ₜ[laurentSubalgebra ℤ ℚ] l : B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) =
        (c ⊗ₜ[laurentSubalgebra ℤ ℚ] ((⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
            Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l) :
          B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) := by
    refine (baseChangeAction_tmul (A := laurentSubalgebra ℤ ℚ) (B := B)
      (S := Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (M := WeylModule.IntegralForm C x)
      1 c _ l).trans ?_
    rw [one_mul]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, r, w, hr, rfl⟩
    rw [SetLike.mem_coe]
    refine TensorProduct.induction_on (motive := fun w : WeylModule C B ζ x =>
      WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w ∈
        Submodule.span B (WeylModule.latticeBasis C B ζ x b '' S)) w ?_ (fun c l => ?_)
      fun w w' hw hw' => ?_
    · exact (map_zero (WeylModule.action C B ζ x _)).symm ▸ zero_mem _
    · have h1 := one_tmul_mem_span C B ζ x (h.le (Submodule.subset_span ⟨i, r, l, hr, rfl⟩))
      rw [← Set.image_comp] at h1
      have e : (c ⊗ₜ[laurentSubalgebra ℤ ℚ] ((⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
            Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l) :
          B ⊗[laurentSubalgebra ℤ ℚ] WeylModule.IntegralForm C x) =
          c • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] ((⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
            Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) • l)) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hF, e]
      refine Submodule.smul_mem _ c (Submodule.span_mono ?_ h1)
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, hj, hb j⟩
    · exact (map_add (WeylModule.action C B ζ x _) w w').symm ▸ add_mem hw hw'
  · rintro _ ⟨j, hj, rfl⟩
    have h1 := one_tmul_mem_span C B ζ x (h.ge (Submodule.subset_span ⟨j, hj, rfl⟩))
    rw [SetLike.mem_coe, hb]
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨i, r, l, hr, rfl⟩, rfl⟩
    exact ⟨i, r, _, hr, (hF i r 1 l).symm⟩

end FurtherTheory.TiltingField
