import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionBijective

/-!
# De Rham cohomology of pullbacks along `𝔸^(n+m) → 𝔸^n`

The pullback of the structure sheaf along a projection forgetting one coordinate is the structure
sheaf. So in characteristic zero, pulling back along the projection forgetting `m` coordinates
identifies the maps from the structure sheaf of `𝔸^n` into any complex with the maps from that of
`𝔸^(n+m)` into its pullback: de Rham cohomology does not see the extra coordinates.

## Main results

* `AffineDModule.nonempty_projectionPullback_structureSheaf`: pullback of the structure sheaf.
* `AffineDModule.nonempty_structureSheaf_homEquiv`: the invariance for `m` coordinates.
-/

noncomputable section

open CategoryTheory TensorProduct

universe w u

namespace AffineDModule

variable {k : Type u} [Field k] {n : ℕ}

/-- The section `p q` of the structure sheaf attached to `p ⊗ q`. -/
def structureSheafMul : pullback (projection (k := k)) (structureSheaf k (Fin n)) →+
    structureSheaf k (Fin (n + 1)) :=
  letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun p ↦ AddMonoidHom.mk'
        (fun q ↦ functionSection (p * MvPolynomial.aeval projection
          (show MvPolynomial (Fin n) k from q)))
        fun a b ↦ (congrArg functionSection ((congrArg (p * ·)
          (map_add (MvPolynomial.aeval projection) (show MvPolynomial (Fin n) k from a)
            (show MvPolynomial (Fin n) k from b))).trans (mul_add p _ _)) :)
      map_zero' := AddMonoidHom.ext fun q ↦ congrArg functionSection (zero_mul _)
      map_add' := fun p p' ↦ AddMonoidHom.ext fun q ↦ congrArg functionSection (add_mul p p' _) }
    fun r p q ↦ by
      refine congrArg functionSection ?_
      show MvPolynomial.aeval projection r * p * _ = p * MvPolynomial.aeval projection _
      have e : (show MvPolynomial (Fin n) k from r • q) = r * (show MvPolynomial (Fin n) k from q) :=
        Connection.ofPolynomial_smul_section
          (N := ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) _ r _
      rw [e, map_mul]
      ring

/-- A section of the structure sheaf, seen in its pullback. -/
abbrev structureSheafPullbackSection (p : MvPolynomial (Fin (n + 1)) k)
    (q : MvPolynomial (Fin n) k) : pullback (projection (k := k)) (structureSheaf k (Fin n)) :=
  pullbackPoint (pullbackTmul projection (structureSheaf k (Fin n)) p (functionSection q))

theorem structureSheafMul_tmul (p : MvPolynomial (Fin (n + 1)) k) (q : MvPolynomial (Fin n) k) :
    structureSheafMul (structureSheafPullbackSection p q) =
      functionSection (p * MvPolynomial.aeval projection q) :=
  rfl

theorem structureSheafPullbackSection_eq (p : MvPolynomial (Fin (n + 1)) k)
    (q : MvPolynomial (Fin n) k) :
    structureSheafPullbackSection p q =
      structureSheafPullbackSection (p * MvPolynomial.aeval projection q) 1 := by
  have e : (show functions (structureSheaf k (Fin n)) from functionSection q) =
      q • (show functions (structureSheaf k (Fin n)) from functionSection 1) :=
    ((Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) _ q 1).trans
        (congrArg functionSection (mul_one q))).symm
  refine (congrArg (fun m ↦ pullbackPoint (pullbackTmul projection _ p m)) e).trans ?_
  refine (congrArg pullbackPoint (pullbackTmul_smul _ _ _ _ _)).trans ?_
  rw [mul_comm]

theorem exists_eq_structureSheafPullbackSection
    (x : pullback (projection (k := k)) (structureSheaf k (Fin n))) :
    ∃ p, x = structureSheafPullbackSection p 1 := by
  induction (show pullbackFunctions (projection (k := k)) (structureSheaf k (Fin n)) from x)
    using pullback_induction with
  | zero => exact ⟨0, (zero_pullbackTmul _ _ _).symm⟩
  | tmul p q => exact ⟨_, structureSheafPullbackSection_eq p q⟩
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, (congrArg₂ (· + ·) hp hq).trans (add_pullbackTmul _ _ p q _).symm⟩

/-- The pullback of the structure sheaf along a projection is the structure sheaf. -/
theorem nonempty_projectionPullback_structureSheaf :
    Nonempty ((projectionPullback k n).obj (structureSheaf k (Fin n)) ≅
      structureSheaf k (Fin (n + 1))) := by
  have hbij : Function.Bijective (structureSheafMul (k := k) (n := n)) := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := exists_eq_structureSheafPullbackSection x
      obtain ⟨q, rfl⟩ := exists_eq_structureSheafPullbackSection y
      rw [structureSheafMul_tmul, structureSheafMul_tmul, map_one, mul_one, mul_one] at h
      exact congrArg (structureSheafPullbackSection · 1) h
    · intro p
      refine ⟨structureSheafPullbackSection (show MvPolynomial (Fin (n + 1)) k from p) 1, ?_⟩
      rw [structureSheafMul_tmul, map_one, mul_one]
  let e : pullback (projection (k := k)) (structureSheaf k (Fin n)) ≃ₗ[WeylAlgebra k (Fin (n + 1))]
      structureSheaf k (Fin (n + 1)) :=
    { AddEquiv.ofBijective structureSheafMul hbij with
      map_smul' := fun a x ↦ by
        refine ExponentialPullback.map_smul_of_generators structureSheafMul (fun p m ↦ ?_)
          (fun i m ↦ ?_) a x
        · obtain ⟨r, rfl⟩ := exists_eq_structureSheafPullbackSection m
          rw [structureSheafMul_tmul, map_one, mul_one]
          refine (congrArg structureSheafMul (ofPolynomial_smul_tmul p r _)).trans ?_
          refine (structureSheafMul_tmul (p * r) 1).trans ?_
          rw [map_one, mul_one]
          exact (Connection.ofPolynomial_smul_section (N := ModuleCat.of
            (MvPolynomial (Fin (n + 1)) k) (MvPolynomial (Fin (n + 1)) k)) _ p r).symm
        · obtain ⟨r, rfl⟩ := exists_eq_structureSheafPullbackSection m
          rw [structureSheafMul_tmul, map_one, mul_one, D_smul_functionSection,
            D_smul_pullbackPoint]
          have h0 : ∀ j, del (structureSheaf k (Fin n)) j (functionSection 1) = 0 := fun j ↦
            (D_smul_functionSection j 1).trans (congrArg functionSection MvPolynomial.pderiv_one)
          refine (congrArg (fun t ↦ structureSheafMul (pullbackPoint t))
            (pullbackDel_tmul (projection (k := k)) (structureSheaf k (Fin n)) i r
              (functionSection 1))).trans ?_
          rw [Finset.sum_eq_zero fun j _ ↦ (congrArg (pullbackTmul (projection (k := k))
            (structureSheaf k (Fin n)) _) (h0 j)).trans (pullbackTmul_zero _ _ _), add_zero]
          refine (structureSheafMul_tmul _ 1).trans ?_
          rw [map_one, mul_one] }
  exact ⟨e.toModuleIso⟩

variable [CharZero k] [∀ j, HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin j)))]

/-- Derived pullback along the projection `𝔸^(n+m) → 𝔸^n` forgetting the first `m` coordinates,
one coordinate at a time. -/
def derivedProjectionPullback (n : ℕ) : ∀ m : ℕ,
    DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))) ⥤
      DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin (n + m))))
  | 0 => 𝟭 _
  | m + 1 => derivedProjectionPullback n m ⋙ (projectionPullback k (n + m)).mapDerivedCategory

/-- De Rham cohomology does not change under pullback along `𝔸^(n+m) → 𝔸^n`: maps from the
structure sheaf into any complex are the maps from the structure sheaf into its pullback. -/
theorem nonempty_structureSheaf_homEquiv (m : ℕ)
    (Y : DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))) :
    Nonempty (((DerivedCategory.singleFunctor _ 0).obj (structureSheaf k (Fin n)) ⟶ Y) ≃
      ((DerivedCategory.singleFunctor _ 0).obj (structureSheaf k (Fin (n + m))) ⟶
        (derivedProjectionPullback n m).obj Y)) := by
  induction m with
  | zero => exact ⟨Equiv.refl _⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨i⟩ := nonempty_projectionPullback_structureSheaf (k := k) (n := n + m)
    exact ⟨(e.trans (Equiv.ofBijective _ (homBijective_structureSheaf _))).trans
      (((projectionPullback k (n + m)).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso i).homFromEquiv⟩

end AffineDModule

end
