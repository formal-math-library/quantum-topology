import Canon.Lemmas.Cluster.SeedCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.XMutation

/-!
# Quantum mutations of cluster X-coordinates in two settings

The quantum mutation of Fock and Goncharov is written in the library in two ways.
`Cluster.IsQuantumXMutation` is about seeds in any lattice, with a rational form and with
multipliers. `Canon.IsQuantumXMutation` is about the quantum torus of a skew-symmetric integer
matrix. The second is the case of the first in which the form is integral and all multipliers are
equal to one. In this case the parameter of the mutation is that of the quantum torus, and the skew
fields of fractions in the two settings are isomorphic in exactly one way that carries the
generators to the cluster coordinates (`coordinateEquiv`).

## Main results

* `Published.Links.QuantumXMutation.isQuantumXMutation_iff`: for an integral form and multipliers
  equal to one, the quantum mutations of seeds are those of matrices.
* `Published.Links.QuantumXMutation.isQuantumXMutation_iff_exists`: every quantum mutation of a
  matrix comes from a quantum mutation of seeds.
-/

noncomputable section

open Canon.BasedQuantumTorus Skein.QuantumTorus

namespace Published.Links.QuantumXMutation

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {q qk : Rˣ} {ε : Matrix ι ι ℤ} {k : ι}

/-- The rule `Canon.mutateForm` for the mutation of a square matrix is the rule
`Cluster.matrixMutation`. -/
theorem mutateForm_eq (ε : Matrix ι ι ℤ) (k : ι) :
    Canon.mutateForm ε k = Cluster.matrixMutation id ε k := by
  ext i j
  simp [Canon.mutateForm, Canon.mutateExchangeMatrix, Cluster.matrixMutation]

section Torus

omit [IsDomain R] [DecidableEq ι] [UniqueSums Λ]

/-- The quantum torus of the matrix of a form in a basis of a lattice maps to the quantum torus of
the form: a monomial goes to the generator of the vector with the same coordinates. -/
def torusHom (b : Module.Basis ι ℤ Λ) (hb : ∀ i j, ω (b i) (b j) = ε i j) :
    Canon.BasedQuantumTorus q ε →ₐ[R] Skein.QuantumTorus R q ω :=
  Canon.BasedQuantumTorus.lift (fun a => e q ω (b.equivFun.symm a)) (by rw [map_zero, e_zero])
    fun a c => by
      rw [e_mul_e, Cluster.form_equivFun_symm, map_add, Cluster.TorusModel.form_apply]
      congr 6
      ext i j
      exact hb i j

/-- The map `torusHom` of quantum tori is bijective. -/
theorem torusHom_bijective (b : Module.Basis ι ℤ Λ) (hb : ∀ i j, ω (b i) (b j) = ε i j) :
    Function.Bijective (torusHom (R := R) (q := q) b hb) := by
  have h : (torusHom (R := R) (q := q) b hb).toLinearMap =
      ((Canon.BasedQuantumTorus.basis q ε).equiv (Skein.QuantumTorus.basis q ω)
        b.equivFun.symm.toEquiv).toLinearMap :=
    (Canon.BasedQuantumTorus.basis q ε).ext fun a => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Skein.QuantumTorus.basis_apply,
        Canon.BasedQuantumTorus.basis_apply]
      exact lift_monomial ..
  rw [← AlgHom.coe_toLinearMap, h]
  exact LinearEquiv.bijective _

end Torus

/-- Two algebra maps out of the skew field of fractions of the quantum torus of a matrix are equal
if they agree on the generators. -/
theorem algHom_ext_gen {D : Type*} [DivisionRing D] [Algebra R D]
    {f g : Canon.BasedQuantumTorus.FractionRing q ε →ₐ[R] D}
    (h : ∀ i, f (toFractionRing q ε (gen q ε i)) = g (toFractionRing q ε (gen q ε i))) : f = g := by
  have htop : AlgHom.equalizer f g = ⊤ := Canon.eq_top_of_gen_mem _
    (fun x hx => by rw [AlgHom.mem_equalizer] at hx ⊢; rw [map_inv₀, map_inv₀, hx])
    fun i => (AlgHom.mem_equalizer ..).2 (h i)
  exact AlgHom.ext fun x => (AlgHom.mem_equalizer ..).1 (htop ▸ Algebra.mem_top)

/-- The skew field of fractions of the quantum torus of a matrix is, in exactly one way, that of the
lattice of a seed with this exchange matrix and all multipliers equal to one, the generators being
the cluster coordinates of the seed. -/
theorem existsUnique_algEquiv {X : ι → FractionField R q ω}
    (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X) :
    ∃! φ : Canon.BasedQuantumTorus.FractionRing q ε ≃ₐ[R] FractionField R q ω,
      ∀ i, φ (toFractionRing q ε (gen q ε i)) = X i := by
  obtain ⟨-, b, hb, hX⟩ := hX
  simp only [Nat.cast_one, mul_one] at hb
  have hT := torusHom_bijective (R := R) (q := q) b hb
  let f : Canon.BasedQuantumTorus.FractionRing q ε →ₐ[R] FractionField R q ω :=
    liftFraction ((toFractionField q ω).comp (torusHom b hb))
      (toFractionField_injective.comp hT.1)
  have hf : ∀ x, f (toFractionRing q ε x) = toFractionField q ω (torusHom b hb x) :=
    liftFraction_toFractionRing _ _
  have hfX : ∀ i, f (toFractionRing q ε (gen q ε i)) = X i := fun i => by
    rw [hf, hX, gen, torusHom, lift_monomial, Cluster.equivFun_symm_single]
  refine ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, fun x => ?_⟩, hfX, fun φ hφ => ?_⟩
  · obtain ⟨P, Q, hQ, rfl⟩ := FractionField.exists_eq_inv_mul x
    obtain ⟨P, rfl⟩ := hT.2 P
    obtain ⟨Q, rfl⟩ := hT.2 Q
    exact ⟨(toFractionRing q ε Q)⁻¹ * toFractionRing q ε P, by rw [map_mul, map_inv₀, hf, hf]⟩
  · have h : (φ : Canon.BasedQuantumTorus.FractionRing q ε →ₐ[R] FractionField R q ω) = f :=
      algHom_ext_gen fun i => (hφ i).trans (hfX i).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

/-- The isomorphism of skew fields of fractions that carries the generators of the quantum torus of
a matrix to the cluster coordinates of a seed with this exchange matrix. -/
def coordinateEquiv {X : ι → FractionField R q ω}
    (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X) :
    Canon.BasedQuantumTorus.FractionRing q ε ≃ₐ[R] FractionField R q ω :=
  (existsUnique_algEquiv hX).choose

/-- The isomorphism `coordinateEquiv` carries the generators to the cluster coordinates. -/
theorem coordinateEquiv_gen {X : ι → FractionField R q ω}
    (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X) (i : ι) :
    coordinateEquiv hX (toFractionRing q ε (gen q ε i)) = X i :=
  (existsUnique_algEquiv hX).choose_spec.1 i

omit [IsDomain R] in
/-- An isomorphism carries the products in the rule of mutation to each other. -/
theorem map_xMutationProd {D D' : Type*} [DivisionRing D] [Algebra R D] [DivisionRing D']
    [Algebra R D'] (φ : D ≃ₐ[R] D') (a : ℕ) (x : D) :
    φ (Canon.xMutationProd q a x) =
      ((List.range a).map fun j => 1 + (q : R) ^ (2 * j + 1) • φ x).prod := by
  rw [Canon.xMutationProd, map_list_prod, List.map_map]
  congr 2
  funext j
  simp

/-- **Quantum mutations.** The quantum mutations `Cluster.IsQuantumXMutation` of seeds with an
integral form and with all multipliers equal to one are the quantum mutations
`Canon.IsQuantumXMutation` of their exchange matrices: the parameter of the mutation is then that of
the quantum torus, and the isomorphisms `coordinateEquiv` of the skew fields of fractions carry one
to the other. -/
theorem isQuantumXMutation_iff {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω} :
    Cluster.IsQuantumXMutation 1 q (fun _ => 1) ε k qk X X' μ ↔
      qk = q ∧ ∃ (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X)
        (hX' : Cluster.IsSeedCoordinates q (fun _ => 1) (Canon.mutateForm ε k) X'),
        Canon.IsQuantumXMutation q ε k
          (((coordinateEquiv hX').trans μ).trans (coordinateEquiv hX).symm) := by
  rw [Cluster.isQuantumXMutation_one_left_iff, ← mutateForm_eq]
  simp only [zero_lt_one, implies_true, pow_one, Nat.cast_one, mul_one, true_and]
  have key (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X)
      (hX' : Cluster.IsSeedCoordinates q (fun _ => 1) (Canon.mutateForm ε k) X') (i : ι)
      (y : Canon.BasedQuantumTorus.FractionRing q ε) :
      (((coordinateEquiv hX').trans μ).trans (coordinateEquiv hX).symm)
        (toFractionRing q _ (gen q _ i)) = y ↔ μ (X' i) = coordinateEquiv hX y := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, coordinateEquiv_gen]
  constructor
  · rintro ⟨rfl, hε, hX, hX', hk, h⟩
    refine ⟨rfl, hX, hX', ?_, (key hX hX' k _).2 ?_, fun i hi => (key hX hX' i _).2 ?_⟩
    · ext i j
      exact hε j i
    · rw [map_inv₀, coordinateEquiv_gen, hk]
    · rw [map_mul, coordinateEquiv_gen, Canon.xMutationFactor]
      split_ifs with h0
      · rw [map_xMutationProd, coordinateEquiv_gen]
        exact (h i hi).1 h0
      · rw [map_inv₀, map_xMutationProd, map_inv₀, coordinateEquiv_gen]
        exact (h i hi).2 (not_le.1 h0).le
  · rintro ⟨rfl, hX, hX', hε, hk, h⟩
    refine ⟨rfl, fun i j => congrFun (congrFun hε j) i, hX, hX', ?_, fun i hi => ?_⟩
    · rw [(key hX hX' k _).1 hk, map_inv₀, coordinateEquiv_gen]
    · have := (key hX hX' i _).1 (h i hi)
      rw [map_mul, coordinateEquiv_gen, Canon.xMutationFactor] at this
      split_ifs at this with h0
      · rw [map_xMutationProd, coordinateEquiv_gen] at this
        refine ⟨fun _ => this, fun h1 => ?_⟩
        simpa [le_antisymm h0 h1] using this
      · rw [map_inv₀, map_xMutationProd, map_inv₀, coordinateEquiv_gen] at this
        exact ⟨fun h1 => (h0 h1).elim, fun _ => this⟩

/-- Every quantum mutation `Canon.IsQuantumXMutation` of a matrix comes from a quantum mutation
`Cluster.IsQuantumXMutation`, between any two seeds that have the matrix and its mutation as
exchange matrices and all multipliers equal to one. Such seeds exist on the lattice of integer
vectors, by `Cluster.isSeedCoordinates_xCoord`. -/
theorem isQuantumXMutation_iff_exists {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    (hX : Cluster.IsSeedCoordinates q (fun _ => 1) ε X)
    (hX' : Cluster.IsSeedCoordinates q (fun _ => 1) (Canon.mutateForm ε k) X')
    {Φ : Canon.BasedQuantumTorus.FractionRing q (Canon.mutateForm ε k) →ₐ[R]
      Canon.BasedQuantumTorus.FractionRing q ε} :
    Canon.IsQuantumXMutation q ε k Φ ↔
      ∃ μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω,
        Cluster.IsQuantumXMutation 1 q (fun _ => 1) ε k q X X' μ ∧
          ∀ x, μ (coordinateEquiv hX' x) = coordinateEquiv hX (Φ x) := by
  constructor
  · intro h
    let μ := ((coordinateEquiv hX').symm.trans (AlgEquiv.ofBijective Φ (h.bijective q))).trans
      (coordinateEquiv hX)
    have hμ : ∀ x, μ (coordinateEquiv hX' x) = coordinateEquiv hX (Φ x) := fun x => by
      simp [μ]
    refine ⟨μ, isQuantumXMutation_iff.2 ⟨rfl, hX, hX', ?_⟩, hμ⟩
    convert h
    ext x
    simp [hμ]
  · rintro ⟨μ, hμ, h⟩
    obtain ⟨-, _, _, hΦ⟩ := isQuantumXMutation_iff.1 hμ
    convert hΦ
    ext x
    simp [h]

end Published.Links.QuantumXMutation
