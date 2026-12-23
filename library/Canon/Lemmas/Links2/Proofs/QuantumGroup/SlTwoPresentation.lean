/-
The two presentations of the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.Uqsl2Relations
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRepresentation

/-!
# The two presentations of the quantum group of `sl₂`

The official quantum group `QuantumGroup.Uqsl2 q` of `sl₂` is presented by the letters `E`, `F`,
`K`, `K⁻¹`.  That of the proofs is the quantum group of the root lattice of type `A₁`, presented by
letters `E`, `F` and `K_γ` for all `γ` in the root lattice.  The two algebras are isomorphic at
every parameter `q ≠ q⁻¹` of a field.

## Main definitions

* `Published2.Links.QuantumSlTwo.rootLatticeEquiv`: the isomorphism, with its values on the four
  letters in `Published2.Links.QuantumSlTwo.rootLatticeEquiv_gen`.
-/

noncomputable section

open QuantumGroup (Gen Uqsl2 UqAt)

namespace Published2.Links.QuantumSlTwo

variable {k : Type*} [Field k] {q : kˣ}

variable (q) in
/-- The images in the quantum group of the root lattice of the four letters: `K` and `K⁻¹` go to
`K_α` and `K_{-α}` for the simple root `α`. -/
def letterImage :
    Gen Unit → Canon.QuantumGroup (Canon.CartanDatum.typeA 1).rootLattice q
  | .E _ => Canon.QuantumGroup.E 0
  | .F _ => Canon.QuantumGroup.F 0
  | .K _ => Canon.QuantumGroup.Ki 0
  | .Kinv _ => Canon.QuantumGroup.K (-(Canon.CartanDatum.typeA 1).rootLattice.root 0)

/-- The map from the presentation by four letters to that by the root lattice. -/
def toRootLattice (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) :
    Uqsl2 q →ₐ[k] Canon.QuantumGroup (Canon.CartanDatum.typeA 1).rootLattice q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (letterImage q), fun x y h => by
    cases h with
    | K_Kinv i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, letterImage]
      exact Canon.QuantumGroup.K_mul_K_neg _
    | Kinv_K i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, letterImage]
      exact Canon.QuantumGroup.K_neg_mul_K _
    | K_K i j => simp only [map_mul, FreeAlgebra.lift_ι_apply, letterImage]
    | K_E i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, letterImage]
      exact Canon.QuantumGroup.Ki_mul_E 0 0
    | K_F i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, letterImage]
      exact Canon.QuantumGroup.Ki_mul_F 0 0
    | E_F i =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, letterImage]
      rw [Canon.QuantumGroup.E_mul_F_self]
      refine smul_inv_smul₀ (α := k) ?_ _
      change ((q ^ 1 : kˣ) : k) - (((q ^ 1 : kˣ)⁻¹ : kˣ) : k) ≠ 0
      rw [pow_one]
      exact sub_ne_zero.2 hq
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- The map `toRootLattice` on the four letters. -/
theorem toRootLattice_gen (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) (g : Gen Unit) :
    toRootLattice hq (UqAt.gen _ 1 q g) = letterImage q g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)

variable (q) in
/-- The generator `K` as a unit. -/
def unitK : (Uqsl2 q)ˣ where
  val := UqAt.gen _ 1 q (.K ())
  inv := UqAt.gen _ 1 q (.Kinv ())
  val_inv := QuantumGroup.Uqsl2.gen_K_mul_gen_Kinv q
  inv_val := QuantumGroup.Uqsl2.gen_Kinv_mul_gen_K q

/-- If a unit `u` of an algebra commutes with `x` up to a scalar `c`, then `u ^ n` commutes with `x`
up to `c ^ n`. -/
theorem zpow_mul_eq_smul {A : Type*} [Ring A] [Algebra k A] (u : Aˣ) (c : kˣ) {x : A}
    (h : u * x = (c : k) • (x * u)) (n : ℤ) :
    ((u ^ n : Aˣ) : A) * x = ((c ^ n : kˣ) : k) • (x * ((u ^ n : Aˣ) : A)) := by
  have h' : ((u⁻¹ : Aˣ) : A) * x = ((c⁻¹ : kˣ) : k) • (x * ((u⁻¹ : Aˣ) : A)) := by
    rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
      Units.mul_inv, mul_one, smul_smul, Units.inv_mul, one_smul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, mul_assoc, h, mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_comm (c : k), mul_assoc]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, mul_assoc, h', mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_comm (((c⁻¹ : kˣ) : k)), mul_assoc]

/-- The map from the presentation by the root lattice to that by four letters. -/
def ofRootLattice (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) :
    Canon.QuantumGroup (Canon.CartanDatum.typeA 1).rootLattice q →ₐ[k] Uqsl2 q :=
  Canon.QuantumGroup.lift (fun _ => UqAt.gen _ 1 q (.E ())) (fun _ => UqAt.gen _ 1 q (.F ()))
    (fun γ => ((unitK q ^ γ 0 : (Uqsl2 q)ˣ) : Uqsl2 q)) fun a b h => by
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [Finsupp.add_apply, zpow_add, Units.val_mul]
    | K_mul_E γ i =>
      rw [zpow_mul_eq_smul (unitK q) (q ^ 2) (QuantumGroup.Uqsl2.gen_K_mul_gen_E q),
        Canon.rootLattice_typeA_coroot]
      simp only [Canon.CartanDatum.typeA, Nat.cast_one, one_mul, zpow_mul]
      rfl
    | K_mul_F γ i =>
      rw [zpow_mul_eq_smul (unitK q) (q ^ 2)⁻¹ (QuantumGroup.Uqsl2.gen_K_mul_gen_F q),
        Canon.rootLattice_typeA_coroot]
      simp only [Canon.CartanDatum.typeA, Nat.cast_one, one_mul, zpow_neg, zpow_mul, inv_zpow]
      rfl
    | E_mul_F_self i =>
      have h1 : ((Canon.CartanDatum.typeA 1).rootLattice.root i) 0 = 1 := by
        rw [Subsingleton.elim i 0]
        exact Finsupp.single_eq_same
      rw [eq_inv_smul_iff₀]
      · rw [Finsupp.neg_apply, h1, zpow_neg, zpow_one]
        simp only [Canon.CartanDatum.typeA, pow_one]
        exact QuantumGroup.Uqsl2.sub_smul_gen_E_mul_gen_F_sub q
      · simp only [Canon.CartanDatum.typeA, pow_one]
        exact sub_ne_zero.2 hq
    | E_mul_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- The map `ofRootLattice` on the generator `K_γ`. -/
theorem ofRootLattice_K (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) (γ : Fin 1 →₀ ℤ) :
    ofRootLattice hq (Canon.QuantumGroup.K γ) = ((unitK q ^ γ 0 : (Uqsl2 q)ˣ) : Uqsl2 q) :=
  Canon.QuantumGroup.lift_K _ _ _ _ γ

/-- A power of the unit `K` is sent to the generator of the multiple of the simple root. -/
theorem toRootLattice_unitK_zpow (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) (γ : Fin 1 →₀ ℤ) :
    toRootLattice hq ((unitK q ^ γ 0 : (Uqsl2 q)ˣ) : Uqsl2 q) = Canon.QuantumGroup.K γ := by
  let κ : Multiplicative (Fin 1 →₀ ℤ) →*
      Canon.QuantumGroup (Canon.CartanDatum.typeA 1).rootLattice q :=
    { toFun := fun γ => Canon.QuantumGroup.K γ.toAdd
      map_one' := Canon.QuantumGroup.K_zero
      map_mul' := fun γ δ => (Canon.QuantumGroup.K_mul_K γ.toAdd δ.toAdd).symm }
  let φ := Units.map (toRootLattice hq).toMonoidHom
  have h1 : φ (unitK q) = κ.toHomUnits (.ofAdd (Finsupp.single 0 1)) :=
    Units.ext (toRootLattice_gen hq (.K ()))
  have h2 : φ (unitK q ^ γ 0) = κ.toHomUnits (.ofAdd (Finsupp.single 0 1) ^ γ 0) := by
    rw [map_zpow, h1, map_zpow]
  refine (congrArg Units.val h2).trans (congrArg Canon.QuantumGroup.K (Finsupp.ext fun i => ?_))
  rw [Subsingleton.elim i 0, toAdd_zpow]
  simp

/-- The two presentations of the quantum group of `sl₂` are isomorphic: by the four letters `E`,
`F`, `K`, `K⁻¹`, and by the root lattice of type `A₁`. -/
def rootLatticeEquiv (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) :
    Uqsl2 q ≃ₐ[k] Canon.QuantumGroup (Canon.CartanDatum.typeA 1).rootLattice q :=
  AlgEquiv.ofAlgHom (toRootLattice hq) (ofRootLattice hq)
    (Canon.QuantumGroup.algHom_ext
      (fun i => by
        rw [Subsingleton.elim i 0]
        simp [ofRootLattice, toRootLattice_gen, letterImage])
      (fun i => by
        rw [Subsingleton.elim i 0]
        simp [ofRootLattice, toRootLattice_gen, letterImage])
      fun γ => by simp [ofRootLattice_K, toRootLattice_unitK_zpow])
    (RingQuot.ringQuot_ext' k _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      change ofRootLattice hq (toRootLattice hq (UqAt.gen _ 1 q x)) = UqAt.gen _ 1 q x
      rw [toRootLattice_gen]
      cases x with
      | E i => exact Canon.QuantumGroup.lift_E _ _ _ _ 0
      | F i => exact Canon.QuantumGroup.lift_F _ _ _ _ 0
      | K i =>
        refine (ofRootLattice_K hq _).trans ?_
        simp [Canon.CartanDatum.rootLattice, unitK]
      | Kinv i =>
        refine (ofRootLattice_K hq _).trans ?_
        simp [Canon.CartanDatum.rootLattice, unitK])

/-- The isomorphism of the two presentations on the four letters. -/
theorem rootLatticeEquiv_gen (hq : (q : k) ≠ ((q⁻¹ : kˣ) : k)) (g : Gen Unit) :
    rootLatticeEquiv hq (UqAt.gen _ 1 q g) = letterImage q g :=
  toRootLattice_gen hq g

end Published2.Links.QuantumSlTwo
