import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The quantum group of a root datum

`Canon.QuantumGroup R q` is the quantum group of a root datum `R`, with simple coroots as
functionals on the lattice.  `QuantumGroup.Uq k q R` is the quantum group of lattice data, with the
pairings `⟨·, α_i⟩` as functionals.  A root datum gives lattice data on the same lattice through
`⟨·, α_i⟩ = d_i ⟨h_i, ·⟩`, and the two quantum groups are then isomorphic, by an isomorphism that
matches the generators.

## Main definitions

* `Published.Links.QuantumGroup.latticeDatum`: the lattice data of a root datum.
* `Published.Links.QuantumGroup.equiv`: the isomorphism of the two quantum groups.
-/

noncomputable section

namespace Published.Links.QuantumGroup

open _root_.QuantumGroup Published.Links.CartanDatum

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]
  (R : Canon.RootDatum D X)

/-- The lattice data of a root datum: the same simple roots, and the pairing `⟨·, α_i⟩` is `d_i`
times the simple coroot. -/
def latticeDatum : LatticeDatum (cartanDatumEquiv.symm D) X :=
  LatticeDatum.mk R.root (fun i => (D.d i : ℤ) • (R.coroot i).toAddMonoidHom) fun i j => by
    change (D.d j : ℤ) • R.coroot j (R.root i) = (D.d i : ℤ) * D.a i j
    rw [R.coroot_root, smul_eq_mul, D.symmetrizable]

/-- The simple roots of the lattice data. -/
@[simp]
theorem latticeDatum_root : (latticeDatum R).root = R.root := rfl

/-- The pairings of the lattice data. -/
@[simp]
theorem latticeDatum_pairing (i : I) (x : X) :
    (latticeDatum R).pairing i x = (D.d i : ℤ) * R.coroot i x := by
  simp [latticeDatum]

variable {k : Type*} [Field k] (q : kˣ)

/-- The homomorphism from `Canon.QuantumGroup` that matches the generators. -/
def ofOther : Canon.QuantumGroup R q →ₐ[k] Uq k q (latticeDatum R) :=
  Canon.QuantumGroup.lift (Uq.E k q _) (Uq.F k q _) (Uq.K k q _) fun a b h => by
    cases h with
    | K_zero => exact Uq.K_zero
    | K_add γ δ => exact Uq.K_mul_K γ δ
    | K_mul_E γ i => rw [← latticeDatum_pairing]; exact Uq.K_mul_E γ i
    | K_mul_F γ i => rw [← latticeDatum_pairing]; exact Uq.K_mul_F γ i
    | E_mul_F_self i => exact Uq.E_mul_F_sub i
    | E_mul_F_ne i j h => exact Uq.E_mul_F_comm h
    | serre_E i j h =>
      exact (qSerre_eq_quantumSerre (cartanDatumEquiv.symm D) q _ i j).symm.trans (Uq.qSerre_E h)
    | serre_F i j h =>
      exact (qSerre_eq_quantumSerre (cartanDatumEquiv.symm D) q _ i j).symm.trans (Uq.qSerre_F h)

/-- The homomorphism to `Canon.QuantumGroup` that matches the generators. -/
def toOther : Uq k q (latticeDatum R) →ₐ[k] Canon.QuantumGroup R q :=
  Uq.lift Canon.QuantumGroup.E Canon.QuantumGroup.F Canon.QuantumGroup.K Canon.QuantumGroup.K_zero
    Canon.QuantumGroup.K_mul_K
    (fun μ i => by rw [latticeDatum_pairing]; exact Canon.QuantumGroup.K_mul_E μ i)
    (fun μ i => by rw [latticeDatum_pairing]; exact Canon.QuantumGroup.K_mul_F μ i)
    Canon.QuantumGroup.E_mul_F_self (fun _ _ => Canon.QuantumGroup.E_mul_F_of_ne)
    (fun i j h => (qSerre_eq_quantumSerre (cartanDatumEquiv.symm D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_E h))
    (fun i j h => (qSerre_eq_quantumSerre (cartanDatumEquiv.symm D) q _ i j).trans
      (Canon.QuantumGroup.quantumSerre_F h))

/-- **The two quantum groups of a root datum are isomorphic**: `Canon.QuantumGroup R q` is
`QuantumGroup.Uq` of the lattice data of `R`, and the generators `E_i`, `F_i`, `K_γ` correspond. -/
def equiv : Canon.QuantumGroup R q ≃ₐ[k] Uq k q (latticeDatum R) :=
  have hE (i : I) : toOther R q (Uq.E k q _ i) = Canon.QuantumGroup.E i :=
    Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i
  have hF (i : I) : toOther R q (Uq.F k q _ i) = Canon.QuantumGroup.F i :=
    Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i
  have hK (γ : X) : toOther R q (Uq.K k q _ γ) = Canon.QuantumGroup.K γ :=
    Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ γ
  AlgEquiv.ofAlgHom (ofOther R q) (toOther R q)
    (Uq.hom_ext (fun i => by simp [hE, ofOther]) (fun i => by simp [hF, ofOther])
      fun γ => by simp [hK, ofOther])
    (Canon.QuantumGroup.algHom_ext (fun i => by simp [hE, ofOther])
      (fun i => by simp [hF, ofOther]) fun γ => by simp [hK, ofOther])

/-- The image of `E_i`. -/
@[simp]
theorem equiv_E (i : I) : equiv R q (Canon.QuantumGroup.E i) = Uq.E k q (latticeDatum R) i :=
  Canon.QuantumGroup.lift_E _ _ _ _ i

/-- The image of `F_i`. -/
@[simp]
theorem equiv_F (i : I) : equiv R q (Canon.QuantumGroup.F i) = Uq.F k q (latticeDatum R) i :=
  Canon.QuantumGroup.lift_F _ _ _ _ i

/-- The image of `K_γ`. -/
@[simp]
theorem equiv_K (γ : X) : equiv R q (Canon.QuantumGroup.K γ) = Uq.K k q (latticeDatum R) γ :=
  Canon.QuantumGroup.lift_K _ _ _ _ γ

end Published.Links.QuantumGroup
