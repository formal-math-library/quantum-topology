/-
`U_q(sl₂)` on the letters `E, F, K, K⁻¹` and the official quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Models.QuantumSl2.Bridge
import Canon.QuantumGroup.CartanSlTwo
import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep
import Mathlib.Algebra.Polynomial.Laurent

/-!
# `U_q(sl₂)` and its natural representation

`UqSl2.U q` is the algebra on the letters `E`, `F`, `K`, `K⁻¹` in which the relation between `E`
and `F` has its denominator cleared.  It is the official `QuantumGroup.Uqsl2 q` for every unit
`q`, and the official Drinfeld–Jimbo quantum group `QuantumGroup.Uq` of the Cartan datum of `sl₂`
with torus the root lattice exactly when `q² ≠ 1`.

## Main statements

* `existsUnique_algEquiv_uqsl2`: the isomorphism with `QuantumGroup.Uqsl2 q`.
* `exists_algEquiv_uq_iff`: the isomorphism with `QuantumGroup.Uq`, for `q² ≠ 1` and only then.
* `toLin'_natRep`, `toLin'_natGen`: the natural representations agree.
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open UqSl2 (gen equivUqsl2 equivUqsl2_gen)

variable {k : Type u} [Field k]

/-- For every unit `q` there is exactly one isomorphism from the algebra `UqSl2.U q` to the
official `U_q(sl₂)`, `QuantumGroup.Uqsl2 q`, that sends each of `E`, `F`, `K` and `K⁻¹` to the
generator of the same name. -/
theorem existsUnique_algEquiv_uqsl2 (q : kˣ) :
    ∃! e : UqSl2.U q ≃ₐ[k] Uqsl2 q,
      e (gen .E) = UqAt.gen _ _ q (.E ()) ∧ e (gen .F) = UqAt.gen _ _ q (.F ()) ∧
      e (gen .K) = UqAt.gen _ _ q (.K ()) ∧ e (gen .Kinv) = UqAt.gen _ _ q (.Kinv ()) := by
  refine ⟨equivUqsl2 q, ⟨equivUqsl2_gen _, equivUqsl2_gen _, equivUqsl2_gen _,
    equivUqsl2_gen _⟩, fun e h => AlgEquiv.ext fun x => ?_⟩
  refine DFunLike.congr_fun (f := (e : UqSl2.U q →ₐ[k] Uqsl2 q))
    (g := (equivUqsl2 q : UqSl2.U q →ₐ[k] Uqsl2 q)) (UqSl2.algHom_ext fun g => ?_) x
  change e (gen g) = equivUqsl2 q (gen g)
  rw [equivUqsl2_gen]
  cases g
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The natural two-dimensional representation of `UqSl2.U q` by matrices is the official standard
representation `QuantumGroup.Uqsl2.standardRep`, for every unit `q` and along the isomorphism that
matches the generators. -/
theorem toLin'_natRep (q : kˣ) (x : UqSl2.U q) :
    Matrix.toLin' (UqSl2.natRep q x) = Uqsl2.standardRep q (equivUqsl2 q x) := by
  refine DFunLike.congr_fun
    (f := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp (UqSl2.natRep q))
    (g := (Uqsl2.standardRep q).comp (equivUqsl2 q : UqSl2.U q →ₐ[k] Uqsl2 q))
    (UqSl2.algHom_ext fun g => ?_) x
  change Matrix.toLinAlgEquiv' (UqSl2.natRep q (gen g)) = Uqsl2.standardRep q (equivUqsl2 q (gen g))
  rw [equivUqsl2_gen, UqSl2.natRep_gen]
  cases g <;> simp [Uqsl2.standardRep, UqAt.gen, UqSl2.LibraryPresentation.toGen,
    Uqsl2.standardMatrix, UqSl2.natGen]

/-- The matrix of a generator in the natural representation is its operator in the official standard
representation, for every unit `q`. -/
theorem toLin'_natGen (q : kˣ) (g : UqSl2.Gen) :
    Matrix.toLin' (UqSl2.natGen q g) = Uqsl2.standardRep q (equivUqsl2 q (gen g)) := by
  rw [← toLin'_natRep, UqSl2.natRep_gen]

/-- The generator of the official quantum group of `sl₂` that a letter stands for: `E`, `F`,
`K = K_α` and `K⁻¹ = K_{-α}`, with `α` the simple root. -/
def slTwoGen (q : kˣ) : UqSl2.Gen → Uq k q (RootDatum.rootLattice CartanDatum.slTwo)
  | .E => Uq.E k q _ 0
  | .F => Uq.F k q _ 0
  | .K => Uq.K k q _ (Finsupp.single 0 1)
  | .Kinv => Uq.K k q _ (-Finsupp.single 0 1)

/-- The Cartan matrix of `sl₂`. -/
private theorem slTwo_cartan (i j : Fin 1) : CartanDatum.slTwo.cartan i j = 2 := by
  rw [Subsingleton.elim j i]
  exact CartanDatum.slTwo.cartan_diag i

/-- The pairing of the simple root of `sl₂` with itself. -/
private theorem slTwo_pairing (i j : Fin 1) :
    (RootDatum.rootLattice CartanDatum.slTwo).pairing j (Finsupp.single i 1) = 2 := by
  rw [show Finsupp.single i (1 : ℤ) = (RootDatum.rootLattice CartanDatum.slTwo).root i from rfl,
    LatticeDatum.pairing_root, slTwo_cartan]
  rfl

/-- If `q² ≠ 1` then `q ≠ q⁻¹`. -/
private theorem sub_inv_ne_zero {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) :
    (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun h => hq <| by
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h]
  exact q.mul_inv

/-- The generators of the official quantum group satisfy the relations of `UqSl2.U q`. -/
private theorem slTwoGen_rel {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) ⦃x y : FreeAlgebra k UqSl2.Gen⦄
    (h : UqSl2.Rel q x y) :
    FreeAlgebra.lift k (slTwoGen q) x = FreeAlgebra.lift k (slTwoGen q) y := by
  cases h
  · simp [slTwoGen, Uq.K_mul_K_neg]
  · simp [slTwoGen, Uq.K_neg_mul_K]
  · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, slTwoGen, Uq.K_mul_E, slTwo_pairing]
    rfl
  · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, slTwoGen, Uq.K_mul_F, slTwo_pairing]
  · simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, slTwoGen, Uq.E_mul_F_sub]
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, pow_one, smul_inv_smul₀ (sub_inv_ne_zero hq)]
    rfl

/-- The map from the official quantum group of `sl₂` to `UqSl2.U q`, for `q² ≠ 1`. -/
private def ofUq {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) :
    Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] UqSl2.U q :=
  Uq.liftRootLattice (fun _ => gen .E) (fun _ => gen .F) (fun _ => UqSl2.Kunit)
    (fun _ _ => rfl)
    (fun i j => by
      change gen .K * gen .E * gen .Kinv = _
      rw [UqSl2.K_mul_E, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one, slTwo_cartan,
        show CartanDatum.slTwo.d i = 1 from rfl, pow_one]
      rfl)
    (fun i j => by
      change gen .K * gen .F * gen .Kinv = _
      rw [UqSl2.K_mul_F, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one, slTwo_cartan,
        show CartanDatum.slTwo.d i = 1 from rfl, pow_one])
    (fun i => by
      rw [show CartanDatum.slTwo.d i = 1 from rfl, pow_one, eq_inv_smul_iff₀ (sub_inv_ne_zero hq)]
      exact UqSl2.E_F_comm)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)

/-- The algebra `UqSl2.U q` is the official quantum group `QuantumGroup.Uq` of the Cartan datum of
`sl₂` with torus the root lattice, by an isomorphism that sends `E` and `F` to the generators of
the same names, `K` to `K_α` and `K⁻¹` to `K_{-α}`, exactly when `q² ≠ 1`.  (At `q² = 1` the
cleared relation of `UqSl2.U q` says `K = K⁻¹`, that of `QuantumGroup.Uq` says `E F = F E`.) -/
theorem exists_algEquiv_uq_iff (q : kˣ) :
    (∃ e : UqSl2.U q ≃ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo),
      ∀ g, e (gen g) = slTwoGen q g) ↔ (q : k) ^ 2 ≠ 1 := by
  constructor
  · rintro ⟨e, he⟩ hq
    have h0 : (q : k) - ((q⁻¹ : kˣ) : k) = 0 := by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by rw [← sq, hq]) |>.trans (Units.val_inv_eq_inv_val q).symm
    have hK : slTwoGen q .K = slTwoGen q .Kinv := by
      rw [← he, ← he, ← sub_eq_zero, ← map_sub, ← UqSl2.E_F_comm, h0, zero_smul, map_zero]
    let φ : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] LaurentPolynomial k :=
      Uq.liftRootLattice 0 0 (fun _ => ⟨.T 1, .T (-1),
        (LaurentPolynomial.T_add 1 (-1)).symm.trans LaurentPolynomial.T_zero,
        (LaurentPolynomial.T_add (-1) 1).symm.trans LaurentPolynomial.T_zero⟩)
        (fun _ _ => rfl) (by simp) (by simp)
        (fun i => by
          rw [show CartanDatum.slTwo.d i = 1 from rfl, pow_one, h0]
          simp)
        (by simp)
        (fun i j h => absurd (Subsingleton.elim i j) h)
        (fun i j h => absurd (Subsingleton.elim i j) h)
    have h1 : φ (slTwoGen q .K) = LaurentPolynomial.T 1 := Uq.liftRootLattice_K_single ..
    have h2 : φ (slTwoGen q .Kinv) = LaurentPolynomial.T (-1) := by
      refine (Uq.liftRootLattice_K ..).trans ?_
      rw [ofAdd_neg, map_inv, Uq.torusHom_single]
      rfl
    have h := congrArg (fun p => AddMonoidAlgebra.coeff p 1)
      ((h1.symm.trans (congrArg φ hK)).trans h2)
    simp at h
  · intro hq
    let f : UqSl2.U q →ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo) :=
      RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (slTwoGen q), slTwoGen_rel hq⟩
    have hf : ∀ g, f (gen g) = slTwoGen q g := fun g => by
      simp [f]
    have hg : ∀ g, ofUq hq (slTwoGen q g) = gen g := fun g => by
      cases g
      · exact Uq.liftRootLattice_E ..
      · exact Uq.liftRootLattice_F ..
      · exact Uq.liftRootLattice_K_single ..
      · refine (Uq.liftRootLattice_K ..).trans ?_
        rw [ofAdd_neg, map_inv, Uq.torusHom_single]
        rfl
    refine ⟨AlgEquiv.ofAlgHom f (ofUq hq) ?_ (UqSl2.algHom_ext fun g => by simp [hf, hg]), hf⟩
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_ <;>
      rw [Subsingleton.elim i 0]
    · exact (congrArg f (hg .E)).trans (hf .E)
    · exact (congrArg f (hg .F)).trans (hf .F)
    · exact (congrArg f (hg .K)).trans (hf .K)

end Published2.Links.QuantumGroup
