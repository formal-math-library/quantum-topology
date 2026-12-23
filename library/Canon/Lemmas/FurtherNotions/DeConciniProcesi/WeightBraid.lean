/-
The braid automorphisms of the simply connected quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnectedBasis
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The braid automorphisms of the simply connected quantum group

For a Cartan datum of finite type and a parameter that is not a root of unity, Lusztig's braid
automorphism `T_i` of the quantum group of the root lattice extends to the quantum group of the
weight lattice: it sends `K_λ` to `K_(s_i λ)` for every weight `λ`.

## Main definitions

* `FurtherNotions.WeightBraid.IsReflecting.extend`: the extension of a map that permutes the homogeneous
  parts by a simple reflection.
* `FurtherNotions.WeightBraid.braid`: the braid automorphism.

## Main results

* `FurtherNotions.WeightBraid.braid_ofRootLattice`, `FurtherNotions.WeightBraid.braid_K`: its values.
-/

noncomputable section

namespace FurtherNotions.WeightBraid

open QuantumGroup QuantumGroup.Uq QuantumGroup.Triangular

universe u v

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k] {q : kˣ}

/-- The map from the root lattice to the weight lattice commutes with the simple reflections. -/
theorem rootSum_reflection (i : I) (μ : I →₀ ℤ) :
    rootSum C.weightDatum (C.rootLatticeReflection i μ) =
      C.simpleReflection i (rootSum C.weightDatum μ) := by
  rw [← C.weightReflection_apply]
  induction μ using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add μ ν hμ hν => simp only [map_add, hμ, hν]
  | single j n =>
    rw [C.rootLatticeReflection_single, map_sub, C.weightReflection_apply]
    have h : ∀ (j : I) (n : ℤ), rootSum C.weightDatum (Finsupp.single j n) =
        n • fun l => C.cartan l j := rootSum_weightLattice_single C
    rw [h, h, CartanDatum.simpleReflection]
    rfl

variable [Fintype I]

/-- The simple reflections preserve the pairing of the root lattice with the weight lattice. -/
theorem weightPairing_reflection (i : I) (μ : I →₀ ℤ) (x : I → ℤ) :
    C.weightPairing (C.rootLatticeReflection i μ)
        (Finsupp.equivFunOnFinite.symm (C.simpleReflection i x)) =
      C.weightPairing μ (Finsupp.equivFunOnFinite.symm x) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | add μ ν hμ hν => simp only [map_add, AddMonoidHom.add_apply, hμ, hν]
  | single j n =>
    have h := C.symm i j
    have hi := C.cartan_diag i
    rw [C.rootLatticeReflection_single, map_sub, AddMonoidHom.sub_apply,
      C.weightPairing_single_left, C.weightPairing_single_left, C.weightPairing_single_left]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, CartanDatum.simpleReflection,
      CartanDatum.simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi]
    linear_combination (n * x i) * h

/-- A map of the quantum group of the root lattice that permutes the homogeneous parts by the simple
reflection `s_i`, and the elements `K_μ` in the same way. -/
structure IsReflecting (i : I)
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) : Prop where
  /-- The elements `K_μ` are permuted by the reflection. -/
  map_K : ∀ μ, T (K k q _ μ) = K k q _ (C.rootLatticeReflection i μ)
  /-- The homogeneous parts are permuted by the reflection. -/
  map_mem : ∀ μ, ∀ x ∈ gradedPart k q (RootDatum.rootLattice C) μ,
    T x ∈ gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)

namespace IsReflecting

variable {i : I} {T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)}

/-- In the quantum group of the weight lattice `K_(s_i λ)` commutes with the image of a homogeneous
element under `T` as `K_λ` does with the element. -/
theorem K_mul (hT : IsReflecting i T) {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) (y : I → ℤ) :
    K k q C.weightDatum (C.simpleReflection i y) * ofRootLattice q C.weightDatum (T x) =
      ((q ^ C.weightPairing μ (Finsupp.equivFunOnFinite.symm y) : kˣ) : k) •
        (ofRootLattice q C.weightDatum (T x) *
          K k q C.weightDatum (C.simpleReflection i y)) := by
  have h := K_mul_ofRootLattice_of_mem_gradedPart (hT.map_mem μ x hx)
    (Finsupp.equivFunOnFinite.symm (C.simpleReflection i y))
  rwa [weightPairing_reflection, Finsupp.coe_equivFunOnFinite_symm] at h

/-- The images of the generators under `T`, with the elements `K_(s_i λ)`, satisfy the relations of
the quantum group of the weight lattice. -/
theorem isRep (hT : IsReflecting i T) :
    IsRep (serreDatum k q C.weightDatum)
      (fun j => ofRootLattice q C.weightDatum (T (E k q _ j)))
      (fun j => ofRootLattice q C.weightDatum (T (F k q _ j)))
      (fun x => K k q C.weightDatum (C.simpleReflection i x)) where
  g_zero := by rw [← C.weightReflection_apply, map_zero, K_zero]
  g_add x y := by
    simp only [← C.weightReflection_apply]
    rw [map_add, K_mul_K]
  g_e x j := by
    have h : C.weightPairing (Finsupp.single j 1) (Finsupp.equivFunOnFinite.symm x) =
        C.weightDatum.pairing j x := (C.weightPairing_single_left j 1 _).trans (one_mul _)
    rw [hT.K_mul (E_mem_gradedPart k q _ j), LatticeDatum.rootLattice_root, h]
    rfl
  g_f x j := by
    have h : C.weightPairing (-Finsupp.single j 1) (Finsupp.equivFunOnFinite.symm x) =
        C.weightDatum.pairing j (-x) := by
      rw [map_neg, AddMonoidHom.neg_apply, C.weightPairing_single_left, one_mul, map_neg]
      rfl
    rw [hT.K_mul (F_mem_gradedPart k q _ j), LatticeDatum.rootLattice_root, h]
    rfl
  e_f j := by
    have h := congrArg (fun y => ofRootLattice q C.weightDatum (T y))
      (E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) j)
    simp only [map_sub, map_mul, map_smul, hT.map_K, ofRootLattice_K, rootSum_reflection,
      map_neg, rootSum_root] at h
    have hneg : C.simpleReflection i (-C.weightDatum.root j) =
        -C.simpleReflection i (C.weightDatum.root j) := map_neg (C.weightReflection i) _
    rw [sub_eq_iff_eq_add', ← hneg] at h
    exact h
  e_f_ne j l hjl := by
    rw [← map_mul, ← map_mul, E_mul_F_comm hjl, map_mul, map_mul]
  serre_e j l hjl := by
    rw [serreDatum_serre hjl, ← map_qSerre, ← map_qSerre, qSerre_E hjl, map_zero, map_zero]
  serre_f j l hjl := by
    rw [serreDatum_serre hjl, ← map_qSerre, ← map_qSerre, qSerre_F hjl, map_zero, map_zero]

/-- The extension of `T` to the quantum group of the weight lattice, with the value `K_(s_i λ)` at
`K_λ`. -/
def extend (hT : IsReflecting i T) : Uq k q C.weightDatum →ₐ[k] Uq k q C.weightDatum :=
  liftOfIsRep hT.isRep

/-- The value of the extension at `K_λ`. -/
theorem extend_K (hT : IsReflecting i T) (x : I → ℤ) :
    hT.extend (K k q _ x) = K k q _ (C.simpleReflection i x) :=
  liftOfIsRep_K _ x

/-- The extension extends `T`. -/
theorem extend_ofRootLattice (hT : IsReflecting i T) (x : Uq k q (RootDatum.rootLattice C)) :
    hT.extend (ofRootLattice q _ x) = ofRootLattice q _ (T x) := by
  have h : hT.extend.comp (ofRootLattice q C.weightDatum) =
      (ofRootLattice q C.weightDatum).comp T := by
    refine hom_ext (fun j => ?_) (fun j => ?_) fun μ => ?_
    · rw [AlgHom.comp_apply, ofRootLattice_E]
      exact liftOfIsRep_E _ j
    · rw [AlgHom.comp_apply, ofRootLattice_F]
      exact liftOfIsRep_F _ j
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hT.map_K, ofRootLattice_K, ofRootLattice_K,
        extend_K, rootSum_reflection]
  exact DFunLike.congr_fun h x

/-- The extensions of two maps inverse to each other are inverse to each other. -/
theorem extend_extend {T' : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)}
    (hT : IsReflecting i T) (hT' : IsReflecting i T') (h : ∀ x, T (T' x) = x) :
    hT.extend.comp hT'.extend = AlgHom.id k _ := by
  refine hom_ext (fun j => ?_) (fun j => ?_) fun x => ?_
  · rw [AlgHom.comp_apply, ← ofRootLattice_E, extend_ofRootLattice, extend_ofRootLattice, h,
      AlgHom.id_apply]
  · rw [AlgHom.comp_apply, ← ofRootLattice_F, extend_ofRootLattice, extend_ofRootLattice, h,
      AlgHom.id_apply]
  · rw [AlgHom.comp_apply, extend_K, extend_K, C.simpleReflection_simpleReflection_apply,
      AlgHom.id_apply]

end IsReflecting

variable [DecidableEq I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)

/-- The braid automorphism of the quantum group of the root lattice permutes the homogeneous parts
by the simple reflection. -/
theorem isReflecting_braid :
    IsReflecting i (Uq.braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _) where
  map_K := braid_K hC hq i
  map_mem := (isBraidOp_braid hC hq i).map_gradedPart

/-- The inverse of the braid automorphism permutes the homogeneous parts by the simple reflection
too. -/
theorem isReflecting_braid_symm :
    IsReflecting i ((Uq.braid k q hC hq i).symm : Uq k q (RootDatum.rootLattice C) →ₐ[k] _) where
  map_K := braid_symm_K hC hq i
  map_mem _ _ := (isBraidOp_braid hC hq i).symm_mem_gradedPart

/-- **The braid automorphism** `T_i` of the quantum group of the weight lattice. -/
def braid : Uq k q C.weightDatum ≃ₐ[k] Uq k q C.weightDatum :=
  AlgEquiv.ofAlgHom (isReflecting_braid hC hq i).extend (isReflecting_braid_symm hC hq i).extend
    (IsReflecting.extend_extend _ _ (Uq.braid k q hC hq i).apply_symm_apply)
    (IsReflecting.extend_extend _ _ (Uq.braid k q hC hq i).symm_apply_apply)

/-- `T_i K_λ = K_(s_i λ)` for every weight `λ`. -/
theorem braid_K (x : I → ℤ) : braid hC hq i (K k q _ x) = K k q _ (C.simpleReflection i x) :=
  IsReflecting.extend_K _ x

/-- The inverse of `T_i` sends `K_λ` to `K_(s_i λ)` as well. -/
theorem braid_symm_K (x : I → ℤ) :
    (braid hC hq i).symm (K k q _ x) = K k q _ (C.simpleReflection i x) :=
  IsReflecting.extend_K _ x

/-- On the quantum group of the root lattice `T_i` is Lusztig's braid automorphism. -/
theorem braid_ofRootLattice (x : Uq k q (RootDatum.rootLattice C)) :
    braid hC hq i (ofRootLattice q _ x) = ofRootLattice q _ (Uq.braid k q hC hq i x) :=
  IsReflecting.extend_ofRootLattice _ x

/-- On the quantum group of the root lattice the inverse of `T_i` is the inverse of Lusztig's braid
automorphism. -/
theorem braid_symm_ofRootLattice (x : Uq k q (RootDatum.rootLattice C)) :
    (braid hC hq i).symm (ofRootLattice q _ x) =
      ofRootLattice q _ ((Uq.braid k q hC hq i).symm x) :=
  IsReflecting.extend_ofRootLattice _ x

end FurtherNotions.WeightBraid

end
