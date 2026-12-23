/-
Primitive vectors of the comodules of `O_q(SL_n)` in the proofs and the official ones.
-/
import Canon.Lemmas.QuantumMatrix.RForm
import Canon.Lemmas.VerlindeSL.Primitive
import Canon.Published2.OqSL.PrimitiveVectors

/-!
# Primitive vectors of the comodules of `O_q(SL_n)`

The proofs find the primitive vectors of a comodule by the coefficients `φ_ij`, `j < i`, of the
matrix that the universal R-form puts on the vector comodule.  Officially they are the vectors that
the generators `E_i` of `U_q(sl_n)` kill.  The form `φ_ij` with `i = j + 1` is a multiple of `E_j`
up to a character, and these forms generate the others.

## Main results

* `Published2.Links.VerlindeSL.primitive_eq`: the primitive vectors agree if `q² ≠ 1`.
-/

noncomputable section

open QuantumGroup TensorProduct

open QuantumGroup.OqSL (x rCoeff rChar)

namespace Published2.Links.VerlindeSL

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

section Translation

variable {A : Type*} [Ring A] [HopfAlgebra k A] (β : A →ₐ[k] k)

/-- The left translation `a ↦ ∑ β(a₁) a₂` by a character `β`. -/
def translate : A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    ((Algebra.TensorProduct.map β (AlgHom.id k A)).comp (Bialgebra.comulAlgHom k A))

/-- A form after a translation is a convolution. -/
theorem comp_translate (φ : A →ₗ[k] k) :
    φ ∘ₗ (translate β).toLinearMap =
      LinearMap.mul' k k ∘ₗ TensorProduct.map β.toLinearMap φ ∘ₗ Coalgebra.comul := by
  have h : φ ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
      TensorProduct.map β.toLinearMap LinearMap.id =
      LinearMap.mul' k k ∘ₗ TensorProduct.map β.toLinearMap φ :=
    TensorProduct.ext' fun a b => by simp
  exact congrArg (· ∘ₗ Coalgebra.comul) h

/-- A character acts on every comodule by an injective map. -/
theorem act_character_injective (M : FDComod k A) :
    Function.Injective (FDComod.act β.toLinearMap M) := by
  have h : LinearMap.mul' k k ∘ₗ TensorProduct.map (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
      β.toLinearMap ∘ₗ Coalgebra.comul = Coalgebra.counit := by
    have h1 : LinearMap.mul' k k ∘ₗ TensorProduct.map (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
        β.toLinearMap = β.toLinearMap ∘ₗ LinearMap.mul' k A ∘ₗ
          (HopfAlgebra.antipode k).rTensor A := TensorProduct.ext' fun a b => by simp
    rw [← LinearMap.comp_assoc, h1]
    refine LinearMap.ext fun a => ?_
    simp [HopfAlgebra.mul_antipode_rTensor_comul_apply]
  have h2 := FDComod.act_comp_act (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) β.toLinearMap M
  rw [h, FDComod.act_counit] at h2
  exact Function.LeftInverse.injective
    (g := FDComod.act (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) M) (LinearMap.congr_fun h2)

end Translation

variable (hq : q ^ 2 ≠ 1)

/-- The linear form `a ↦ ⟨u, a⟩` on `O_q(SL_n)`. -/
def form (u : Uq k q (RootDatum.rootLattice (glCartan n))) : (OqSL k q n).1 →ₗ[k] k :=
  LinearMap.applyₗ u ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
    (QuantumMatrix.slPairing q n hq).toLinearMap

/-- Its value at a generator. -/
theorem form_x (u : Uq k q (RootDatum.rootLattice (glCartan n))) (i j : Fin n) :
    form hq u (x i j) =
      QuantumMatrix.vectorCoefficient q hq i j (Uq.ofRootLattice q (glLattice n) u) :=
  LinearMap.congr_fun (congrArg WithConv.ofConv (OqSL.lift_x (fun i j => WithConv.toConv
    ((QuantumMatrix.vectorCoefficient q hq i j).ofConv ∘ₗ
      (Uq.ofRootLattice q (glLattice n)).toLinearMap))
    (QuantumMatrix.rel_vectorCoefficient_ofRootLattice hq) i j)) u

/-- The value of `E s` at a generator. -/
theorem form_E_x (s : Fin (n - 1)) (i j : Fin n) :
    form hq (Uq.E k q _ s) (x i j) = if i.1 = s.1 ∧ j.1 = s.1 + 1 then 1 else 0 := by
  rw [form_x, Uq.ofRootLattice_E]
  change glVectorRep q n hq (Uq.E k q (glLattice n) s) (Pi.single j 1) i = _
  rw [GlVectorRep.vector_E]
  simp [Pi.single_apply, Fin.ext_iff, ← ite_and, eq_comm]

/-- The character of `O_q(SL_n)` of an element of the torus of `U_q(sl_n)`. -/
def weightCharacter (μ : Fin (n - 1) →₀ ℤ) : (OqSL k q n).1 →ₐ[k] k :=
  (QuantumMatrix.evalGroupLike (Uq.isGroupLikeElem_K (k := k) (q := q)
    (R := RootDatum.rootLattice (glCartan n)) μ)).comp (QuantumMatrix.slPairing q n hq)

/-- Its value at a generator. -/
theorem weightCharacter_x (μ : Fin (n - 1) →₀ ℤ) (i j : Fin n) :
    weightCharacter hq μ (x i j) =
      if i = j then ((q ^ Uq.rootSum (glLattice n) μ i : kˣ) : k) else 0 := by
  refine (form_x hq _ i j).trans ?_
  rw [Uq.ofRootLattice_K, QuantumMatrix.vectorCoefficient_K]

/-- `E s` is a derivation up to a character. -/
theorem form_E_mul (s : Fin (n - 1)) (a b : (OqSL k q n).1) :
    form hq (Uq.E k q _ s) (a * b) =
      form hq (Uq.E k q _ s) a * weightCharacter hq (Finsupp.single s 1) b +
        Coalgebra.counit a * form hq (Uq.E k q _ s) b := by
  have h1 : weightCharacter hq 0 = Bialgebra.counitAlgHom k (OqSL k q n).1 :=
    OqSL.hom_ext fun i j => by
      rw [weightCharacter_x, Bialgebra.counitAlgHom_apply, OqSL.coalgebra_counit_x]
      simp
  have h2 : form hq 1 a = Coalgebra.counit a := by
    refine Eq.trans ?_ (DFunLike.congr_fun h1 a)
    rw [← Uq.K_zero]
    rfl
  rw [← h2]
  change (QuantumMatrix.slPairing q n hq (a * b)) (Uq.E k q _ s) = _
  rw [map_mul, LinearMap.convMul_apply, Uq.comul_apply, Uq.comul_E]
  simp
  rfl

variable {c : k} (hc : c ^ n * (q : k) = 1)

/-- The translation of a generator by a character of the proofs. -/
theorem translate_x (l i j : Fin n) :
    translate (rChar q hc l) (x i j) = (c * if l = i then (q : k) else 1) • x i j := by
  change TensorProduct.lid k _ (Algebra.TensorProduct.map (rChar q hc l) (AlgHom.id k _)
    (Coalgebra.comul (x i j))) = _
  rw [OqSL.coalgebra_comul_x]
  simp [OqSL.rChar_x, ite_smul]

/-- Two neighbouring characters of the proofs differ by the character of a root. -/
theorem weightCharacter_translate (s : Fin (n - 1)) (a : (OqSL k q n).1) :
    weightCharacter hq (Finsupp.single s 1) (translate (rChar q hc ⟨s + 1, by omega⟩) a) =
      rChar q hc ⟨s, by omega⟩ a := by
  refine DFunLike.congr_fun (f := (weightCharacter hq (Finsupp.single s 1)).comp
    (translate (rChar q hc ⟨s + 1, by omega⟩))) (OqSL.hom_ext fun i j => ?_) a
  rw [AlgHom.comp_apply, translate_x, map_smul, weightCharacter_x, OqSL.rChar_x,
    QuantumMatrix.rootSum_single, smul_eq_mul, mul_ite, mul_zero, mul_assoc]
  refine if_congr Iff.rfl (congrArg (c * ·) ?_) rfl
  rw [glLattice, LatticeDatum.root_mk, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- The coefficient `φ_ij` with `i = j + 1` is a multiple of `E j` after a translation. -/
theorem rCoeff_succ (s : Fin (n - 1)) (a : (OqSL k q n).1) :
    rCoeff q hc ⟨s + 1, by omega⟩ ⟨s, by omega⟩ a = ((q : k) - ↑q⁻¹) *
      form hq (Uq.E k q _ s) (translate (rChar q hc ⟨s + 1, by omega⟩) a) := by
  have hs : (⟨s + 1, by omega⟩ : Fin n) ≠ ⟨s, by omega⟩ := fun h => by simp at h
  have hε (a : (OqSL k q n).1) : Coalgebra.counit (R := k)
      (translate (rChar q hc ⟨s + 1, by omega⟩) a) = rChar q hc ⟨s + 1, by omega⟩ a := by
    refine DFunLike.congr_fun (f := (Bialgebra.counitAlgHom k _).comp
      (translate (rChar q hc ⟨s + 1, by omega⟩))) (OqSL.hom_ext fun i j => ?_) a
    rw [AlgHom.comp_apply, translate_x, map_smul, Bialgebra.counitAlgHom_apply,
      OqSL.coalgebra_counit_x, OqSL.rChar_x]
    simp
  have h : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n =>
      (x p.1 p.2 : (OqSL k q n).1)) := by
    rw [OqSL.adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, j⟩, rfl⟩ := ha
    rw [translate_x, map_smul, form_E_x, OqSL.rCoeff_apply, OqSL.rRep_x, rMat_apply]
    simp only [Fin.ext_iff, Fin.lt_def]
    split_ifs <;> first | omega | simp [mul_comm]
  | algebraMap t =>
    have h1 := form_E_mul hq s (1 : (OqSL k q n).1) 1
    rw [map_one (weightCharacter hq _), Bialgebra.counit_one, mul_one, one_mul, mul_one,
      left_eq_add] at h1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one (translate _), h1,
      OqSL.rCoeff_apply, map_one, Matrix.one_apply_ne hs, smul_zero, mul_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
  | mul a b _ _ ha hb =>
    rw [map_mul (translate _), form_E_mul, weightCharacter_translate, hε, mul_add, ← mul_assoc,
      ← ha, mul_left_comm, ← hb]
    refine (OqSL.rCoeff_mul hc _ _ a b).trans ((Finset.sum_eq_add _ _ hs (fun p _ hp => ?_)
      (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h).trans
        (add_comm _ _))
    rcases lt_or_gt_of_ne hp.2 with h | h
    · rw [OqSL.rCoeff_apply q hc p, OqSL.rRep_apply_of_lt q hc b h, mul_zero]
    · have h' : (⟨s + 1, by omega⟩ : Fin n) < p := lt_of_le_of_ne (Nat.succ_le_of_lt h) hp.1.symm
      rw [OqSL.rCoeff_apply q hc _ p, OqSL.rRep_apply_of_lt q hc a h', zero_mul]

/-- **The primitive vectors agree**: for every comodule of `O_q(SL_n)` with `q² ≠ 1` they are the
vectors that the generators `E_i` of `U_q(sl_n)` kill. -/
theorem primitive_eq {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) (hq : q ^ 2 ≠ 1)
    (M : FDComod ℂ (OqSL ℂ q n).1) :
    VerlindeSL.primitive hc M = OqSL.primitiveVectors hq M.toComod := by
  have hq0 : (q : ℂ) - ↑q⁻¹ ≠ 0 := fun h => hq (by
    rw [sq]
    exact (congrArg (q * ·) (Units.ext (sub_eq_zero.1 h))).trans (mul_inv_cancel q))
  have hsmul (t : ℂ) (φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) :
      FDComod.act (t • φ) M = t • FDComod.act φ M := by
    rw [FDComod.act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  have hmul (φ ψ : WithConv ((OqSL ℂ q n).1 →ₗ[ℂ] ℂ)) (m : M) :
      FDComod.act (φ * ψ).ofConv M m = FDComod.act φ.ofConv M (FDComod.act ψ.ofConv M m) :=
    LinearMap.congr_fun (FDComod.act_comp_act _ _ M).symm m
  have hs (s : Fin (n - 1)) (m : M) :
      FDComod.act (rCoeff q hc ⟨s + 1, by omega⟩ ⟨s, by omega⟩) M m = 0 ↔
        FDComod.act (form hq (Uq.E ℂ q _ s)) M m = 0 := by
    have h : rCoeff q hc ⟨s + 1, by omega⟩ ⟨s, by omega⟩ = ((q : ℂ) - ↑q⁻¹) •
        (form hq (Uq.E ℂ q _ s) ∘ₗ (translate (rChar q hc ⟨s + 1, by omega⟩)).toLinearMap) :=
      LinearMap.ext (rCoeff_succ hq hc s)
    rw [h, comp_translate, hsmul, LinearMap.smul_apply, smul_eq_zero_iff_right hq0,
      ← FDComod.act_comp_act, LinearMap.comp_apply,
      map_eq_zero_iff _ (act_character_injective _ M)]
  refine Submodule.ext fun m => ?_
  rw [VerlindeSL.mem_primitive_iff, OqSL.primitiveVectors, Submodule.mem_iInf]
  refine Iff.trans ⟨fun h s => h _ _ (Nat.lt_succ_self _), fun h i j hij => ?_⟩
    (forall_congr' fun s => hs s m)
  have hadj (i j : Fin n) (hij : i.1 = j.1 + 1) : FDComod.act (rCoeff q hc i j) M m = 0 := by
    have hj : j.1 + 1 < n := hij ▸ i.isLt
    obtain rfl : i = ⟨j + 1, hj⟩ := Fin.ext hij
    exact h ⟨j, by omega⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  induction d generalizing i with
  | zero => exact hadj i j hd
  | succ d ih =>
    let l : Fin n := ⟨j + d + 1, by omega⟩
    have hjl : j < l := Fin.lt_def.2 (by simp only [l]; omega)
    have hli : l < i := Fin.lt_def.2 (by simp only [l]; omega)
    have h1 := (OqSL.isQMatrix_rConv (q := q) hc).diag hli hjl
    rw [(OqSL.isQMatrix_rConv (q := q) hc).anti hli hjl] at h1
    have h2 := LinearMap.congr_fun (congrArg (fun f => FDComod.act f.unop.ofConv M) h1) m
    simp only [OqSL.rConv, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_smul,
      MulOpposite.unop_op, WithConv.ofConv_add, WithConv.ofConv_smul, FDComod.act_add, hsmul,
      LinearMap.add_apply, LinearMap.smul_apply, hmul, ih l hjl rfl, hadj i l hd, map_zero,
      zero_add] at h2
    refine (map_eq_zero_iff _ (act_character_injective (rChar q hc l) M)).1
      ((smul_eq_zero.1 h2.symm).resolve_left fun h => hq0 ?_)
    rw [← neg_eq_zero, neg_sub, h]

end Published2.Links.VerlindeSL
