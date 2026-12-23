import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.Links2.QuantumMatrix.SlPairing
import Canon.Published2.OqSL.PrimitiveVectors
import Canon.Published2.OqSL.RForm

/-!
# Primitive vectors and the universal R-form

The linear forms `r(-, x i j)` with `j < i` act on a comodule of `O_q(SL_n)` as the raising operators: for
neighbouring indices the form is a multiple of `E i`, up to an invertible factor, and the others are commutators of
these.  So the primitive vectors are the vectors that all these forms kill.

## Main result

* `Published2.OqSL.mem_primitiveVectors_iff_rForm`: the description by the R-form.
-/

open scoped TensorProduct Coalgebra

open QuantumGroup WithConv

open QuantumGroup.OqSL (x rCoeff rChar)

universe u

namespace Published2.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The linear form `a ↦ ⟨u, a⟩` on `O_q(SL_n)`. -/
noncomputable def slForm (u : Uq k q (RootDatum.rootLattice (glCartan n))) :
    WithConv ((OqSL k q n).1 →ₗ[k] k) :=
  toConv (LinearMap.applyₗ u ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
    (QuantumMatrix.slPairing q n hq).toLinearMap)

/-- The values of the pairing on the generators are the matrix coefficients of the vector representation. -/
theorem slForm_x (u : Uq k q (RootDatum.rootLattice (glCartan n))) (i j : Fin n) : (slForm hq u).ofConv (x i j) =
    QuantumMatrix.vectorCoefficient q hq i j (Uq.ofRootLattice q (glLattice n) u) := by
  change QuantumMatrix.slPairing q n hq (x i j) u = _
  rw [QuantumMatrix.slPairing, OqSL.lift_x]
  rfl

/-- The value of `⟨E s, -⟩` on the generators. -/
theorem slForm_E_x (s : Fin (n - 1)) (i j : Fin n) :
    (slForm hq (Uq.E k q _ s)).ofConv (x i j) = if i.1 = s.1 ∧ j.1 = s.1 + 1 then 1 else 0 := by
  rw [slForm_x, Uq.ofRootLattice_E]
  change glVectorRep q n hq (Uq.E k q (glLattice n) s) (Pi.single j 1) i = _
  rw [GlVectorRep.vector_E]
  simp [Pi.single_apply, Fin.ext_iff, ← ite_and, eq_comm]

private theorem isDualPairing : Bialgebra.FRT.IsDualPairing (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp
    ((glVectorRep q n hq).comp (Uq.ofRootLattice q (glLattice n)))) (Matrix.of x)
    (LinearMap.flip ((WithConv.linearEquiv k (Uq k q (RootDatum.rootLattice (glCartan n)) →ₗ[k]
      k)).toLinearMap ∘ₗ (QuantumMatrix.slPairing q n hq).toLinearMap)) :=
  ⟨fun u i j => slForm_x hq u i j,
    fun u => LinearMap.congr_fun (congrArg WithConv.ofConv (map_one (QuantumMatrix.slPairing q n hq))) u,
    fun u a b => LinearMap.congr_fun (congrArg WithConv.ofConv (map_mul (QuantumMatrix.slPairing q n hq) a b)) u⟩

private theorem isComatrix : Bialgebra.IsComatrix (k := k) (Matrix.of fun i j => (x i j : (OqSL k q n).1)) :=
  ⟨OqSL.coalgebra_comul_x, OqSL.coalgebra_counit_x⟩

/-- The value of `⟨E s, -⟩` at `1`. -/
theorem slForm_E_one (s : Fin (n - 1)) : (slForm hq (Uq.E k q _ s)).ofConv 1 = 0 :=
  ((isDualPairing hq).apply_one _).trans (Uq.counit_E s)

private theorem slForm_E_mul (s : Fin (n - 1)) (a b : (OqSL k q n).1) :
    (slForm hq (Uq.E k q _ s)) (a * b) = (slForm hq (Uq.E k q _ s)) a *
        (slForm hq (Uq.K k q _ ((RootDatum.rootLattice (glCartan n)).root s))) b +
      Coalgebra.counit a * (slForm hq (Uq.E k q _ s)) b := by
  have h := (isDualPairing hq).apply_mul (Uq.E k q _ s) a b
  rw [Uq.comul_apply, Uq.comul_E] at h
  rw [← (isDualPairing hq).map_one isComatrix OqSL.adjoin_range_x a]
  exact h

private theorem conv_skew {β : (OqSL k q n).1 →ₐ[k] k} {e κ : WithConv ((OqSL k q n).1 →ₗ[k] k)}
    (he : ∀ a b, e (a * b) = e a * κ b + Coalgebra.counit a * e b) (a b : (OqSL k q n).1) :
    (toConv β.toLinearMap * e) (a * b) = (toConv β.toLinearMap * e) a * (toConv β.toLinearMap * κ) b +
      β a * (toConv β.toLinearMap * e) b := by
  let Ra := ℛ k a
  let Rb := ℛ k b
  have h : β a = (toConv β.toLinearMap * 1) a := by rw [mul_one]; rfl
  rw [h, LinearMap.convMul_apply, Bialgebra.comul_mul, Ra.convMul_apply, Rb.convMul_apply,
    Ra.convMul_apply, Rb.convMul_apply, ← Ra.eq, ← Rb.eq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
    LinearMap.mul'_apply, ← Finset.sum_add_distrib, AlgHom.toLinearMap_apply, map_mul, he,
    LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem rChar_mul (s : Fin (n - 1)) {c : k} (hc : c ^ n * (q : k) = 1) :
    toConv (rChar q hc ⟨s + 1, by omega⟩).toLinearMap *
        slForm hq (Uq.K k q _ ((RootDatum.rootLattice (glCartan n)).root s)) =
      toConv (rChar q hc ⟨s, by omega⟩).toLinearMap := by
  have hK := Uq.isGroupLikeElem_K (k := k) (q := q) (R := RootDatum.rootLattice (glCartan n))
    ((RootDatum.rootLattice (glCartan n)).root s)
  refine (AlgHom.toLinearMap_convMul (toConv (rChar q hc ⟨s + 1, by omega⟩))
    (toConv ((QuantumMatrix.evalGroupLike hK).comp (QuantumMatrix.slPairing q n hq)))).symm.trans ?_
  refine congrArg (fun f : (OqSL k q n).1 →ₐ[k] k => toConv f.toLinearMap) (OqSL.hom_ext fun i j => ?_)
  rw [AlgHom.convMul_apply, OqSL.coalgebra_comul_x]
  simp only [map_sum, Algebra.TensorProduct.lift_tmul, OqSL.rChar_x, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have h : ((QuantumMatrix.evalGroupLike hK).comp (QuantumMatrix.slPairing q n hq)) (x i j) =
      if i = j then ((q ^ (glLattice n).root s i : kˣ) : k) else 0 := by
    refine (slForm_x hq _ i j).trans ?_
    rw [Uq.ofRootLattice_K, QuantumMatrix.vectorCoefficient_K]
    exact congrArg (fun μ : Fin n → ℤ => if i = j then ((q ^ μ i : kˣ) : k) else 0)
      (QuantumMatrix.rootSum_single s)
  rw [h, mul_ite, mul_zero, glLattice, LatticeDatum.root_mk, mul_assoc]
  refine if_congr Iff.rfl (congrArg (c * ·) ?_) rfl
  have hs : (⟨s, by omega⟩ : Fin n) ≠ ⟨s + 1, by omega⟩ := fun h => by simp at h
  rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : (⟨s + 1, by omega⟩ : Fin n) = i
  · subst h1
    simp [hs, hs.symm]
  · by_cases h2 : (⟨s, by omega⟩ : Fin n) = i
    · subst h2
      simp [hs, hs.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem rCoeff_succ (s : Fin (n - 1)) {c : k} (hc : c ^ n * (q : k) = 1) :
    toConv (rCoeff q hc ⟨s + 1, by omega⟩ ⟨s, by omega⟩) = ((q : k) - ↑q⁻¹) •
      (toConv (rChar q hc ⟨s + 1, by omega⟩).toLinearMap * slForm hq (Uq.E k q _ s)) := by
  have hs : (⟨s + 1, by omega⟩ : Fin n) ≠ ⟨s, by omega⟩ := fun h => by simp at h
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have h : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL k q n).1)) := by
    rw [OqSL.adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨i, j⟩, rfl⟩ := ha
    rw [ofConv_smul, LinearMap.smul_apply, LinearMap.convMul_apply, OqSL.coalgebra_comul_x]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, OqSL.rChar_x,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, slForm_E_x, OqSL.rCoeff_apply, OqSL.rRep_x,
      rMat_apply]
    rw [if_neg fun h => hs h.2, zero_add]
    by_cases h : i.1 = s.1 ∧ j.1 = s.1 + 1
    · have h1 : i = ⟨s, by omega⟩ := Fin.ext h.1
      have h2 : j = ⟨s + 1, by omega⟩ := Fin.ext h.2
      rw [if_pos h, if_pos ⟨⟨h1, h2.symm⟩, h2 ▸ Nat.lt_succ_self _⟩, if_neg (h1 ▸ hs), mul_one, mul_one,
        smul_eq_mul, mul_comm]
    · rw [if_neg h, if_neg fun h' => h ⟨congrArg Fin.val h'.1.1, (congrArg Fin.val h'.1.2).symm⟩, mul_zero,
        smul_zero]
  | algebraMap t =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ofConv_smul, LinearMap.smul_apply,
      LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearMap.mul'_apply, slForm_E_one, mul_zero, smul_zero, ofConv_toConv, OqSL.rCoeff_apply, map_one,
      Matrix.one_apply_ne hs]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb =>
    rw [ofConv_smul, LinearMap.smul_apply] at ha hb ⊢
    rw [conv_skew (slForm_E_mul hq s), rChar_mul, smul_add, ← smul_mul_assoc, ← ha, ← mul_smul_comm, ← hb]
    refine (OqSL.rCoeff_mul hc _ _ a b).trans ((Finset.sum_eq_add _ _ hs (fun p _ hp => ?_)
      (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h).trans (add_comm _ _))
    rcases lt_or_gt_of_ne hp.2 with h | h
    · rw [OqSL.rCoeff_apply q hc p, OqSL.rRep_apply_of_lt q hc b h, mul_zero]
    · have h' : (⟨s + 1, by omega⟩ : Fin n) < p := lt_of_le_of_ne (Nat.succ_le_of_lt h) hp.1.symm
      rw [OqSL.rCoeff_apply q hc _ p, OqSL.rRep_apply_of_lt q hc a h', zero_mul]

private theorem antipode_mul (β : (OqSL k q n).1 →ₐ[k] k) :
    toConv (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv β.toLinearMap = 1 := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  have h : LinearMap.mul' k k ∘ₗ TensorProduct.map (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) β.toLinearMap =
      β.toLinearMap ∘ₗ LinearMap.mul' k _ ∘ₗ (HopfAlgebra.antipode k).rTensor _ :=
    TensorProduct.ext' fun a b => by simp
  refine (LinearMap.congr_fun h _).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply]
  simp

private theorem act_mul (M : FDComod k (OqSL k q n).1) (φ ψ : WithConv ((OqSL k q n).1 →ₗ[k] k)) (m : M) :
    FDComod.act (φ * ψ).ofConv M m = FDComod.act φ.ofConv M (FDComod.act ψ.ofConv M m) :=
  (LinearMap.congr_fun (FDComod.act_comp_act φ.ofConv ψ.ofConv M) m).symm

private theorem act_smul (M : FDComod k (OqSL k q n).1) (t : k) (φ : WithConv ((OqSL k q n).1 →ₗ[k] k)) (m : M) :
    FDComod.act (t • φ).ofConv M m = t • FDComod.act φ.ofConv M m := by
  rw [FDComod.act, ofConv_smul, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
  rfl

private theorem eq_zero_of_act (M : FDComod k (OqSL k q n).1) (β : (OqSL k q n).1 →ₐ[k] k) {m : M}
    (h : FDComod.act β.toLinearMap M m = 0) : m = 0 := by
  have e := (act_mul M _ _ m).symm.trans
    (congrArg (fun φ : WithConv ((OqSL k q n).1 →ₗ[k] k) => FDComod.act φ.ofConv M m) (antipode_mul β))
  rw [ofConv_toConv, h, map_zero] at e
  exact (e.trans (LinearMap.congr_fun (FDComod.act_counit M) m)).symm

/-- The primitive vectors of a comodule are the vectors that the linear forms `r(-, x i j)` with `j < i` kill, for
the universal R-form `r`. -/
theorem mem_primitiveVectors_iff_rForm {c : k} (hc : c ^ n * (q : k) = 1) {M : FDComod k (OqSL k q n).1}
    {m : M} : m ∈ primitiveVectors hq M.toComod ↔
      ∀ i j, j < i → FDComod.act ((rForm hc).flip (x i j)) M m = 0 := by
  have hr (i j : Fin n) : (rForm hc).flip (x i j) = rCoeff q hc i j := OqSL.rForm_form_x hc i j
  have hq0 : (q : k) - ↑q⁻¹ ≠ 0 := fun h => hq (by
    rw [sq]
    exact (congrArg (q * ·) (Units.ext (sub_eq_zero.1 h))).trans (mul_inv_cancel q))
  have hs (s : Fin (n - 1)) : FDComod.act (rCoeff q hc ⟨s + 1, by omega⟩ ⟨s, by omega⟩) M m =
      ((q : k) - ↑q⁻¹) • FDComod.act (rChar q hc ⟨s + 1, by omega⟩).toLinearMap M
        (FDComod.act (slForm hq (Uq.E k q _ s)).ofConv M m) := by
    refine (congrArg (fun φ : WithConv ((OqSL k q n).1 →ₗ[k] k) => FDComod.act φ.ofConv M m)
      (rCoeff_succ hq s hc)).trans ?_
    rw [act_smul, act_mul]
  have hE : m ∈ primitiveVectors hq M.toComod ↔
      ∀ i, FDComod.act (slForm hq (Uq.E k q _ i)).ofConv M m = 0 := by
    rw [primitiveVectors, Submodule.mem_iInf]
    rfl
  rw [hE]
  simp only [hr]
  constructor
  · intro h
    have hadj (i j : Fin n) (hij : i.1 = j.1 + 1) : FDComod.act (rCoeff q hc i j) M m = 0 := by
      have hj : j.1 + 1 < n := hij ▸ i.isLt
      obtain rfl : i = ⟨j + 1, hj⟩ := Fin.ext hij
      refine (hs ⟨j, by omega⟩).trans ?_
      rw [h, map_zero, smul_zero]
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i with
    | zero => exact hadj i j hd
    | succ d ih =>
      let l : Fin n := ⟨j + d + 1, by omega⟩
      have hjl : j < l := Fin.lt_def.2 (by simp only [l]; omega)
      have hli : l < i := Fin.lt_def.2 (by simp only [l]; omega)
      have h1 := (OqSL.isQMatrix_rConv (q := q) hc).diag hli hjl
      rw [(OqSL.isQMatrix_rConv (q := q) hc).anti hli hjl] at h1
      have h2 := congrArg (fun f => FDComod.act f.unop.ofConv M m) h1
      simp only [OqSL.rConv, MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_smul,
        MulOpposite.unop_op, ofConv_add, FDComod.act_add, act_smul, LinearMap.add_apply, act_mul,
        ih l hjl rfl, hadj i l hd, map_zero, zero_add] at h2
      exact eq_zero_of_act M (rChar q hc l) ((smul_eq_zero.1 h2.symm).resolve_left fun h =>
        hq0 (by rw [← neg_eq_zero, neg_sub, h]))
  · intro h s
    have h1 := hs s
    rw [h _ _ (Nat.lt_succ_self _)] at h1
    exact eq_zero_of_act M _ ((smul_eq_zero.1 h1.symm).resolve_left hq0)

end Published2.OqSL
