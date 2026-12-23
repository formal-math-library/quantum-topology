import Canon.Lemmas.FurtherNotions.FredholmK.DirectSum
import Canon.Lemmas.FurtherNotions.FredholmK.Index
import Canon.Lemmas.FurtherNotions.FredholmK.Invertible

/-!
# The index over a point

Over a point, for the trivial group, the group of Fredholm families is the group of integers, by the
index.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.line`: the trivial line bundle.

## Main results

* `FurtherNotions.FredholmK.bijective_indexAt`: the index is bijective.
-/

noncomputable section

open KTheory Module
open InnerProductSpace (rankOne)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped InnerProductSpace

namespace FurtherNotions

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An injective self-adjoint operator whose square is `1` up to a compact operator is
invertible. -/
lemma isUnit_of_injective {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hk : IsCompactOperator (A * A - 1 : H →L[ℂ] H)) (hi : Function.Injective A) : IsUnit A := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, LinearMap.range_eq_top.1 ?_⟩
  have hc := (FloerAnalysis.semiFredholm_of_norm_le A _ hk (norm_le_of_isCompactOperator_sub A)).2
  have : CompleteSpace A.range := hc.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro v hv
  refine hi ?_
  rw [map_zero]
  refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
  exact (hA.isSymmetric (A v) v).symm.trans ((Submodule.mem_orthogonal _ _).1 hv _ ⟨A v, rfl⟩)

/-- An odd operator whose kernel has even and odd parts of equal dimension is invertible up to a
compact one. -/
lemma exists_isUnit_add {g F : H →L[ℂ] H} (hg : ∀ v, g (g v) = v) (hs : IsSelfAdjoint g)
    (hF : IsSelfAdjoint F) (ho : ∀ v, F (g v) = -g (F v)) [FiniteDimensional ℂ F.ker]
    (h : finrank ℂ ↥(eigenspace g.toLinearMap 1 ⊓ F.ker) =
      finrank ℂ ↥(eigenspace g.toLinearMap (-1) ⊓ F.ker)) :
    ∃ K : H →L[ℂ] H, IsSelfAdjoint K ∧ (∀ v, K (g v) = -g (K v)) ∧ IsCompactOperator K ∧
      Function.Injective (F + K) := by
  have : FiniteDimensional ℂ ↥(eigenspace g.toLinearMap 1 ⊓ F.ker) :=
    Submodule.finiteDimensional_inf_right _ _
  have : FiniteDimensional ℂ ↥(eigenspace g.toLinearMap (-1) ⊓ F.ker) :=
    Submodule.finiteDimensional_inf_right _ _
  let b := stdOrthonormalBasis ℂ ↥(eigenspace g.toLinearMap 1 ⊓ F.ker)
  let b' :=
    (stdOrthonormalBasis ℂ ↥(eigenspace g.toLinearMap (-1) ⊓ F.ker)).reindex (finCongr h.symm)
  let K : H →L[ℂ] H := ∑ i, (rankOne ℂ (b' i : H) (b i : H) + rankOne ℂ (b i : H) (b' i : H))
  have hK (v : H) : K v = ∑ i, (⟪(b i : H), v⟫_ℂ • (b' i : H) + ⟪(b' i : H), v⟫_ℂ • (b i : H)) := by
    simp [K]
  have hgi (v w : H) : ⟪g v, w⟫_ℂ = ⟪v, g w⟫_ℂ := hs.isSymmetric v w
  have hFi (v w : H) : ⟪F v, w⟫_ℂ = ⟪v, F w⟫_ℂ := hF.isSymmetric v w
  have g₁ i : g (b i) = b i := (mem_eigenspace_iff.1 (b i).2.1).trans (one_smul _ _)
  have g₂ i : g (b' i) = -(b' i : H) := (mem_eigenspace_iff.1 (b' i).2.1).trans (neg_one_smul _ _)
  have F₁ i : F (b i) = 0 := (b i).2.2
  have F₂ i : F (b' i) = 0 := (b' i).2.2
  have o₁ i j : ⟪(b i : H), b j⟫_ℂ = if i = j then 1 else 0 := b.inner_eq_ite i j
  have o₂ i j : ⟪(b' i : H), b' j⟫_ℂ = if i = j then 1 else 0 := b'.inner_eq_ite i j
  have o₃ i j : ⟪(b i : H), b' j⟫_ℂ = 0 := by
    have h := hgi (b i) (b' j)
    rw [g₁, g₂, inner_neg_right] at h
    exact self_eq_neg.1 h
  have o₄ i j : ⟪(b' i : H), b j⟫_ℂ = 0 := inner_eq_zero_symm.1 (o₃ j i)
  refine ⟨K, ?_, fun v => ?_, ?_, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => ?_
    show ⟪K v, w⟫_ℂ = ⟪v, K w⟫_ℂ
    simp only [hK, sum_inner, inner_sum, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h₁ i : ⟪(b i : H), g v⟫_ℂ = ⟪(b i : H), v⟫_ℂ := by rw [← hgi, g₁]
    have h₂ i : ⟪(b' i : H), g v⟫_ℂ = -⟪(b' i : H), v⟫_ℂ := by rw [← hgi, g₂, inner_neg_left]
    simp only [hK, h₁, h₂, map_sum, map_add, map_smul, g₁, g₂, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  · have hr (v w : H) : IsCompactOperator (rankOne ℂ v w) :=
      (isCompactOperator_of_locallyCompactSpace_rng (.toSpanSingleton ℂ v)).comp_clm (innerSL ℂ w)
    exact (compactOperator (RingHom.id ℂ) H H).sum_mem fun i _ => (hr _ _).add (hr _ _)
  · have hv' : F v + K v = 0 := hv
    have h₁ i : ⟪(b i : H), v⟫_ℂ = 0 := by
      have h := congrArg (inner ℂ (b' i : H)) hv'
      rw [inner_add_right, ← hFi, F₂, hK] at h
      simpa [inner_sum, inner_add_right, inner_smul_right, o₂, o₄] using h
    have h₂ i : ⟪(b' i : H), v⟫_ℂ = 0 := by
      have h := congrArg (inner ℂ (b i : H)) hv'
      rw [inner_add_right, ← hFi, F₁, hK] at h
      simpa [inner_sum, inner_add_right, inner_smul_right, o₁, o₃] using h
    have h₃ : F v = 0 := by simpa [hK, h₁, h₂] using hv'
    have e₁ : v + g v = 0 := by
      have h := congrArg Subtype.val (b.sum_repr' ⟨v + g v, mem_eigenspace_iff.2 (by
        simp [hg, add_comm]), by simp [h₃, ho]⟩)
      simpa [inner_add_right, ← hgi, g₁, h₁] using h.symm
    have e₂ : v - g v = 0 := by
      have h := congrArg Subtype.val (b'.sum_repr' ⟨v - g v, mem_eigenspace_iff.2 (by
        simp [hg]), by simp [h₃, ho]⟩)
      simpa [inner_sub_right, ← hgi, g₂, h₂] using h.symm
    linear_combination (norm := module) (2⁻¹ : ℂ) • e₁ + (2⁻¹ : ℂ) • e₂

end Operator

variable {τ : EquivariantTwist}

section Point

variable [Subsingleton τ.sym]

/-- Every lift of the trivial group is an element of the circle. -/
lemma exists_inl_eq (e : τ.extension.carrier) : ∃ z : Circle, τ.extension.ext.inl z = e := by
  have h : e ∈ τ.extension.ext.rightHom.ker := Subsingleton.elim _ _
  rwa [← τ.extension.ext.range_inl_eq_ker_rightHom] at h

/-- Over the trivial group linear operators have the parity `c`. -/
lemma op_apply_of_subsingleton (H : TwistedHilbertBundle τ) (A : H.fiber →L[ℂ] H.fiber)
    (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) : H.op e x (A v) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • A (H.op e x v) := by
  obtain ⟨z, rfl⟩ := exists_inl_eq e
  have h : τ.extension.ext.rightHom (τ.extension.ext.inl z) = 1 := Subsingleton.elim _ _
  rw [H.op_inl, H.op_inl, h]
  simp

/-- A family of index zero over a point has class zero. -/
lemma FredholmK.mk_eq_zero_of_index [Subsingleton τ.space] {P : TwistedFredholm τ} {x : τ.space}
    (h : finrank ℂ (P.kernelAt x 1) = finrank ℂ (P.kernelAt x (-1))) : mk P = 0 := by
  obtain ⟨K, h₁, h₂, h₃, h₄⟩ := exists_isUnit_add (P.bundle.grading_grading x)
    (P.bundle.isSelfAdjoint_grading x) (P.operator.isSelfAdjoint x) (P.operator.odd x) h
  obtain ⟨H, F⟩ := P
  have hc (y : τ.space) : IsCompactOperator ((F.toFun y + K) * (F.toFun y + K) - 1 :
      H.fiber →L[ℂ] H.fiber) := by
    have e : (F.toFun y + K) * (F.toFun y + K) - 1 =
        F.toFun y * F.toFun y - 1 + (F.toFun y * K + K * (F.toFun y + K)) := by noncomm_ring
    rw [e]
    exact (F.isCompactOperator y).add ((h₃.clm_comp (F.toFun y)).add (h₃.comp_clm (F.toFun y + K)))
  let F' : H.OddFredholm :=
    { toFun := ⟨fun y => F.toFun y + K, by fun_prop⟩
      isSelfAdjoint := fun y => (F.isSelfAdjoint y).add h₁
      odd := fun y v => by
        obtain rfl : x = y := Subsingleton.elim _ _
        show F.toFun x (H.grading x v) + K (H.grading x v) = -H.grading x (F.toFun x v + K v)
        rw [F.odd, h₂, map_add, neg_add]
      isCompactOperator := hc
      op_toFun := fun e y v => by
        rw [Subsingleton.elim (τ.act (τ.extension.ext.rightHom e) y) y]
        exact op_apply_of_subsingleton H (F.toFun y + K) e y v }
  refine (mk_eq_of_isCompactOperator_sub F F' fun y => ?_).trans (mk_eq_zero_of_isUnit fun y => ?_)
  · have e : F.toFun y + K - F.toFun y = K := add_sub_cancel_left _ _
    exact (congrArg (fun A : H.fiber →L[ℂ] H.fiber => IsCompactOperator A) e).mpr h₃
  · obtain rfl : x = y := Subsingleton.elim _ _
    exact isUnit_of_injective ((F.isSelfAdjoint x).add h₁) (hc x) h₄

/-- The element of the circle of a lift of the trivial group. -/
def phaseOf (e : τ.extension.carrier) : Circle := (exists_inl_eq e).choose

lemma inl_phaseOf (e : τ.extension.carrier) : τ.extension.ext.inl (phaseOf e) = e :=
  (exists_inl_eq e).choose_spec

lemma phaseOf_eq {e : τ.extension.carrier} {z : Circle} (h : τ.extension.ext.inl z = e) :
    phaseOf e = z :=
  τ.extension.ext.inl_injective ((inl_phaseOf e).trans h.symm)

variable (τ) in
/-- The trivial line bundle for the trivial group. -/
def TwistedHilbertBundle.line : TwistedHilbertBundle τ where
  fiber := ℂ
  op e := .const _ ((phaseOf e : ℂ) • .id ℝ ℂ)
  op_mul e e' x v := by
    have h : phaseOf (e * e') = phaseOf e * phaseOf e' :=
      phaseOf_eq (by rw [map_mul, inl_phaseOf, inl_phaseOf])
    simp [h, mul_assoc]
  op_inl z x v := by simp [phaseOf_eq (τ := τ) (z := z) rfl]
  op_lift n x v := by
    have h₁ : phaseOf (τ.lift n) = 1 :=
      phaseOf_eq (by rw [map_one, Subsingleton.elim n 1, map_one])
    have h₂ := τ.scalar_mul 1 1 x
    rw [one_mul, left_eq_mul] at h₂
    rw [h₁, Subsingleton.elim n 1, h₂]
    simp
  inner_op e x v w := by
    have h : τ.extension.ext.rightHom e = 1 := Subsingleton.elim _ _
    have h₁ : (starRingEnd ℂ) (phaseOf e : ℂ) * (phaseOf e : ℂ) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self]
      simp
    simp [h, signConj]
    linear_combination (w * starRingEnd ℂ v) * h₁
  grading := .const _ (.id ℂ ℂ)
  isSelfAdjoint_grading _ := .one _
  grading_grading _ _ := rfl
  op_grading e x v := by
    have h : τ.extension.ext.rightHom e = 1 := Subsingleton.elim _ _
    simp [h]

instance : FiniteDimensional ℂ (TwistedHilbertBundle.line τ).fiber :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- The index of the line bundle is one. -/
lemma FredholmK.indexAt_line (x : τ.space) : indexAt x (mk ⟨.line τ, 0⟩) = 1 := by
  have h₁ : TwistedFredholm.kernelAt (⟨.line τ, 0⟩ : TwistedFredholm τ) x 1 = ⊤ :=
    eq_top_iff.2 fun v _ => TwistedFredholm.mem_kernelAt.2 ⟨(one_smul ℂ v).symm, rfl⟩
  have h₂ : TwistedFredholm.kernelAt (⟨.line τ, 0⟩ : TwistedFredholm τ) x (-1) = ⊥ :=
    eq_bot_iff.2 fun (v : ℂ) hv => by
      have h : v = (-1 : ℂ) • v := (TwistedFredholm.mem_kernelAt.1 hv).1
      have h' : v = 0 := self_eq_neg.1 (h.trans (neg_one_smul ℂ v))
      exact h'
  rw [indexAt_mk, h₁, h₂, finrank_top, finrank_bot]
  have h₃ : finrank ℂ (TwistedHilbertBundle.line τ).fiber = 1 := finrank_self ℂ
  simp [h₃]

/-- **Over a point, for the trivial group, the index is an isomorphism to the integers.** -/
theorem FredholmK.bijective_indexAt [Subsingleton τ.space] (x : τ.space) :
    Function.Bijective (indexAt x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun n =>
    ⟨n • mk ⟨.line τ, 0⟩, by rw [map_zsmul, indexAt_line, smul_eq_mul, mul_one]⟩⟩
  obtain ⟨P, rfl⟩ := mk_surjective a
  rw [indexAt_mk, sub_eq_zero, Nat.cast_inj] at ha
  exact mk_eq_zero_of_index ha

end Point

end FurtherNotions

end
