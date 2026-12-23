import Canon.Lemmas.Links.CompactQuantumGroup.GNSMap
import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.Published.CompactQuantumGroup.Convolution
import Canon.StandardForms.CompactQuantumGroup

/-!
# The right regular corepresentation exists

Let `π`, `Ω` be a GNS triple of the Haar state of a compact quantum group `(A, Δ)`, on the Hilbert
space `H`, and let `Λ a = π a Ω`. There is a unitary multiplier `V` of `K(H) ⊗ A` with
`V (Λ a ⊗ 1) = (Λ ⊗ id) (Δ a)`: the invariance of the state makes the map isometric, and the
cancellation property of `Δ` makes its range dense.

## Main results

* `DoubleCentralizer.exists_unitary_fst_eq`: a unitary multiplier from two maps with dense range.
* `Published.Links.RegularUnitary.exists_unitary_ket`: the multiplier `V`, by its left action.
* `Published.Links.RegularUnitary.existsUnique_isMatrixCoefficient`: the multiplier `V`, by its
  matrix coefficients.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumCorep
open StandardForms.CompactQuantumGroup Published.CompactQuantumGroup
open scoped InnerProductSpace TensorProduct

universe u

namespace DoubleCentralizer

/-- Two linear maps into a C*-algebra with dense range and the same products `star x * y` differ by
a unitary multiplier. -/
theorem exists_unitary_fst_eq {M X : Type u} [NonUnitalCStarAlgebra M] [AddCommGroup X] [Module ℂ X]
    {e f : X →ₗ[ℂ] M} (he : DenseRange e) (hf : DenseRange f)
    (h : ∀ x y, star (f x) * f y = star (e x) * e y) :
    ∃ v ∈ unitary (𝓜(ℂ, M)), ∀ x, v.fst (e x) = f x := by
  have hn : ∀ x, ‖f x‖ = ‖e x‖ := fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, ← CStarRing.norm_star_mul_self, h,
      CStarRing.norm_star_mul_self]
  let L : M →L[ℂ] M := f.extendOfNorm e
  let L' : M →L[ℂ] M := e.extendOfNorm f
  have hL : ∀ x, L (e x) = f x := LinearMap.extendOfNorm_eq he ⟨1, fun x => by rw [hn, one_mul]⟩
  have hL' : ∀ x, L' (f x) = e x := LinearMap.extendOfNorm_eq hf ⟨1, fun x => by rw [hn, one_mul]⟩
  have h1 : ∀ a, L' (L a) = a := fun a => he.induction_on a
    (isClosed_eq (by fun_prop) continuous_id) fun x => by rw [hL, hL']
  have h2 : ∀ a, L (L' a) = a := fun a => hf.induction_on a
    (isClosed_eq (by fun_prop) continuous_id) fun x => by rw [hL', hL]
  have h3 : ∀ a b, star (L a) * L b = star a * b := fun a b => he.induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => by rw [hL, hL, h]) a b
  have h4 : ∀ a b, star (L' a) * L' b = star a * b := fun a b => by rw [← h3, h2, h2]
  let v : 𝓜(ℂ, M) :=
    { fst := L
      snd := (((starₗᵢ ℂ : M ≃ₗᵢ⋆[ℂ] M) : M →L⋆[ℂ] M).comp L').comp
        ((starₗᵢ ℂ : M ≃ₗᵢ⋆[ℂ] M) : M →L⋆[ℂ] M)
      central := fun a b => by
        change star (L' (star a)) * b = a * L b
        rw [← h1 b, h4, star_star, h2] }
  have hv : ∀ a, (star v).fst a = L' a := fun a => by
    rw [star_fst]
    change star (star (L' (star (star a)))) = L' a
    rw [star_star, star_star]
  refine ⟨v, Unitary.mem_iff.2 ⟨ext_fst fun a => ?_, ext_fst fun a => ?_⟩, hL⟩
  · rw [mul_fst, mul_apply_eq_comp, hv]
    exact h1 a
  · rw [mul_fst, mul_apply_eq_comp, hv]
    exact h2 a

end DoubleCentralizer

namespace Published.Links.RegularUnitary

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A continuous linear map on a minimal tensor product takes its values in a closed subspace when
those at the elementary tensors lie there. -/
theorem apply_mem_of_tmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : CStarMinTensor A B →L[ℂ] E) {D : Submodule ℂ E} (hD : IsClosed (D : Set E))
    (h : ∀ a b, S (tmul a b) ∈ D) (z : CStarMinTensor A B) : S z ∈ D := by
  have := hD
  exact (Submodule.Quotient.mk_eq_zero D).1 (DFunLike.congr_fun
    (CStarMinTensor.clm_ext (S := D.mkQL.comp S) (T := 0) fun a b =>
      (Submodule.Quotient.mk_eq_zero D).2 (h a b)) z)

/-- A closed subspace of `K(H) ⊗ B` that contains the `|y⟩⟨x| ⊗ b` for a dense set of vectors `y` is
everything. -/
theorem eq_top_of_rankOneTmul_mem {ι : Type*} {S : ι → H} (hS : DenseRange S)
    {D : Submodule ℂ (compactTensor H B)} (hD : IsClosed (D : Set (compactTensor H B)))
    (h : ∀ i x b, rankOneTmul (S i) x b ∈ D) : D = ⊤ := by
  have := hD
  have hc : ∀ x b, Continuous fun y : H => (rankOneTmul y x b : compactTensor H B) := fun x b =>
    Continuous.subtype_mk
      ((tmulLeftCLM B b).comp ((rankOne ℂ (E := H) (F := H)).flip x)).continuous _
  have h1 : ∀ y x b, rankOneTmul y x b ∈ D := fun y x b =>
    hS.induction_on y (hD.preimage (hc x b)) fun a => h a x b
  exact Submodule.eq_top_iff'.2 fun z => (Submodule.Quotient.mk_eq_zero D).1 <|
    DFunLike.congr_fun (compactTensor_clm_ext (S := D.mkQL) (T := 0) fun y x b =>
      (Submodule.Quotient.mk_eq_zero D).2 (h1 y x b)) z

section Ket

variable (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω x y : H)

/-- The map `a ⊗ b ↦ |π a Ω⟩⟨x| ⊗ b`. -/
def ket : CStarMinTensor A B →L[ℂ] compactTensor H B :=
  let T : CStarMinTensor A B →L[ℂ] CStarMinTensor (H →L[ℂ] H) B :=
    ((ContinuousLinearMap.mul ℂ _).flip (tmul (rankOne ℂ Ω x) 1)).comp (homCLM (mapLeft π B))
  T.codRestrict (compactSubmodule H B) <| apply_mem_of_tmul T (isClosed_compactSubmodule H B)
    fun a b => by
      change mapLeft π B (tmul a b) * tmul (rankOne ℂ Ω x) 1 ∈ _
      rw [mapLeft_tmul, tmul_mul_rankOne]
      exact tmul_rankOne_mem_compactSubmodule H B _ _ _

/-- The value of `ket`, read in `B(H) ⊗ B`. -/
theorem coe_ket (z : CStarMinTensor A B) :
    (ket π Ω x z : CStarMinTensor (H →L[ℂ] H) B) = mapLeft π B z * tmul (rankOne ℂ Ω x) 1 := rfl

/-- The value of `ket` on an elementary tensor. -/
theorem ket_tmul (a : A) (b : B) : ket π Ω x (tmul a b) = rankOneTmul (π a Ω) x b :=
  Subtype.ext (by rw [coe_ket, mapLeft_tmul, tmul_mul_rankOne, mul_one]; rfl)

/-- For a unit vector `Ω` the second leg of `ket` is a map of right modules. -/
theorem ket_mul {Ω : H} (hΩ : ‖Ω‖ = 1) (z : CStarMinTensor A B) (b : B) :
    ket π Ω Ω z * rankOneTmul Ω x b = ket π Ω x (z * tmul 1 b) := by
  apply Subtype.ext
  change mapLeft π B z * tmul (rankOne ℂ Ω Ω) 1 * tmul (rankOne ℂ Ω x) b =
    mapLeft π B (z * tmul 1 b) * tmul (rankOne ℂ Ω x) 1
  rw [map_mul, mapLeft_tmul, map_one, mul_assoc, mul_assoc, tmul_mul_rankOne, tmul_mul_rankOne]
  simp [hΩ]

variable {Ω}

/-- The entries of the values of `ket` are slices. -/
theorem rankOneTmul_mul_ket {ξ : H} {φ : StrongDual ℂ A} (hφ : ∀ a, φ a = ⟪ξ, π a Ω⟫_ℂ)
    (z : CStarMinTensor A B) :
    rankOneTmul x ξ 1 * ket π Ω y z = rankOneTmul x y (sliceLeft φ z) := by
  let T := CStarMinTensor (H →L[ℂ] H) B
  refine Subtype.ext (DFunLike.congr_fun (CStarMinTensor.clm_ext
    (S := (ContinuousLinearMap.mul ℂ T (tmul (rankOne ℂ x ξ) 1)).comp
      (((ContinuousLinearMap.mul ℂ T).flip (tmul (rankOne ℂ Ω y) 1)).comp (homCLM (mapLeft π B))))
    (T := (tmulRightCLM (rankOne ℂ x y)).comp (sliceLeft φ)) fun a b => ?_) z)
  change tmul (rankOne ℂ x ξ) 1 * (mapLeft π B (tmul a b) * tmul (rankOne ℂ Ω y) 1) =
    tmul (rankOne ℂ x y) (sliceLeft φ (tmul a b))
  rw [mapLeft_tmul, tmul_mul_rankOne, mul_one, tmul_mul_rankOne, one_mul, sliceLeft_tmul, hφ,
    rankOne_apply, tmul_smul, map_smul]
  simp [smul_tmul]

/-- The products of two values of `ket` are slices. -/
theorem star_ket_mul_ket {ω : StrongDual ℂ A} (hω : ∀ a, ω a = ⟪Ω, π a Ω⟫_ℂ)
    (z w : CStarMinTensor A B) :
    star (ket π Ω x z) * ket π Ω y w = rankOneTmul x y (sliceLeft ω (star z * w)) := by
  rw [← rankOneTmul_mul_ket π x y hω]
  apply Subtype.ext
  change star (mapLeft π B z * tmul (rankOne ℂ Ω x) 1) * (mapLeft π B w * tmul (rankOne ℂ Ω y) 1) =
    tmul (rankOne ℂ x Ω) 1 * (mapLeft π B (star z * w) * tmul (rankOne ℂ Ω y) 1)
  rw [star_mul, star_tmul, star_one, star_rankOne, ← map_star, map_mul, mul_assoc, mul_assoc]

end Ket

variable {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- **Existence of the right regular corepresentation.**  Let `Ω` be a cyclic unit vector whose
state `ω` is invariant.  There is a unitary multiplier that takes `|π a Ω⟩⟨x| ⊗ b` to the image of
`Δ a (1 ⊗ b)`. -/
theorem exists_unitary_ket (hΩ : ‖Ω‖ = 1) {ω : StrongDual ℂ A} (hω : ∀ a, ω a = ⟪Ω, π a Ω⟫_ℂ)
    (hd : DenseRange fun a => π a Ω) (hinv : ∀ a, sliceLeft ω (Δ a) = ω a • 1)
    (hΔ : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * tmul 1 p.2) :
      Set (CStarMinTensor A A))) :
    ∃ v ∈ unitary (𝓜(ℂ, compactTensor H A)), ∀ a b x,
      v.fst (rankOneTmul (π a Ω) x b) = ket π Ω x (Δ a * tmul 1 b) := by
  let M := compactTensor H A
  let T : A →ₗ[ℂ] M := (ket π Ω Ω).toLinearMap ∘ₗ (homCLM (inl A A)).toLinearMap
  let T' : A →ₗ[ℂ] M := (ket π Ω Ω).toLinearMap ∘ₗ (homCLM Δ).toLinearMap
  let e : A ⊗[ℂ] M →ₗ[ℂ] M := TensorProduct.lift (LinearMap.mul ℂ M ∘ₗ T)
  let f : A ⊗[ℂ] M →ₗ[ℂ] M := TensorProduct.lift (LinearMap.mul ℂ M ∘ₗ T')
  have he : ∀ a b x, e (a ⊗ₜ rankOneTmul Ω x b) = rankOneTmul (π a Ω) x b := fun a b x => by
    change ket π Ω Ω (tmul a 1) * rankOneTmul Ω x b = _
    rw [ket_mul π x hΩ, tmul_mul_tmul, mul_one, one_mul, ket_tmul]
  have hf : ∀ a b x, f (a ⊗ₜ rankOneTmul Ω x b) = ket π Ω x (Δ a * tmul 1 b) := fun a b x =>
    ket_mul π x hΩ (Δ a) b
  have hT : ∀ a b, star (T' a) * T' b = star (T a) * T b := fun a b => by
    change star (ket π Ω Ω (Δ a)) * ket π Ω Ω (Δ b) =
      star (ket π Ω Ω (tmul a 1)) * ket π Ω Ω (tmul b 1)
    rw [star_ket_mul_ket π _ _ hω, star_ket_mul_ket π _ _ hω, ← map_star, ← map_mul, hinv,
      star_tmul, star_one, tmul_mul_tmul, one_mul, sliceLeft_tmul]
  have hed : DenseRange e := fun z => by
    have h := eq_top_of_rankOneTmul_mem hd (D := (LinearMap.range e).topologicalClosure)
      (Submodule.isClosed_topologicalClosure _) fun a x b =>
        Submodule.le_topologicalClosure _ ⟨_, he a b x⟩
    exact (h ▸ Submodule.mem_top : z ∈ (LinearMap.range e).topologicalClosure)
  have hfd : DenseRange f := fun z => by
    let D := (LinearMap.range f).topologicalClosure
    have hD : IsClosed (D : Set M) := Submodule.isClosed_topologicalClosure _
    have h1 : ∀ x w, ket π Ω x w ∈ D := fun x w => by
      refine hΔ.induction (P := fun w => ket π Ω x w ∈ D) (fun w hw => ?_)
        (hD.preimage (ket π Ω x).continuous) w
      refine (Submodule.span_le (p := D.comap (ket π Ω x).toLinearMap)).2 ?_ hw
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨_, hf a b x⟩
    have h := eq_top_of_rankOneTmul_mem hd hD fun a x b => by
      rw [← ket_tmul]
      exact h1 x _
    exact (h ▸ Submodule.mem_top : z ∈ D)
  have hef : ∀ z w, star (f z) * f w = star (e z) * e w := fun z w => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, star_add, add_mul, hz, hz']
    | tmul a y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, mul_add, hw, hw']
      | tmul b y' =>
        change star (T' a * y) * (T' b * y') = star (T a * y) * (T b * y')
        rw [star_mul, star_mul, mul_assoc, mul_assoc, ← mul_assoc (star (T' a)), hT, mul_assoc]
  obtain ⟨v, hv, hve⟩ := DoubleCentralizer.exists_unitary_fst_eq hed hfd hef
  exact ⟨v, hv, fun a b x => by rw [← he, hve, hf]⟩

/-- A multiplier is determined by its action on the `|y⟩⟨e| ⊗ 1` for a dense set of vectors `y`. -/
theorem ext_of_denseRange {ι : Type*} {S : ι → H} (hS : DenseRange S) {e : H} (he : ‖e‖ = 1)
    {v w : 𝓜(ℂ, compactTensor H A)}
    (h : ∀ i, v.fst (rankOneTmul (S i) e 1) = w.fst (rankOneTmul (S i) e 1)) : v = w := by
  have h1 : ∀ y, v.fst (rankOneTmul y e 1) = w.fst (rankOneTmul y e 1) := fun y =>
    hS.induction_on y (isClosed_eq (v.fst.comp (colCLM A e)).continuous
      (w.fst.comp (colCLM A e)).continuous) h
  refine DoubleCentralizer.ext_fst fun x => DFunLike.congr_fun
    (compactTensor_clm_ext (S := v.fst) (T := w.fst) fun p q a => ?_) x
  rw [rankOneTmul_eq_mul he, v.fst_mul_right, w.fst_mul_right, h1]

/-- **The right regular corepresentation by its matrix coefficients.**  Let `Λ a = π a Ω` for a GNS
triple of the Haar state.  One multiplier has the coefficient `(⟪ξ, Λ ·⟫ ⊗ id) (Δ a)` at `ξ` and
`Λ a`; it is unitary and takes `|Λ a⟩⟨Ω| ⊗ 1` to the image of `Δ a`. -/
theorem existsUnique_isMatrixCoefficient (hΔ : IsCompactQuantumGroup Δ) {h : A →ₗ[ℂ] ℂ}
    (hh : IsHaarState Δ h) (hπ : π.IsGNSTriple h Ω) {Λ : A →L[ℂ] H} (hΛ : ∀ a, Λ a = π a Ω) :
    (∃! V : 𝓜(ℂ, compactTensor H A), ∀ ξ a,
      IsMatrixCoefficient V ξ (Λ a) (leftConv Δ ((innerSL ℂ ξ).comp Λ) a)) ∧
    ∀ V : 𝓜(ℂ, compactTensor H A), (∀ ξ a,
      IsMatrixCoefficient V ξ (Λ a) (leftConv Δ ((innerSL ℂ ξ).comp Λ) a)) →
        V ∈ unitary (𝓜(ℂ, compactTensor H A)) ∧
          ∀ a, V.fst (rankOneTmul (π a Ω) Ω 1) = ket π Ω Ω (Δ a) := by
  obtain ⟨hst, L, R, -, hR, hinv⟩ := hh
  let ω : StrongDual ℂ A := (innerSL ℂ Ω).comp Λ
  have hω : ∀ a, ω a = ⟪Ω, π a Ω⟫_ℂ := fun a => congrArg (inner ℂ Ω) (hΛ a)
  have hωh : ∀ a, ω a = h a := fun a => (hω a).trans (hπ.inner_apply a)
  have hS : sliceLeft ω = R := CStarMinTensor.clm_ext fun a b => by rw [sliceLeft_tmul, hωh, hR]
  have hΩ : ‖Ω‖ = 1 := by
    have h1 := hω 1
    rw [hωh, hst.apply_one, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖Ω‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact h1.symm)
    exact (sq_eq_one_iff.1 h2).resolve_right (by linarith [norm_nonneg Ω])
  obtain ⟨v, hv, hvk⟩ := exists_unitary_ket hΩ hω hπ.denseRange
    (fun a => by rw [hS, (hinv a).2, hωh]) hΔ.dense_right
  have hvc : ∀ ξ a, IsMatrixCoefficient v ξ (Λ a) (leftConv Δ ((innerSL ℂ ξ).comp Λ) a) :=
    fun ξ a => ⟨fun e => by
      rw [hΛ, hvk, tmul_one_one, mul_one, rankOneTmul_mul_ket π e e (φ := (innerSL ℂ ξ).comp Λ)
        fun b => congrArg (inner ℂ ξ) (hΛ b)]
      rfl, fun hξ => by
      have h0 : (sliceLeft (0 : StrongDual ℂ A) : CStarMinTensor A A →L[ℂ] A) = 0 :=
        CStarMinTensor.clm_ext fun a b => by simp
      simp [leftConv, hξ, h0]⟩
  have key : ∀ w : 𝓜(ℂ, compactTensor H A), (∀ ξ a,
      IsMatrixCoefficient w ξ (Λ a) (leftConv Δ ((innerSL ℂ ξ).comp Λ) a)) → w = v :=
    fun w hw => ext_of_denseRange hπ.denseRange hΩ fun a => eq_of_entry hΩ fun x y => by
      rw [entry_fst_col hΩ, entry_fst_col hΩ, ← hΛ, ← eq_coeff_of_isMatrixCoefficient hΩ (hw x a),
        ← eq_coeff_of_isMatrixCoefficient hΩ (hvc x a)]
  exact ⟨⟨v, hvc, key⟩, fun w hw =>
    key w hw ▸ ⟨hv, fun a => by rw [hvk, tmul_one_one, mul_one]⟩⟩

end Published.Links.RegularUnitary
