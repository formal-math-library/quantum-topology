import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPart
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterGrading
import Canon.Lemmas.Lie.TwistedRMatrix.LabelStep

/-!
# Triples of simple weights of a Coxeter automorphism

The isomorphism of a triple of simple weights of a Coxeter automorphism exists, with any nonzero
values on chosen vectors of the simple weights, and its r-matrix is a nondegenerate trigonometric
solution.

## Main results

* `FurtherNotions.IsCoxeterAutomorphism.exists_isTripleExtension`: existence of the isomorphism.
* `FurtherNotions.IsCoxeterAutomorphism.exists_isGradedStep`: its graded step.
* `FurtherNotions.IsCoxeterAutomorphism.isSolution`: the solutions.
-/

noncomputable section

open TensorProduct Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}
  {B : LinearMap.BilinForm ℂ g} {hC : IsCoxeterAutomorphism C h H}

/-- The labels of the first set of a triple of simple weights. -/
abbrev sourceLabel (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
    (i : T.source) : simpleWeights hC := i

/-- The images of the labels of the first set of a triple of simple weights. -/
abbrev targetLabel (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
    (i : T.source) : simpleWeights hC := T.map i

variable [FiniteDimensional ℂ g] [IsSimple ℂ g]

section Labelling

variable {γ : simpleWeights hC → g}
  (hγ : ∀ δ, ∀ k : H, killingForm ℂ g (γ δ) k = (δ : Dual ℂ H) k)

namespace IsCoxeterAutomorphism

variable (hC)

/-- The simple weights are represented by the weights of degree one. -/
theorem exists_labelling : ∃ γ : simpleWeights hC → g,
    (∀ δ, ∀ k : H, killingForm ℂ g (γ δ) k = (δ : Dual ℂ H) k) ∧
      IsPrincipalLabelling (coxeterDegree C h) H γ := by
  have hV := hC.isPrincipalGrading
  choose γ hγH hγ using fun δ : simpleWeights hC ↦ hV.exists_killingForm_eq (δ : Dual ℂ H)
  refine ⟨γ, hγ, fun δ δ' e ↦ Subtype.ext (LinearMap.ext fun k ↦ ?_), fun δ ↦ ⟨hγH δ, ?_⟩,
    fun t ht ↦ ?_⟩
  · rw [← hγ, ← hγ, e]
  · rw [← coxeterWeightSpace_eq (hγ δ)]
    exact δ.2
  · let χ : Dual ℂ H := killingForm ℂ g t ∘ₗ H.toSubmodule.subtype
    have hχ : χ ∈ simpleWeights hC := by
      rw [simpleWeights, Set.mem_ofPred_eq, coxeterWeightSpace_eq (t := t) fun k ↦ rfl]
      exact ht.2
    exact ⟨⟨χ, hχ⟩, hV.eq_of_forall_killingForm (hγH _) ht.1 fun k hk ↦ hγ ⟨χ, hχ⟩ ⟨k, hk⟩⟩

/-- There are finitely many simple weights. -/
theorem finite_simpleWeights : Finite (simpleWeights hC) := by
  obtain ⟨γ, -, hγ⟩ := hC.exists_labelling
  have := hC.isPrincipalGrading.finite_isLoopWeight.to_subtype
  exact Finite.of_injective (fun δ ↦ (⟨γ δ, 1, hγ.isLoopWeight δ⟩ :
    {t | ∃ n, IsLoopWeight (coxeterDegree C h) H t n})) fun δ δ' e ↦
      hγ.injective (congrArg Subtype.val e)

/-- There are simple weights. -/
theorem nonempty_simpleWeights : Nonempty (simpleWeights hC) := by
  obtain ⟨γ, -, hγ⟩ := hC.exists_labelling
  have hV := hC.isPrincipalGrading
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨x, -, hx0⟩ := hV.exists_ne_zero
  exact hx0 (eq_zero_of_lieSpan_eq_top hV.lieSpan_one fun e he ↦
    hV.induction_one hγ (p := fun e ↦ ⁅e, x⁆ = 0) (by simp)
      (fun u v hu hv ↦ by rw [add_lie, hu, hv, add_zero]) (fun δ ↦ hne.elim δ) he)

end IsCoxeterAutomorphism

include hγ

omit [IsSimple ℂ g] in
/-- The subalgebra of some simple weights. -/
theorem simpleSubalgebra_eq (Γ : Finset (simpleWeights hC)) :
    simpleSubalgebra Γ = labelSpan (coxeterDegree C h) H γ Γ := by
  rw [simpleSubalgebra, labelSpan]
  congr 1
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_ofPred_eq, exists_prop]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦ by rw [coxeterWeightSpace_eq (hγ δ)]

/-- The isomorphism of a triple extended by zero, in terms of the labels. -/
theorem isTripleExtension_iff [Finite (simpleWeights hC)] [Nonempty (simpleWeights hC)]
    {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
    {θ : Module.End ℂ g} (hV : IsPrincipalGrading h (coxeterDegree C h) H)
    (hlab : IsPrincipalLabelling (coxeterDegree C h) H γ) : IsTripleExtension T θ ↔
      IsLabelExtension (coxeterDegree C h) H γ (sourceLabel T) (targetLabel T) θ := by
  have hG : simpleSubalgebra T.source =
      labelSpan (coxeterDegree C h) H γ (Set.range (sourceLabel T)) := by
    rw [simpleSubalgebra_eq hγ]
    congr 1
    ext δ
    simp
  constructor
  · intro hθ
    have := Fintype.ofFinite (simpleWeights hC)
    obtain ⟨l, hl⟩ := T.exists_notMem_source
    refine ⟨fun i ↦ ?_, fun x hx y hy ↦ hθ.map_lie x (hG ▸ hx) y (hG ▸ hy), fun t ht n x hx hxG ↦
      hθ.map_eq_zero n (killingForm ℂ g t ∘ₗ H.toSubmodule.subtype) ?_ x ?_⟩
    · rw [← coxeterWeightSpace_eq (hγ _), ← coxeterWeightSpace_eq (hγ _)]
      exact hθ.map_simple i
    · rw [coxeterWeightSpace_eq (t := t) fun k ↦ rfl, hG, ← disjoint_iff, Submodule.disjoint_def]
      intro u hu huG
      by_contra hu0
      exact hxG (hV.loopWeight_le_labelSpan hlab (l := l) (by rintro ⟨i, rfl⟩; exact hl i.2) huG ht
        hu hu0 hx)
    · rwa [coxeterWeightSpace_eq (t := t) fun k ↦ rfl]
  · intro hθ
    refine ⟨fun i ↦ ?_, fun x hx y hy ↦ hθ.map_lie x (hG ▸ hx) y (hG ▸ hy), fun n δ hd x hx ↦ ?_⟩
    · rw [coxeterWeightSpace_eq (hγ _), coxeterWeightSpace_eq (hγ _)]
      exact hθ.map_weight i
    · obtain ⟨t, ht, htδ⟩ := hV.exists_killingForm_eq δ
      by_cases hxG : x ∈ labelSpan (coxeterDegree C h) H γ (Set.range (sourceLabel T))
      · rw [Submodule.disjoint_def.1 (disjoint_iff.2 hd) x hx (hG ▸ hxG), map_zero]
      · exact hθ.map_eq_zero t ht n x (by rwa [← coxeterWeightSpace_eq htδ]) hxG

end Labelling

namespace IsCoxeterAutomorphism

variable (hC) (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g)
include hC hB hB_inv

/-- An invariant form is nondegenerate on the fixed subalgebra. -/
theorem bijective_restrict :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hV := hC.isPrincipalGrading
  have hinj : Function.Injective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext
      (hV.eq_zero_of_forall_killingForm x.2 fun y hy ↦ ?_)
    have h1 := LinearMap.congr_fun hx ⟨y, hy⟩
    rw [LinearMap.zero_apply] at h1
    change B x y = 0 at h1
    exact (mul_eq_zero.1 ((hBκ x y).symm.trans h1)).resolve_left hc
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- The form on the dual of the fixed subalgebra is a multiple of the Killing form on the elements
that represent the simple weights. -/
theorem dualForm_eq {γ : simpleWeights hC → g} (hγH : ∀ δ, γ δ ∈ H)
    (hγ : ∀ δ, ∀ k : H, killingForm ℂ g (γ δ) k = (δ : Dual ℂ H) k) {c : ℂ} (hc : c ≠ 0)
    (hBκ : ∀ x y, B x y = c * killingForm ℂ g x y) (δ δ' : simpleWeights hC) :
    H.dualForm B (δ : Dual ℂ H) (δ' : Dual ℂ H) = c⁻¹ * killingForm ℂ g (γ δ) (γ δ') := by
  have h1 : ∀ δ : simpleWeights hC, ∀ z : H,
      B ((c⁻¹ • ⟨γ δ, hγH δ⟩ : H) : g) z = (δ : Dual ℂ H) z := fun δ z ↦ by
    rw [hBκ, ← hγ, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hc]
  rw [H.dualForm_eq_apply_of_forall_apply_eq (hC.bijective_restrict hB hB_inv) (h1 δ) (h1 δ'),
    hBκ, SetLike.val_smul, SetLike.val_smul, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hc]

/-- A triple preserves the pairings of the elements that represent its labels. -/
theorem killingForm_targetLabel {γ : simpleWeights hC → g} (hγH : ∀ δ, γ δ ∈ H)
    (hγ : ∀ δ, ∀ k : H, killingForm ℂ g (γ δ) k = (δ : Dual ℂ H) k)
    (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
    (i j : T.source) : killingForm ℂ g (γ (sourceLabel T i)) (γ (sourceLabel T j)) =
      killingForm ℂ g (γ (targetLabel T i)) (γ (targetLabel T j)) := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have h2 := T.form_map i j
  rw [hC.dualForm_eq hB hB_inv hγH hγ hc hBκ, hC.dualForm_eq hB hB_inv hγH hγ hc hBκ] at h2
  exact (mul_left_cancel₀ (inv_ne_zero hc) h2).symm

/-- The isomorphism of a triple with given values on vectors of the labels. -/
theorem exists_isTripleExtension_apply_eq
    (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
    {e e' : T.source → g} (he : ∀ i, e i ∈ coxeterWeightSpace C h H 1 (sourceLabel T i))
    (he0 : ∀ i, e i ≠ 0) (he' : ∀ i, e' i ∈ coxeterWeightSpace C h H 1 (targetLabel T i))
    (he'0 : ∀ i, e' i ≠ 0) : ∃ θ, IsTripleExtension T θ ∧ ∀ i, θ (e i) = e' i := by
  obtain ⟨γ, hγ, hlab⟩ := hC.exists_labelling
  have := hC.finite_simpleWeights
  have := hC.nonempty_simpleWeights
  have hV := hC.isPrincipalGrading
  have hp : IsLabelPair (coxeterDegree C h) H γ (sourceLabel T) (targetLabel T) e e' :=
    { injective_left := Subtype.val_injective
      injective_right := Subtype.val_injective.comp T.map.injective
      mem_left := fun i ↦ by rw [← coxeterWeightSpace_eq (hγ _)]; exact he i
      mem_right := fun i ↦ by rw [← coxeterWeightSpace_eq (hγ _)]; exact he' i
      ne_zero_left := he0
      ne_zero_right := he'0
      form_eq := hC.killingForm_targetLabel hB hB_inv (fun δ ↦ (hlab.isLoopWeight δ).1) hγ T }
  obtain ⟨l, hl⟩ := T.exists_notMem_source
  obtain ⟨l', hl'⟩ := T.exists_notMem_target
  obtain ⟨θ, hθ, hθe⟩ := hp.exists_isLabelExtension hV hlab (l := l) (l' := l')
    (by rintro ⟨i, rfl⟩; exact hl i.2) (by rintro ⟨i, rfl⟩; exact hl' (T.map i).2)
  exact ⟨θ, (isTripleExtension_iff hγ hV hlab).2 hθ, hθe⟩

/-- **Existence of the isomorphism of a triple.** -/
theorem exists_isTripleExtension
    (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)) :
    ∃ θ, IsTripleExtension T θ := by
  choose e he he0 using fun δ : simpleWeights hC ↦ Submodule.exists_mem_ne_zero_of_ne_bot δ.2
  obtain ⟨θ, hθ, -⟩ := hC.exists_isTripleExtension_apply_eq hB hB_inv T
    (fun i ↦ he (sourceLabel T i)) (fun _ ↦ he0 _) (fun i ↦ he (targetLabel T i)) fun _ ↦ he0 _
  exact ⟨θ, hθ⟩

variable {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
  {θ : Module.End ℂ g}

/-- The step of the isomorphism of a triple. -/
theorem exists_isLabelStep (hθ : IsTripleExtension T θ) :
    ∃ (γ : simpleWeights hC → g) (e : T.source → g) (θ' : Module.End ℂ g),
      (∀ δ, ∀ k : H, killingForm ℂ g (γ δ) k = (δ : Dual ℂ H) k) ∧
      IsLabelStep h (coxeterDegree C h) H γ (sourceLabel T) (targetLabel T) e θ θ' := by
  obtain ⟨γ, hγ, hlab⟩ := hC.exists_labelling
  have := hC.finite_simpleWeights
  have := hC.nonempty_simpleWeights
  have hV := hC.isPrincipalGrading
  have hθ' := (isTripleExtension_iff hγ hV hlab).1 hθ
  choose e he he0 using fun i ↦ (hlab.isLoopWeight (sourceLabel T i)).exists_mem
  obtain ⟨l, hl⟩ := T.exists_notMem_source
  obtain ⟨l', hl'⟩ := T.exists_notMem_target
  have hκ := IsKilling.killingForm_nondegenerate ℂ g
  exact ⟨γ, e, (killingForm ℂ g).leftAdjointOfNondegenerate hκ θ, hγ, hV, hlab, hθ',
    hθ'.isLabelPair hV hlab Subtype.val_injective (Subtype.val_injective.comp T.map.injective)
      (hC.killingForm_targetLabel hB hB_inv (fun δ ↦ (hlab.isLoopWeight δ).1) hγ T) he he0,
    ⟨l, by rintro ⟨i, rfl⟩; exact hl i.2⟩, ⟨l', by rintro ⟨i, rfl⟩; exact hl' (T.map i).2⟩,
    LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate _ hκ θ⟩

variable {hC} in
omit hB hB_inv in
/-- The isomorphism of a triple is nilpotent. -/
theorem _root_.LieAlgebra.IsLabelStep.exists_pow_apply_eq_zero {γ : simpleWeights hC → g}
    {e : T.source → g} {θ' : Module.End ℂ g}
    (hs : IsLabelStep h (coxeterDegree C h) H γ (sourceLabel T) (targetLabel T) e θ θ')
    (i : T.source) : ∃ k, (θ ^ k) (e i) = 0 := by
  obtain ⟨k, c, rfl, hc, hout⟩ := T.nilpotent i
  have key : ∀ j (hj : j < k + 1), (θ ^ j) (e (c 0)) ∈
      loopWeight (coxeterDegree C h) H (γ (sourceLabel T (c ⟨j, hj⟩))) 1 := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ hs.pair.mem_left _
    | succ j ih =>
      intro hj
      have h1 := (hs.extension.map_weight _).le ⟨_, ih (by omega), rfl⟩
      rw [pow_succ', Module.End.mul_apply]
      convert h1 using 2
      exact congrArg γ (hc ⟨j, by omega⟩).symm
  refine ⟨k + 2, ?_⟩
  rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
  refine hs.map_eq_zero_of_notMem (l := targetLabel T (c (Fin.last k))) ?_
    ((hs.extension.map_weight _).le ⟨_, key k (by omega), rfl⟩)
  rintro ⟨i, hi⟩
  have hi : (i : simpleWeights hC) = T.map (c (Fin.last k)) := hi
  exact hout (hi ▸ i.2)

/-- The graded step of the isomorphism of a triple and a compatible Cartan part. -/
theorem exists_isGradedStep (hB_symm : B.IsSymm) (hθ : IsTripleExtension T θ) {r₀ : H ⊗[ℂ] H}
    (hr₀ : IsCompatibleCartanPart T r₀) : ∃ (M : ℕ) (θ' : Module.End ℂ g), M ≠ 0 ∧ θ ^ M = 0 ∧
      (∀ x y, B (θ' x) y = B x (θ y)) ∧
      (∀ n, ∀ x ∈ coxeterDegree C h n, θ x ∈ coxeterDegree C h n) ∧
      IsGradedStep (killingForm ℂ g) h (coxeterDegree C h) M (fun n ↦ if n < h then θ else 0)
        (fun n ↦ if -(h : ℤ) < n then θ' else 0) (1 - cartanOperator B r₀) := by
  obtain ⟨γ, e, θ', hγ, hs⟩ := hC.exists_isLabelStep hB hB_inv hθ
  have := hC.finite_simpleWeights
  have hV := hs.grading
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hbij := hC.bijective_restrict hB hB_inv
  obtain ⟨M, hM0, hM⟩ := hs.exists_pow_eq_zero hs.exists_pow_apply_eq_zero
  have hR : ∀ x ∈ H, ∀ y ∈ H, killingForm ℂ g (cartanOperator B r₀ x) y +
      killingForm ℂ g x (cartanOperator B r₀ y) = killingForm ℂ g x y := fun x hx y hy ↦ by
    have h1 := cartanOperator_add_transpose hbij hB_symm hr₀ hx hy
    rw [hBκ, hBκ, hBκ, ← mul_add] at h1
    exact mul_left_cancel₀ hc h1
  refine ⟨M, θ', hM0, hM, fun x y ↦ by rw [hBκ, hBκ, hs.form_eq], fun n x hx ↦ hs.map_mem hx,
    hs.isGradedStep hM0 hM (fun x hx ↦ sub_mem hx (hV.le_zero _ (cartanOperator_mem r₀ x)))
      (fun x hx y hy ↦ ?_) fun i x hx ↦ ?_⟩
  · have h1 := hR x (hV.mem_of_zero x hx) y (hV.mem_of_zero y hy)
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    linear_combination -h1
  · have hx := hV.mem_of_zero x hx
    have hγH := fun δ ↦ (hs.labelling.isLoopWeight δ).1
    have ht : ∀ δ : simpleWeights hC, ∀ k : H,
        B ((c⁻¹ • ⟨γ δ, hγH δ⟩ : H) : g) k = (δ : Dual ℂ H) k := fun δ k ↦ by
      rw [hBκ, ← hγ, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ hc]
    have h1 := cartanOperator_pair_label hbij hB_symm hr₀ i (ht _) (ht _)
    rw [SetLike.val_smul, SetLike.val_smul, ← smul_sub, map_smul, ← smul_neg] at h1
    have h2 := congrArg (fun v ↦ killingForm ℂ g v x)
      (smul_right_injective g (inv_ne_zero hc) h1)
    have h3 := hR _ (hγH (sourceLabel T i)) x hx
    have h4 := hR _ (hγH (targetLabel T i)) x hx
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, Module.End.one_apply]
      at h2 ⊢
    linear_combination h2 - h3 + h4

/-- **The solutions of the triples of a Coxeter automorphism.** -/
theorem isSolution (hB_symm : B.IsSymm) (hθ : IsTripleExtension T θ) {r₀ : H ⊗[ℂ] H}
    (hr₀ : IsCompatibleCartanPart T r₀) :
    IsDifferenceYangBaxterSolution (coxeterRMatrix B C h θ r₀) Set.univ ∧
      IsNondegenerateOn (coxeterRMatrix B C h θ r₀) Set.univ ∧
      IsTrigonometric (coxeterRMatrix B C h θ r₀) := by
  have : Nontrivial g := IsSimple.nontrivial ℂ g
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  obtain ⟨M, θ', hM0, hM, hθ', hθC, hs⟩ := hC.exists_isGradedStep hB hB_inv hB_symm hθ hr₀
  have hF := (hs.isLoopCayley (IsKilling.killingForm_nondegenerate ℂ g)
    ⟨LieModule.traceForm_comm ℂ g g⟩ (LieModule.traceForm_lieInvariant ℂ g g)).smul c
  rw [show c • killingForm ℂ g = B from LinearMap.ext₂ fun x y ↦ by
    simpa using (hBκ x y).symm] at hF
  exact hF.isTrigonometric_solution hB hB_symm hB_inv fun u ↦
    tensorOperator_comm_coxeterRMatrix hF.grading hB hB_symm (fun x hx ↦ (hC.mem_iff x).1 hx) hθ'
      hθC hM0 hM r₀ u

end IsCoxeterAutomorphism

end FurtherNotions
