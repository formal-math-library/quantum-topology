/-
The signature cocycle of Meyer on the isometries of a symplectic form.
-/
import Canon.Lemmas.LinearAlgebra.LagrangianRelation
import Canon.Lemmas.LinearAlgebra.MaslovEquiv
import Mathlib.LinearAlgebra.Prod

/-!
# Meyer's signature form as a Maslov index of graphs

Let `ω` be a nondegenerate alternating form on a real space `V` of finite dimension and let `A`,
`B` be isometries of `ω`.  On the pairs `(x, y)` with `A⁻¹ x - x + (B y - y) = 0` the form
`(p, q) ↦ ω (p.1 + p.2) (q.2 - B q.2)` is symmetric.  Its signature is the Maslov index of the
graphs of `A * B`, `A` and `1`, three Lagrangian subspaces of `V × V` for the form `-ω ⊕ ω`, and
so the cocycle identity of the Maslov index gives the cocycle identity of these signatures.

## Main results

* `LinearMap.BilinForm.meyerForm_comm`: the form is symmetric.
* `LinearMap.BilinForm.meyerFormSig_eq_maslovIndexB`: its signature as a Maslov index.
* `LinearMap.BilinForm.meyerFormSig_cocycle`: the cocycle identity.
* `LinearMap.BilinForm.meyerFormSig_one_left`, `LinearMap.BilinForm.meyerFormSig_one_right`,
  `LinearMap.BilinForm.meyerFormSig_inv`, `LinearMap.BilinForm.meyerFormSig_conj`: the values
  at the identity and at an inverse, and the invariance under conjugation.
-/

open Module QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {A B C S : V ≃ₗ[ℝ] V}

/-- The pairs `(x, y)` with `A⁻¹ x - x + (B y - y) = 0`. -/
def meyerSpace (A B : V ≃ₗ[ℝ] V) : Submodule ℝ (V × V) :=
  LinearMap.ker ((A.symm.toLinearMap - LinearMap.id) ∘ₗ LinearMap.fst ℝ V V +
    (B.toLinearMap - LinearMap.id) ∘ₗ LinearMap.snd ℝ V V)

/-- Membership in `meyerSpace`: the vector `A⁻¹ x` is `x + y - B y`. -/
theorem mem_meyerSpace {p : V × V} :
    p ∈ meyerSpace A B ↔ A.symm p.1 = p.1 + p.2 - B p.2 := by
  simp only [meyerSpace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  rw [← sub_eq_zero (a := A.symm p.1)]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The form `(p, q) ↦ ω (p.1 + p.2) (q.2 - B q.2)` on `meyerSpace A B`. -/
def meyerForm (ω : LinearMap.BilinForm ℝ V) (A B : V ≃ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ (meyerSpace A B) :=
  ω.compl₁₂ ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V) ∘ₗ (meyerSpace A B).subtype)
    (((LinearMap.id - B.toLinearMap) ∘ₗ LinearMap.snd ℝ V V) ∘ₗ (meyerSpace A B).subtype)

/-- The value of `meyerForm`. -/
theorem meyerForm_apply (p q : meyerSpace A B) :
    meyerForm ω A B p q = ω ((p : V × V).1 + (p : V × V).2) ((q : V × V).2 - B (q : V × V).2) :=
  rfl

/-- The signature of `meyerForm`. -/
def meyerFormSig (ω : LinearMap.BilinForm ℝ V) (A B : V ≃ₗ[ℝ] V) : ℤ :=
  (sigPos (meyerForm ω A B).toQuadraticMap : ℤ) - (sigNeg (meyerForm ω A B).toQuadraticMap : ℤ)

/-- The inverse of an isometry is an isometry. -/
theorem apply_symm_symm (hA : ∀ a b, ω (A a) (A b) = ω a b) (a b : V) :
    ω (A.symm a) (A.symm b) = ω a b := by
  rw [← hA, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The product of two isometries is an isometry. -/
theorem apply_mul_mul (hA : ∀ a b, ω (A a) (A b) = ω a b) (hB : ∀ a b, ω (B a) (B b) = ω a b)
    (a b : V) : ω ((A * B) a) ((A * B) b) = ω a b := by
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hA, hB]

/-- **Meyer's form is symmetric.** -/
theorem meyerForm_comm (hω : ω.IsAlt) (hA : ∀ a b, ω (A a) (A b) = ω a b)
    (hB : ∀ a b, ω (B a) (B b) = ω a b) (p q : meyerSpace A B) :
    meyerForm ω A B p q = meyerForm ω A B q p := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨x', y'⟩, hq⟩ := q
  have h := apply_symm_symm hA x x'
  rw [mem_meyerSpace.1 hp, mem_meyerSpace.1 hq] at h
  have h' := hB y y'
  have hs : ∀ a b : V, ω b a = -ω a b := fun a b => (hω.neg_eq a b).symm
  simp only [meyerForm_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h h' ⊢
  rw [hs y x', hs y y', hs (B y) x', hs (B y) y'] at *
  linarith

/-- The graph of an isometry of a nondegenerate alternating form is a Lagrangian subspace for
`-ω ⊕ ω`. -/
theorem isLagrangianB_graph (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hA : ∀ a b, ω (A a) (A b) = ω a b) :
    (diffForm ω ω).IsLagrangianB A.toLinearMap.graph := by
  refine isLagrangian_of_forall_mem_iff fun p => ⟨fun hp q hq => ?_, fun h => ?_⟩
  · rw [LinearMap.mem_graph_iff] at hp hq
    simp [hp, hq, hA]
  · rw [LinearMap.mem_graph_iff]
    refine (sub_eq_zero.1 (hn.2 _ fun v => ?_))
    have := h (A.symm v, v) (by simp [LinearMap.mem_graph_iff])
    simp only [diffForm_apply, map_sub] at this ⊢
    have e : ω (A.symm v) p.1 = ω v (A p.1) := by
      conv_rhs => rw [← A.apply_symm_apply v, hA]
    rw [← hω.neg_eq v p.2, ← hω.neg_eq (A.symm v) p.1] at this
    simp only [LinearEquiv.coe_coe]
    linarith

/-- The image of the graph of `B` under `(u, v) ↦ (u, A v)` is the graph of `A * B`. -/
theorem map_graph_prodCongr (A B : V ≃ₗ[ℝ] V) :
    B.toLinearMap.graph.map ((LinearEquiv.refl ℝ V).prodCongr A).toLinearMap =
      (A * B).toLinearMap.graph := by
  ext p
  simp only [Submodule.mem_map, LinearMap.mem_graph_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp [hq]
  · intro h
    exact ⟨(p.1, B p.1), rfl, Prod.ext rfl (by simp [h])⟩

/-- The image of the graph of `B` under `(u, v) ↦ (S u, S v)` is the graph of `S * B * S⁻¹`. -/
theorem map_graph_prodCongr_self (S B : V ≃ₗ[ℝ] V) :
    B.toLinearMap.graph.map (S.prodCongr S).toLinearMap =
      (S * B * S⁻¹).toLinearMap.graph := by
  ext p
  simp only [Submodule.mem_map, LinearMap.mem_graph_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp [hq]
  · intro h
    exact ⟨(S.symm p.1, B (S.symm p.1)), rfl,
      Prod.ext (by simp) (by simp [h])⟩

/-- Translating the graphs by an isometry leaves the Maslov index fixed. -/
theorem maslovIndexB_graph_mul_left (hA : ∀ a b, ω (A a) (A b) = ω a b) (L M N : V ≃ₗ[ℝ] V) :
    maslovIndexB (diffForm ω ω) (A * L).toLinearMap.graph (A * M).toLinearMap.graph
        (A * N).toLinearMap.graph =
      maslovIndexB (diffForm ω ω) L.toLinearMap.graph M.toLinearMap.graph
        N.toLinearMap.graph := by
  let e := (LinearEquiv.refl ℝ V).prodCongr A
  have h : (diffForm ω ω).compl₁₂ e.toLinearMap e.toLinearMap = diffForm ω ω :=
    LinearMap.ext₂ fun p q => by simp [e, hA]
  rw [← map_graph_prodCongr, ← map_graph_prodCongr, ← map_graph_prodCongr,
    ← maslovIndexB_compl₁₂ _ _ e.bijective, h]

/-- The signature of Meyer's form of `(A, B)` is the Maslov index of the graphs of `B`, of `1`
and of `A⁻¹`. -/
theorem meyerFormSig_eq_maslovIndexB_aux :
    meyerFormSig ω A B = maslovIndexB (diffForm ω ω) B.toLinearMap.graph
      (1 : V ≃ₗ[ℝ] V).toLinearMap.graph A.symm.toLinearMap.graph := by
  have hmem : ∀ z : (V × V) × (V × V), z ∈ maslovDomain B.toLinearMap.graph
      (1 : V ≃ₗ[ℝ] V).toLinearMap.graph A.symm.toLinearMap.graph ↔
        z.1.2 = B z.1.1 ∧ z.2.2 = z.2.1 ∧ z.1.2 + z.2.2 = A.symm (z.1.1 + z.2.1) := fun z => by
    simp [maslovDomain, LinearMap.mem_graph_iff, and_assoc]
  let f : meyerSpace A B →ₗ[ℝ] maslovDomain B.toLinearMap.graph
      (1 : V ≃ₗ[ℝ] V).toLinearMap.graph A.symm.toLinearMap.graph :=
    ((((-(LinearMap.snd ℝ V V)).prod (-(B.toLinearMap ∘ₗ LinearMap.snd ℝ V V))).prod
      ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).prod
        (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V))) ∘ₗ (meyerSpace A B).subtype).codRestrict _
      fun p => (hmem _).2 ⟨(map_neg B _).symm, rfl, by
        have h := mem_meyerSpace.1 p.2
        change -B (p : V × V).2 + ((p : V × V).1 + (p : V × V).2) =
          A.symm (-(p : V × V).2 + ((p : V × V).1 + (p : V × V).2))
        rw [neg_add_cancel_comm_assoc, h]
        abel⟩
  have hf_apply : ∀ p, ((f p : (V × V) × (V × V))) =
      ((-(p : V × V).2, -B (p : V × V).2),
        ((p : V × V).1 + (p : V × V).2, (p : V × V).1 + (p : V × V).2)) := fun p => rfl
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      rw [hf_apply, hf_apply, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, neg_inj] at h'
      refine Subtype.ext (Prod.ext ?_ h'.1.1)
      have h₂ := h'.2.1
      rw [h'.1.1] at h₂
      exact add_right_cancel h₂
    · rintro ⟨⟨⟨u, u'⟩, ⟨w, w'⟩⟩, hz⟩
      obtain ⟨h₁, h₂, h₃⟩ := (hmem _).1 hz
      simp only at h₁ h₂ h₃
      subst u' w'
      refine ⟨⟨(w + u, -u), mem_meyerSpace.2 ?_⟩, Subtype.ext ?_⟩
      · simp only [map_neg, sub_neg_eq_add]
        rw [add_comm w u, ← h₃]
        abel
      · rw [hf_apply]
        simp
  have he : Equivalent (meyerForm ω A B).toQuadraticMap (maslovForm (diffForm ω ω)
      B.toLinearMap.graph (1 : V ≃ₗ[ℝ] V).toLinearMap.graph A.symm.toLinearMap.graph) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hf
       map_app' := fun p => by
        obtain ⟨⟨x, y⟩, hp⟩ := p
        change maslovForm _ _ _ _ (f ⟨(x, y), hp⟩) = meyerForm ω A B ⟨(x, y), hp⟩ ⟨(x, y), hp⟩
        simp only [maslovForm, QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
          LinearMap.compl₁₂_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          hf_apply, meyerForm_apply, LinearMap.neg_apply, map_add, map_sub, map_neg]
        linarith }⟩
  rw [meyerFormSig, maslovIndexB, he.sigPos_eq, he.sigNeg_eq]

/-- **Meyer's signature as a Maslov index**: the signature of the form of `(A, B)` is the Maslov
index of the graphs of `A * B`, `A` and `1`. -/
theorem meyerFormSig_eq_maslovIndexB (hA : ∀ a b, ω (A a) (A b) = ω a b) :
    meyerFormSig ω A B = maslovIndexB (diffForm ω ω) (A * B).toLinearMap.graph
      A.toLinearMap.graph (1 : V ≃ₗ[ℝ] V).toLinearMap.graph := by
  rw [meyerFormSig_eq_maslovIndexB_aux, ← maslovIndexB_graph_mul_left hA B 1 A.symm, mul_one,
    show A * A.symm = 1 from mul_inv_cancel A]

/-- Meyer's signature is invariant under simultaneous conjugation by an isometry. -/
theorem meyerFormSig_conj (hA : ∀ a b, ω (A a) (A b) = ω a b)
    (hS : ∀ a b, ω (S a) (S b) = ω a b) :
    meyerFormSig ω (S * A * S⁻¹) (S * B * S⁻¹) = meyerFormSig ω A B := by
  have hS' : ∀ a b, ω (S⁻¹ a) (S⁻¹ b) = ω a b := apply_symm_symm hS
  have h : (diffForm ω ω).compl₁₂ (S.prodCongr S).toLinearMap (S.prodCongr S).toLinearMap =
      diffForm ω ω :=
    LinearMap.ext₂ fun p q => by simp [hS]
  rw [meyerFormSig_eq_maslovIndexB (apply_mul_mul (apply_mul_mul hS hA) hS'),
    meyerFormSig_eq_maslovIndexB hA]
  conv_rhs => rw [← h, maslovIndexB_compl₁₂ _ _ (S.prodCongr S).bijective]
  rw [map_graph_prodCongr_self, map_graph_prodCongr_self, map_graph_prodCongr_self,
    show S * A * S⁻¹ * (S * B * S⁻¹) = S * (A * B) * S⁻¹ by group, mul_one, mul_inv_cancel]

variable [FiniteDimensional ℝ V]

/-- **The cocycle identity of Meyer's signature.** -/
theorem meyerFormSig_cocycle (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hA : ∀ a b, ω (A a) (A b) = ω a b) (hB : ∀ a b, ω (B a) (B b) = ω a b)
    (hC : ∀ a b, ω (C a) (C b) = ω a b) :
    meyerFormSig ω A B + meyerFormSig ω (A * B) C =
      meyerFormSig ω A (B * C) + meyerFormSig ω B C := by
  have hAB := apply_mul_mul hA hB
  have h := maslovIndexB_cocycle (isAlt_diffForm hω hω)
    (isLagrangianB_graph hω hn (apply_mul_mul hAB hC)) (isLagrangianB_graph hω hn hAB)
    (isLagrangianB_graph hω hn hA)
    (isLagrangianB_graph hω hn (A := 1) fun a b => rfl)
  rw [meyerFormSig_eq_maslovIndexB hA, meyerFormSig_eq_maslovIndexB hAB,
    meyerFormSig_eq_maslovIndexB hA, meyerFormSig_eq_maslovIndexB hB,
    ← maslovIndexB_graph_mul_left hA (B * C) B 1, ← mul_assoc, mul_one]
  omega

/-- Meyer's signature vanishes when the first isometry is the identity. -/
theorem meyerFormSig_one_left (ω : LinearMap.BilinForm ℝ V) (B : V ≃ₗ[ℝ] V) : meyerFormSig ω 1 B = 0 := by
  rw [meyerFormSig_eq_maslovIndexB fun _ _ => rfl]
  refine maslovIndexB_self_right_of_isotropic _ _ fun p hp q hq => ?_
  rw [LinearMap.mem_graph_iff] at hp hq
  simp [hp, hq]

/-- Meyer's signature vanishes when the second isometry is the identity. -/
theorem meyerFormSig_one_right (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hA : ∀ a b, ω (A a) (A b) = ω a b) : meyerFormSig ω A 1 = 0 := by
  have LA := isLagrangianB_graph hω hn hA
  rw [meyerFormSig_eq_maslovIndexB hA, mul_one,
    maslovIndexB_rotate (isAlt_diffForm hω hω)
      (isLagrangianB_graph hω hn (A := 1) fun _ _ => rfl) LA LA]
  exact maslovIndexB_self_right_of_isotropic _ _ LA.1

/-- Meyer's signature of an isometry and its inverse vanishes. -/
theorem meyerFormSig_inv (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hA : ∀ a b, ω (A a) (A b) = ω a b) : meyerFormSig ω A A⁻¹ = 0 := by
  have L₁ := isLagrangianB_graph hω hn (A := 1) fun _ _ => rfl
  rw [meyerFormSig_eq_maslovIndexB hA, mul_inv_cancel,
    ← maslovIndexB_rotate (isAlt_diffForm hω hω) L₁ (isLagrangianB_graph hω hn hA) L₁]
  exact maslovIndexB_self_right_of_isotropic _ _ L₁.1

end LinearMap.BilinForm
