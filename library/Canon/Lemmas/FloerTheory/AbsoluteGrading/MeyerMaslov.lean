/-
Meyer's signature against the Maslov index of the translates of a Lagrangian subspace.
-/
import Canon.Lemmas.LinearAlgebra.MeyerTransvection
import Canon.Lemmas.LinearAlgebra.LagrangianTransport

/-!
# Meyer's cocycle and the Maslov index of translates

Let `ω` be a nondegenerate alternating form on a real space `V` of finite dimension, `L` a
Lagrangian subspace and `A`, `B` isometries.  Meyer's signature of `(A, B)` and the Maslov index
`μ(L, A L, A B L)` are cocycles on the isometries whose sum is the coboundary of the index of the
graph of `A` with `L × L` and the diagonal.  In particular Meyer's cocycle is a coboundary on the
isometries that preserve `L`.

## Main definitions

* `FloerTheory.AbsoluteGrading.graphDefect ω L A`: the Maslov index of `L × L`, the graph of `A`
  and the diagonal.

## Main results

* `FloerTheory.AbsoluteGrading.meyerFormSig_add_maslovIndexB`: the comparison.
* `FloerTheory.AbsoluteGrading.graphDefect_eq_sig`: `graphDefect` as the signature of
  `u ↦ ω (A u) u` on the vectors moved inside `L`.
* `FloerTheory.AbsoluteGrading.graphDefect_transvection`: its value at a transvection along a vector
  of `L`.
-/

open Module QuadraticMap LinearMap.BilinForm

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {L : Submodule ℝ V} {A B : V ≃ₗ[ℝ] V}

/-- The Maslov index, for `-ω ⊕ ω`, of `L × L`, the graph of `A` and the diagonal. -/
def graphDefect (ω : LinearMap.BilinForm ℝ V) (L : Submodule ℝ V) (A : V ≃ₗ[ℝ] V) : ℤ :=
  (diffForm ω ω).maslovIndexB (L.prod L) A.toLinearMap.graph
    (1 : V ≃ₗ[ℝ] V).toLinearMap.graph

variable [FiniteDimensional ℝ V]

/-- The defect of the identity vanishes. -/
theorem graphDefect_one : graphDefect ω L 1 = 0 :=
  maslovIndexB_self_right_of_isotropic _ _ fun p hp q hq => by
    rw [LinearMap.mem_graph_iff] at hp hq
    simp [hp, hq]

/-- Reversing the order of three Lagrangian subspaces changes the sign of their Maslov index. -/
theorem maslovIndexB_reverse (hω : ω.IsAlt) {X Y Z : Submodule ℝ V} (hX : ω.IsLagrangianB X)
    (hY : ω.IsLagrangianB Y) (hZ : ω.IsLagrangianB Z) :
    ω.maslovIndexB Z Y X = -ω.maslovIndexB X Y Z := by
  have h := maslovIndexB_cocycle hω hX hY hZ hY
  rw [maslovIndexB_self_right_of_isotropic ω X hY.1, maslovIndexB_rotate hω hY hY hZ,
    maslovIndexB_rotate hω hZ hY hY, maslovIndexB_self_right_of_isotropic ω Z hY.1] at h
  rw [maslovIndexB_rotate hω hX hZ hY]
  omega

omit [FiniteDimensional ℝ V] in
/-- The image of a Lagrangian subspace under an isometry is Lagrangian. -/
theorem isLagrangianB_map (hA : ∀ a b, ω (A a) (A b) = ω a b) (hL : ω.IsLagrangianB L) :
    ω.IsLagrangianB (L.map (A : V →ₗ[ℝ] V)) :=
  (isLagrangianB_map_equiv_iff A hA L).2 hL

/-- The index of the graph of `B` with `L × L` and `L × M` is that of `B L`, `L` and `M`. -/
theorem maslovIndexB_prod_prod_graph (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hL : ω.IsLagrangianB L) {M : Submodule ℝ V} (hM : ω.IsLagrangianB M)
    (hB : ∀ a b, ω (B a) (B b) = ω a b) :
    (diffForm ω ω).maslovIndexB (L.prod L) (L.prod M) B.toLinearMap.graph =
      ω.maslovIndexB (L.map (B : V →ₗ[ℝ] V)) L M := by
  rw [maslovIndexB_rotate (isAlt_diffForm hω hω) (isLagrangianB_graph hω hn hB)
    (hL.prod_diffForm hω hω hL) (hL.prod_diffForm hω hω hM), LinearMap.graph_eq_range_prod,
    maslovIndexB_range_prod_prod_right hL, Submodule.comap_id]

/-- **Meyer's signature against the Maslov index.**  The sum of Meyer's signature of `(A, B)` and
the Maslov index of `L`, `A L` and `A B L` is the coboundary of `graphDefect`. -/
theorem meyerFormSig_add_maslovIndexB (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hL : ω.IsLagrangianB L) (hA : ∀ a b, ω (A a) (A b) = ω a b)
    (hB : ∀ a b, ω (B a) (B b) = ω a b) :
    meyerFormSig ω A B +
        ω.maslovIndexB L (L.map (A : V →ₗ[ℝ] V))
          (L.map ((A * B : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)) =
      graphDefect ω L A + graphDefect ω L B - graphDefect ω L (A * B) := by
  set M := L.map (A.symm : V →ₗ[ℝ] V) with hMdef
  have hM : ω.IsLagrangianB M := isLagrangianB_map (apply_symm_symm hA) hL
  have hD := isAlt_diffForm hω hω
  have hAB := apply_mul_mul hA hB
  have L1 := isLagrangianB_graph hω hn (A := 1) fun _ _ => rfl
  have LA := isLagrangianB_graph hω hn hA
  have LB := isLagrangianB_graph hω hn hB
  have LAB := isLagrangianB_graph hω hn hAB
  have LP := hL.prod_diffForm hω hω hL
  have LQ := hL.prod_diffForm hω hω hM
  have hMA : M.map (A : V →ₗ[ℝ] V) = L := by
    rw [hMdef, ← Submodule.map_comp]
    ext x
    simp
  -- the translate of the three subspaces by `(u, v) ↦ (u, A v)`
  let e := (LinearEquiv.refl ℝ V).prodCongr A
  have he : (diffForm ω ω).compl₁₂ e.toLinearMap e.toLinearMap = diffForm ω ω :=
    LinearMap.ext₂ fun p q => by simp [e, hA]
  have hPQ : (L.prod M).map e.toLinearMap = L.prod L := by
    rw [show e.toLinearMap = LinearMap.id.prodMap (A : V →ₗ[ℝ] V) from rfl,
      LinearMap.prodMap, ← hMA]
    ext p
    simp only [Submodule.mem_map, Submodule.mem_prod, LinearMap.prod_apply]
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, q.2, h2, rfl⟩
    · rintro ⟨h1, y, h2, hy⟩
      exact ⟨(p.1, y), ⟨h1, h2⟩, Prod.ext rfl hy⟩
  have h₂ : (diffForm ω ω).maslovIndexB (L.prod L) (A * B).toLinearMap.graph A.toLinearMap.graph =
      (diffForm ω ω).maslovIndexB (L.prod M) B.toLinearMap.graph
        (1 : V ≃ₗ[ℝ] V).toLinearMap.graph := by
    conv_rhs => rw [← he, maslovIndexB_compl₁₂ _ _ e.bijective]
    rw [hPQ, map_graph_prodCongr, map_graph_prodCongr, mul_one]
  -- the index of `B L`, `L` and `A⁻¹ L` moved by `A`
  have h₃ : ω.maslovIndexB (L.map (B : V →ₗ[ℝ] V)) L M =
      -ω.maslovIndexB L (L.map (A : V →ₗ[ℝ] V))
        (L.map ((A * B : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)) := by
    rw [← maslovIndexB_reverse hω hL (isLagrangianB_map hA hL) (isLagrangianB_map hAB hL)]
    have h : ω.compl₁₂ (A : V →ₗ[ℝ] V) (A : V →ₗ[ℝ] V) = ω :=
      LinearMap.ext₂ fun p q => hA p q
    conv_lhs => rw [← h, maslovIndexB_compl₁₂ _ _ A.bijective, hMA, ← Submodule.map_comp]
    rfl
  have c₁ := maslovIndexB_cocycle hD LP LAB LA L1
  have c₂ := maslovIndexB_cocycle hD LP LQ LB L1
  rw [maslovIndexB_prod_prod_graph hω hn hL hM hB,
    maslovIndexB_prod_prod_graph hω hn hL hM fun _ _ => rfl, ← h₂] at c₂
  have h₀ : ω.maslovIndexB (L.map ((1 : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)) L M = 0 := by
    rw [show ((1 : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.id from rfl, Submodule.map_id,
      maslovIndexB_rotate hω hM hL hL]
    exact maslovIndexB_self_right_of_isotropic ω M hL.1
  rw [h₀, h₃] at c₂
  rw [meyerFormSig_eq_maslovIndexB hA]
  unfold graphDefect
  omega

/-- The defect of `A` is the signature of the form `u ↦ ω (A u) u` on the vectors `u` with
`A u - u` in `L`. -/
theorem graphDefect_eq_sig (hω : ω.IsAlt) (hL : ω.IsLagrangianB L) :
    graphDefect ω L A =
      Goeritz.sig ((LinearMap.BilinMap.toQuadraticMap (ω ∘ₗ (A : V →ₗ[ℝ] V))).restrict
        (L.comap ((A : V →ₗ[ℝ] V) - LinearMap.id))) := by
  set N := maslovDomain (L.prod L) A.toLinearMap.graph (1 : V ≃ₗ[ℝ] V).toLinearMap.graph
  have hmem : ∀ z : (V × V) × (V × V), z ∈ N ↔
      (z.1.1 ∈ L ∧ z.1.2 ∈ L) ∧ z.2.2 = A z.2.1 ∧ z.1.2 + z.2.2 = z.1.1 + z.2.1 := fun z => by
    simp [N, maslovDomain, LinearMap.mem_graph_iff, and_assoc]
  let g : N →ₗ[ℝ] L.comap ((A : V →ₗ[ℝ] V) - LinearMap.id) :=
    LinearMap.codRestrict _ (LinearMap.fst ℝ V V ∘ₗ LinearMap.snd ℝ (V × V) (V × V) ∘ₗ N.subtype)
      fun z => by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hmem _).1 z.2
        show A z.1.2.1 - z.1.2.1 ∈ L
        rw [← h3]
        have : z.1.2.2 - z.1.2.1 = z.1.1.1 - z.1.1.2 := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm, h4]
        exact this ▸ L.sub_mem h1 h2
  have hg : Function.Surjective g := fun u =>
    ⟨⟨((A (u : V) - u, 0), (u, A (u : V))),
      (hmem _).2 ⟨⟨u.2, L.zero_mem⟩, rfl, by simp⟩⟩, rfl⟩
  show Goeritz.sig (maslovForm (diffForm ω ω) (L.prod L) A.toLinearMap.graph
    (1 : V ≃ₗ[ℝ] V).toLinearMap.graph) = _
  rw [← Goeritz.sig_comp_of_surjective _ g hg]
  congr 1
  ext z
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hmem _).1 z.2
  have h5 : ω (A z.1.2.1 - z.1.2.1) z.1.1.1 = 0 := by
    rw [← h3]
    have : z.1.2.2 - z.1.2.1 = z.1.1.1 - z.1.1.2 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h4]
    exact this ▸ hL.1 _ (L.sub_mem h1 h2) _ h1
  have h6 : z.1.1.2 + z.1.2.2 = z.1.1.1 + z.1.2.1 := h4
  show diffForm ω ω z.1.2 (z.1.1 + z.1.2) = ω (A z.1.2.1) z.1.2.1
  rw [diffForm_apply, Prod.fst_add, Prod.snd_add, h6, h3, map_add, map_add, hω.self_eq_zero]
  rw [map_sub, LinearMap.sub_apply] at h5
  linarith

/-- The defect of a transvection along a non-zero vector of `L` is the opposite of its sign. -/
theorem graphDefect_transvection (hω : ω.IsAlt) (hn : ω.Nondegenerate) (hL : ω.IsLagrangianB L)
    {s : ℝ} {v : V} (hv : v ≠ 0) (hvL : v ∈ L) (hT : ∀ x, A x = x + (s * ω x v) • v) :
    graphDefect ω L A = -(SignType.sign s : ℤ) := by
  obtain ⟨y, hy⟩ : ∃ y, ω y v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (hn.2 v h)
  have htop : ∀ x, A x - x ∈ L := fun x => by
    rw [hT, add_sub_cancel_left]
    exact L.smul_mem _ hvL
  set U := L.comap ((A : V →ₗ[ℝ] V) - LinearMap.id)
  rw [graphDefect_eq_sig hω hL, Goeritz.sig,
    QuadraticForm.sigPos_sub_sigNeg_eq_sign_of_sq _ (ω.flip v ∘ₗ U.subtype) (-s)
      (p := ⟨(ω y v)⁻¹ • y, htop _⟩) (by simp [hy]) fun x => ?_, Left.sign_neg, SignType.coe_neg]
  show ω (A (x : V)) (x : V) = -s * (ω (x : V) v * ω (x : V) v)
  rw [hT, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω.self_eq_zero, ← hω.neg_eq (x : V) v]
  ring

end FloerTheory.AbsoluteGrading
