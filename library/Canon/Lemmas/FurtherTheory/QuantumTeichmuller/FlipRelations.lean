import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MonomialIntertwiner
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation

/-!
# The relations of the flip intertwiners

The operators of a cluster transformation are unitary, every transformation can be run backwards,
and where all edges are inner two transformations with the same ends have the same operators up to
a phase.  So the flip intertwiners satisfy, up to phases, every relation between flips and changes
of indices, in particular the relations of the square and of the pentagon.

## Main results

* `FareySet.IdealTriangulation.IsFlipChainOperator.exists_linearIsometryEquiv`: the operators are
  unitary.
* `FareySet.IdealTriangulation.exists_isFlipChainOperator`: any two triangulations are joined.
* `FareySet.IdealTriangulation.IsFlipChainOperator.exists_eq_smul`: the relations.
-/

open QuantumTeichmuller Cluster WeylSystem Relation
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace FareySet

namespace IdealTriangulation

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Fintype ι] [DecidableEq ι]
  {ħ : ℝ} {lam : C → ℝ}

/-- A flip intertwiner is unitary. -/
theorem exists_linearIsometryEquiv_flipIntertwiner {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H]
    {T T' : IdealTriangulation G p cusp ι} {W : (ι → ℝ) → H →L[ℂ] H}
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hħ : 0 < ħ) {k : ι} (hk : T.IsFlip T' k)
    {W' : (ι → ℝ) → H' →L[ℂ] H'} (hW' : T'.IsHeisenbergRepresentation ħ lam W')
    {K : H' ≃ₗᵢ[ℂ] H} (hK : T.IsMonomialIntertwiner k W W' K) :
    ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ x, flipIntertwiner hW k hk hW' hK x = U x := by
  have hu := (hW.unitaryGroup k).calculus_mem_unitary (f := fockGoncharovPhiLine ħ)
    (norm_fockGoncharovPhiLine hħ)
  refine ⟨K.trans (Unitary.linearIsometryEquiv ⟨_, hu⟩), fun x => ?_⟩
  rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
  rfl

variable {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}

/-- Transformations compose, the one that starts first acting last. -/
theorem IsFlipChainOperator.comp {w w' : List (ι ⊕ Equiv.Perm ι)}
    {T T' T'' : NondegenerateTriangulation G p cusp ι} {R : V T' →L[ℂ] V T}
    {R' : V T'' →L[ℂ] V T'} (h : IsFlipChainOperator hW w T T' R)
    (h' : IsFlipChainOperator hW w' T' T'' R') :
    IsFlipChainOperator hW (w ++ w') T T'' (R ∘L R') := by
  induction h with
  | refl T => exact h'
  | flip k hk K hK _ ih =>
    rw [ContinuousLinearMap.comp_assoc]
    exact .flip k hk K hK (ih h')
  | relabel σ hσ J hJ _ ih =>
    rw [ContinuousLinearMap.comp_assoc]
    exact .relabel σ hσ J hJ (ih h')

/-- The operator of a transformation is unitary. -/
theorem IsFlipChainOperator.exists_linearIsometryEquiv (hħ : 0 < ħ)
    {w : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G p cusp ι}
    {R : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' R) :
    ∃ U : V T' ≃ₗᵢ[ℂ] V T, ∀ x, R x = U x := by
  induction h with
  | refl T => exact ⟨LinearIsometryEquiv.refl ℂ _, fun _ => rfl⟩
  | flip k hk K hK _ ih =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨U', hU'⟩ := exists_linearIsometryEquiv_flipIntertwiner (hW _) hħ hk (hW _) hK
    exact ⟨U.trans U', fun x => (hU' _).trans (congrArg U' (hU x))⟩
  | relabel σ hσ J hJ _ ih =>
    obtain ⟨U, hU⟩ := ih
    exact ⟨U.trans J.symm, fun x => congrArg J.symm (hU x)⟩

/-- Every transformation can be run backwards. -/
theorem IsFlipChainOperator.exists_symm (hħ : ħ ≠ 0)
    {w : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G p cusp ι}
    {R : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' R) :
    ∃ (w' : List (ι ⊕ Equiv.Perm ι)) (R' : V T →L[ℂ] V T'),
      IsFlipChainOperator hW w' T' T R' := by
  induction h with
  | refl T => exact ⟨_, _, .refl T⟩
  | @flip _ A A' _ k hk K hK _ _ ih =>
    obtain ⟨w', R', h'⟩ := ih
    obtain ⟨K', hK', -⟩ := exists_isMonomialIntertwiner hħ A'.2 A.2 hk.symm (hW A') (hW A)
    exact ⟨_, _, h'.comp (.flip k hk.symm K' hK' (.refl A))⟩
  | @relabel _ A A' _ σ hσ J hJ _ _ ih =>
    obtain ⟨w', R', h'⟩ := ih
    refine ⟨_, _, h'.comp (.relabel σ⁻¹ ?_ J.symm (fun i t x => ?_) (.refl A))⟩
    · rw [hσ, reindex_reindex, mul_inv_cancel, reindex_one]
    · refine J.injective ?_
      rw [J.apply_symm_apply]
      have := hJ (σ.symm i) t (J.symm x)
      rw [J.apply_symm_apply, σ.apply_symm_apply] at this
      exact this.symm

omit [∀ T, CompleteSpace (V T)] in
/-- Where all edges are inner, the central character of one family of representations gives
compatible characters and models at all triangulations. -/
theorem exists_characterSystems (hħ : ħ ≠ 0)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T₀ : NondegenerateTriangulation G p cusp ι) :
    ∃ (N : ℕ) (θ : IdealTriangulation G p cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ)
      (W₀ : IdealTriangulation G p cusp ι → (ι → ℝ) →
        Schrodinger.L2 (Fin N) →L[ℂ] Schrodinger.L2 (Fin N)),
      (∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W₀ T)) ∧
      (∀ T : NondegenerateTriangulation G p cusp ι,
        IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T)) ∧
      (∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
        θ T' r = θ T (monomialMap T.signedAdjacency i r)) ∧
      (∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
        θ (T.reindex α) (r ∘ α) = θ T r) ∧
      ∀ φ : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        ∀ T, ∀ r ∈ formRadical T.signedAdjacency, θ (φ • T) r = θ T r := by
  have := T₀.1.isFareyAction
  have := T₀.1.finite_quotient_orbitRel
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel G C))
  have hc := existsUnique_mem_orbit_out (G := G) (C := C)
  obtain ⟨θ, hθ, hθ', hθN, hφ⟩ :=
    exists_centralCharacter T₀.2 (hin T₀.1) hc lam fun a d => (hW T₀).map_smul a d
  have hdim := finrank_formRadical T₀.2 (hin T₀.1) hc
  obtain ⟨N, -, hN, -⟩ := exists_irreducible ((hW T₀).weylSystem T₀.2).alt 0
  have hker : LinearMap.ker (xForm ħ T₀.1.signedAdjacency fun _ => 1) =
      formRadical T₀.1.signedAdjacency := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.ext_iff, ← forall_xForm_eq_zero_iff hħ]
    rfl
  rw [hker, hdim, Module.finrank_fintype_fun_eq_card] at hN
  choose W₀ hW₀ using fun T : IdealTriangulation G p cusp ι =>
    exists_isCharacterSystem T.signedAdjacency_apply_eq_neg (θ T) hħ (N := N) (by rw [hdim, hN])
  exact ⟨N, θ, W₀, hW₀, fun T => (hW T).isCharacterSystem T.2 (hθN T.1 T.2), hθ, hθ',
    hφ⟩

/-- **The relations of flips.**  Two transformations with the same ends have the same operators, up
to a phase. -/
theorem IsFlipChainOperator.exists_eq_smul (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    {w w' : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G p cusp ι}
    {R R' : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' R)
    (h' : IsFlipChainOperator hW w' T T' R') : ∃ z : Circle, R' = (z : ℂ) • R := by
  have := T.1.isFareyAction
  obtain ⟨N, θ, W₀, hW₀, hWθ, hθ, hθ', hφ⟩ := exists_characterSystems hħ.ne' hW hin T
  obtain ⟨P, -, -, hval⟩ := exists_symmetryOperators hħ hW hWθ hW₀ hθ hθ' hφ hin T
  obtain ⟨v, S, hS⟩ := h.exists_symm hħ.ne'
  obtain ⟨U, hU⟩ := hS.exists_linearIsometryEquiv hħ
  have hT1 : T.1 = ((1 : orderNormalizer G C) • T.1).reindex 1 := by rw [one_smul, reindex_one]
  obtain ⟨a, ha⟩ := (hval 1 fun _ => rfl).2 T 1 (LinearIsometryEquiv.refl ℂ _) _ _ hT1
    (h.comp hS) fun _ _ _ => rfl
  obtain ⟨b, hb⟩ := (hval 1 fun _ => rfl).2 T 1 (LinearIsometryEquiv.refl ℂ _) _ _ hT1
    (h'.comp hS) fun _ _ _ => rfl
  refine ⟨b⁻¹ * a, ContinuousLinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := U.surjective y
  have e : (b : ℂ) • R' (S x) = (a : ℂ) • R (S x) := (hb x).symm.trans (ha x)
  rw [hU] at e
  show R' (U x) = ((b⁻¹ * a : Circle) : ℂ) • R (U x)
  rw [Circle.coe_mul, mul_smul, ← e, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    one_smul]

/-- Any two triangulations are joined by a transformation. -/
theorem exists_isFlipChainOperator (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T T' : NondegenerateTriangulation G p cusp ι) :
    ∃ (w : List (ι ⊕ Equiv.Perm ι)) (R : V T' →L[ℂ] V T), IsFlipChainOperator hW w T T' R := by
  have := T.1.isFareyAction
  obtain ⟨N, θ, W₀, -, hWθ, -, hθ', hφ⟩ := exists_characterSystems hħ.ne' hW hin T
  obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T.1 T'.1 (hin T.1)
    (isNondegenerate_iff.1 T.2) (isNondegenerate_iff.1 T'.2)
  suffices ∀ A : IdealTriangulation G p cusp ι, ReflTransGen
      (fun A B : IdealTriangulation G p cusp ι => (∃ i, A.IsFlip B i) ∧
        (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0) A (T'.1.reindex σ) →
      ∀ hA : A.IsNondegenerate, ∃ w R, IsFlipChainOperator hW w ⟨A, hA⟩ T' R from this T.1 hσ T.2
  intro A hA
  induction hA using ReflTransGen.head_induction_on with
  | refl =>
    intro hA
    have e : T'.1 = ((1 : orderNormalizer G C) • T'.1.reindex σ).reindex σ⁻¹ := by
      rw [one_smul, reindex_reindex, mul_inv_cancel, reindex_one]
    obtain ⟨J, hJ, -⟩ := exists_transport hħ hWθ hθ' (hφ 1 fun _ => rfl)
      (T := ⟨T'.1.reindex σ, hA⟩) (T' := T') e
    exact ⟨_, _, .relabel σ⁻¹ (by rwa [one_smul] at e) J hJ (.refl T')⟩
  | @head A B hAB _ ih =>
    intro hA
    obtain ⟨⟨k, hk⟩, -, hB⟩ := hAB
    obtain ⟨w, R, hR⟩ := ih (isNondegenerate_iff.2 hB)
    obtain ⟨K, hK, -⟩ := exists_isMonomialIntertwiner hħ.ne' hA (isNondegenerate_iff.2 hB) hk
      (hW ⟨A, hA⟩) (hW ⟨B, isNondegenerate_iff.2 hB⟩)
    exact ⟨_, _, .flip k hk K hK hR⟩

/-- Two flips at edges with no corner between them make no self-folded triangle if neither of them
does alone. -/
theorem IsFlip.isNondegenerate_of_square {T T₁ T₂ T₃ : IdealTriangulation G p cusp ι} {k l : ι}
    (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ l) (h₁₃ : T₁.IsFlip T₃ l) (hkl : k ≠ l)
    (h : T.cornerCount k l = 0) (h' : T.cornerCount l k = 0) (hT : T.IsNondegenerate)
    (hT₁ : T₁.IsNondegenerate) (hT₂ : T₂.IsNondegenerate) : T₃.IsNondegenerate := by
  have := T.isFareyAction
  rw [isNondegenerate_iff] at *
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := h₂.exists_square
  have e := hq.cornerCount_left hi ha hc k
  have e' := hq.cornerCount_right hi hb hd k
  -- the edge `k` is no side of the square of `l`, which is a square of `T₁` too
  have hne : k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by grind
  have hi₁ := (h₁.2 _ l hkl.symm).1 hi
  have ha₁ := (h₁.2 _ a hne.1.symm).1 ha
  have hb₁ := (h₁.2 _ b hne.2.1.symm).1 hb
  have hc₁ := (h₁.2 _ c hne.2.2.1.symm).1 hc
  have hd₁ := (h₁.2 _ d hne.2.2.2.symm).1 hd
  have s₂ := h₂.sum_cornerCount_self hq hi ha hb hc hd
  have s₃ := h₁₃.sum_cornerCount_self ⟨hq.1, hq.2.1, T₁.isEdge_of_label_eq_some ha₁,
    T₁.isEdge_of_label_eq_some hb₁, T₁.isEdge_of_label_eq_some hc₁,
    T₁.isEdge_of_label_eq_some hd₁, T₁.isEdge_of_label_eq_some hi₁⟩ hi₁ ha₁ hb₁ hc₁ hd₁
  simp only [hT, hT₁, hT₂, Finset.sum_const_zero] at s₂ s₃
  rw [← s₂] at s₃
  exact fun i => Finset.sum_eq_zero_iff.1 (Nat.add_right_cancel s₃) i (Finset.mem_univ i)

end IdealTriangulation

end FareySet
