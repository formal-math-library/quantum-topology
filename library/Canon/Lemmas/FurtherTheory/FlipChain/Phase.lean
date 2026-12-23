import Canon.Lemmas.FareySet.FlipCommute
import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.QuantumTeichmuller.Projective.MappingClasses
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation

/-!
# The operators of two chains of flips agree up to a phase

On a punctured surface the operator of a chain of flips and changes of indices depends, up to a
scalar of modulus one, on the two triangulations at its ends alone. In particular the operator of
a closed chain is a scalar, and flips at two edges without a common triangle commute up to one.

## Main results

* `FurtherTheory.exists_isMonomialIntertwiner`: every flip has a monomial intertwiner, unique up
  to a phase.
* `FurtherTheory.exists_phase_of_isFlipChainOperator`: two chains with the same ends.
* `FurtherTheory.exists_eq_smul_id_of_isFlipChainOperator`: a closed chain, such as a pentagon.
* `FurtherTheory.exists_phase_rectangle`: the rectangle relation.
-/

noncomputable section

open FareySet FareySet.IdealTriangulation QuantumTeichmuller Relation
open Complex (fockGoncharovPhiLine)

namespace FurtherTheory

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ι₀ : S → Sbar} {g n : ℕ} {ħ : ℝ} {lam : C → ℝ}
  {V : NondegenerateTriangulation G π cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)]
  {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

omit [Fintype ι] [DecidableEq ι] in
/-- Every edge of a triangulation of a punctured surface is inner. -/
private theorem isInnerEdge_of_isPuncturedSurface (hS : Surface.IsPuncturedSurface ι₀ g n)
    (T : IdealTriangulation G π cusp ι) (i : ι) : T.IsInnerEdge i := by
  have := hS.1.t2Space
  have := hS.2.1.isEmbedding.t2Space
  exact T.isInnerEdge_of_isOfType hS.isOfType i

/-- The characters and irreducible models at all triangulations of a punctured surface. -/
private theorem exists_characterSystems (hS : Surface.IsPuncturedSurface ι₀ g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (hħ : 0 < ħ) (hlam : ∀ (a : G) (c : C), lam (a • c) = lam c)
    (hW : ∀ T : NondegenerateTriangulation G π cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (T₀ : NondegenerateTriangulation G π cusp ι) :
    ∃ (θ : IdealTriangulation G π cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ)
      (W₀ : IdealTriangulation G π cusp ι → (ι → ℝ) →
        Schrodinger.L2 (Fin (3 * g + n - 3)) →L[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3))),
      (∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W₀ T)) ∧
      (∀ T : NondegenerateTriangulation G π cusp ι,
        IsCharacterSystem ħ T.1.signedAdjacency (θ T.1) (W T)) ∧
      (∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
        θ T' r = θ T (monomialMap T.signedAdjacency i r)) ∧
      (∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
        θ (T.reindex α) (r ∘ α) = θ T r) ∧
      ∀ φ : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        ∀ T, ∀ r ∈ formRadical T.signedAdjacency, θ (φ • T) r = θ T r := by
  have := hS.1.t2Space
  have := hS.2.1.isEmbedding.t2Space
  have hinner := isInnerEdge_of_isPuncturedSurface (G := G) (π := π) (cusp := cusp) (ι := ι) hS
  have := T₀.1.isFareyAction
  obtain ⟨c, hc⟩ := T₀.1.exists_puncture_representatives hS
  have : Nonempty C := ⟨c ⟨0, hn⟩⟩
  obtain ⟨θ, hθ, hθ', hθN, hφ⟩ := exists_centralCharacter T₀.2 (hinner T₀.1) hc lam hlam
  choose W₀ hW₀ using fun T : IdealTriangulation G π cusp ι =>
    exists_isCharacterSystem T.signedAdjacency_apply_eq_neg (θ T) hħ.ne'
      (N := 3 * g + n - 3) (by
        rw [finrank_formRadical T₀.2 (hinner T₀.1) hc, Fintype.card_fin]
        have := T₀.1.card_edges_add_six_of_isOfType hS.isOfType
        rw [Nat.card_eq_fintype_card] at this
        omega)
  exact ⟨θ, W₀, hW₀, fun T =>
    (hW T).isCharacterSystem T.2 (hθN T.1 T.2), hθ, hθ', hφ⟩

variable [∀ T, CompleteSpace (V T)]

/-- **The monomial part of a flip exists**, and it is unique up to a phase. -/
theorem exists_isMonomialIntertwiner (hS : Surface.IsPuncturedSurface ι₀ g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (hħ : 0 < ħ) (hlam : ∀ (a : G) (c : C), lam (a • c) = lam c)
    (hW : ∀ T : NondegenerateTriangulation G π cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G π cusp ι} {k : ι} (hk : T.1.IsFlip T'.1 k) :
    ∃ K : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K ∧
      ∀ K₂ : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K₂ →
        ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K x := by
  obtain ⟨θ, -, -, hWθ, hθ, -⟩ := exists_characterSystems hS hn hgn hħ hlam hW T
  exact exists_monomialIntertwiner hħ hWθ hθ hk

/-- The operators of two chains compose to one of the joined chain. -/
theorem isFlipChainOperator_comp {hW : ∀ T : NondegenerateTriangulation G π cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)} {w w' : List (ι ⊕ Equiv.Perm ι)}
    {T T' T'' : NondegenerateTriangulation G π cusp ι} {R : V T' →L[ℂ] V T}
    {R' : V T'' →L[ℂ] V T'} (h : IsFlipChainOperator hW w T T' R)
    (h' : IsFlipChainOperator hW w' T' T'' R') :
    IsFlipChainOperator hW (w ++ w') T T'' (R ∘L R') := by
  induction h with
  | refl T => exact h'
  | flip k hk K hK _ ih => exact .flip k hk K hK (ih h')
  | relabel σ hσ J hJ _ ih => exact .relabel σ hσ J hJ (ih h')

/-- The operator of a chain is onto. -/
theorem surjective_of_isFlipChainOperator (hħ : 0 < ħ)
    {hW : ∀ T : NondegenerateTriangulation G π cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)} {w : List (ι ⊕ Equiv.Perm ι)}
    {T T' : NondegenerateTriangulation G π cusp ι} {R : V T' →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T' R) : Function.Surjective R := by
  induction h with
  | refl T => exact Function.surjective_id
  | @flip _ T _ _ k hk K hK R _ ih =>
    have hu := ((hW T).unitaryGroup k).calculus_mem_unitary (f := fockGoncharovPhiLine ħ)
      (norm_fockGoncharovPhiLine hħ)
    intro y
    obtain ⟨x, hx⟩ := (Unitary.linearIsometryEquiv ⟨_, hu⟩).surjective y
    obtain ⟨x, rfl⟩ := K.surjective x
    obtain ⟨x, rfl⟩ := ih x
    refine ⟨x, ?_⟩
    rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
    exact hx
  | relabel σ hσ J hJ _ ih =>
    intro y
    obtain ⟨x, hx⟩ := J.symm.surjective y
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x, hx⟩

/-- **Two chains with the same ends** have the same operator up to a phase. -/
theorem exists_phase_of_isFlipChainOperator (hS : Surface.IsPuncturedSurface ι₀ g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (hħ : 0 < ħ) (hlam : ∀ (a : G) (c : C), lam (a • c) = lam c)
    (hW : ∀ T : NondegenerateTriangulation G π cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {w w' : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G π cusp ι}
    {R R' : V T' →L[ℂ] V T} (hR : IsFlipChainOperator hW w T T' R)
    (hR' : IsFlipChainOperator hW w' T T' R') : ∃ z : Circle, R' = (z : ℂ) • R := by
  have := T.1.isFareyAction
  have hinner := isInnerEdge_of_isPuncturedSurface (G := G) (π := π) (cusp := cusp) (ι := ι) hS
  obtain ⟨θ, W₀, hW₀, hWθ, hθ, hθ', hφ⟩ := exists_characterSystems hS hn hgn hħ hlam hW T
  obtain ⟨P, -, -, hval⟩ :=
    exists_symmetryOperators hħ hW hWθ hW₀ hθ hθ' hφ hinner T
  have h1 : ∀ d, lam (((1 : orderNormalizer G C) : Equiv.Perm C) d) = lam d := fun _ => rfl
  -- a chain back to `T`, up to the indices
  obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T'.1 T.1 (hinner T'.1)
    (isNondegenerate_iff.1 T'.2) (isNondegenerate_iff.1 T.2)
  let U : NondegenerateTriangulation G π cusp ι := ⟨T.1.reindex σ, T.2.reindex σ⟩
  have hback : ∀ A : IdealTriangulation G π cusp ι, ReflTransGen
      (fun A B : IdealTriangulation G π cusp ι => (∃ i, A.IsFlip B i) ∧
        (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0) A U.1 →
      ∀ hA : A.IsNondegenerate, ∃ w Q, IsFlipChainOperator hW w ⟨A, hA⟩ U Q := by
    intro A hA
    induction hA using ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨_, _, .refl U⟩
    | @head A B hAB _ ih =>
      intro hA
      obtain ⟨⟨k, hk⟩, -, hB⟩ := hAB
      obtain ⟨w, Q, hQ⟩ := ih (isNondegenerate_iff.2 hB)
      obtain ⟨K, hK, -⟩ := exists_monomialIntertwiner hħ hWθ hθ
        (T := ⟨A, hA⟩) (T' := ⟨B, isNondegenerate_iff.2 hB⟩) (k := k) hk
      exact ⟨_, _, .flip k hk K hK hQ⟩
  obtain ⟨v, Q, hQ⟩ := hback T'.1 hσ T'.2
  obtain ⟨J, hJ, -⟩ := exists_transport hħ hWθ hθ' (hφ 1 h1) (T := T) (T' := U) (σ := σ)
    (by rw [one_smul])
  obtain ⟨z, hz⟩ := (hval 1 h1).2 U σ J _ _ (by rw [one_smul]) (isFlipChainOperator_comp hR hQ) hJ
  obtain ⟨z', hz'⟩ := (hval 1 h1).2 U σ J _ _ (by rw [one_smul])
    (isFlipChainOperator_comp hR' hQ) hJ
  refine ⟨z'⁻¹ * z, ContinuousLinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_of_isFlipChainOperator hħ hQ y
  obtain ⟨x, rfl⟩ := J.surjective x
  have h := (hz x).symm.trans (hz' x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
  rw [smul_apply, Circle.coe_mul, mul_smul, h, smul_smul, ← Circle.coe_mul,
    inv_mul_cancel, Circle.coe_one, one_smul]

/-- The operator of a closed chain is a scalar of modulus one. -/
theorem exists_eq_smul_id_of_isFlipChainOperator (hS : Surface.IsPuncturedSurface ι₀ g n)
    (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) (hħ : 0 < ħ) (hlam : ∀ (a : G) (c : C), lam (a • c) = lam c)
    (hW : ∀ T : NondegenerateTriangulation G π cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {w : List (ι ⊕ Equiv.Perm ι)} {T : NondegenerateTriangulation G π cusp ι} {R : V T →L[ℂ] V T}
    (hR : IsFlipChainOperator hW w T T R) :
    ∃ z : Circle, R = (z : ℂ) • ContinuousLinearMap.id ℂ (V T) :=
  exists_phase_of_isFlipChainOperator hS hn hgn hħ hlam hW (.refl T) hR

omit [DecidableEq ι] in
/-- If flips at two edges without a common triangle give no self-folded triangle, neither do both
flips together. -/
theorem isNondegenerate_of_isFlip_of_isFlip {T Ti Tj U : IdealTriangulation G π cusp ι} {i j : ι}
    (hT : Ti.IsNondegenerate) (hT' : Tj.IsNondegenerate) (hi : T.IsFlip Ti i) (hj : T.IsFlip Tj j)
    (hij : i ≠ j) (h0 : T.cornerCount i j = 0) (h0' : T.cornerCount j i = 0) (hU : Ti.IsFlip U j) :
    U.IsNondegenerate := by
  classical
  have := T.isFareyAction
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hk, -, ⟨ha, hb, hc, hd⟩, -⟩ := hj.exists_square
  -- no side of the square of `j` is a lift of `i`
  have r := hq.cornerCount_right hk hb hd i
  have l := hq.cornerCount_left hk ha hc i
  rw [h0] at r
  rw [h0'] at l
  have hia : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by grind
  -- so it is a square of `Ti`, with the same indices
  have ha' := (hi.2 _ a hia.1.symm).mp ha
  have hb' := (hi.2 _ b hia.2.1.symm).mp hb
  have hc' := (hi.2 _ c hia.2.2.1.symm).mp hc
  have hd' := (hi.2 _ d hia.2.2.2.symm).mp hd
  have hk' := (hi.2 _ j hij.symm).mp hk
  have hq' : Ti.IsLiftedSquare v₁ v₂ v₃ v₄ :=
    ⟨hq.1, hq.2.1, Ti.isEdge_of_label_eq_some ha', Ti.isEdge_of_label_eq_some hb',
      Ti.isEdge_of_label_eq_some hc', Ti.isEdge_of_label_eq_some hd',
      Ti.isEdge_of_label_eq_some hk'⟩
  have h1 := hj.sum_cornerCount_self hq hk ha hb hc hd
  have h2 := hU.sum_cornerCount_self hq' hk' ha' hb' hc' hd'
  rw [isNondegenerate_iff] at hT hT' ⊢
  simp only [hT, hT', Finset.sum_const_zero, zero_add] at h1 h2
  intro l
  have h3 : ∑ j, U.cornerCount j j = 0 := by omega
  exact Finset.sum_eq_zero_iff.1 h3 l (Finset.mem_univ l)

/-- **The rectangle relation**: flips at two edges `i ≠ j` without a common triangle can be done in
either order, and the operators of the two chains agree up to a phase. -/
theorem exists_phase_rectangle (hS : Surface.IsPuncturedSurface ι₀ g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) (hħ : 0 < ħ) (hlam : ∀ (a : G) (c : C), lam (a • c) = lam c)
    (hW : ∀ T : NondegenerateTriangulation G π cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T Ti Tj : NondegenerateTriangulation G π cusp ι} {i j : ι} (hi : T.1.IsFlip Ti.1 i)
    (hj : T.1.IsFlip Tj.1 j) (hij : i ≠ j) (h0 : T.1.cornerCount i j = 0)
    (h0' : T.1.cornerCount j i = 0) :
    ∃ (U : NondegenerateTriangulation G π cusp ι) (R R' : V U →L[ℂ] V T),
      IsFlipChainOperator hW [Sum.inl i, Sum.inl j] T U R ∧
      IsFlipChainOperator hW [Sum.inl j, Sum.inl i] T U R' ∧
        ∃ z : Circle, R' = (z : ℂ) • R := by
  have := T.1.isFareyAction
  obtain ⟨U, hU', hU⟩ := IsFlip.exists_isFlip_of_cornerCount_eq_zero
    (fun U k _ _ _ _ hq hk h₁ h₂ h₃ h₄ => (hq.exists_isFlip hk h₁ h₂ h₃ h₄).imp fun _ h => h.1)
    hi hj hij h0 h0'
  let U' : NondegenerateTriangulation G π cusp ι :=
    ⟨U, isNondegenerate_of_isFlip_of_isFlip Ti.2 Tj.2 hi hj hij h0 h0' hU⟩
  have key : ∀ {A B : NondegenerateTriangulation G π cusp ι} {k : ι}, A.1.IsFlip B.1 k →
      ∃ K : V B ≃ₗᵢ[ℂ] V A, A.1.IsMonomialIntertwiner k (W A) (W B) K := fun h =>
    (exists_isMonomialIntertwiner hS hn hgn hħ hlam hW h).imp fun _ h => h.1
  obtain ⟨K₁, h₁⟩ := key hi
  obtain ⟨K₂, h₂⟩ := key (B := U') hU
  obtain ⟨K₃, h₃⟩ := key hj
  obtain ⟨K₄, h₄⟩ := key (B := U') hU'
  have hR := IsFlipChainOperator.flip (hW := hW) i hi K₁ h₁ (.flip j hU K₂ h₂ (.refl U'))
  have hR' := IsFlipChainOperator.flip (hW := hW) j hj K₃ h₃ (.flip i hU' K₄ h₄ (.refl U'))
  exact ⟨U', _, _, hR, hR', exists_phase_of_isFlipChainOperator hS hn hgn hħ hlam hW hR hR'⟩

end FurtherTheory
