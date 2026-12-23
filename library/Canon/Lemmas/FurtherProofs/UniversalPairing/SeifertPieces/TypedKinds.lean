/-
Finitely many kinds of pieces know the invariants of the Seifert vertices of a tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.SeifertVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeKinds

/-!
# Finitely many typed kinds

Pieces of any number of kinds know the invariants of the Seifert vertices of a tree.  A group acts
on the tree with finitely many orbits, so finitely many of these kinds suffice.

## Main results

* `UniversalPairing.HasTypedPiece.smul`: the vertices of one orbit.
* `UniversalPairing.HasTypedPiece.exists_finite`: finitely many kinds.
-/

open Function MulAction LowDimensionalTopology LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {Λ : Type*} {O Q : Λ → Type} {C : Type} {P P' : Λ → Type} {X Y W W' : Type} {V V' : Type*}
  [Group X] [Group Y] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)] [MulAction X V] [MulAction Y V'] {A : PieceMarking O Q C X W P}
  {B : PieceMarking O Q C Y W' P'} {T : SimpleGraph V} {T' : SimpleGraph V'} {R : Set V}
  {R' : Set V'} {ν : V → W} {ν' : V' → W'} {v : V'}

/-- Fewer vertices of the first tree. -/
theorem HasTypedPiece.mono (h : HasTypedPiece A B T T' R ν ν' v) {R₁ : Set V} (hR : R₁ ⊆ R) :
    HasTypedPiece A B T T' R₁ ν ν' v := by
  obtain ⟨l, o, q, q', ε, g, r, α, β, hl, h⟩ := h
  exact ⟨l, o, q, q', ε, g, r, α, β, fun v hv => hl v (hR hv), h⟩

/-- The vertices of an orbit have pieces of the same kinds. -/
theorem HasTypedPiece.smul (h : HasTypedPiece A B T T' R ν ν' v)
    (hadj : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b)) {y : Y}
    (hν : ν' (y • v) = y • ν' v) : HasTypedPiece A B T T' R ν ν' (y • v) := by
  obtain ⟨l, o, q, q', ε, g, r, α, β, hl, p, n, e, a, m, s, k, hL, ha, hp, h1, h2⟩ := h
  let f : stabilizer Y v ≃* stabilizer Y (y • v) := stabilizerEquivStabilizer rfl
  have hf : ∀ x, (f x : Y) = y * x * y⁻¹ := stabilizerEquivStabilizer_apply rfl
  have hf' : ∀ x, (f.symm x : Y) = y⁻¹ * x * y := fun x =>
    (stabilizerEquivStabilizer_symm_apply rfl x).trans (by simp)
  refine ⟨l, o, q, q', ε, g, r, α, β, hl, y • p, n, f.symm.trans e, fun i => y • a i, m, s, k, hL,
    ⟨fun i => hadj y (ha.adj i), fun i x => ?_, fun i i' x hx =>
      ha.eq_of_smul_eq i i' (f.symm x) ?_, fun w hw => ?_⟩, by rw [B.op_smul, hp, hν], ?_, ?_⟩
  · rw [MulEquiv.trans_apply, ← ha.smul_eq_iff, hf', mul_smul, mul_smul, inv_smul_eq_iff]
  · rw [hf', mul_smul, mul_smul, hx, inv_smul_smul]
  · obtain ⟨i, x, hx⟩ := ha.exists_smul_eq (y⁻¹ • w) (by
      have := hadj y⁻¹ hw
      rwa [inv_smul_smul] at this)
    exact ⟨i, f x, by rw [hf, mul_smul, mul_smul, inv_smul_smul, hx, smul_inv_smul]⟩
  · rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, hf, h1, B.val_smul]
  · rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, hf, h2, B.val_smul]

/-- **Finitely many kinds know the invariants of the vertices**, and so does every larger family of
kinds. -/
theorem HasTypedPiece.exists_finite [Finite (orbitRel.Quotient Y V')]
    (hadj : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hν : IsVertexMark Y R' ν') : ∃ t : Set Λ, t.Finite ∧ ∀ {κ : Type} (k : κ → Λ),
      t ⊆ Set.range k → ∀ v ∈ R', HasTypedPiece A B T T' R ν ν' v →
        HasTypedPiece (A.comp k) (B.comp k) T T' R ν ν' v := by
  obtain ⟨t, ht, htD⟩ := exists_finite_kinds (X := Y) (D := V') (R := fun v l => v ∈ R' ∧
      HasTypedPiece (A.comp fun _ : Unit => l) (B.comp fun _ : Unit => l) T T' R ν ν' v)
    (fun y v l hv => ⟨hν.smul_mem y hv.1, hv.2.smul hadj (hν.map_smul y hv.1)⟩)
    (Set.finite_range fun q : orbitRel.Quotient Y V' => q.out)
  refine ⟨t, ht, fun {κ} k hk v hv ⟨l, hl⟩ => ?_⟩
  obtain ⟨l', hlt, -, _, hl'⟩ := htD v
    ((orbitRel_apply.1 (Quotient.mk_out (s := orbitRel Y V') v)).imp fun x hx => ⟨_, hx.symm⟩)
    ⟨l, hv, (), hl⟩
  obtain ⟨i, rfl⟩ := hk hlt
  exact ⟨i, hl'⟩

end UniversalPairing
