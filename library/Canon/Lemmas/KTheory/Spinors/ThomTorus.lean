/-
The Thom class of the Lie algebra restricted to the maximal torus.
-/
import Canon.Lemmas.KTheory.Spinors.GradedSymbol
import Canon.Lemmas.KTheory.Spinors.TorusForm

/-!
# The Thom class on the maximal torus

Let a group `K` map to the maximal torus.  On the fixed space `𝔱 × ℝ^d` the symbol of spinors of
`𝔤 × ℝ^d` has, over `K`, the exterior product of the Bott class with the alternating sum
`± ∑ sign(s) e^(ρ - roots of s)`, which is `± e^ρ ∏ (1 - e^(-α))` over the positive roots.

## Main results

* `KTheory.Spinors.thomTorusVector`: the fixed space in `𝔤 × ℝ^d`.
* `KTheory.Spinors.isProperSymbol_torus`: the restricted symbol.
* `KTheory.Spinors.symbolClass_eq_alternating_sum`: the class of a symbol in a basis of signs.
* `KTheory.Spinors.exists_symbolClass_torus`: its class for the Lie algebra.
-/

noncomputable section

open Filter Matrix Topology LieStrata
open scoped Matrix.Norms.L2Operator Kronecker

namespace KTheory.Spinors

section Sum

variable {J F : Type*} [Fintype J] [DecidableEq J] [Fintype F] [DecidableEq F]
  (p : J → Prop) [DecidablePred p] (r : F → Prop) [DecidablePred r]

/-- The even and the odd pairs of two index types with a parity. -/
def partsEquiv :
    (({j // p j} × {s // r s}) ⊕ ({j // ¬p j} × {s // ¬r s})) ⊕
      (({j // ¬p j} × {s // r s}) ⊕ ({j // p j} × {s // ¬r s})) ≃ J × F :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumCongr
      ((Equiv.sumProdDistrib _ _ _).symm.trans
        ((Equiv.sumCompl p).prodCongr (Equiv.refl {s // r s})))
      (((Equiv.sumComm _ _).trans (Equiv.sumProdDistrib _ _ _).symm).trans
        ((Equiv.sumCompl p).prodCongr (Equiv.refl {s // ¬r s})))).trans
      ((Equiv.prodSumDistrib J _ _).symm.trans
        ((Equiv.refl J).prodCongr (Equiv.sumCompl r))))

omit [Fintype J] [DecidableEq J] [Fintype F] [DecidableEq F] in
/-- The pair of an index of a part. -/
theorem partsEquiv_apply :
    (∀ a, partsEquiv p r (Sum.inl (Sum.inl a)) = ((a.1 : J), (a.2 : F))) ∧
      (∀ a, partsEquiv p r (Sum.inl (Sum.inr a)) = ((a.1 : J), (a.2 : F))) ∧
      (∀ a, partsEquiv p r (Sum.inr (Sum.inl a)) = ((a.1 : J), (a.2 : F))) ∧
      ∀ a, partsEquiv p r (Sum.inr (Sum.inr a)) = ((a.1 : J), (a.2 : F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a <;> simp [partsEquiv, Equiv.sumSumSumComm]

omit [Fintype J] [DecidableEq J] [Fintype F] in
/-- A self-adjoint matrix exchanging the two parts, tensor one, in the sorted pairs. -/
theorem submatrix_partsEquiv_kronecker (γ : Matrix J J ℂ)
    (hodd : ∀ i j, (p i ↔ p j) → γ i j = 0) (hγ : γᴴ = γ) :
    (γ ⊗ₖ (1 : Matrix F F ℂ)).submatrix (partsEquiv p r) (partsEquiv p r) = fromBlocks 0
      (fromBlocks (γ.submatrix (Subtype.val : {j // ¬p j} → J) (Subtype.val : {j // p j} → J) ⊗ₖ
          (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
        ((γ.submatrix (Subtype.val : {j // ¬p j} → J) (Subtype.val : {j // p j} → J))ᴴ ⊗ₖ
          (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ)))ᴴ
      (fromBlocks (γ.submatrix (Subtype.val : {j // ¬p j} → J) (Subtype.val : {j // p j} → J) ⊗ₖ
          (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
        ((γ.submatrix (Subtype.val : {j // ¬p j} → J) (Subtype.val : {j // p j} → J))ᴴ ⊗ₖ
          (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ))) 0 := by
  obtain ⟨g₁, g₂, g₃, g₄⟩ := partsEquiv_apply p r
  have he : ∀ i j : {j // p j}, γ i j = 0 := fun i j => hodd _ _ (iff_of_true i.2 j.2)
  have ho : ∀ i j : {j // ¬p j}, γ i j = 0 := fun i j => hodd _ _ (iff_of_false i.2 j.2)
  have hc : ∀ i j, starRingEnd ℂ (γ i j) = γ j i := fun i j => congrFun (congrFun hγ j) i
  have hn : ∀ (s : {s // r s}) (t : {s // ¬r s}), (s : F) ≠ (t : F) := fun s t h => t.2 (h ▸ s.2)
  have hn' : ∀ (t : {s // ¬r s}) (s : {s // r s}), (t : F) ≠ (s : F) := fun t s => (hn s t).symm
  ext a b
  rcases a with (⟨i, s⟩ | ⟨i, s⟩) | (⟨i, s⟩ | ⟨i, s⟩) <;>
    rcases b with (⟨j, t⟩ | ⟨j, t⟩) | (⟨j, t⟩ | ⟨j, t⟩) <;>
    simp [g₁, g₂, g₃, g₄, he, ho, hc, hn, hn', one_apply, Subtype.ext_iff, eq_comm] <;>
    split_ifs <;> simp [hc]

end Sum

section General

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)
  {K : Type*} [Group K] [TopologicalSpace K] {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] {k : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

/-- **The class of a symbol in a basis of signs.**  If on the image of `v` spinors are the
standard spinors of coordinates `e` tensor a basis `F` of signs, on which a group acts by
characters, then the symbol has the exterior product of the Bott class with the alternating sum
of the characters. -/
theorem symbolClass_eq_alternating_sum (ψ : K →* G) (v : W → V) (e : W ≃L[ℝ] (Fin (2 * k) → ℝ))
    (hq : ∀ x, q (v x) = e x ⬝ᵥ e x)
    (hs : IsProperSymbol (X := WithTrivialAction K W) (S.evenRep.comp ψ) (S.oddRep.comp ψ)
      (fun x => S.halfClifford (v x.out)) fun x => q (v x.out))
    (ε : F → ℤˣ) (χ : F → (K →* ℂ)) (hχ : ∀ s, Continuous (χ s))
    {U : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ k) × F) ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hcl : ∀ x, S.clifford (v x) * U = U * (complexGamma k (e x) ⊗ₖ 1))
    (hE : (S.evenProj - S.oddProj) * U =
      U * (spinorGrading k ⊗ₖ diagonal fun s => ((ε s : ℤ) : ℂ)))
    (hrep : ∀ g, S.rep (ψ g) * U = U * diagonal fun i => χ i.2 g)
    (h₁ : Continuous (S.evenRep.comp ψ)) (h₂ : Continuous (S.oddRep.comp ψ)) :
    hs.symbolClass h₁ h₂ = exteriorMul (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      (fun _ => continuous_id) (bottClass K e) (∑ s, (ε s : ℤ) • charClass (χ s) (hχ s)) := by
  have hqX : (fun x : WithTrivialAction K W => q (v x.out)) =
      fun x => e x.out ⬝ᵥ e x.out := funext fun x => hq x.out
  set S₀ := standardSpinors K e
  let par : Fin (2 ^ k) → Prop := fun a => spinorParity k a = true
  let r : F → Prop := fun s => ε s = 1
  let _ : DecidablePred par := fun a => inferInstanceAs (Decidable (spinorParity k a = true))
  let _ : DecidablePred r := fun s => inferInstanceAs (Decidable (ε s = 1))
  let _ : DecidableEq (({j // par j} × {s // r s}) ⊕ ({j // ¬par j} × {s // ¬r s})) :=
    inferInstance
  let Wp : K →* Matrix {s // r s} {s // r s} ℂ := diagRep fun s => χ s.1
  let Wn : K →* Matrix {s // ¬r s} {s // ¬r s} ℂ := diagRep fun s => χ s.1
  have hWp : Continuous Wp := continuous_diagRep fun s => hχ s.1
  have hWn : Continuous Wn := continuous_diagRep fun s => hχ s.1
  have hc := S₀.isProperSymbol
  have hc' := (hc.kronecker Wp).fromBlocks (hc.adjoint.kronecker Wn)
  set g := partsEquiv par r
  obtain ⟨g₁, g₂, g₃, g₄⟩ := partsEquiv_apply par r
  have hUg : (U.submatrix id g)ᴴ * U.submatrix id g = 1 := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
      submatrix_one_equiv]
  have hUg' : U.submatrix id g * (U.submatrix id g)ᴴ = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hU', submatrix_id_id]
  have hmove : ∀ (M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ)
      (N : Matrix (Fin (2 ^ k) × F) (Fin (2 ^ k) × F) ℂ),
      M * U = U * N → M * U.submatrix id g = U.submatrix id g * N.submatrix g g := fun M N h => by
    rw [submatrix_mul_equiv, ← h, submatrix_mul _ _ id id g Function.bijective_id,
      submatrix_id_id]
  have hNE : (spinorGrading k ⊗ₖ diagonal fun s => ((ε s : ℤ) : ℂ)).submatrix g g =
      fromBlocks 1 0 0 (-1) := by
    rw [spinorGrading, diagonal_kronecker_diagonal, submatrix_diagonal_equiv, ← diagonal_one,
      ← diagonal_one, diagonal_neg, fromBlocks_diagonal]
    congr 1
    funext a
    rcases a with (⟨⟨a, ha⟩, ⟨s, ht⟩⟩ | ⟨⟨a, ha⟩, ⟨s, ht⟩⟩) |
        (⟨⟨a, ha⟩, ⟨s, ht⟩⟩ | ⟨⟨a, ha⟩, ⟨s, ht⟩⟩) <;>
      simp only [par, r, Bool.not_eq_true] at ha ht <;>
      first
        | (simp [g, g₁, g₂, g₃, g₄, ha, ht]; done)
        | simp [g, g₂, g₄, ha, (Int.units_eq_one_or _).resolve_left ht]
  have hNR : ∀ y, (diagonal fun i : Fin (2 ^ k) × F => χ i.2 y).submatrix g g =
      blockRep (blockRep (tensorRep S₀.evenRep Wp) (tensorRep S₀.oddRep Wn))
        (blockRep (tensorRep S₀.oddRep Wp) (tensorRep S₀.evenRep Wn)) y := fun y => by
    have h₀ : S₀.rep y = 1 := rfl
    have he : S₀.evenRep y = diagonal fun _ => 1 := by
      ext i j
      simp [SpinorModule.evenRep, h₀, one_apply, diagonal_apply, Subtype.ext_iff]
    have ho : S₀.oddRep y = diagonal fun _ => 1 := by
      ext i j
      simp [SpinorModule.oddRep, h₀, one_apply, diagonal_apply, Subtype.ext_iff]
    simp only [blockRep_apply, tensorRep_apply, he, ho, Wp, Wn, diagRep_apply,
      diagonal_kronecker_diagonal, fromBlocks_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext a
    rcases a with (a | a) | (a | a) <;> simp [g, g₁, g₂, g₃, g₄] <;> rfl
  have hNC : ∀ x : WithTrivialAction K W,
      (complexGamma k (e x.out) ⊗ₖ (1 : Matrix F F ℂ)).submatrix g g = fromBlocks 0
        (fromBlocks (S₀.halfClifford x ⊗ₖ (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
          ((S₀.halfClifford x)ᴴ ⊗ₖ (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ)))ᴴ
        (fromBlocks (S₀.halfClifford x ⊗ₖ (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
          ((S₀.halfClifford x)ᴴ ⊗ₖ (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ))) 0 := fun x =>
    submatrix_partsEquiv_kronecker par r _
      (fun i j h => complexGamma_odd (e x.out) i j (Bool.eq_iff_iff.2 h))
      (conjTranspose_complexGamma k (e x.out))
  -- the class in the basis
  have hcp := continuous_tensorRep S₀.continuous_evenRep hWp
  have hcn := continuous_tensorRep S₀.continuous_oddRep hWn
  have hdp := continuous_tensorRep S₀.continuous_oddRep hWp
  have hdn := continuous_tensorRep S₀.continuous_evenRep hWn
  have hc'' : IsProperSymbol (X := WithTrivialAction K W)
      (blockRep (tensorRep S₀.evenRep Wp) (tensorRep S₀.oddRep Wn))
      (blockRep (tensorRep S₀.oddRep Wp) (tensorRep S₀.evenRep Wn))
      (fun x => fromBlocks (S₀.halfClifford x ⊗ₖ (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
          ((S₀.halfClifford x)ᴴ ⊗ₖ (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ)))
      (fun x => q (v x.out)) := by rw [hqX]; exact hc'
  rw [S.symbolClass_comp_eq hs hc'' hUg hUg'
    ((hmove _ _ hE).trans (by rw [hNE]; rfl))
    (fun y => (hmove _ _ (hrep y)).trans (by rw [hNR]; rfl))
    (fun x => (hmove _ _ (hcl x.out)).trans (by rw [hNC]; rfl)) h₁ h₂
    (continuous_blockRep hcp hcn) (continuous_blockRep hdp hdn)]
  have hq' : ∀ q', q' = (fun x : WithTrivialAction K W => e x.out ⬝ᵥ e x.out) →
      ∀ h : IsProperSymbol (X := WithTrivialAction K W)
        (blockRep (tensorRep S₀.evenRep Wp) (tensorRep S₀.oddRep Wn))
        (blockRep (tensorRep S₀.oddRep Wp) (tensorRep S₀.evenRep Wn))
        (fun x => fromBlocks (S₀.halfClifford x ⊗ₖ (1 : Matrix {s // r s} {s // r s} ℂ)) 0 0
          ((S₀.halfClifford x)ᴴ ⊗ₖ (1 : Matrix {s // ¬r s} {s // ¬r s} ℂ))) q',
      h.symbolClass (continuous_blockRep hcp hcn) (continuous_blockRep hdp hdn) =
        hc'.symbolClass (continuous_blockRep hcp hcn) (continuous_blockRep hdp hdn) := by
    rintro q' rfl h
    rfl
  rw [hq' _ hqX hc'', (hc.kronecker Wp).symbolClass_fromBlocks (hc.adjoint.kronecker Wn) hcp hdp
      hcn hdn, hc.symbolClass_kronecker Wp hWp S₀.continuous_evenRep S₀.continuous_oddRep,
    hc.adjoint.symbolClass_kronecker Wn hWn S₀.continuous_oddRep S₀.continuous_evenRep,
    hc.symbolClass_adjoint S₀.continuous_evenRep S₀.continuous_oddRep, map_neg,
    AddMonoidHom.neg_apply, ← sub_eq_add_neg, ← map_sub]
  show exteriorMul _ _ _ (bottClass K e) _ = _
  refine congrArg _ ?_
  have hsp : repClass Wp hWp = ∑ s : {s // r s}, charClass (χ s.1) (hχ s.1) :=
    repClass_diagRep (fun s : {s // r s} => χ s.1) fun s => hχ s.1
  have hsn : repClass Wn hWn = ∑ s : {s // ¬r s}, charClass (χ s.1) (hχ s.1) :=
    repClass_diagRep (fun s : {s // ¬r s} => χ s.1) fun s => hχ s.1
  rw [← Fintype.sum_subtype_add_sum_subtype r, hsp, hsn, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => ?_) ?_
  · rw [show ε s.1 = 1 from s.2, Units.val_one, one_smul]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show ε s.1 = -1 from (Int.units_eq_one_or _).resolve_left s.2, Units.val_neg,
      Units.val_one, neg_smul, one_smul]

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
include hF in
/-- The torus directions are in the space of the Lie algebra. -/
theorem mk_torusDir_mem (x : ι → ℝ) :
    (MatrixConj.mk (torusDir b φ x) : MatrixConj G) ∈ adjointSubspace G :=
  (mem_adjointSubspace_iff hF.isCompactForm.isCompact.isClosed).2 (hF.torusDir_mem x)

variable (d) in
/-- The point of `𝔤 × ℝ^d` of a point of the fixed space `𝔱 × ℝ^d`. -/
def thomTorusVector (w : (ι → ℝ) × EuclideanSpace ℝ (Fin d)) : ThomSpace G d :=
  (⟨MatrixConj.mk (torusDir b φ w.1), mk_torusDir_mem hF w.1⟩, WithTrivialAction.mk w.2)

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [DecidableEq ι] in
/-- The matrix of such a point. -/
theorem thomTorusVector_out (w : (ι → ℝ) × EuclideanSpace ℝ (Fin d)) :
    (thomTorusVector d hF w).1.out.out = torusDir b φ w.1 :=
  rfl

variable (S : SpinorModule G (ThomSpace G d) thomForm) {K : Type*} [Group K] [TopologicalSpace K]
  (ψ : K →* G) (hψ : Continuous ψ) (hT : ∀ g, ∃ y, toMatrix G (ψ g) = torusPoint b φ y)

include hT in
/-- **The symbol of spinors on the fixed space.** -/
theorem isProperSymbol_torus :
    IsProperSymbol (X := WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin d)))
      (S.evenRep.comp ψ) (S.oddRep.comp ψ)
      (fun x => S.halfClifford (thomTorusVector d hF x.out))
      fun x => thomForm (thomTorusVector d hF x.out) := by
  obtain ⟨k, P, β, ρ, e, U, σ, -, -, -, -, -, -, hv, -, -⟩ := exists_torus_form hF S
  let e' := e.toContinuousLinearEquiv
  have hqe : (fun x : WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) =>
      thomForm (thomTorusVector d hF x.out)) = fun x => e' x.out ⬝ᵥ e' x.out :=
    funext fun x => (hv (thomTorusVector d hF x.out) x.out.1 rfl).1
  have h₀ := (standardSpinors K e').isProperSymbol
  have hs := S.isProperSymbol
  have hfix : ∀ g (x : WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin d))),
      ψ g • thomTorusVector d hF x.out = thomTorusVector d hF x.out := fun g x => by
    obtain ⟨y, hy⟩ := hT g
    refine Prod.ext (Subtype.ext ?_) rfl
    show toMatrix G (ψ g) * torusDir b φ x.out.1 * star (toMatrix G (ψ g)) = torusDir b φ x.out.1
    have hu : toMatrix G (ψ g) * star (toMatrix G (ψ g)) = 1 :=
      mem_unitaryGroup_iff.1 (ψ g : Matrix.unitaryGroup n ℂ).2
    rw [hy, torusPoint, ((hF.commute_torusDir y x.out.1).exp_left).eq, ← torusPoint, ← hy,
      mul_assoc, hu, mul_one]
  let lin : ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] Matrix S.OddIndex S.EvenIndex ℂ :=
    { toFun := fun w => S.halfClifford (thomTorusVector d hF w)
      map_add' := fun w w' => by
        rw [show thomTorusVector d hF (w + w') =
            thomTorusVector d hF w + thomTorusVector d hF w' from
          Prod.ext (Subtype.ext (by
            show torusDir b φ (w.1 + w'.1) = torusDir b φ w.1 + torusDir b φ w'.1
            simp [torusDir])) rfl]
        simp [SpinorModule.halfClifford]
        rfl
      map_smul' := fun c w => by
        rw [show thomTorusVector d hF (c • w) = c • thomTorusVector d hF w from
          Prod.ext (Subtype.ext (by
            show torusDir b φ (c • w.1) = c • torusDir b φ w.1
            rw [torusDir, torusDir, map_smul (cartanVec b), ← LinearMap.map_smul_of_tower φ,
              smul_comm])) rfl]
        simp [SpinorModule.halfClifford]
        rfl }
  exact
    { continuous_symbol := (lin.continuous_of_finiteDimensional : Continuous fun w => lin w)
      continuous_norm := hqe ▸ h₀.continuous_norm
      nonneg := fun x => hs.nonneg _
      tendsto := hqe ▸ h₀.tendsto
      conjTranspose_mul := fun x => hs.conjTranspose_mul _
      mul_conjTranspose := fun x => hs.mul_conjTranspose _
      equivariant := fun g x => by
        have h := hs.equivariant (ψ g) (thomTorusVector d hF x.out)
        rw [hfix] at h
        exact h
      invariant := fun g x => rfl }

include hψ hT in
/-- **The Thom class on the maximal torus.**  With `β` the positive roots, `ρ` half their sum,
coordinates `e` of `𝔱 × ℝ^d` and `χ` the characters of the weights `planeWeight ρ β s`, the
symbol of the spinors on the fixed space has `±` the exterior product of the Bott class with
`∑ sign(s) χ s`; by `sum_planeSign_single` the sum is `e^ρ ∏ (1 - e^(-α))`. -/
theorem exists_symbolClass_torus :
    ∃ (k P : ℕ) (β : Fin P → ι → ℤ) (ρ : ι → ℤ)
      (e : ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (Fin (2 * k) → ℝ)) (σ : ℤˣ)
      (χ : (Fin P → Bool) → (K →* ℂ)) (hχ : ∀ s, Continuous (χ s)),
      Function.Injective β ∧ Set.range β = positiveRootSet b ∧
      2 • ρ = ∑ j, rootWeight b (β j) ∧ S.m = k + P ∧
      (∀ s g y, toMatrix G (ψ g) = torusPoint b φ y →
        χ s g = weightCharacter (planeWeight b ρ β s) y) ∧
      (∀ w, thomForm (thomTorusVector d hF w) = e w ⬝ᵥ e w) ∧
      (isProperSymbol_torus hF S ψ hT).symbolClass (S.continuous_evenRep.comp hψ)
          (S.continuous_oddRep.comp hψ) =
        (σ : ℤ) • exteriorMul (WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin d)))
          (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (bottClass K e)
          (∑ s, planeSign s • charClass (χ s) (hχ s)) := by
  obtain ⟨k, P, β, ρ, e, U, σ, hm, hinj, hrange, hρ, hU, hU', hv, hE, hR⟩ := exists_torus_form hF S
  let a₀ : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  let χ' : (Fin P → Bool) → K → ℂ := fun s g => (Uᴴ * S.rep (ψ g) * U) (a₀, s) (a₀, s)
  have hχ' : ∀ s g y, toMatrix G (ψ g) = torusPoint b φ y →
      χ' s g = weightCharacter (planeWeight b ρ β s) y := fun s g y hy => by
    show (Uᴴ * S.rep (ψ g) * U) (a₀, s) (a₀, s) = _
    rw [show Uᴴ * S.rep (ψ g) * U = diagonal fun i => weightCharacter (planeWeight b ρ β i.2) y
      from (Matrix.mul_assoc _ _ _).trans ((congrArg (Uᴴ * ·) (hR (ψ g) y hy)).trans
        ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) hU).trans (Matrix.one_mul _))))]
    exact diagonal_apply_eq _ _
  let χ : (Fin P → Bool) → (K →* ℂ) := fun s =>
    { toFun := χ' s
      map_one' := by
        rw [hχ' s 1 0 (by rw [map_one, IsCompactFrame.torusPoint_zero]; rfl),
          weightCharacter_apply_zero]
      map_mul' := fun g g' => by
        obtain ⟨y, hy⟩ := hT g
        obtain ⟨y', hy'⟩ := hT g'
        rw [hχ' s g y hy, hχ' s g' y' hy', hχ' s (g * g') (y + y') (by
          rw [hF.torusPoint_add, ← hy, ← hy', map_mul]; rfl), weightCharacter_add_apply] }
  have hχc : ∀ s, Continuous (χ s) := fun s =>
    ((continuous_const.matrix_mul (S.continuous_rep.comp hψ)).matrix_mul
      continuous_const).matrix_elem _ _
  have hsign : ∀ s : Fin P → Bool, IsUnit (planeSign s) := fun s =>
    IsUnit.prod_iff.2 fun j _ => by split_ifs <;> simp
  refine ⟨k, P, β, ρ, e.toContinuousLinearEquiv, σ, χ, hχc, hinj, hrange, hρ, hm,
    fun s g y hy => hχ' s g y hy, fun w => (hv _ w.1 rfl).1, ?_⟩
  rw [← map_zsmul, Finset.smul_sum]
  rw [symbolClass_eq_alternating_sum S ψ (thomTorusVector d hF) e.toContinuousLinearEquiv
    (fun w => (hv _ w.1 rfl).1) (isProperSymbol_torus hF S ψ hT)
    (fun s => σ * (hsign s).unit) χ hχc hU hU' (fun w => (hv _ w.1 rfl).2) ?_ ?_]
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Units.val_mul, IsUnit.unit_spec, smul_smul]
  · refine hE.trans ((Matrix.mul_smul U _ _).symm.trans (congrArg (U * ·) ?_))
    ext a b
    simp only [Matrix.smul_apply, kroneckerMap_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [mul_left_comm]
  · intro g
    obtain ⟨y, hy⟩ := hT g
    rw [hR (ψ g) y hy]
    congr 2
    funext i
    exact (hχ' i.2 g y hy).symm

end KTheory.Spinors

end
