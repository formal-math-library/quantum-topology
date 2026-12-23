import Canon.Lemmas.FusionTheory.WalkerWang.Network
import Canon.Lemmas.FusionTheory.WalkerWang.WeightedSum

/-!
# The vertex and plaquette operators

The vertex operators are commuting orthogonal projections that commute with every plaquette
operator, and the plaquette operators inherit commutation and idempotence from the operators of
single strings.

## Main results

* `FusionTheory.isStarProjection_vertexProj`, `FusionTheory.commute_vertexProj`
* `FusionTheory.commute_vertexProj_walkerWangPlaquette`
* `FusionTheory.commute_walkerWangPlaquette`
* `FusionTheory.isStarProjection_walkerWangPlaquette_of`
* `FusionTheory.commute_walkerWangLoopOp_self`
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

omit [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] in
/-- Commuting operators commute after a scaling. -/
theorem commute_smul_right {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul ℂ A] {f g : A →L[ℂ] A} (h : Commute f g)
    (c : ℂ) : Commute f (c • g) := by
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  exact congrArg (c • ·) h.eq

/-- A vertex operator is an orthogonal projection. -/
theorem isStarProjection_vertexProj (v : V) : IsStarProjection (T.vertexProj Γ b v) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, vertexProj, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext c
    split_ifs <;> simp
  · rw [IsSelfAdjoint, vertexProj, ← map_star]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext c
    simp only [Pi.star_apply]
    split_ifs <;> simp

/-- Two vertex operators commute. -/
theorem commute_vertexProj (v w : V) :
    Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w) := by
  rw [Commute, SemiconjBy, vertexProj, vertexProj, ← map_mul, ← map_mul,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext c
  exact mul_comm _ _

/-- A vertex operator commutes with a plaquette operator. -/
theorem commute_vertexProj_walkerWangPlaquette (hΓ : Γ.IsTrivalent) {B : T.Braiding} (v : V)
    (p : P) : Commute (T.vertexProj Γ b v) (T.walkerWangPlaquette B Γ b L p) :=
  commute_smul_right (Commute.sum_right _ _ _ fun s _ =>
    commute_smul_right (commute_vertexProj_walkerWangLoopOp hΓ v p s) _) _

/-- Plaquette operators commute when their strings do. -/
theorem commute_walkerWangPlaquette {B : T.Braiding} {p q : P}
    (h : ∀ s t, Commute (T.walkerWangLoopOp B Γ b L p s) (T.walkerWangLoopOp B Γ b L q t)) :
    Commute (T.walkerWangPlaquette B Γ b L p) (T.walkerWangPlaquette B Γ b L q) :=
  (commute_smul_right (Commute.symm <| commute_smul_right
    (Commute.sum_right _ _ _ fun t _ => commute_smul_right (Commute.symm <|
      Commute.sum_right _ _ _ fun s _ => commute_smul_right (h s t).symm _) _) _) _).symm

/-- A plaquette operator is an orthogonal projection when its strings multiply as the labels
fuse and have the dual strings as adjoints. -/
theorem isStarProjection_walkerWangPlaquette_of {B : T.Braiding} {p : P}
    (hmul : ∀ s t, T.walkerWangLoopOp B Γ b L p s * T.walkerWangLoopOp B Γ b L p t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u)
    (hstar : ∀ s, star (T.walkerWangLoopOp B Γ b L p s) =
      T.walkerWangLoopOp B Γ b L p (T.dual s)) :
    IsStarProjection (T.walkerWangPlaquette B Γ b L p) :=
  isStarProjection_weightedSum T _ hmul hstar

omit [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Exchanging two labels keeps their fusion multiplicities. -/
theorem Braiding.card_V_comm (B : T.Braiding) (s t u : M) :
    Fintype.card (T.V s t u) = Fintype.card (T.V t s u) :=
  le_antisymm
    (Matrix.rank_one (n := T.V s t u) (R := ℂ) ▸ B.R_mul_conjTranspose s t u ▸
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
    (Matrix.rank_one (n := T.V t s u) (R := ℂ) ▸ B.R_mul_conjTranspose t s u ▸
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

/-- The strings of one plaquette commute when they multiply as the labels fuse. -/
theorem commute_walkerWangLoopOp_self {B : T.Braiding} {p : P}
    (hmul : ∀ s t, T.walkerWangLoopOp B Γ b L p s * T.walkerWangLoopOp B Γ b L p t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u) (s t : M) :
    Commute (T.walkerWangLoopOp B Γ b L p s) (T.walkerWangLoopOp B Γ b L p t) := by
  rw [Commute, SemiconjBy, hmul, hmul]
  exact Finset.sum_congr rfl fun u _ => by rw [B.card_V_comm]

end FusionTheory
