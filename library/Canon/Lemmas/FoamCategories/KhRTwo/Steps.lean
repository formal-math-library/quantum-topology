/-
Dots and the steps of the cube of resolutions.
-/
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddle

/-!
# Dots and the steps at a crossing

The maps of the membranes at a crossing of an uncoloured diagram commute with the dots on the
segments whose thickness they keep.  Up and down again is, up to signs of the colourings, the
difference of two dots, so its square is the square of that difference.

## Main definitions

* `FoamCat.KhRTwo.IsDiagonal`: maps that multiply the value at each colouring.

## Main results

* `FoamCat.KhRTwo.dotMap_riseMap`, `FoamCat.KhRTwo.dotMap_fallMap`: dots elsewhere.
* `FoamCat.KhRTwo.fallMap_mul_riseMap_sq`, `FoamCat.KhRTwo.riseMap_mul_fallMap_sq`: the squares of
  the round trips.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks.Window

noncomputable section

namespace FoamCat.KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Slab

variable {N : ℕ} {Γ Γ' : PlaneWeb} (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ')

/-- The dot on the class of a vector. -/
theorem dotMap_classOfVector (h : CovectorsSeparate N Γ) (e : Fin Γ.numEdges)
    (x : colourLattice N Γ) :
    dotMap h e (classOfVector N Γ x) = classOfVector N Γ
      ⟨Matrix.vecMul x.1 (dotDiagonal N e), (carriesLattice_dotDiagonal e).vecMul_mem x.2⟩ :=
  StateSpace.matrixMap_classOfVector _ _ x

open Classical in
/-- **Dots slide along a foam** that keeps the pigments at their segments. -/
theorem dotMap_comp_map {W : SlabFoam Γ Γ'} {e : Fin Γ.numEdges} {e' : Fin Γ'.numEdges}
    (h : ∀ γ γ', SlabFoam.colourMatrix N W γ γ' ≠ 0 → γ e = γ' e') :
    (dotMap hΓ'.separate e').comp (W.map hΓ hΓ') = (W.map hΓ hΓ').comp (dotMap hΓ.separate e) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SlabFoam.map_classOfVector, dotMap_classOfVector,
    dotMap_classOfVector, SlabFoam.map_classOfVector]
  congr 1
  refine Subtype.ext ?_
  show Matrix.vecMul (Matrix.vecMul v.1 _) _ = Matrix.vecMul (Matrix.vecMul v.1 _) _
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  congr 1
  ext γ γ'
  rw [dotDiagonal, dotDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : SlabFoam.colourMatrix N W γ γ' = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [h γ γ' h0, mul_comm]

/-- The map multiplies the value of a vector at each colouring by a number. -/
def IsDiagonal (A : Module.End (SymPoly N ℤ) (StateSpace N ℤ Γ))
    (a : (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ)) : Prop :=
  ∀ x : colourLattice N Γ, ∃ y : colourLattice N Γ,
    A (classOfVector N Γ x) = classOfVector N Γ y ∧ ∀ γ, y.1 γ = x.1 γ * a γ

namespace IsDiagonal

variable {A B : Module.End (SymPoly N ℤ) (StateSpace N ℤ Γ)}
  {a b : (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ)}

/-- A dot multiplies by the sum of the variables of its pigments. -/
theorem dot (h : CovectorsSeparate N Γ) (e : Fin Γ.numEdges) :
    IsDiagonal (dotMap h e) fun γ => algebraMap (MvPolynomial (Fin N) ℤ) _
      (∑ i ∈ γ e, MvPolynomial.X i) := fun x => by
  classical
  exact ⟨_, dotMap_classOfVector h e x, fun γ => Matrix.vecMul_diagonal _ _ γ⟩

/-- Symmetric polynomials multiply by themselves. -/
theorem smul_one (p : SymPoly N ℤ) :
    IsDiagonal (p • (1 : Module.End (SymPoly N ℤ) (StateSpace N ℤ Γ)))
      fun _ => algebraMap (MvPolynomial (Fin N) ℤ) _ p.1 := fun x =>
  ⟨p • x, by rw [LinearMap.smul_apply, Module.End.one_apply, map_smul], fun γ => by
    show p • x.1 γ = _
    rw [Algebra.smul_def, mul_comm]
    rfl⟩

/-- Sums of diagonal maps. -/
theorem add (hA : IsDiagonal A a) (hB : IsDiagonal B b) :
    IsDiagonal (A + B) fun γ => a γ + b γ := fun x => by
  obtain ⟨y, hy, hy'⟩ := hA x
  obtain ⟨z, hz, hz'⟩ := hB x
  exact ⟨y + z, by rw [LinearMap.add_apply, hy, hz, map_add], fun γ => by
    show y.1 γ + z.1 γ = _
    rw [hy', hz', mul_add]⟩

/-- Differences of diagonal maps. -/
theorem sub (hA : IsDiagonal A a) (hB : IsDiagonal B b) :
    IsDiagonal (A - B) fun γ => a γ - b γ := fun x => by
  obtain ⟨y, hy, hy'⟩ := hA x
  obtain ⟨z, hz, hz'⟩ := hB x
  exact ⟨y - z, by rw [LinearMap.sub_apply, hy, hz, map_sub], fun γ => by
    show y.1 γ - z.1 γ = _
    rw [hy', hz', mul_sub]⟩

open Classical in
/-- **Squares of diagonal foams.**  A foam that is diagonal on the colourings squares to the square
of a diagonal map with the same squares. -/
theorem map_sq (hA : IsDiagonal A a) {W : SlabFoam Γ Γ}
    (h : ∀ γ, Γ.IsColouring γ → (∀ δ, δ ≠ γ → SlabFoam.colourMatrix N W γ δ = 0) ∧
      SlabFoam.colourMatrix N W γ γ ^ 2 = a γ ^ 2) :
    (W.map hΓ hΓ : Module.End _ _) ^ 2 = A ^ 2 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  obtain ⟨y, hy, hy'⟩ := hA v
  obtain ⟨z, hz, hz'⟩ := hA y
  rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, hy, hz,
    SlabFoam.map_classOfVector, SlabFoam.map_classOfVector]
  congr 1
  refine Subtype.ext (funext fun γ => ?_)
  have row : ∀ w : ColourFunction N Γ, (∀ γ, ¬Γ.IsColouring γ → w γ = 0) → ∀ γ,
      Matrix.vecMul w (SlabFoam.colourMatrix N W) γ = w γ * SlabFoam.colourMatrix N W γ γ := by
    intro w hw γ
    refine Finset.sum_eq_single γ (fun δ _ hδ => ?_) fun h => absurd (Finset.mem_univ _) h
    by_cases hc : Γ.IsColouring δ
    · exact mul_eq_zero_of_right _ ((h δ hc).1 γ hδ.symm)
    · exact mul_eq_zero_of_left (hw δ hc) _
  have hv : ∀ γ, ¬Γ.IsColouring γ → v.1 γ = 0 := fun γ hγ => eq_zero_of_mem_colourLattice v.2 hγ
  have hv' : ∀ γ, ¬Γ.IsColouring γ →
      Matrix.vecMul v.1 (SlabFoam.colourMatrix N W) γ = 0 := fun γ hγ => by
    rw [row _ hv, hv γ hγ, zero_mul]
  show Matrix.vecMul (Matrix.vecMul v.1 (SlabFoam.colourMatrix N W)) _ γ = z.1 γ
  rw [row _ hv', row _ hv, hz', hy']
  by_cases hγ : Γ.IsColouring γ
  · linear_combination v.1 γ * (h γ hγ).2
  · rw [hv γ hγ]
    ring

end IsDiagonal

open Classical in
/-- A foam that is diagonal on the colourings with squares those of the difference of two dots
squares to the square of that difference. -/
theorem map_mul_self {W : SlabFoam Γ Γ} {e f : Fin Γ.numEdges}
    (h : ∀ γ, Γ.IsColouring γ → (∀ δ, δ ≠ γ → SlabFoam.colourMatrix N W γ δ = 0) ∧
      SlabFoam.colourMatrix N W γ γ ^ 2 =
        algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (∑ i ∈ γ e, MvPolynomial.X i - ∑ i ∈ γ f, MvPolynomial.X i) ^ 2) :
    (W.map hΓ hΓ : Module.End _ _) ^ 2 =
      (dotMap hΓ.separate e - dotMap hΓ.separate f : Module.End _ _) ^ 2 :=
  ((IsDiagonal.dot hΓ.separate e).sub (.dot hΓ.separate f)).map_sq hΓ fun γ hγ =>
    ⟨(h γ hγ).1, by rw [(h γ hγ).2, map_sub]⟩

end Slab

section Rows

variable {D : DrawnDiagram} {N : ℕ} {s s' : D.State}
  {U : SlabFoam (D.resolution s) (D.resolution s')}
  {F : SlabFoam (D.resolution s') (D.resolution s)}

/-- A segment that keeps its thickness keeps its pigments along a step of pieces. -/
theorem eq_of_isPieceStep
    (hU : IsPieceStep (hg := D.isThinning_pieceThickness s) (hg' := D.isThinning_pieceThickness s')
      N U) {i : Fin (D.resolution s).numEdges} {j : Fin (D.resolution s').numEdges}
    (h : D.pieceAt s i = D.pieceAt s' j)
    (ht : (D.resolution s).thickness i = (D.resolution s').thickness j)
    {γ : Fin (D.resolution s).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution s').numEdges → Finset (Fin N)}
    (h0 : SlabFoam.colourMatrix N U γ γ' ≠ 0) : γ i = γ' j := by
  obtain ⟨-, -, a, ha⟩ := hU.exists_of_ne_zero h0
  have k := ha.eq_of_eq (x := D.pieceAt s i) ((congrArg (D.pieceThickness s') h).trans ht.symm)
  erw [webColour_pieceThickness, webColour_pieceThickness] at k
  rw [D.pieceColour_pieceAt, h, D.pieceColour_pieceAt] at k
  exact k.symm

open Classical in
/-- **There and back again** along steps that remove a piece of thickness one each: the colouring
comes back, if it can leave. -/
theorem mul_row_of_isPieceStep
    (hU : IsPieceStep (hg := D.isThinning_pieceThickness s) (hg' := D.isThinning_pieceThickness s')
      N U)
    (hF : IsPieceStep (hg := D.isThinning_pieceThickness s') (hg' := D.isThinning_pieceThickness s)
      N F) {x y : D.Piece} (hx : D.pieceThickness s x = 1) (hx' : D.pieceThickness s' x = 0)
    (hy : D.pieceThickness s' y = 1) (hy' : D.pieceThickness s y = 0)
    (γ : Fin (D.resolution s).numEdges → Finset (Fin N)) :
    (∀ δ, δ ≠ γ → (SlabFoam.colourMatrix N U * SlabFoam.colourMatrix N F) γ δ = 0) ∧
      ((∀ τ, SlabFoam.colourMatrix N U γ τ = 0) ∧
          (SlabFoam.colourMatrix N U * SlabFoam.colourMatrix N F) γ γ = 0 ∨
        ∃ τ, SlabFoam.colourMatrix N U γ τ ≠ 0 ∧ SlabFoam.colourMatrix N F τ γ ≠ 0 ∧
          (SlabFoam.colourMatrix N U * SlabFoam.colourMatrix N F) γ γ =
            SlabFoam.colourMatrix N U γ τ * SlabFoam.colourMatrix N F τ γ) := by
  by_cases h : ∃ τ, SlabFoam.colourMatrix N U γ τ ≠ 0
  · obtain ⟨τ, hτ⟩ := h
    obtain ⟨hγ, hτc, a, ha⟩ := hU.exists_of_ne_zero hτ
    obtain ⟨γ', -, e, hback⟩ := hF.exists_entry hτc
      ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness s)).2 hγ) ha.symm
    obtain rfl : γ' = γ := webColour_injective e
    have hrow := fun δ => mul_apply_of_row (A := SlabFoam.colourMatrix N U)
      (B := SlabFoam.colourMatrix N F) (fun _ hz => hU.eq_of_row hx hx' hz hτ) δ
    refine ⟨fun δ hδ => ?_, .inr ⟨τ, hτ, hback, hrow _⟩⟩
    rw [hrow, show SlabFoam.colourMatrix N F τ δ = 0 from
      not_ne_iff.1 fun hne => hδ (hF.eq_of_row hy hy' hne hback), mul_zero]
  · have h0 : ∀ τ, SlabFoam.colourMatrix N U γ τ = 0 := fun τ => not_ne_iff.1 fun hne => h ⟨τ, hne⟩
    have hz : ∀ δ, (SlabFoam.colourMatrix N U * SlabFoam.colourMatrix N F) γ δ = 0 := fun δ =>
      Matrix.mul_apply.trans (Finset.sum_eq_zero fun τ _ => by rw [h0, zero_mul])
    exact ⟨fun δ _ => hz δ, .inl ⟨h0, hz γ⟩⟩

end Rows

section Steps

variable {D : DrawnDiagram} (hD : D.IsUncoloured) {N : ℕ} {c : Fin D.numCrossings}
  {r r' : D.State} (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1)
include hD

/-- **Dots elsewhere** commute with the membranes of a step. -/
theorem dotMap_riseMap {e : Fin (D.resolution r).numEdges} {e' : Fin (D.resolution r').numEdges}
    (h : D.pieceAt r e = D.pieceAt r' e')
    (ht : (D.resolution r).thickness e = (D.resolution r').thickness e')
    (x : StateSpace N ℤ (D.resolution r)) :
    dotMap (D.isDualWeb_resolution N r').separate e' (riseMap N hne hc x) =
      riseMap N hne hc (dotMap (D.isDualWeb_resolution N r).separate e x) := by
  rw [riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r')]
  exact LinearMap.congr_fun (dotMap_comp_map _ _ fun γ γ' h0 =>
    eq_of_isPieceStep (isPieceStep_riseSlab hD hne hc).1 h ht h0) x

/-- **Dots elsewhere** commute with the membranes of a step back. -/
theorem dotMap_fallMap {e : Fin (D.resolution r).numEdges} {e' : Fin (D.resolution r').numEdges}
    (h : D.pieceAt r e = D.pieceAt r' e')
    (ht : (D.resolution r).thickness e = (D.resolution r').thickness e')
    (x : StateSpace N ℤ (D.resolution r')) :
    dotMap (D.isDualWeb_resolution N r).separate e (fallMap N hne hc x) =
      fallMap N hne hc (dotMap (D.isDualWeb_resolution N r').separate e' x) := by
  rw [fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r') (D.isDualWeb_resolution N r)]
  exact LinearMap.congr_fun (dotMap_comp_map _ _ fun γ γ' h0 =>
    eq_of_isPieceStep (isPieceStep_riseSlab hD hne hc).2 h.symm ht.symm h0) x

include hc

/-- The choices at a step. -/
theorem choices_of_step : (r c : ℕ) = 0 ∧ (r' c : ℕ) = 1 := by
  have h := (r' c).isLt
  have hl : D.leftColour c = 1 := hD _
  have hr : D.rightColour c = 1 := hD _
  omega

/-- The thicknesses that change at a step. -/
theorem pieceThickness_step :
    (D.pieceThickness r (.inr (c, 3)) = 1 ∧ D.pieceThickness r' (.inr (c, 3)) = 0) ∧
      D.pieceThickness r' (.inr (c, 4)) = 1 ∧ D.pieceThickness r (.inr (c, 4)) = 0 := by
  obtain ⟨h, h'⟩ := choices_of_step hD hc
  simp [hD.pieceThickness_inr, h, h']

open Classical in
/-- **Up and down again** is the difference of the dots on the two strands up to signs. -/
theorem fallMap_mul_riseMap_sq {e f : Fin (D.resolution r).numEdges}
    (he : D.pieceAt r e = .inr (c, 0)) (hf : D.pieceAt r f = .inr (c, 1)) :
    ((fallMap N hne hc).comp (riseMap N hne hc) : Module.End _ _) ^ 2 =
      (dotMap (D.isDualWeb_resolution N r).separate e -
        dotMap (D.isDualWeb_resolution N r).separate f : Module.End _ _) ^ 2 := by
  obtain ⟨h0, h1⟩ := choices_of_step hD hc
  obtain ⟨⟨t3, t3'⟩, t4, t4'⟩ := pieceThickness_step hD hc
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have key : (fallMap N hne hc).comp (riseMap N hne hc) =
      ((riseSlab hne hc).stack (fallSlab hne hc)).map (D.isDualWeb_resolution N r)
        (D.isDualWeb_resolution N r) := by
    rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N r'), SlabFoam.map_toSlab,
      SlabFoam.map_toSlab]
    rfl
  rw [key]
  refine map_mul_self _ fun γ hγ => ?_
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r')]
  obtain ⟨hoff, hon⟩ := mul_row_of_isPieceStep hU hF t3 t3' t4 t4' γ
  refine ⟨hoff, ?_⟩
  have kγ : D.IsPieceColouring (D.pieceThickness r) (D.pieceColour r γ) := by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
  have ke : D.pieceColour r γ (.inr (c, 0)) = γ e := by rw [← he, D.pieceColour_pieceAt]
  have kf : D.pieceColour r γ (.inr (c, 1)) = γ f := by rw [← hf, D.pieceColour_pieceAt]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((congrArg Finset.card ke).symm.trans
    ((kγ.card _).trans (by simp [hD.pieceThickness_inr])))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((congrArg Finset.card kf).symm.trans
    ((kγ.card _).trans (by simp [hD.pieceThickness_inr])))
  rw [hp, hq, Finset.sum_singleton, Finset.sum_singleton]
  rcases hon with ⟨hz, hon⟩ | ⟨τ, u, d, hon⟩
  · rw [hon]
    by_cases hpq : p = q
    · simp [hpq]
    · exfalso
      obtain ⟨a, κ, hκ, ha⟩ := exists_thicken hD hne h0 h1 kγ (by
        rw [ke, kf, hp, hq, Finset.disjoint_singleton]
        exact Ne.symm hpq)
      rw [← webColour_pieceThickness] at ha
      obtain ⟨τ, -, -, hτ⟩ := hU.exists_entry hγ hκ ha
      exact hτ (hz τ)
  · rw [hon]
    refine (roundTrip_membrane_sq hD (D.isSquareStep_resolution hne hc)
      (D.isSquareStep_resolution_symm hne hc) (.inl rfl) (.inr rfl) h0 h1 u d (kf.trans hp)
      (ke.trans hq)).trans ?_
    rw [← map_pow, ← map_pow]
    congr 1
    ring

open Classical in
/-- **Down and up again** is the difference of the dots at opposite corners up to signs. -/
theorem riseMap_mul_fallMap_sq {e f : Fin (D.resolution r').numEdges}
    (he : D.pieceAt r' e = .inr (c, 0)) (hf : D.pieceAt r' f = .inr (c, 6)) :
    ((riseMap N hne hc).comp (fallMap N hne hc) : Module.End _ _) ^ 2 =
      (dotMap (D.isDualWeb_resolution N r').separate e -
        dotMap (D.isDualWeb_resolution N r').separate f : Module.End _ _) ^ 2 := by
  obtain ⟨h0, h1⟩ := choices_of_step hD hc
  obtain ⟨⟨t3, t3'⟩, t4, t4'⟩ := pieceThickness_step hD hc
  obtain ⟨hU, hF⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  have key : (riseMap N hne hc).comp (fallMap N hne hc) =
      ((fallSlab hne hc).stack (riseSlab hne hc)).map (D.isDualWeb_resolution N r')
        (D.isDualWeb_resolution N r') := by
    rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N r), SlabFoam.map_toSlab,
      SlabFoam.map_toSlab]
    rfl
  rw [key]
  refine map_mul_self _ fun γ hγ => ?_
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution r)]
  obtain ⟨hoff, hon⟩ := mul_row_of_isPieceStep hF hU t4 t4' t3 t3' γ
  refine ⟨hoff, ?_⟩
  have colour : ∀ {s : D.State} {δ : Fin (D.resolution s).numEdges → Finset (Fin N)},
      (D.resolution s).IsColouring δ →
        D.IsPieceColouring (D.pieceThickness s) (D.pieceColour s δ) := fun {s δ} hδ => by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff (D.isThinning_pieceThickness s)).2 hδ
  have kγ := colour hγ
  have ke : D.pieceColour r' γ (.inr (c, 0)) = γ e := by rw [← he, D.pieceColour_pieceAt]
  have kf : D.pieceColour r' γ (.inr (c, 6)) = γ f := by rw [← hf, D.pieceColour_pieceAt]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((congrArg Finset.card ke).symm.trans
    ((kγ.card _).trans (by simp [hD.pieceThickness_inr])))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((congrArg Finset.card kf).symm.trans
    ((kγ.card _).trans (by simp [hD.pieceThickness_inr])))
  rw [hp, hq, Finset.sum_singleton, Finset.sum_singleton]
  rcases hon with ⟨hz, hon⟩ | ⟨τ, d, u, hon⟩
  · rw [hon]
    by_cases hpq : p = q
    · simp [hpq]
    · exfalso
      obtain ⟨d₁, d₂, -, -, e₁, e₂⟩ := kγ.disjoint t3'
      obtain ⟨a, κ, hκ, ha⟩ := exists_smoothen hD (fun x hx => (hne x hx).symm) h1 h0 kγ (by
        rw [IsStraightAt, kf, hp]
        have hm : p ∈ D.pieceColour r' γ (.inr (c, 0)) ∪ D.pieceColour r' γ (.inr (c, 1)) := by
          rw [← e₁, e₂, kf, hp]
          simp
        rw [ke, hq, Finset.mem_union, Finset.mem_singleton] at hm
        exact (Finset.card_eq_one.1 ((kγ.card (.inr (c, 1))).trans
          (by simp [hD.pieceThickness_inr]))).elim fun b hb => by
            rw [hb] at hm ⊢
            rw [Finset.mem_singleton.1 (hm.resolve_left hpq)])
      rw [← webColour_pieceThickness] at ha
      obtain ⟨τ, -, -, hτ⟩ := hF.exists_entry hγ hκ ha
      exact hτ (hz τ)
  · rw [hon]
    obtain ⟨hτ, -, a, ha⟩ := hU.exists_of_ne_zero u
    erw [webColour_pieceThickness, webColour_pieceThickness] at ha
    have same : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 6 →
        D.pieceColour r' γ (.inr (c, k)) = D.pieceColour r τ (.inr (c, k)) := by
      intro k hk
      refine ha.eq_of_eq ?_
      rcases hk with rfl | rfl | rfl <;> simp [hD.pieceThickness_inr]
    obtain ⟨st, -⟩ := (colour hτ).straight t4' (by simp [hD.pieceThickness_inr, h0])
    rw [mul_comm]
    refine (roundTrip_membrane_sq hD (D.isSquareStep_resolution hne hc)
      (D.isSquareStep_resolution_symm hne hc) (.inl rfl) (.inr rfl) h0 h1 u d
      (st.trans ((same 6 (by simp)).symm.trans (kf.trans hp)))
      ((same 0 (by simp)).symm.trans (ke.trans hq))).trans ?_
    rw [← map_pow, ← map_pow]
    congr 1
    ring

end Steps

end FoamCat.KhRTwo

end
