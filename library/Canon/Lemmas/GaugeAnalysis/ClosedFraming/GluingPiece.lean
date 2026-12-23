/-
Bordered operators along moving frames, read in coordinates for gluing.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.BorderReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingOrder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MiddleModel

/-!
# Pieces for gluing

A bordered operator along resting frames is read in one order and one linear weight by a solution
operator, in coordinates of its unknowns and equations in which the bounds do not see where it is
put in time.  Two such pieces with their windows far apart glue along frames and terms near theirs
to a piece with bounds from theirs alone, whose solutions for the data of each are near those of
that piece.

## Main definitions

* `FarTopology.InstantonClosed.GluingPiece`: the reading by a solution operator.
* `FarTopology.InstantonClosed.GluingPiece.IsTight`: its bounds and its window.
* `FarTopology.InstantonClosed.GluingPiece.IsGlued`: two pieces glued in both orders.

## Main results

* `FarTopology.InstantonClosed.GluingPiece.exists_translate`: pieces put at other times.
* `FarTopology.InstantonClosed.exists_glued_gluingPiece`: glued pieces.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The border `β` over an operator with the term `B` along the frames `F`, read in the order `n`
and the weight `exp (d t)`, and a solution operator in coordinates of unknowns and equations. -/
structure GluingPiece (e : OrientedFrame o) (n : ℕ) (d : ℝ) (F : ℝ → OrientedFrame o)
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (β : Border (PairPath M) (PairPath M)) (P Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The vectors. -/
  vec : P →L[ℝ] (ℝ →ᵇ Completion (PairFields e))
  /-- The functions. -/
  form : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] Y
  /-- The matrix. -/
  mat : P →L[ℝ] Y
  /-- The solution operator. -/
  sol : (ℝ →ᵇ Completion (PairFields e)) × Y →L[ℝ] (ℝ →ᵇ Completion (PairFields e)) × P
  /-- The coordinates of the unknowns. -/
  unknowns : (Fin β.m → ℝ) ≃L[ℝ] P
  /-- The coordinates of the equations. -/
  equations : Y ≃L[ℝ] (Fin β.n → ℝ)
  /-- It solves. -/
  solves : IsSolutionOperator toCompletion (movingOrderHessian e F n) B vec form mat sol
  /-- It reads the border. -/
  reading : IsBorderReading e F n d β (vec.comp unknowns.toContinuousLinearMap)
    (equations.toContinuousLinearMap.comp form)
  /-- It reads the matrix of the border. -/
  mat_eq : equations.toContinuousLinearMap.comp (mat.comp unknowns.toContinuousLinearMap) =
    β.M.mulVecLin.toContinuousLinearMap

variable {e : OrientedFrame o} {n : ℕ} {d : ℝ} {F : ℝ → OrientedFrame o}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {β : Border (PairPath M) (PairPath M)} {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The piece has solutions bounded by `c`, vectors at most `η` outside `[lo, hi]` and functions
which look only there. -/
structure GluingPiece.IsTight (p : GluingPiece e n d F B β P Y) (c η lo hi : ℝ) : Prop where
  /-- The bound. -/
  norm_sol : ‖p.sol‖ ≤ c
  /-- The window is one. -/
  le : lo ≤ hi
  /-- The vectors. -/
  small : ∀ q t, t ∉ Icc lo hi → ‖p.vec q t‖ ≤ η * ‖q‖
  /-- The functions. -/
  window : ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t ∈ Icc lo hi, v t = w t) →
    p.form v = p.form w

/-- Weaker bounds and a larger window. -/
theorem GluingPiece.IsTight.mono {p : GluingPiece e n d F B β P Y} {c c' η η' lo lo' hi hi' : ℝ}
    (h : p.IsTight c η lo hi) (hc : c ≤ c') (hη : η ≤ η') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    p.IsTight c' η' lo' hi' :=
  ⟨h.norm_sol.trans hc, (hlo.trans h.le).trans hhi,
    fun q t ht => (h.small q t fun hm => ht (Icc_subset_Icc hlo hhi hm)).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg q)),
    fun v w hvw => h.window v w fun t ht => hvw t (Icc_subset_Icc hlo hhi ht)⟩

/-- The moving Hessian in an order sees only the frame at the time. -/
theorem movingOrderHessian_congr {F G : ℝ → OrientedFrame o} {s t : ℝ} (h : F s = G t) :
    movingOrderHessian e F n s = movingOrderHessian e G n t := by
  simp only [movingOrderHessian, h]

omit [T2Space M] in
/-- A change of frames moves vectors small outside a window where it is the identity a little. -/
theorem frameChange_bounds {G : ℝ → OrientedFrame o} {C η lo hi : ℝ}
    (Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (V : P →L[ℝ] (ℝ →ᵇ Completion (PairFields e))) (hΘ : ∀ t, ‖Θ t‖ ≤ C * C)
    (hid : ∀ t, G t = F t → Θ t = ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (hG : ∀ t ∈ Icc lo hi, G t = F t) (hV : ∀ q t, t ∉ Icc lo hi → ‖V q t‖ ≤ η * ‖q‖)
    (hη : 0 ≤ η) :
    (∀ q, ‖mulOp Θ (V q) - V q‖ ≤ (C * C + 1) * η * ‖q‖) ∧
      ∀ q t, t ∉ Icc lo hi → ‖mulOp Θ (V q) t‖ ≤ C * C * η * ‖q‖ := by
  have hC := mul_self_nonneg C
  have h2 : ∀ q t, t ∉ Icc lo hi → ‖mulOp Θ (V q) t‖ ≤ C * C * η * ‖q‖ := fun q t ht => by
    rw [mulOp_apply, mul_assoc]
    exact (Θ t).le_of_opNorm_le_of_le (hΘ t) (hV q t ht)
  refine ⟨fun q => (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_, h2⟩
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
  by_cases ht : t ∈ Icc lo hi
  · rw [mulOp_apply, hid t (hG t ht), ContinuousLinearMap.id_apply, sub_self, norm_zero]
    positivity
  · linarith [norm_sub_le (mulOp Θ (V q) t) (V q t), h2 q t ht, hV q t ht]

/-- **A piece put at another time.**  Its coordinates take up the change of the weight. -/
theorem GluingPiece.exists_translate (p : GluingPiece e n d F B β P Y) (a : ℝ) :
    ∃ q : GluingPiece e n d (fun t => F (t - a)) (B.compContinuous (ContinuousMap.addRight (-a)))
      (β.transport (shift a) (shift (-a))) P Y,
      (∀ c η lo hi, p.IsTight c η lo hi → q.IsTight c η (lo + a) (hi + a)) ∧
      (∀ (h : β.m = (β.transport (shift a) (shift (-a))).m) x,
        q.unknowns x = p.unknowns (Real.exp (d * a) • fun i => x (Fin.cast h i))) ∧
      (∀ (h : (β.transport (shift a) (shift (-a))).n = β.n) y,
        q.equations y = Real.exp (-(d * a)) • fun i => p.equations y (Fin.cast h i)) ∧
      ∀ f y, q.sol (shiftPath (-a) f, y) =
        (shiftPath (-a) (p.sol (f, y)).1, (p.sol (f, y)).2) := by
  obtain ⟨R, hR, hn', hRf⟩ := p.solves.translate (-a)
  rw [neg_neg] at hR
  obtain ⟨eP, eY, hP, hY, hr, hM⟩ := p.reading.exists_shift a
  refine ⟨⟨(shiftPath (-a)).comp p.vec, p.form.comp (shiftPath a), p.mat, R, eP.trans p.unknowns,
    p.equations.trans eY, ?_, ?_, ?_⟩, fun c η lo hi hp => ⟨hn'.trans hp.norm_sol,
      by linarith [hp.le],
      fun q t ht => hp.small q (t + -a) fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      fun v w hvw => hp.window _ _ fun t ht =>
        hvw (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
    fun h x => congrArg p.unknowns (hP h x), fun h y => hY h (p.equations y), hRf⟩
  · convert hR using 1
    · funext t
      exact movingOrderHessian_congr (by rw [sub_eq_add_neg])
    · rfl
  · convert hr using 1 <;> rfl
  · refine Eq.trans ?_ hM
    rw [← p.mat_eq]
    rfl

variable {P' Y' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- **Two borders side by side.**  A solution operator of both pieces, with their vectors changed
to the new frames, is a piece of the concatenated border. -/
theorem exists_gluingPiece_append {F₀ F₁ : ℝ → OrientedFrame o} {k lo hi η : ℝ} {T₀ T₁ : Set ℝ}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {β₀ β₁ : Border (PairPath M) (PairPath M)} (p₀ : GluingPiece e n d F₀ B₀ β₀ P Y)
    (p₁ : GluingPiece e n d F₁ B₁ β₁ P' Y')
    {Θ₀ Θ₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hΘ₀ : ∀ (u : smoothPaths M) t,
      Θ₀ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F₀ u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t))
    (hΘ₁ : ∀ (u : smoothPaths M) t,
      Θ₁ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F₁ u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t))
    (hw₀ : ∀ t ∈ T₀, F₀ t = F t) (hw₁ : ∀ t ∈ T₁, F₁ t = F t)
    (hQ₀ : ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t ∈ T₀, v t = w t) → p₀.form v = p₀.form w)
    (hQ₁ : ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t ∈ T₁, v t = w t) → p₁.form v = p₁.form w)
    (hT₀ : T₀ ⊆ Icc lo hi) (hT₁ : T₁ ⊆ Icc lo hi) (hle : lo ≤ hi)
    (hc₀ : ∀ q t, t ∉ Icc lo hi → ‖mulOp Θ₀ (p₀.vec q) t‖ ≤ η * ‖q‖)
    (hc₁ : ∀ q t, t ∉ Icc lo hi → ‖mulOp Θ₁ (p₁.vec q) t‖ ≤ η * ‖q‖) (hη : 0 ≤ η)
    {S : (ℝ →ᵇ Completion (PairFields e)) × Y × Y' →L[ℝ]
      (ℝ →ᵇ Completion (PairFields e)) × P × P'}
    (hS : IsSolutionOperator toCompletion (movingOrderHessian e F n) B
      (((mulOp Θ₀).comp p₀.vec).coprod ((mulOp Θ₁).comp p₁.vec)) (p₀.form.prod p₁.form)
      (p₀.mat.prodMap p₁.mat) S) (hnS : ‖S‖ ≤ k) :
    ∃ q : GluingPiece e n d F B (β₀.append β₁) (P × P') (Y × Y'), q.sol = S ∧
      q.IsTight k (2 * η) lo hi ∧
      (∀ (h : β₀.m + β₁.m = (β₀.append β₁).m) x, q.unknowns x =
        (p₀.unknowns fun i => x (Fin.cast h (Fin.castAdd β₁.m i)),
          p₁.unknowns fun i => x (Fin.cast h (Fin.natAdd β₀.m i)))) ∧
      ∀ (h : (β₀.append β₁).n = β₀.n + β₁.n) y i, q.equations y i =
        Fin.append (p₀.equations y.1) (p₁.equations y.2) (Fin.cast h i) := by
  obtain ⟨eP, eY, hP, hY, hrd, hM⟩ :=
    (p₀.reading.reframe hΘ₀ T₀ hw₀ fun v w h => congrArg p₀.equations (hQ₀ v w h)).exists_append
      (p₁.reading.reframe hΘ₁ T₁ hw₁ fun v w h => congrArg p₁.equations (hQ₁ v w h))
  obtain ⟨g₁, g₂, g₃⟩ := comp_prodCongr ((mulOp Θ₀).comp p₀.vec) ((mulOp Θ₁).comp p₁.vec)
    p₀.form p₁.form p₀.mat p₁.mat p₀.unknowns p₁.unknowns p₀.equations p₁.equations eP eY
  simp only [ContinuousLinearMap.comp_assoc] at g₁ hrd
  rw [g₁, g₂] at hrd
  rw [← p₀.mat_eq, ← p₁.mat_eq, g₃] at hM
  refine ⟨⟨_, _, _, S, _, _, hS, hrd, hM⟩, rfl, ⟨hnS, hle, fun x t ht => ?_,
    fun v w h => Prod.ext (hQ₀ v w fun t ht => h t (hT₀ ht)) (hQ₁ v w fun t ht => h t (hT₁ ht))⟩,
    fun h x => congrArg (Prod.map p₀.unknowns p₁.unknowns) (hP h x),
    fun h y i => hY h (p₀.equations y.1, p₁.equations y.2) i⟩
  show ‖mulOp Θ₀ (p₀.vec x.1) t + mulOp Θ₁ (p₁.vec x.2) t‖ ≤ _
  refine (norm_add_le_of_le (hc₀ x.1 t ht) (hc₁ x.2 t ht)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (norm_fst_le x) hη,
    mul_le_mul_of_nonneg_left (norm_snd_le x) hη]

/-- The pieces `q` and `q'` are `p₀` and `p₁` glued at `m`, in both orders of the borders: their
coordinates are those of both, they have the same solutions, and for data of one side, small by `η`
on the other, these are within `δ` of those of that piece there, `L` away from `m`. -/
structure GluingPiece.IsGlued {F₀ F₁ : ℝ → OrientedFrame o}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {β₀ β₁ : Border (PairPath M) (PairPath M)} (p₀ : GluingPiece e n d F₀ B₀ β₀ P Y)
    (p₁ : GluingPiece e n d F₁ B₁ β₁ P' Y')
    (q : GluingPiece e n d F B (β₀.append β₁) (P × P') (Y × Y'))
    (q' : GluingPiece e n d F B (β₁.append β₀) (P' × P) (Y' × Y)) (L η δ m : ℝ) : Prop where
  /-- The unknowns. -/
  unknowns_eq : ∀ (h : β₀.m + β₁.m = (β₀.append β₁).m) x, q.unknowns x =
    (p₀.unknowns fun i => x (Fin.cast h (Fin.castAdd β₁.m i)),
      p₁.unknowns fun i => x (Fin.cast h (Fin.natAdd β₀.m i)))
  /-- The equations. -/
  equations_eq : ∀ (h : (β₀.append β₁).n = β₀.n + β₁.n) y i, q.equations y i =
    Fin.append (p₀.equations y.1) (p₁.equations y.2) (Fin.cast h i)
  /-- The unknowns in the other order. -/
  unknowns_eq' : ∀ (h : β₁.m + β₀.m = (β₁.append β₀).m) x, q'.unknowns x =
    (p₁.unknowns fun i => x (Fin.cast h (Fin.castAdd β₀.m i)),
      p₀.unknowns fun i => x (Fin.cast h (Fin.natAdd β₁.m i)))
  /-- The equations in the other order. -/
  equations_eq' : ∀ (h : (β₁.append β₀).n = β₁.n + β₀.n) y i, q'.equations y i =
    Fin.append (p₁.equations y.1) (p₀.equations y.2) (Fin.cast h i)
  /-- The same solutions. -/
  swap : ∀ f y y', q'.sol (f, (y', y)) =
    ((q.sol (f, (y, y'))).1, (q.sol (f, (y, y'))).2.2, (q.sol (f, (y, y'))).2.1)
  /-- Near the first piece for its data. -/
  near_left : ∀ f y, (∀ t, m - L ≤ t → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
    ‖(q.sol (f, (y, 0))).2.1 - (p₀.sol (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
      ∀ t, t ≤ m - L → ‖(q.sol (f, (y, 0))).1 t - (p₀.sol (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖)
  /-- Near the second piece for its data. -/
  near_right : ∀ f y, (∀ t, t ≤ m + L → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
    ‖(q.sol (f, (0, y))).2.2 - (p₁.sol (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
      ∀ t, m + L ≤ t → ‖(q.sol (f, (0, y))).1 t - (p₁.sol (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖)

variable [ConnectedSpace M]

/-- **Gluing pieces.**  Pieces with windows far on the two sides of a middle glue, along frames
which are theirs on their sides and a term near theirs there, to pieces in both orders of the
borders, with bounds from theirs alone.  For data of one piece their solutions are near those of
that piece on its side. -/
theorem exists_glued_gluingPiece [CompleteSpace P] [CompleteSpace P'] [CompleteSpace Y]
    [CompleteSpace Y'] {c C δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ {F F₀ F₁ : ℝ → OrientedFrame o} {a a₀ a₁ : ℝ}
        {B B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
        {β₀ β₁ : Border (PairPath M) (PairPath M)} (p₀ : GluingPiece e n d F₀ B₀ β₀ P Y)
        (p₁ : GluingPiece e n d F₁ B₁ β₁ P' Y') {m lo₀ hi₀ lo₁ hi₁ η₀ : ℝ},
        2 ≤ n → IsRestingPath e F a → IsRestingPath e F₀ a₀ → IsRestingPath e F₁ a₁ →
        (∀ t, IsFrameBound e n C (F t)) → (∀ t, IsFrameBound e n C (F₀ t)) →
        (∀ t, IsFrameBound e n C (F₁ t)) →
        p₀.IsTight c η₀ lo₀ hi₀ → p₁.IsTight c η₀ lo₁ hi₁ → 0 ≤ η₀ → η₀ ≤ η →
        hi₀ + L < m → m + L < lo₁ →
        (∀ t, t ≤ m + L → F t = F₀ t) → (∀ t, m - L ≤ t → F t = F₁ t) →
        (∀ t, t ≤ m + L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, m - L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
        ∃ (q : GluingPiece e n d F B (β₀.append β₁) (P × P') (Y × Y'))
          (q' : GluingPiece e n d F B (β₁.append β₀) (P' × P) (Y' × Y)),
          q.IsTight (48 * c) (2 * (C * C) * η₀) lo₀ hi₁ ∧
          q'.IsTight (48 * c) (2 * (C * C) * η₀) lo₀ hi₁ ∧ p₀.IsGlued p₁ q q' L η δ m := by
  obtain ⟨L, ε, η', hL, hε, hη', hmid⟩ := exists_gluedOperator_middle
    (i := (toCompletion : PairFields e →ₗ[ℝ] Completion (PairFields e))) (S := PairFields e)
    (P := P) (P' := P') (Y := Y) (Y' := Y') hc hδ
  have hCC : 0 ≤ C * C := mul_self_nonneg C
  obtain ⟨η, hη⟩ : ∃ η, η = η' / (C * C + 1) := ⟨_, rfl⟩
  have hηle : η ≤ η' := (le_of_eq hη).trans (div_le_self hη'.le (le_add_of_nonneg_left hCC))
  have hη0 : 0 < η := lt_of_lt_of_eq (div_pos hη' (add_pos_of_nonneg_of_pos hCC one_pos)) hη.symm
  refine ⟨L, ε, η, hL, hε, hη0, ?_⟩
  intro F F₀ F₁ a a₀ a₁ B B₀ B₁ β₀ β₁ p₀ p₁ m lo₀ hi₀ lo₁ hi₁ η₀ hn hF hF₀ hF₁ hC hC₀ hC₁
    hp₀ hp₁ hη₀0 hη₀ hhi hlo hl hr hBl hBr
  obtain ⟨Θ₀, hΘ₀, hΘ₀i, hΘ₀n⟩ := exists_frameChange hF₀ hF hn
  obtain ⟨Θ₁, hΘ₁, hΘ₁i, hΘ₁n⟩ := exists_frameChange hF₁ hF hn
  have hη₀' : η₀ ≤ η' := hη₀.trans hηle
  have hη₀C : (C * C + 1) * η₀ ≤ η' := by
    rw [hη, le_div_iff₀ (by positivity)] at hη₀
    linarith
  have hw₀ : ∀ t ∈ Icc lo₀ hi₀, F₀ t = F t := fun t ht => (hl t (by linarith [ht.2])).symm
  have hw₁ : ∀ t ∈ Icc lo₁ hi₁, F₁ t = F t := fun t ht => (hr t (by linarith [ht.1])).symm
  obtain ⟨hb₀, hc₀⟩ := frameChange_bounds Θ₀ p₀.vec (hΘ₀n C hC₀ hC) hΘ₀i hw₀ hp₀.small hη₀0
  obtain ⟨hb₁, hc₁⟩ := frameChange_bounds Θ₁ p₁.vec (hΘ₁n C hC₁ hC) hΘ₁i hw₁ hp₁.small hη₀0
  obtain ⟨S, hS, hnS, hnl, hnr⟩ := hmid (V := (mulOp Θ₀).comp p₀.vec)
    (V' := (mulOp Θ₁).comp p₁.vec) p₀.solves p₁.solves
    (continuous_movingOrderHessian e F hF.smooth n) hp₀.norm_sol hp₁.norm_sol
    (fun t ht => movingOrderHessian_congr (hl t ht))
    (fun t ht => movingOrderHessian_congr (hr t ht)) hBl hBr
    (fun q t ht => (hp₀.small q t fun hm => by linarith [hm.2]).trans
      (mul_le_mul_of_nonneg_right hη₀' (norm_nonneg q)))
    (fun q t ht => (hp₁.small q t fun hm => by linarith [hm.1]).trans
      (mul_le_mul_of_nonneg_right hη₀' (norm_nonneg q)))
    (fun v w hvw => hp₀.window v w fun t ht => hvw t (by linarith [ht.2]))
    (fun v w hvw => hp₁.window v w fun t ht => hvw t (by linarith [ht.1]))
    (fun q => (hb₀ q).trans (mul_le_mul_of_nonneg_right hη₀C (norm_nonneg q)))
    (fun q => (hb₁ q).trans (mul_le_mul_of_nonneg_right hη₀C (norm_nonneg q)))
  have hs₀ : Icc lo₀ hi₀ ⊆ Icc lo₀ hi₁ := Icc_subset_Icc le_rfl (by linarith [hp₁.le])
  have hs₁ : Icc lo₁ hi₁ ⊆ Icc lo₀ hi₁ := Icc_subset_Icc (by linarith [hp₀.le]) le_rfl
  have hle : lo₀ ≤ hi₁ := by linarith [hp₀.le, hp₁.le]
  have hd₀ := fun q t (ht : t ∉ Icc lo₀ hi₁) => hc₀ q t fun hm => ht (hs₀ hm)
  have hd₁ := fun q t (ht : t ∉ Icc lo₀ hi₁) => hc₁ q t fun hm => ht (hs₁ hm)
  obtain ⟨q, hq, hqt, hqP, hqY⟩ := exists_gluingPiece_append p₀ p₁ hΘ₀ hΘ₁ hw₀ hw₁
    hp₀.window hp₁.window hs₀ hs₁ hle hd₀ hd₁ (by positivity) hS hnS
  obtain ⟨S', hS', hnS', hS'v⟩ := hS.exists_swap
  obtain ⟨q', hq', hqt', hqP', hqY'⟩ := exists_gluingPiece_append p₁ p₀ hΘ₁ hΘ₀ hw₁ hw₀
    hp₁.window hp₀.window hs₁ hs₀ hle hd₁ hd₀ (by positivity) hS' (hnS'.trans hnS)
  rw [← mul_assoc] at hqt hqt'
  subst hq hq'
  exact ⟨q, q', hqt, hqt', hqP, hqY, hqP', hqY', hS'v,
    fun f y hf => hnl f y fun t ht => (hf t ht).trans
      (mul_le_mul_of_nonneg_right hηle (add_nonneg (norm_nonneg f) (norm_nonneg y))),
    fun f y hf => hnr f y fun t ht => (hf t ht).trans
      (mul_le_mul_of_nonneg_right hηle (add_nonneg (norm_nonneg f) (norm_nonneg y)))⟩

end FarTopology.InstantonClosed

end
