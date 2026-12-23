/-
The relative signs of framings of a piece of spliced paths.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramingSigns
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SplicedPieces
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingComplexOperator

/-!
# Signs of framings of pieces of spliced paths

Two borders framing a switch square of a piece, put at its time after a framing of the other
piece, frame the squares of the spliced paths.  For data of the piece moved to its time their
solutions tend, seen from there, to those of the piece, so in the end their relative sign is that
of the piece.

## Main definitions

* `FarTopology.InstantonClosed.GluingPiece.IsNearMoved`: a glued piece near a moved one.
* `FarTopology.InstantonClosed.IsSplicedTerm`: terms coming near two moved terms on their sides.

## Main results

* `FarTopology.InstantonClosed.eventually_relSign_spliced_left`,
  `FarTopology.InstantonClosed.eventually_relSign_spliced_right`: the signs.
* `FarTopology.InstantonClosed.isGluedPiece_of_models_left`,
  `FarTopology.InstantonClosed.isGluedPiece_of_models_right`: glued pieces.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Abstract

variable {E A B' Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B'] [NormedSpace ℝ B'] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- Scaled data of the second of two borders have scaled solutions. -/
theorem clm_smul_snd (T : E × A × B' →L[ℝ] Z) (a : ℝ) (u : E) (v : B') :
    T (a • u, ((0 : A), a • v)) = a • T (u, (0, v)) := by
  rw [← map_smul]
  simp

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {n : ℕ} {d : ℝ}
  {F : ℝ → OrientedFrame o} {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {P Y P' Y' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- The piece `q` of `z` and then the border of `p` put at the time `c` has the frames of `p`
moved by `c` near `c`, its coordinates, and, for data `f`, `y` moved there, solutions within `δ` of
those of `p` up to the distance `ρ` from `c`. -/
structure GluingPiece.IsNearMoved {z g : Border (PairPath M) (PairPath M)}
    {G : ℝ → OrientedFrame o}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} (c : ℝ)
    (p : GluingPiece e n d F B g P Y)
    (q : GluingPiece e n d G B' (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y))
    (f : ℝ →ᵇ Completion (PairFields e)) (y : Y) (δ ρ : ℝ) : Prop where
  /-- The frames. -/
  window : ∀ t, |t| ≤ ρ → G (t + c) = F t
  /-- The unknowns. -/
  unknowns_eq : ∀ (h : z.m + g.m = (z.append (g.transport (shift c) (shift (-c)))).m) x,
    (q.unknowns x).2 = p.unknowns (Real.exp (d * c) • fun i => x (Fin.cast h (Fin.natAdd z.m i)))
  /-- The equations. -/
  equations_eq : ∀ (h : (z.append (g.transport (shift c) (shift (-c)))).n = z.n + g.n) y i,
    q.equations (0, y) i =
      Fin.append 0 (Real.exp (-(d * c)) • p.equations y) (Fin.cast h i)
  /-- The solutions. -/
  near : ∃ Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
    (∀ (u : smoothPaths M) t,
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e (fun s => F (s - c)) u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G u t)) ∧
    ‖(q.sol (mulOp Θ (shiftPath (-c) f), (0, y))).2.2 - (p.sol (f, y)).2‖ ≤ δ ∧
    ∀ t, |t| ≤ ρ →
      ‖(q.sol (mulOp Θ (shiftPath (-c) f), (0, y))).1 (t + c) - (p.sol (f, y)).1 t‖ ≤ δ

variable [ConnectedSpace M]

omit [T2Space M] [ConnectedSpace M] in
/-- Where the frames are those moved by `c` the fields are those of the path seen from `c`. -/
theorem pathPairFields_moved {G : ℝ → OrientedFrame o} {c t : ℝ} (hG : G (t + c) = F t)
    (u u' : smoothPaths M) (hu : (u' : PairPath M) = shift (-c) (u : PairPath M)) :
    pathPairFields e F u' t = pathPairFields e G u (t + c) := by
  refine FrameFields.ext' (funext fun x => ?_)
  rw [pathPairFields_apply, pathPairFields_apply, hG]
  congr 2
  refine toPair_injective ?_
  rw [toPair_smoothField, toPair_smoothField, hu, shift, sub_neg_eq_add]

omit [ConnectedSpace M] in
/-- Scaled data moved to `c` have the unknowns of the piece among their solutions. -/
theorem GluingPiece.IsNearMoved.unknowns_near {z g : Border (PairPath M) (PairPath M)}
    {G : ℝ → OrientedFrame o} {c δ ρ : ℝ}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {p : GluingPiece e n d F B g P Y}
    {q : GluingPiece e n d G B' (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y)}
    {f : ℝ →ᵇ Completion (PairFields e)} {y : Y} (hq : GluingPiece.IsNearMoved c p q f y δ ρ)
    {Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h2 : ‖(q.sol (mulOp Θ (shiftPath (-c) f), (0, y))).2.2 - (p.sol (f, y)).2‖ ≤ δ)
    (h : z.m + g.m = (z.append (g.transport (shift c) (shift (-c)))).m) :
    ‖p.unknowns (fun i => q.unknowns.symm
        (Real.exp (d * c) • q.sol (mulOp Θ (shiftPath (-c) f), (0, y))).2
        (Fin.cast h (Fin.natAdd z.m i))) - (p.sol (f, y)).2‖ ≤ δ := by
  have k := hq.unknowns_eq h (q.unknowns.symm
    (Real.exp (d * c) • q.sol (mulOp Θ (shiftPath (-c) f), (0, y))).2)
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul p.unknowns] at k
  exact le_of_eq_of_le
    (congrArg (‖· - _‖) (smul_right_injective P (Real.exp_ne_zero (d * c)) k).symm) h2

omit [ConnectedSpace M] in
/-- The data of a piece moved to `c`, read along the frames changed by `Θ`. -/
theorem moved_datum_apply {G : ℝ → OrientedFrame o} {c : ℝ}
    {Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hΘ : ∀ (u : smoothPaths M) t,
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e (fun s => F (s - c)) u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G u t))
    {w w' : smoothPaths M} (hw : (w' : PairPath M) = shift c (w : PairPath M))
    {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) (t : ℝ) :
    (Real.exp (d * c) • mulOp Θ (shiftPath (-c) f)) t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G w' t) := by
  rw [BoundedContinuousFunction.coe_smul]
  simp only [mulOp_apply, shiftPath_apply]
  rw [hf, map_smul, smul_smul, ← Real.exp_add, ← hΘ,
    pathPairFields_shift c (u₀ := w) (fun s => by rw [hw]; rfl), sub_eq_add_neg t c,
    show d * c + d * (t + -c) = d * t by ring]

omit [ConnectedSpace M] in
/-- The coordinates of data of the second border moved to `c`. -/
theorem GluingPiece.IsNearMoved.symm_equations {z g : Border (PairPath M) (PairPath M)}
    {G : ℝ → OrientedFrame o} {c δ ρ : ℝ}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {p : GluingPiece e n d F B g P Y}
    {q : GluingPiece e n d G B' (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y)}
    {f : ℝ →ᵇ Completion (PairFields e)} {y' : Y} (hq : GluingPiece.IsNearMoved c p q f y' δ ρ)
    (y : Fin g.n → ℝ) (hk : (z.append (g.transport (shift c) (shift (-c)))).n = z.n + g.n) :
    q.equations.symm (fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i)) =
      (0, Real.exp (d * c) • p.equations.symm y) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (funext fun i => by
    rw [hq.equations_eq hk, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul, ContinuousLinearEquiv.apply_symm_apply])

omit [ConnectedSpace M] in
/-- Scaled readings seen from `c`. -/
theorem reading_moved {G : ℝ → OrientedFrame o} {c t : ℝ} (hG : G (t + c) = F t)
    {u u' : smoothPaths M} (hu : (u' : PairPath M) = shift (-c) (u : PairPath M))
    {x : Completion (PairFields e)}
    (h : Real.exp (d * c) • x = Real.exp (d * (t + c)) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G u (t + c))) :
    Real.exp (d * t) • (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
      (pathPairFields e F u' t) = x := by
  refine smul_right_injective _ (Real.exp_ne_zero (d * c)) ?_
  show Real.exp (d * c) • _ = Real.exp (d * c) • _
  rw [smul_smul, ← Real.exp_add, ← mul_add, add_comm c t, pathPairFields_moved hG u u' hu]
  exact h.symm

/-- **A piece after a common border solves for moved data.**  Seen from the time of the piece its
solutions are read by those of the glued piece. -/
theorem exists_solve_moved {D : PairPath M → PairPath M} {c δ ρ : ℝ} {G : ℝ → OrientedFrame o}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {z g : Border (PairPath M) (PairPath M)} {p : GluingPiece e n d F B g P Y}
    (q : GluingPiece e n d G B' (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y))
    (hD : IsReadOperator e G n d D B') {w : smoothPaths M}
    (hw : (w : PairPath M) ∈ orientationSubmodule e)
    (hwd : (w : PairPath M) ∈ weightedPaths e d d) {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, f t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F w t)) (y : Fin g.n → ℝ)
    (hq : GluingPiece.IsNearMoved c p q f (p.equations.symm y) δ ρ)
    (hm : z.m + g.m = (z.append (g.transport (shift c) (shift (-c)))).m)
    (hk : (z.append (g.transport (shift c) (shift (-c)))).n = z.n + g.n) :
    ∃ u : smoothPaths M,
      (u : PairPath M) = shift (-c) (Border.solve D (orientationSubmodule e : Set (PairPath M))
        (z.append (g.transport (shift c) (shift (-c)))).ψ
        (z.append (g.transport (shift c) (shift (-c)))).Q
        (z.append (g.transport (shift c) (shift (-c)))).M
        (shift c (w : PairPath M), fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i))).1 ∧
      ‖p.unknowns (fun j => (Border.solve D (orientationSubmodule e : Set (PairPath M))
          (z.append (g.transport (shift c) (shift (-c)))).ψ
          (z.append (g.transport (shift c) (shift (-c)))).Q
          (z.append (g.transport (shift c) (shift (-c)))).M
          (shift c (w : PairPath M), fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i))).2
            (Fin.cast hm (Fin.natAdd z.m j))) - (p.sol (f, p.equations.symm y)).2‖ ≤ δ ∧
      ∀ t, |t| ≤ ρ → ‖Real.exp (d * t) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (pathPairFields e F u t) - (p.sol (f, p.equations.symm y)).1 t‖ ≤ δ := by
  obtain ⟨Θ, hΘ, h2, h1⟩ := hq.near
  obtain ⟨w', hw'⟩ : ∃ w' : smoothPaths M, (w' : PairPath M) = shift c (w : PairPath M) :=
    ⟨⟨_, orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule c hw)⟩, rfl⟩
  obtain ⟨u, hu, hsol, hut⟩ := q.exists_solve hD w'
    (hw' ▸ shift_mem_orientationSubmodule c hw) (hw' ▸ shift_mem_weightedPaths c hwd)
    (moved_datum_apply hΘ hw' hf)
    fun i => Fin.append (0 : Fin z.n → ℝ) y (Fin.cast hk i)
  rw [hq.symm_equations y hk, clm_smul_snd] at hsol hut
  rw [← hw', hsol]
  refine ⟨⟨shift (-c) (u : PairPath M),
    orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule (-c) hu)⟩, rfl,
    hq.unknowns_near h2 hm, fun t ht => le_of_eq_of_le
      (congrArg (‖· - _‖) (reading_moved (hq.window t ht) rfl (hut (t + c)))) (h1 t ht)⟩

variable {X : Type*} {l : Filter X} {D : X → PairPath M → PairPath M}
  {D₁ : PairPath M → PairPath M} {mz kz : ℕ} {φ : X → Fin mz → PairPath M}
  {R : X → PairPath M → Fin kz → ℝ} {N : X → Matrix (Fin kz) (Fin mz) ℝ} {c : X → ℝ}

/-- **Signs from near moved solutions.**  If pieces of two borders moved to the times `c` after a
common one have, for moved data which vanish far out, solutions which tend near those times to
those of a piece of the second border, their relative sign is in the end that of the two
borders. -/
theorem eventually_relSign_append_moved (hn : 2 ≤ n)
    (hD : ∀ᶠ x in l, IsLinearMap ℝ fun u : orientationSubmodule e => D x u)
    (hD₁ : IsLinearMap ℝ fun u : orientationSubmodule e => D₁ u)
    {g g' : Border (PairPath M) (PairPath M)}
    {Ψ : (Fin g.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g.n → ℝ)}
    {Ψ' : (Fin g'.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin g'.n → ℝ)}
    (hr : IsBorderReading e F n d g Ψ Q) (hr' : IsBorderReading e F n d g' Ψ' Q')
    (hg : g.IsFraming D₁ (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hg' : g'.IsFraming D₁ (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (h₁ : IsReadOperator e F n d D₁ B) (p : GluingPiece e n d F B g' P Y)
    (hglue : ∀ᶠ x in l, (Border.append ⟨mz, kz, φ x, R x, N x⟩
        (g.transport (shift (c x)) (shift (-c x)))).IsFraming (D x) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      (Border.append ⟨mz, kz, φ x, R x, N x⟩
        (g'.transport (shift (c x)) (shift (-c x)))).IsFraming (D x) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M))
    (hnear : ∀ f : ℝ →ᵇ Completion (PairFields e), Tendsto f (cocompact ℝ) (𝓝 0) → ∀ y : Y,
      ∀ δ > (0 : ℝ), ∀ ρ : ℝ, ∀ᶠ x in l, ∃ G B', IsReadOperator e G n d (D x) B' ∧
        ∃ q : GluingPiece e n d G B' (Border.append ⟨mz, kz, φ x, R x, N x⟩
            (g'.transport (shift (c x)) (shift (-c x)))) (P' × P) (Y' × Y),
          GluingPiece.IsNearMoved (c x) p q f y δ ρ) :
    ∀ᶠ x in l, relSign (D x) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M)
        (Border.append ⟨mz, kz, φ x, R x, N x⟩ (g.transport (shift (c x)) (shift (-c x))))
        (Border.append ⟨mz, kz, φ x, R x, N x⟩ (g'.transport (shift (c x)) (shift (-c x)))) =
      relSign D₁ (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e)
        (evalForms M) g g' := by
  obtain ⟨m, k, ψ, Qg, Mg⟩ := g
  obtain ⟨m', k', ψ', Qg', Mg'⟩ := g'
  refine eventually_relSign_append hD hD₁ (fun x => (shiftEquiv M (c x)).toLinearMap)
    (fun x => shift (-c x)) hg hg'
    (hglue.mono fun x hx => ⟨hx.1, hx.2, fun w hw => shift_mem_orientationSubmodule _ hw⟩)
    fun w hw y => ?_
  intro s u₀
  obtain ⟨v, f, rfl, hvm, hvw, hf0, hf⟩ := exists_readingDatum hr hr' hw
  obtain ⟨v₀, -, hv₀, hv₀t⟩ := p.exists_solve h₁ v hvm hvw hf y
  have hu₀ : u₀ = ((v₀ : PairPath M), p.unknowns.symm (p.sol (f, p.equations.symm y)).2) := hv₀
  have key : ∀ δ > (0 : ℝ), ∀ ρ : ℝ, ∀ᶠ x in l, ∃ u : smoothPaths M,
      (u : PairPath M) = shift (-c x) (s x).1 ∧
      ‖p.unknowns (fun j => (s x).2 (Fin.natAdd mz j)) - (p.sol (f, p.equations.symm y)).2‖ ≤ δ ∧
      ∀ t, |t| ≤ ρ → ‖Real.exp (d * t) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
            (pathPairFields e F u t) - (p.sol (f, p.equations.symm y)).1 t‖ ≤ δ := by
    intro δ hδ ρ
    filter_upwards [hnear f hf0 (p.equations.symm y) δ hδ ρ] with x hx
    obtain ⟨G, B', hB', q, hq⟩ := hx
    exact exists_solve_moved q hB' hvm hvw hf y hq rfl rfl
  refine ⟨?_, fun r hr0 => ?_⟩
  · have h : Tendsto (fun x => p.unknowns fun j => (s x).2 (Fin.natAdd mz j)) l
        (𝓝 (p.sol (f, p.equations.symm y)).2) := Metric.tendsto_nhds.2 fun ε hε =>
      (key (ε / 2) (half_pos hε) 0).mono fun x ⟨_, _, h, _⟩ => by
        rw [dist_eq_norm]
        exact h.trans_lt (half_lt_self hε)
    have h' := (p.unknowns.symm.continuous.tendsto _).comp h
    simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h'
    rw [hu₀]
    exact h'
  · obtain ⟨t, ℓ, hℓ⟩ := exists_readingEval (e := e) F hn d hr0
    rw [hu₀]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hc : 0 < ε / (‖ℓ‖ + 1) := by positivity
    filter_upwards [key _ hc |t|] with x hx
    obtain ⟨u, hu, -, h⟩ := hx
    rw [← hu, hℓ u, hℓ v₀, ← hv₀t t, Real.dist_eq, ← map_sub]
    refine lt_of_le_of_lt ((Real.norm_eq_abs _).symm.le.trans
      ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h t le_rfl) ℓ.opNorm_nonneg))) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm ε]
    linarith

/-- A path which vanishes far out is small beyond a time, and it is zero or somewhere not. -/
theorem exists_time_of_vanishing {H : Type*} [NormedAddCommGroup H] {f : ℝ →ᵇ H}
    (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    ∃ t₁ κ : ℝ, 0 < κ ∧ (f = 0 ∨ κ ≤ ‖f t₁‖) ∧
      ∀ ζ > 0, ∃ S, ∀ t, S ≤ |t| → ‖f t‖ ≤ ζ := by
  have hS : ∀ ζ > (0 : ℝ), ∃ S, ∀ t, S ≤ |t| → ‖f t‖ ≤ ζ := fun ζ hζ => by
    rw [cocompact_eq_atBot_atTop, tendsto_sup] at hf
    obtain ⟨S₀, h₀⟩ := eventually_atBot.1 (hf.1.norm.eventually (ge_mem_nhds
      (show ‖(0 : H)‖ < ζ by rwa [norm_zero])))
    obtain ⟨S₁, h₁⟩ := eventually_atTop.1 (hf.2.norm.eventually (ge_mem_nhds
      (show ‖(0 : H)‖ < ζ by rwa [norm_zero])))
    refine ⟨max (-S₀) S₁, fun t ht => ?_⟩
    rcases le_abs'.1 ht with h | h
    · exact h₀ t (by linarith [le_max_left (-S₀) S₁])
    · exact h₁ t ((le_max_right _ _).trans h)
  by_cases h : f = 0
  · exact ⟨0, 1, one_pos, .inl h, hS⟩
  · obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
      by_contra! h0
      exact h (BoundedContinuousFunction.ext h0)
    exact ⟨t, ‖f t‖, norm_pos_iff.2 ht, .inr le_rfl, hS⟩

/-- **Moved data.**  Data moved to `c` and read along frames which are theirs on `S` change by
little, and off `S` they stay small in proportion to their size. -/
theorem exists_moved_data (hn : 2 ≤ n) {G : ℝ → OrientedFrame o} {r r' c C ζ η : ℝ}
    (hF : IsRestingPath e F r) (hG : IsRestingPath e G r') (hbF : ∀ t, IsFrameBound e n C (F t))
    (hbG : ∀ t, IsFrameBound e n C (G t)) {S : Set ℝ} (hS : ∀ t ∈ S, G t = F (t - c))
    (hζ : 0 ≤ ζ) (hη : 0 ≤ η) {f : ℝ →ᵇ Completion (PairFields e)}
    (hf : ∀ t, t ∉ S → ‖f (t - c)‖ ≤ ζ) {t₁ κ : ℝ} (hκ : f = 0 ∨ κ ≤ ‖f t₁‖) (ht₁ : t₁ + c ∈ S)
    (hζκ : C * C * ζ ≤ η * κ) :
    ∃ Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ (u : smoothPaths M) t,
        Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e (fun s => F (s - c)) u t)) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e G u t)) ∧
      ‖mulOp Θ (shiftPath (-c) f) - shiftPath (-c) f‖ ≤ (C * C + 1) * ζ ∧
      ‖mulOp Θ (shiftPath (-c) f)‖ ≤ (C * C + 1) * ‖f‖ ∧
      ∀ k : ℝ, 0 ≤ k → ∀ t, t ∉ S →
        ‖mulOp Θ (shiftPath (-c) f) t‖ ≤ η * (‖mulOp Θ (shiftPath (-c) f)‖ + k) := by
  obtain ⟨Θ, hΘ, hid, hΘn⟩ := exists_frameChange (hF.comp_sub c) hG hn
  have hCC := mul_self_nonneg C
  have hΘC := hΘn C (fun t => hbF (t - c)) hbG
  have hin : ∀ t ∈ S, mulOp Θ (shiftPath (-c) f) t = f (t - c) := fun t ht => by
    rw [mulOp_apply, hid t (hS t ht).symm, ContinuousLinearMap.id_apply, shiftPath_apply,
      sub_eq_add_neg]
  have hout : ∀ t, t ∉ S → ‖mulOp Θ (shiftPath (-c) f) t‖ ≤ C * C * ζ := fun t ht => by
    rw [mulOp_apply]
    refine (Θ t).le_of_opNorm_le_of_le (hΘC t) ?_
    rw [shiftPath_apply, ← sub_eq_add_neg]
    exact hf t ht
  have hall : ∀ t, ‖mulOp Θ (shiftPath (-c) f) t‖ ≤ C * C * ‖f‖ := fun t => by
    rw [mulOp_apply]
    exact (Θ t).le_of_opNorm_le_of_le (hΘC t) (f.norm_coe_le_norm _)
  refine ⟨Θ, hΘ, (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_,
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
      (hall t).trans (by linarith [norm_nonneg f]), fun k hk t ht => ?_⟩
  · rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    by_cases ht : t ∈ S
    · rw [hin t ht, shiftPath_apply, ← sub_eq_add_neg, sub_self, norm_zero]
      positivity
    · refine (norm_sub_le _ _).trans ?_
      rw [shiftPath_apply, ← sub_eq_add_neg]
      linarith [hout t ht, hf t ht]
  · rcases hκ with h0 | h
    · rw [h0, map_zero, map_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      positivity
    · refine (hout t ht).trans (hζκ.trans (mul_le_mul_of_nonneg_left ?_ hη))
      have k₁ := (mulOp Θ (shiftPath (-c) f)).norm_coe_le_norm (t₁ + c)
      rw [hin _ ht₁, add_sub_cancel_right] at k₁
      linarith

/-- Solutions of changed moved data against the moved solutions. -/
theorem norm_translated_sub_le {H P₁ Y₁ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {R R₁ : (ℝ →ᵇ H) × Y₁ →L[ℝ] (ℝ →ᵇ H) × P₁} {c k : ℝ} {f f' : ℝ →ᵇ H} {y : Y₁}
    (hR : R (shiftPath (-c) f, y) = (shiftPath (-c) (R₁ (f, y)).1, (R₁ (f, y)).2))
    (hk : ‖R‖ ≤ k) :
    ‖(R (f', y)).2 - (R₁ (f, y)).2‖ ≤ k * ‖f' - shiftPath (-c) f‖ ∧
      ∀ t, ‖(R (f', y)).1 (t + c) - (R₁ (f, y)).1 t‖ ≤ k * ‖f' - shiftPath (-c) f‖ := by
  have h := R.le_of_opNorm_le hk ((f', y) - (shiftPath (-c) f, y))
  rw [map_sub, hR, Prod.norm_def, Prod.norm_def] at h
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, norm_nonneg, max_eq_left] at h
  refine ⟨(le_max_right _ _).trans h, fun t => ?_⟩
  have k₁ := (((R (f', y)).1 - shiftPath (-c) (R₁ (f, y)).1).norm_coe_le_norm (t + c)).trans
    ((le_max_left _ _).trans h)
  rwa [BoundedContinuousFunction.coe_sub, Pi.sub_apply, shiftPath_apply,
    add_neg_cancel_right] at k₁

section Glued

variable {G F' : ℝ → OrientedFrame o} {z g : Border (PairPath M) (PairPath M)}
  {T T₁ B₁ B₂ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {c L η δ' δ ρ m k : ℝ} {f : ℝ →ᵇ Completion (PairFields e)} {y : Y}
  {Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

omit [ConnectedSpace M] in
/-- A glued piece is near its first piece moved. -/
theorem GluingPiece.IsGlued.isNearMoved_left {p : GluingPiece e n d F T₁ g P Y}
    {p₁ : GluingPiece e n d (fun t => F (t - c)) B₁ (g.transport (shift c) (shift (-c))) P Y}
    {p₂ : GluingPiece e n d F' B₂ z P' Y'}
    {q : GluingPiece e n d G T ((g.transport (shift c) (shift (-c))).append z) (P × P') (Y × Y')}
    {q' : GluingPiece e n d G T (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y)}
    (hq : p₁.IsGlued p₂ q q' L η δ' m) (hk : ‖p₁.sol‖ ≤ k)
    (hP : ∀ (h : g.m = (g.transport (shift c) (shift (-c))).m) x,
      p₁.unknowns x = p.unknowns (Real.exp (d * c) • fun i => x (Fin.cast h i)))
    (hY : ∀ (h : (g.transport (shift c) (shift (-c))).n = g.n) y,
      p₁.equations y = Real.exp (-(d * c)) • fun i => p.equations y (Fin.cast h i))
    (hR : p₁.sol (shiftPath (-c) f, y) = (shiftPath (-c) (p.sol (f, y)).1, (p.sol (f, y)).2))
    (hG : ∀ t, t ≤ m - L → G t = F (t - c)) (hρ : c + |ρ| ≤ m - L)
    (hΘ : ∀ (u : smoothPaths M) t,
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e (fun s => F (s - c)) u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G u t))
    (hsmall : ∀ t, m - L ≤ t → ‖mulOp Θ (shiftPath (-c) f) t‖ ≤
      η * (‖mulOp Θ (shiftPath (-c) f)‖ + ‖y‖))
    (hδ : δ' * (‖mulOp Θ (shiftPath (-c) f)‖ + ‖y‖) +
      k * ‖mulOp Θ (shiftPath (-c) f) - shiftPath (-c) f‖ ≤ δ) :
    GluingPiece.IsNearMoved c p q' f y δ ρ := by
  obtain ⟨m', n', ψ, Q, N⟩ := g
  obtain ⟨h2, h1⟩ := hq.near_left _ y hsmall
  obtain ⟨k2, k1⟩ := norm_translated_sub_le (f' := mulOp Θ (shiftPath (-c) f)) hR hk
  refine ⟨fun t ht => (hG _ (by linarith [(abs_le.1 ht).2, le_abs_self ρ])).trans
      (by rw [add_sub_cancel_right]),
    fun h x => (congrArg Prod.snd (hq.unknowns_eq' h x)).trans (hP rfl _),
    fun h y i => (hq.equations_eq' h (0, y) i).trans (by rw [map_zero, hY rfl]; rfl),
    Θ, hΘ, ?_, fun t ht => ?_⟩
  · rw [hq.swap]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2 k2).trans hδ)
  · rw [hq.swap]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (h1 _ (by linarith [(abs_le.1 ht).2, le_abs_self ρ])) (k1 t)).trans hδ)

omit [ConnectedSpace M] in
/-- A glued piece is near its second piece moved. -/
theorem GluingPiece.IsGlued.isNearMoved_right {p : GluingPiece e n d F T₁ g P Y}
    {p₁ : GluingPiece e n d (fun t => F (t - c)) B₁ (g.transport (shift c) (shift (-c))) P Y}
    {p₀ : GluingPiece e n d F' B₂ z P' Y'}
    {q : GluingPiece e n d G T (z.append (g.transport (shift c) (shift (-c)))) (P' × P) (Y' × Y)}
    {q' : GluingPiece e n d G T ((g.transport (shift c) (shift (-c))).append z) (P × P') (Y × Y')}
    (hq : p₀.IsGlued p₁ q q' L η δ' m) (hk : ‖p₁.sol‖ ≤ k)
    (hP : ∀ (h : g.m = (g.transport (shift c) (shift (-c))).m) x,
      p₁.unknowns x = p.unknowns (Real.exp (d * c) • fun i => x (Fin.cast h i)))
    (hY : ∀ (h : (g.transport (shift c) (shift (-c))).n = g.n) y,
      p₁.equations y = Real.exp (-(d * c)) • fun i => p.equations y (Fin.cast h i))
    (hR : p₁.sol (shiftPath (-c) f, y) = (shiftPath (-c) (p.sol (f, y)).1, (p.sol (f, y)).2))
    (hG : ∀ t, m + L ≤ t → G t = F (t - c)) (hρ : m + L ≤ c - |ρ|)
    (hΘ : ∀ (u : smoothPaths M) t,
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e (fun s => F (s - c)) u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e G u t))
    (hsmall : ∀ t, t ≤ m + L → ‖mulOp Θ (shiftPath (-c) f) t‖ ≤
      η * (‖mulOp Θ (shiftPath (-c) f)‖ + ‖y‖))
    (hδ : δ' * (‖mulOp Θ (shiftPath (-c) f)‖ + ‖y‖) +
      k * ‖mulOp Θ (shiftPath (-c) f) - shiftPath (-c) f‖ ≤ δ) :
    GluingPiece.IsNearMoved c p q f y δ ρ := by
  obtain ⟨m', n', ψ, Q, N⟩ := g
  obtain ⟨h2, h1⟩ := hq.near_right _ y hsmall
  obtain ⟨k2, k1⟩ := norm_translated_sub_le (f' := mulOp Θ (shiftPath (-c) f)) hR hk
  refine ⟨fun t ht => (hG _ (by linarith [(abs_le.1 ht).1, le_abs_self ρ])).trans
      (by rw [add_sub_cancel_right]),
    fun h x => (congrArg Prod.snd (hq.unknowns_eq h x)).trans (hP rfl _),
    fun h y i => (hq.equations_eq h (0, y) i).trans (by rw [map_zero, hY rfl]; rfl),
    Θ, hΘ, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2 k2).trans hδ),
    fun t ht => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (h1 _ (by linarith [(abs_le.1 ht).1, le_abs_self ρ])) (k1 t)).trans hδ)⟩

end Glued

section Spliced

variable {X : Type*} {l : Filter X} {a₁ a₂ : X → ℝ} {F₁ F₂ : ℝ → OrientedFrame o} {r₁ r₂ : ℝ}
  {Fx : X → ℝ → OrientedFrame o} {rx : X → ℝ}
  {B₁ B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bx : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {T : X → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {T₁ T₂ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {β₁ β₂ : Border (PairPath M) (PairPath M)}

/-- The terms `T` come near `T₁` at the times `a₁` up to any distance past the middle and near `T₂`
at the times `a₂` from any distance before it. -/
def IsSplicedTerm (l : Filter X) (a₁ a₂ : X → ℝ)
    (T₁ T₂ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (T : X → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop :=
  ∀ L, ∀ ε > (0 : ℝ), ∀ᶠ x in l,
    (∀ t, t ≤ (a₁ x + a₂ x) / 2 + L →
      ‖T x t - T₁.compContinuous (ContinuousMap.addRight (-a₁ x)) t‖ ≤ ε) ∧
    ∀ t, (a₁ x + a₂ x) / 2 - L ≤ t →
      ‖T x t - T₂.compContinuous (ContinuousMap.addRight (-a₂ x)) t‖ ≤ ε

/-- **Pieces of spliced terms.**  In the end the pieces put at their times glue in both orders, and
for moved data of each the glued piece is near that piece. -/
theorem eventually_exists_spliced_pieces [CompleteSpace P] [CompleteSpace Y] [CompleteSpace P']
    [CompleteSpace Y'] (hn : 2 ≤ n) (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ Fx B₁ B₂ Bx)
    (hF₁ : IsRestingPath e F₁ r₁) (hF₂ : IsRestingPath e F₂ r₂)
    (hFx : ∀ᶠ x in l, IsRestingPath e (Fx x) (rx x))
    (p₁ : GluingPiece e n d F₁ T₁ β₁ P Y)
    (hp₁ : ∀ η > 0, ∃ T, 0 ≤ T ∧ p₁.IsTight ‖p₁.sol‖ η (-T) T)
    (p₂ : GluingPiece e n d F₂ T₂ β₂ P' Y')
    (hp₂ : ∀ η > 0, ∃ T, 0 ≤ T ∧ p₂.IsTight ‖p₂.sol‖ η (-T) T)
    (hT : IsSplicedTerm l a₁ a₂ T₁ T₂ T)
    {f₁ f₂ : ℝ →ᵇ Completion (PairFields e)} (hf₁ : Tendsto f₁ (cocompact ℝ) (𝓝 0))
    (hf₂ : Tendsto f₂ (cocompact ℝ) (𝓝 0)) (y₁ : Y) (y₂ : Y') {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    ∀ᶠ x in l,
      (∃ q : GluingPiece e n d (Fx x) (T x)
          ((β₂.transport (shift (a₂ x)) (shift (-a₂ x))).append
            (β₁.transport (shift (a₁ x)) (shift (-a₁ x)))) (P' × P) (Y' × Y),
        GluingPiece.IsNearMoved (a₁ x) p₁ q f₁ y₁ δ ρ) ∧
      ∃ q : GluingPiece e n d (Fx x) (T x)
          ((β₁.transport (shift (a₁ x)) (shift (-a₁ x))).append
            (β₂.transport (shift (a₂ x)) (shift (-a₂ x)))) (P × P') (Y × Y'),
        GluingPiece.IsNearMoved (a₂ x) p₂ q f₂ y₂ δ ρ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_isFrameBound hF₁ hn
  obtain ⟨C₂, -, hC₂⟩ := exists_isFrameBound hF₂ hn
  obtain ⟨C, hC₁C, hC₂C⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C := ⟨_, le_max_left C₁ C₂, le_max_right C₁ C₂⟩
  have hb₁ := fun t => isFrameBound_mono (hC₁ t) hC₁C
  have hb₂ := fun t => isFrameBound_mono (hC₂ t) hC₂C
  have hCC : 0 < C * C + 1 := add_pos_of_nonneg_of_pos (mul_self_nonneg C) one_pos
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k, ‖p₁.sol‖ ≤ k ∧ ‖p₂.sol‖ ≤ k :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hk0 : 0 ≤ k := p₁.sol.opNorm_nonneg.trans hk₁
  obtain ⟨N, hN0, hN₁, hN₂⟩ : ∃ N, 0 < N ∧ (C * C + 1) * ‖f₁‖ + ‖y₁‖ ≤ N ∧
      (C * C + 1) * ‖f₂‖ + ‖y₂‖ ≤ N :=
    ⟨(C * C + 1) * ‖f₁‖ + ‖y₁‖ + ((C * C + 1) * ‖f₂‖ + ‖y₂‖) + 1, by positivity,
      by linarith [mul_nonneg hCC.le (norm_nonneg f₂), norm_nonneg y₂],
      by linarith [mul_nonneg hCC.le (norm_nonneg f₁), norm_nonneg y₁]⟩
  obtain ⟨δ', hδ'0, hδ'⟩ : ∃ δ', 0 < δ' ∧ δ' * N ≤ δ / 2 :=
    ⟨δ / 2 / N, by positivity, (div_mul_cancel₀ _ hN0.ne').le⟩
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P) (P' := P') (Y := Y) (Y' := Y') (C := C) hk0 hδ'0
  obtain ⟨U₁, -, hU₁⟩ := hp₁ η hη
  obtain ⟨U₂, -, hU₂⟩ := hp₂ η hη
  obtain ⟨t₁, κ₁, hκ₁0, hκ₁, hS₁⟩ := exists_time_of_vanishing hf₁
  obtain ⟨t₂, κ₂, hκ₂0, hκ₂, hS₂⟩ := exists_time_of_vanishing hf₂
  obtain ⟨ζ, hζ0, hζ₁, hζ₂, hζk⟩ : ∃ ζ, 0 < ζ ∧ C * C * ζ ≤ η * κ₁ ∧ C * C * ζ ≤ η * κ₂ ∧
      k * ((C * C + 1) * ζ) ≤ δ / 2 := by
    have := lt_min hκ₁0 hκ₂0
    refine ⟨min (η * min κ₁ κ₂ / (C * C + 1)) (δ / 2 / ((k + 1) * (C * C + 1))),
      lt_min (by positivity) (by positivity), ?_⟩
    generalize hz : min (η * min κ₁ κ₂ / (C * C + 1)) (δ / 2 / ((k + 1) * (C * C + 1))) = ζ
    have h1 := (le_div_iff₀ hCC).1 (hz.symm.le.trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity)).1 (hz.symm.le.trans (min_le_right _ _))
    have h0 : 0 ≤ ζ := hz ▸ le_min (by positivity) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (min_le_left κ₁ κ₂) hη.le]
    · linarith [mul_le_mul_of_nonneg_left (min_le_right κ₁ κ₂) hη.le]
    · linarith [mul_nonneg hCC.le h0]
  obtain ⟨S₁, hS₁⟩ := hS₁ ζ hζ0
  obtain ⟨S₂, hS₂⟩ := hS₂ ζ hζ0
  obtain ⟨K, hKρ, hKt₁, hKt₂, hKS₁, hKS₂, hKU₁, hKU₂⟩ : ∃ K, |ρ| ≤ K ∧ |t₁| ≤ K ∧ |t₂| ≤ K ∧
      S₁ ≤ K ∧ S₂ ≤ K ∧ U₁ ≤ K ∧ U₂ ≤ K :=
    ⟨max |ρ| (max |t₁| (max |t₂| (max S₁ (max S₂ (max U₁ U₂))))), by simp⟩
  filter_upwards [hs.gap.eventually_ge_atTop (2 * (K + L + 1)), hs.frame_left L, hs.frame_right L,
    hs.frame_left 0, hs.frame_right 0, hT L ε hε, hFx] with x hgap hl hr hl0 hr0 hTx hFxx
  obtain ⟨q₁, hq₁, hP₁, hY₁, hR₁⟩ := p₁.exists_translate (a₁ x)
  obtain ⟨q₂, hq₂, hP₂, hY₂, hR₂⟩ := p₂.exists_translate (a₂ x)
  have ht₁ := hq₁ _ _ _ _ (hU₁.mono hk₁ le_rfl le_rfl le_rfl)
  have ht₂ := hq₂ _ _ _ _ (hU₂.mono hk₂ le_rfl le_rfl le_rfl)
  obtain ⟨m, hm⟩ : ∃ m, m = (a₁ x + a₂ x) / 2 := ⟨_, rfl⟩
  rw [← hm] at hl hr hl0 hr0 hTx
  have hbx : ∀ t, IsFrameBound e n C (Fx x t) := fun t => by
    rcases le_total t m with h | h
    · exact hl0 t (by linarith) ▸ hb₁ _
    · exact hr0 t (by linarith) ▸ hb₂ _
  obtain ⟨q, q', -, -, hq⟩ := hglue q₁ q₂ hn hFxx (hF₁.comp_sub _) (hF₂.comp_sub _) hbx
    (fun _ => hb₁ _) (fun _ => hb₂ _) ht₁ ht₂ hη.le le_rfl
    (show U₁ + a₁ x + L < m by linarith) (show m + L < -U₂ + a₂ x by linarith) hl hr hTx.1 hTx.2
  have hδle : ∀ {u v w : ℝ}, u + w ≤ N → v ≤ (C * C + 1) * ζ →
      δ' * (u + w) + k * v ≤ δ := fun hu hv => by
    linarith [mul_le_mul_of_nonneg_left hu hδ'0.le, mul_le_mul_of_nonneg_left hv hk0]
  refine ⟨?_, ?_⟩
  · obtain ⟨Θ, hΘ, hdiff, hsize, hsmall⟩ := exists_moved_data hn hF₁ hFxx hb₁ hbx (c := a₁ x)
      (S := Iio (m - L)) (fun t ht => hl t (by linarith [mem_Iio.1 ht])) hζ0.le hη.le
      (fun t ht => hS₁ _ (hKS₁.trans ((show K ≤ t - a₁ x by
        linarith [not_lt.1 (mt mem_Iio.2 ht)]).trans (le_abs_self _))))
      hκ₁ (mem_Iio.2 (by linarith [le_abs_self t₁])) hζ₁
    exact ⟨q', hq.isNearMoved_left ht₁.norm_sol hP₁ hY₁ (hR₁ _ _)
      (fun t ht => hl t (by linarith)) (by linarith) hΘ
      (fun t ht => hsmall _ (norm_nonneg y₁) t (not_lt.2 ht))
      (hδle (by linarith) hdiff)⟩
  · obtain ⟨Θ, hΘ, hdiff, hsize, hsmall⟩ := exists_moved_data hn hF₂ hFxx hb₂ hbx (c := a₂ x)
      (S := Ioi (m + L)) (fun t ht => hr t (by linarith [mem_Ioi.1 ht])) hζ0.le hη.le
      (fun t ht => hS₂ _ (hKS₂.trans ((show K ≤ -(t - a₂ x) by
        linarith [not_lt.1 (mt mem_Ioi.2 ht)]).trans (neg_le_abs _))))
      hκ₂ (mem_Ioi.2 (by linarith [neg_abs_le t₂])) hζ₂
    exact ⟨q, hq.isNearMoved_right ht₂.norm_sol hP₂ hY₂ (hR₂ _ _)
      (fun t ht => hr t (by linarith)) (by linarith) hΘ
      (fun t ht => hsmall _ (norm_nonneg y₂) t (not_lt.2 ht))
      (hδle (by linarith) hdiff)⟩

omit [T2Space M] [ConnectedSpace M] in
/-- A switched term at a time of the first piece is spliced from that piece switched and the
second linearised. -/
theorem isSplicedTerm_switch_left (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ Fx B₁ B₂ Bx) (σ : ℝ) :
    IsSplicedTerm l a₁ a₂ (switchTerm (B₁ 0) (B₁ 1) σ) (B₂ 0)
      fun x => switchTerm (Bx x 0) (Bx x 1) (a₁ x + σ) := fun L ε hε => by
  filter_upwards [hs.near_left L ε hε, hs.near_right L ε hε,
    hs.gap.eventually_ge_atTop (2 * (σ + L))] with x hl hr hgap
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight]
    simpa [sub_eq_add_neg] using norm_switchTerm_shift_sub_le (r := a₁ x + σ) (hl t ht)
  · rw [switchTerm_apply_of_le (by linarith), BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_addRight]
    simp only [← sub_eq_add_neg]
    exact hr t ht 0

omit [T2Space M] [ConnectedSpace M] in
/-- A switched term at a time of the second piece is spliced from the first complex linear and
that piece switched. -/
theorem isSplicedTerm_switch_right (hs : IsSplicedModel e l a₁ a₂ F₁ F₂ Fx B₁ B₂ Bx) (σ : ℝ) :
    IsSplicedTerm l a₁ a₂ (B₁ 1) (switchTerm (B₂ 0) (B₂ 1) σ)
      fun x => switchTerm (Bx x 0) (Bx x 1) (a₂ x + σ) := fun L ε hε => by
  filter_upwards [hs.near_left L ε hε, hs.near_right L ε hε,
    hs.gap.eventually_ge_atTop (2 * (1 - σ + L))] with x hl hr hgap
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [switchTerm_apply_of_add_le (by linarith),
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight]
    simp only [← sub_eq_add_neg]
    exact hl t ht 1
  · rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight]
    simpa [sub_eq_add_neg] using norm_switchTerm_shift_sub_le (r := a₂ x + σ) (hr t ht)

end Spliced

section Signs

variable {X : Type*} {l : Filter X} {a₁ a₂ : X → ℝ} {L₁ L₂ : ℝ → Pair M → Pair M}
  {Lx : X → ℝ → Pair M → Pair M} {Dm Dp Dq : PairPath M → PairPath M}

omit [ConnectedSpace M] in
/-- The switch operators of a model are linear on the orientation sections. -/
theorem IsSwitchModel.isLinearMap_switched {L : ℝ → Pair M → Pair M}
    {Dm Dp : PairPath M → PairPath M} {F : ℝ → OrientedFrame o} {a : ℝ}
    {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (h : IsSwitchModel e n d L Dm Dp F a B Xm Xp) (r : ℝ) :
    IsLinearMap ℝ fun u : orientationSubmodule e => switchOperator L (0, r) u := by
  obtain ⟨_, _, _, -, -, hK, -⟩ := h.switched r
  exact hK.isLinearMap orientationSubmodule_le_smoothPaths

/-- **The first piece keeps its signs** after a framing of the second. -/
theorem eventually_relSign_spliced_left
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) {x₂ : Border (PairPath M) (PairPath M)}
    (hx₂ : IsPathFraming e L₂ x₂) (σ : ℝ) {g g' : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator L₁ (0, σ)) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hg' : g'.IsFraming (switchOperator L₁ (0, σ)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ x in l, relSign (switchOperator (Lx x) (0, a₁ x + σ))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        ((x₂.transport (shift (a₂ x)) (shift (-a₂ x))).append
          (g.transport (shift (a₁ x)) (shift (-a₁ x))))
        ((x₂.transport (shift (a₂ x)) (shift (-a₂ x))).append
          (g'.transport (shift (a₁ x)) (shift (-a₁ x)))) =
      relSign (switchOperator L₁ (0, σ)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) g g' := by
  obtain ⟨d, hd, hrg, hrg', hrx⟩ := ((hm 2 le_rfl).and ((eventually_exists_isBorderReading
    le_rfl g hg.1 hg.2.1).and ((eventually_exists_isBorderReading le_rfl g' hg'.1 hg'.2.1).and
      (eventually_exists_isBorderReading le_rfl x₂ hx₂.2.1 hx₂.2.2.1)))).exists
  obtain ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Xn', Xq, F, r, B, Ym, Yq, hm₁, hm₂, hmx, hs⟩ := hd
  obtain ⟨Ψ, Q, hr⟩ := hrg F₁ r₁ hm₁.rest
  obtain ⟨Ψ', Q', hr'⟩ := hrg' F₁ r₁ hm₁.rest
  obtain ⟨Ψx, Qx, hrx⟩ := hrx F₂ r₂ hm₂.rest
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece (hm₁.switched σ) hr hg
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece (hm₁.switched σ) hr' hg'
  obtain ⟨pz, -, -, hpz⟩ := exists_gluingPiece hm₂.linearised hrx hx₂.2
  have hFx := hmx.mono fun x hx => hx.rest
  have hT := isSplicedTerm_switch_left hs σ
  have h0 : Tendsto (0 : ℝ →ᵇ Completion (PairFields e)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds
  obtain ⟨mz, kz, ψ, R, N⟩ := x₂
  refine eventually_relSign_append_moved le_rfl
    (hmx.mono fun x hx => hx.isLinearMap_switched _) (hm₁.isLinearMap_switched σ)
    (φ := fun x j => shift (a₂ x) (ψ j)) (R := fun x u => R (shift (-a₂ x) u)) (N := fun _ => N)
    (c := a₁) hr hr' hg hg' (hm₁.switched σ) p'
    (P' := Fin mz → ℝ) (Y' := Fin kz → ℝ) ?_ fun f hf y δ hδ ρ => ?_
  · filter_upwards [hmx,
      eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx p hp pz hpz hT h0 h0 0 0
        one_pos 0,
      eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx p' hp' pz hpz hT h0 h0 0 0
        one_pos 0] with x hx hq hq'
    obtain ⟨q, -⟩ := hq.1
    obtain ⟨q', -⟩ := hq'.1
    exact ⟨q.isFraming (hx.switched _), q'.isFraming (hx.switched _)⟩
  · filter_upwards [hmx, eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx p' hp'
      pz hpz hT hf h0 y 0 hδ ρ] with x hx hq
    exact ⟨_, _, hx.switched _, hq.1⟩

/-- **The second piece keeps its signs** after a complex framing of the first. -/
theorem eventually_relSign_spliced_right
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) {c₁ : Border (PairPath M) (PairPath M)}
    (hc₁ : IsPathComplexFraming e L₁ c₁) (σ : ℝ) {g g' : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator L₂ (0, σ)) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hg' : g'.IsFraming (switchOperator L₂ (0, σ)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ x in l, relSign (switchOperator (Lx x) (0, a₂ x + σ))
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        ((c₁.transport (shift (a₁ x)) (shift (-a₁ x))).append
          (g.transport (shift (a₂ x)) (shift (-a₂ x))))
        ((c₁.transport (shift (a₁ x)) (shift (-a₁ x))).append
          (g'.transport (shift (a₂ x)) (shift (-a₂ x)))) =
      relSign (switchOperator L₂ (0, σ)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) g g' := by
  obtain ⟨k, k', ψc, Qc, Mc, -, -, hcf⟩ := hc₁
  obtain ⟨d, hd, hrg, hrg', hrc⟩ := ((hm 2 le_rfl).and ((eventually_exists_isBorderReading
    le_rfl g hg.1 hg.2.1).and ((eventually_exists_isBorderReading le_rfl g' hg'.1 hg'.2.1).and
      (eventually_exists_isBorderReading le_rfl c₁ hcf.1 hcf.2.1)))).exists
  obtain ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Xn', Xq, F, r, B, Ym, Yq, hm₁, hm₂, hmx, hs⟩ := hd
  obtain ⟨Ψ, Q, hr⟩ := hrg F₂ r₂ hm₂.rest
  obtain ⟨Ψ', Q', hr'⟩ := hrg' F₂ r₂ hm₂.rest
  obtain ⟨Ψc, Qc', hrc⟩ := hrc F₁ r₁ hm₁.rest
  obtain ⟨p, -, -, hp⟩ := exists_gluingPiece (hm₂.switched σ) hr hg
  obtain ⟨p', -, -, hp'⟩ := exists_gluingPiece (hm₂.switched σ) hr' hg'
  obtain ⟨pz, -, -, hpz⟩ := exists_gluingPiece hm₁.complexLinear hrc hcf
  have hFx := hmx.mono fun x hx => hx.rest
  have hT := isSplicedTerm_switch_right hs σ
  have h0 : Tendsto (0 : ℝ →ᵇ Completion (PairFields e)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds
  obtain ⟨mz, kz, ψ, R, N⟩ := c₁
  refine eventually_relSign_append_moved le_rfl
    (hmx.mono fun x hx => hx.isLinearMap_switched _) (hm₂.isLinearMap_switched σ)
    (φ := fun x j => shift (a₁ x) (ψ j)) (R := fun x u => R (shift (-a₁ x) u)) (N := fun _ => N)
    (c := a₂) hr hr' hg hg' (hm₂.switched σ) p'
    (P' := Fin mz → ℝ) (Y' := Fin kz → ℝ) ?_ fun f hf y δ hδ ρ => ?_
  · filter_upwards [hmx,
      eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx pz hpz p hp hT h0 h0 0 0
        one_pos 0,
      eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx pz hpz p' hp' hT h0 h0 0 0
        one_pos 0] with x hx hq hq'
    obtain ⟨q, -⟩ := hq.2
    obtain ⟨q', -⟩ := hq'.2
    exact ⟨q.isFraming (hx.switched _), q'.isFraming (hx.switched _)⟩
  · filter_upwards [hmx, eventually_exists_spliced_pieces le_rfl hs hm₁.rest hm₂.rest hFx pz hpz
      p' hp' hT h0 hf 0 y hδ ρ] with x hx hq
    exact ⟨_, _, hx.switched _, hq.2⟩

/-- **The first piece glued** after a framing of the second. -/
theorem isGluedPiece_of_models_left (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dq)
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) {x₂ : Border (PairPath M) (PairPath M)}
    (hx₂ : IsPathFraming e L₂ x₂) :
    IsGluedPiece e l L₁ Lx a₁ fun x => x₂.transport (shift (a₂ x)) (shift (-a₂ x)) :=
  ⟨fun _ _ _ hg => eventually_isContinuousFraming_spliced_left hmx hm hx₂ hg,
    fun σ _ _ hg hg' => eventually_relSign_spliced_left hm hx₂ σ hg hg'⟩

/-- **The second piece glued** after a complex framing of the first. -/
theorem isGluedPiece_of_models_right (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dq)
    (hm : HasSplicedModels e l a₁ a₂ L₁ L₂ Lx Dm Dp Dq) {c₁ : Border (PairPath M) (PairPath M)}
    (hc₁ : IsPathComplexFraming e L₁ c₁) :
    IsGluedPiece e l L₂ Lx a₂ fun x => c₁.transport (shift (a₁ x)) (shift (-a₁ x)) :=
  ⟨fun _ _ _ hg => eventually_isContinuousFraming_spliced_right hmx hm hc₁ hg,
    fun σ _ _ hg hg' => eventually_relSign_spliced_right hm hc₁ σ hg hg'⟩

end Signs

end FarTopology.InstantonClosed

end
