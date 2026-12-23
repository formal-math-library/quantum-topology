/-
Framings of the pieces of a switch square glue at each of its points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluingPieceFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ModelFramings
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SwitchModel

/-!
# Glued framings of switch squares

Long before its centre a switched term is near the linearised one about the centre and near that
of the early end about the switch, and long after it near the complex linear one and that of the
late end.  So pieces of the two sides glue to pieces of all switched terms far from the diagonal,
with one bound for all nearby terms, and framings of the pieces to framings of the switched
operators of all nearby models.

## Main results

* `FarTopology.InstantonClosed.exists_switchedPiece_early`,
  `FarTopology.InstantonClosed.exists_switchedPiece_late`: pieces on either side of the diagonal.
* `FarTopology.InstantonClosed.eventually_exists_isGluedFraming_near`: the framings glue at every
  point, uniformly for nearby models.
* `FarTopology.InstantonClosed.exists_isGluedFraming_of_models`: the pieces of a path glue.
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
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Dm Dp : PairPath M → PairPath M} {L : ℝ → Pair M → Pair M} {n : ℕ} {d : ℝ}
  {F : ℝ → OrientedFrame o} {a : ℝ}
  {B₀ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {b c fα fβ : Border (PairPath M) (PairPath M)}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- **Centring.**  Borders glued at a point frame where those glued at the centred point do. -/
theorem isFraming_gluedBorder_of_centred {x y : Border (PairPath M) (PairPath M)} {p : ℝ × ℝ}
    (h : (x.append (y.transport (shift (p.2 - p.1)) (shift (-(p.2 - p.1))))).IsFraming
      (switchOperator L (0, p.2 - p.1)) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M)) :
    (gluedBorder x y p).IsFraming (switchOperator L p) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
  have h' := isFraming_transport_shift p.1 (D' := switchOperator L p) (fun u => by
    rw [switchOperator, switchOperator, ← pathOperator_shift]
    simp only [sub_zero]
    congr 1
    funext t
    congr 1
    ring) h
  rwa [FloerAnalysis.Orientation.transport_append, transport_shift_shift,
    add_sub_cancel] at h'

omit [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A frame at rest is a resting path. -/
theorem isRestingPath_frame (f : OrientedFrame o) : IsRestingPath e (fun _ => f) 0 :=
  ⟨fun i j => (contMDiff_transition e f i j).comp contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **A resting path moved in time rests.** -/
theorem Cylinder.IsRestingPath.comp_sub {F : ℝ → OrientedFrame o} {a : ℝ}
    (h : IsRestingPath e F a) (c : ℝ) : IsRestingPath e (fun t => F (t - c)) (a + |c|) :=
  ⟨fun i j => (h.smooth i j).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd),
    fun t ht => (h.left _ (by linarith [neg_abs_le c])).trans
      (h.left _ (by linarith [neg_abs_le c])).symm,
    fun t ht => (h.right _ (by linarith [le_abs_self c])).trans
      (h.right _ (by linarith [le_abs_self c])).symm⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Switched terms are as near switched constant terms as their parts are to the constants. -/
theorem norm_switchTerm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Fin 2 → ℝ →ᵇ (H →L[ℝ] H)} {X : Fin 2 → H →L[ℝ] H} {r t δ : ℝ}
    (h : ∀ j, ‖B j t - X j‖ ≤ δ) :
    ‖switchTerm (B 0) (B 1) r t - (switchTerm (BoundedContinuousFunction.const ℝ (X 0))
      (BoundedContinuousFunction.const ℝ (X 1)) 0).compContinuous
        (ContinuousMap.addRight (-r)) t‖ ≤ δ := by
  have hσ := Real.smoothTransition.nonneg (r - t)
  have hσ' := Real.smoothTransition.le_one (r - t)
  rw [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_addRight,
    switchTerm_apply, switchTerm_apply, BoundedContinuousFunction.const_apply,
    BoundedContinuousFunction.const_apply, show (0 : ℝ) - (t + -r) = r - t by ring]
  set s := Real.smoothTransition (r - t)
  rw [show B 0 t + s • (B 1 t - B 0 t) - (X 0 + s • (X 1 - X 0)) =
    (1 - s) • (B 0 t - X 0) + s • (B 1 t - X 1) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hσ]
  nlinarith [h 0, h 1]

/-- A piece frames all operators read by nearby terms. -/
theorem GluingPiece.exists_isFraming_nearTerm {X : ℝ →ᵇ (Completion (PairFields e) →L[ℝ]
      Completion (PairFields e))} {β : Border (PairPath M) (PairPath M)} {P Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (p : GluingPiece e n d F X β P Y) :
    ∃ ε > 0, ∀ D X', IsReadOperator e F n d D X' → ‖X' - X‖ ≤ ε →
      β.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  refine ⟨1 / (4 * (‖p.sol‖ + 1)), by have := p.sol.opNorm_nonneg; positivity,
    fun D X' hX hle => ?_⟩
  obtain ⟨R', hR', -⟩ := p.solves.exists_near (B' := X') (Ψ' := p.vec) (by
    rw [show ‖p.vec - p.vec‖ = 0 by simp, add_zero]
    refine (mul_le_mul_of_nonneg_left hle p.sol.opNorm_nonneg).trans ?_
    rw [mul_one_div, div_le_iff₀ (by linarith [p.sol.opNorm_nonneg])]
    linarith [p.sol.opNorm_nonneg])
  exact GluingPiece.isFraming
    ⟨p.vec, p.form, p.mat, R', p.unknowns, p.equations, hR', p.reading, p.mat_eq⟩ hX

section Pieces

variable {P P' Y Y' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- **Pieces before the centre.**  With constants of the bounds alone, a piece about the centre
and one of the switched early end glue to a piece of each switched term near theirs, long before
the centre. -/
theorem exists_switchedPiece_early {k C : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) :
    ∃ l ε η : ℝ, 0 < l ∧ 0 < ε ∧ 0 < η ∧ ∀ {F : ℝ → OrientedFrame o} {a S r : ℝ}
      {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {X : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
      {x y : Border (PairPath M) (PairPath M)} (p : GluingPiece e n d F B₁ x P Y)
      (p' : GluingPiece e n d (fun _ => F (-a))
        (switchTerm (BoundedContinuousFunction.const ℝ (X 0))
          (BoundedContinuousFunction.const ℝ (X 1)) 0) y P' Y'),
      IsRestingPath e F a → (∀ t, IsFrameBound e n C (F t)) → ∀ {η' : ℝ}, 0 ≤ η' → η' ≤ η →
      p.IsTight k η' (-S) S → p'.IsTight k η' (-S) S → |a| ≤ S → (∀ t, t ≤ -S → ∀ j, ‖B j t - X j‖ ≤ ε) →
      (∀ t, ‖B 0 t - B₁ t‖ ≤ ε) → r + 2 * (S + l + 1) ≤ 0 →
      ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
          (x.append (y.transport (shift r) (shift (-r)))) (P × P') (Y × Y'),
        q.IsTight (48 * k) (2 * (C * C) * η') (-S + r) S := by
  obtain ⟨l, ε, η, hl, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P') (P' := P) (Y := Y') (Y' := Y) (C := C) hk one_pos
  refine ⟨l, ε, η, hl, hε, hη, fun {F a S r B B₁ X x y} p p' hF hC η' hη'0 hη' hp hp' ha hX hB hr => ?_⟩
  have hS : r / 2 + l + 1 ≤ -S := by linarith
  obtain ⟨p₀, hp₀, -⟩ := p'.exists_translate r
  obtain ⟨-, q, -, hq, -⟩ := hglue (B := switchTerm (B 0) (B 1) r) p₀ p (m := r / 2) hn hF
    (isRestingPath_frame _) hF hC (fun _ => hC (-a)) hC (hp₀ _ _ _ _ hp') hp hη'0 hη'
    (by linarith) (by linarith)
    (fun t ht => hF.left t (by linarith [le_abs_self a])) (fun t _ => rfl)
    (fun t ht => norm_switchTerm_sub_le fun j => hX t (by linarith) j)
    (fun t ht => by
      rw [switchTerm_apply, Real.smoothTransition.zero_of_nonpos
        (show r - t ≤ 0 by linarith [abs_nonneg a]), zero_smul, add_zero]
      exact hB t)
  exact ⟨q, hq⟩

/-- **Pieces after the centre.**  With constants of the bounds alone, a piece about the centre
and one of the switched late end glue to a piece of each switched term near theirs, long after the
centre. -/
theorem exists_switchedPiece_late {k C : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) :
    ∃ l ε η : ℝ, 0 < l ∧ 0 < ε ∧ 0 < η ∧ ∀ {F : ℝ → OrientedFrame o} {a S r : ℝ}
      {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {X : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
      {x y : Border (PairPath M) (PairPath M)} (p : GluingPiece e n d F B₁ x P Y)
      (p' : GluingPiece e n d (fun _ => F a) (switchTerm (BoundedContinuousFunction.const ℝ (X 0))
        (BoundedContinuousFunction.const ℝ (X 1)) 0) y P' Y'),
      IsRestingPath e F a → (∀ t, IsFrameBound e n C (F t)) → ∀ {η' : ℝ}, 0 ≤ η' → η' ≤ η →
      p.IsTight k η' (-S) S → p'.IsTight k η' (-S) S → |a| ≤ S → (∀ t, S ≤ t → ∀ j, ‖B j t - X j‖ ≤ ε) →
      (∀ t, ‖B 1 t - B₁ t‖ ≤ ε) → 2 * (S + l + 1) ≤ r →
      ∃ q : GluingPiece e n d F (switchTerm (B 0) (B 1) r)
          (x.append (y.transport (shift r) (shift (-r)))) (P × P') (Y × Y'),
        q.IsTight (48 * k) (2 * (C * C) * η') (-S) (S + r) := by
  obtain ⟨l, ε, η, hl, hε, hη, hglue⟩ := exists_glued_gluingPiece (e := e) (n := n) (d := d)
    (P := P) (P' := P') (Y := Y) (Y' := Y') (C := C) hk one_pos
  refine ⟨l, ε, η, hl, hε, hη, fun {F a S r B B₁ X x y} p p' hF hC η' hη'0 hη' hp hp' ha hX hB hr => ?_⟩
  have hS : S + 1 ≤ r / 2 - l := by linarith
  obtain ⟨p₁, hp₁, -⟩ := p'.exists_translate r
  obtain ⟨q, -, hq, -, -⟩ := hglue (B := switchTerm (B 0) (B 1) r) p p₁ (m := r / 2) hn hF hF
    (isRestingPath_frame _) hC hC (fun _ => hC a) hp (hp₁ _ _ _ _ hp') hη'0 hη'
    (by linarith) (by linarith)
    (fun t _ => rfl) (fun t ht => hF.right t (by linarith [le_abs_self a]))
    (fun t ht => by
      rw [switchTerm_apply, Real.smoothTransition.one_of_one_le
        (show 1 ≤ r - t by linarith [abs_nonneg a]), one_smul, add_sub_cancel]
      exact hB t)
    (fun t ht => norm_switchTerm_sub_le fun j => hX t (by linarith) j)
  exact ⟨q, hq⟩

end Pieces

/-- **Long before the centre.**  A framing of the linearised operator of a model and one of its
early end glue for all models with nearby terms. -/
theorem exists_isFraming_early (hn : 2 ≤ n) (hm : IsSwitchModel e n d L Dm Dp F a B₀ Xm Xp)
    (hb : b.IsFraming (pathOperator L fun _ => 0) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    {Ψ : (Fin b.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin b.n → ℝ)}
    {Ψ' : (Fin fα.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin fα.n → ℝ)}
    (hrb : IsBorderReading e F n d b Ψ Q)
    (hrα : IsBorderReading e (fun _ => F (-a)) n d fα Ψ' Q') :
    ∃ R, ∃ ε > 0, ∀ L' B', IsSwitchModel e n d L' Dm Dp F a B' Xm Xp →
      (∀ j, ‖B' j - B₀ j‖ ≤ ε) →
      b.IsFraming (pathOperator L' fun _ => 0) (orientationSubmodule e) (orientationSubmodule e)
          (evalForms M) ∧
        ∀ r, r + R ≤ 0 → (b.append (fα.transport (shift r) (shift (-r)))).IsFraming
          (switchOperator L' (0, r)) (orientationSubmodule e) (orientationSubmodule e)
          (evalForms M) := by
  obtain ⟨pb, -, -, hpb⟩ := exists_gluingPiece hm.linearised hrb hb
  obtain ⟨pα, -, -, hpα⟩ := exists_gluingPiece hm.early hrα hα
  obtain ⟨C, -, hC⟩ := exists_isFrameBound hm.rest hn
  obtain ⟨l, ε, η, hl, hε, hη, hglue⟩ := exists_switchedPiece_early (e := e) (n := n) (d := d)
    (P := Fin b.m → ℝ) (P' := Fin fα.m → ℝ) (Y := Fin b.n → ℝ) (Y' := Fin fα.n → ℝ) (C := C) hn
    (le_max_of_le_left (c := ‖pα.sol‖) pb.sol.opNorm_nonneg)
  obtain ⟨Tb, -, hTb⟩ := hpb η hη
  obtain ⟨Tα, -, hTα⟩ := hpα η hη
  obtain ⟨ε', hε', hnearb⟩ := pb.exists_isFraming_nearTerm
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto_atBot j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨S, hSb, hSα, hSa, hSt⟩ : ∃ S, Tb ≤ S ∧ Tα ≤ S ∧ |a| ≤ S ∧ -S ≤ t₀ :=
    ⟨max (max Tb Tα) (max |a| (-t₀)), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      neg_le.1 (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨2 * (S + l + 1), min (ε / 2) ε', lt_min (by positivity) hε', fun L' B' hm' hnear =>
    ⟨hnearb _ _ hm'.linearised ((hnear 0).trans (min_le_right _ _)), fun r hr => ?_⟩⟩
  have hBd : ∀ j t, ‖B' j t - B₀ j t‖ ≤ ε / 2 := fun j t =>
    ((B' j - B₀ j).norm_coe_le_norm t).trans ((hnear j).trans (min_le_left _ _))
  obtain ⟨q, -⟩ := hglue (B := B') pb pα hm.rest hC hη.le le_rfl
    (hTb.mono (le_max_left _ _) le_rfl (by linarith) hSb)
    (hTα.mono (le_max_right _ _) le_rfl (by linarith) hSα) hSa
    (fun t ht j => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (B' j t) (B₀ j t) (Xm j), hBd j t,
        ht₀ t (ht.trans hSt) j])
    (fun t => by linarith [hBd 0 t]) hr
  exact q.isFraming (hm'.switched r)

/-- **Long after the centre.**  A framing of the complex linear operator of a model and one of
its late end glue for all models with nearby terms. -/
theorem exists_isFraming_late (hn : 2 ≤ n) (hm : IsSwitchModel e n d L Dm Dp F a B₀ Xm Xp)
    (hc : c.IsFraming (pathOperator L fun _ => 1) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    {Ψ : (Fin c.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin c.n → ℝ)}
    {Ψ' : (Fin fβ.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin fβ.n → ℝ)}
    (hrc : IsBorderReading e F n d c Ψ Q)
    (hrβ : IsBorderReading e (fun _ => F a) n d fβ Ψ' Q') :
    ∃ R, ∃ ε > 0, ∀ L' B', IsSwitchModel e n d L' Dm Dp F a B' Xm Xp →
      (∀ j, ‖B' j - B₀ j‖ ≤ ε) →
      c.IsFraming (pathOperator L' fun _ => 1) (orientationSubmodule e) (orientationSubmodule e)
          (evalForms M) ∧
        ∀ r, R ≤ r → (c.append (fβ.transport (shift r) (shift (-r)))).IsFraming
          (switchOperator L' (0, r)) (orientationSubmodule e) (orientationSubmodule e)
          (evalForms M) := by
  obtain ⟨pc, -, -, hpc⟩ := exists_gluingPiece hm.complexLinear hrc hc
  obtain ⟨pβ, -, -, hpβ⟩ := exists_gluingPiece hm.late hrβ hβ
  obtain ⟨C, -, hC⟩ := exists_isFrameBound hm.rest hn
  obtain ⟨l, ε, η, hl, hε, hη, hglue⟩ := exists_switchedPiece_late (e := e) (n := n) (d := d)
    (P := Fin c.m → ℝ) (P' := Fin fβ.m → ℝ) (Y := Fin c.n → ℝ) (Y' := Fin fβ.n → ℝ) (C := C) hn
    (le_max_of_le_left (c := ‖pβ.sol‖) pc.sol.opNorm_nonneg)
  obtain ⟨Tc, -, hTc⟩ := hpc η hη
  obtain ⟨Tβ, -, hTβ⟩ := hpβ η hη
  obtain ⟨ε', hε', hnearc⟩ := pc.exists_isFraming_nearTerm
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto_atTop j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨S, hSc, hSβ, hSa, hSt⟩ : ∃ S, Tc ≤ S ∧ Tβ ≤ S ∧ |a| ≤ S ∧ t₀ ≤ S :=
    ⟨max (max Tc Tβ) (max |a| t₀), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨2 * (S + l + 1), min (ε / 2) ε', lt_min (by positivity) hε', fun L' B' hm' hnear =>
    ⟨hnearc _ _ hm'.complexLinear ((hnear 1).trans (min_le_right _ _)), fun r hr => ?_⟩⟩
  have hBd : ∀ j t, ‖B' j t - B₀ j t‖ ≤ ε / 2 := fun j t =>
    ((B' j - B₀ j).norm_coe_le_norm t).trans ((hnear j).trans (min_le_left _ _))
  obtain ⟨q, -⟩ := hglue (B := B') pc pβ hm.rest hC hη.le le_rfl
    (hTc.mono (le_max_left _ _) le_rfl (by linarith) hSc)
    (hTβ.mono (le_max_right _ _) le_rfl (by linarith) hSβ) hSa
    (fun t ht j => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (B' j t) (B₀ j t) (Xp j), hBd j t,
        ht₀ t (hSt.trans ht) j])
    (fun t => by linarith [hBd 1 t]) hr
  exact q.isFraming (hm'.switched r)

/-- **Glued framings, uniformly for nearby models.**  In every small weight a framing of the
linearised operator and a complex framing of a model, glued to framings of the ends far from the
diagonal, frame the switched operators of all models with the same ends and nearby terms. -/
theorem eventually_exists_isGluedFraming_near (hn : 2 ≤ n)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hb : IsPathFraming e L b) (hc : IsPathComplexFraming e L c) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ F a B₀ Xm Xp, IsSwitchModel e n d L Dm Dp F a B₀ Xm Xp →
      ∃ R, ∃ ε > 0, ∀ L' B', IsSwitchModel e n d L' Dm Dp F a B' Xm Xp →
        (∀ j, ‖B' j - B₀ j‖ ≤ ε) →
        IsPathFraming e L' b ∧ IsPathComplexFraming e L' c ∧
          (∀ p ∈ switchEarly R, (gluedBorder b fα p).IsFraming (switchOperator L' p)
            (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) ∧
          ∀ p ∈ switchLate R, (gluedBorder c fβ p).IsFraming (switchOperator L' p)
            (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨k, l, ψ, Q, N, hceq, hQ, hcf⟩ := id hc
  filter_upwards [eventually_exists_isBorderReading hn b hb.2.1 hb.2.2.1,
    eventually_exists_isBorderReading hn c hcf.1 hcf.2.1,
    eventually_exists_isBorderReading hn fα hα.1 hα.2.1,
    eventually_exists_isBorderReading hn fβ hβ.1 hβ.2.1] with d db dc dα dβ
  intro F a B₀ Xm Xp hm
  obtain ⟨Ψb, Qb, hrb⟩ := db F a hm.rest
  obtain ⟨Ψc, Qc, hrc⟩ := dc F a hm.rest
  obtain ⟨Ψα, Qα, hrα⟩ := dα (fun _ => F (-a)) 0 (isRestingPath_frame _)
  obtain ⟨Ψβ, Qβ, hrβ⟩ := dβ (fun _ => F a) 0 (isRestingPath_frame _)
  obtain ⟨R₁, ε₁, hε₁, h₁⟩ := exists_isFraming_early hn hm hb.2 hα hrb hrα
  obtain ⟨R₂, ε₂, hε₂, h₂⟩ := exists_isFraming_late hn hm hcf hβ hrc hrβ
  refine ⟨max R₁ R₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun L' B' hm' hnear => ?_⟩
  obtain ⟨hb', hg₁⟩ := h₁ L' B' hm' fun j => (hnear j).trans (min_le_left _ _)
  obtain ⟨hc', hg₂⟩ := h₂ L' B' hm' fun j => (hnear j).trans (min_le_right _ _)
  exact ⟨⟨hb.1, hb'⟩, ⟨k, l, ψ, Q, N, hceq, hQ, hc'⟩,
    fun p (hp : p.2 + max R₁ R₂ ≤ p.1) => isFraming_gluedBorder_of_centred
      (hg₁ _ (by linarith [le_max_left R₁ R₂])),
    fun p (hp : p.1 + max R₁ R₂ ≤ p.2) => isFraming_gluedBorder_of_centred
      (hg₂ _ (by linarith [le_max_right R₁ R₂]))⟩

/-- **The pieces glue.**  Where a switch square has models, framings of its two pieces glued to
framings of the ends are glued framings far from the diagonal. -/
theorem exists_isGluedFraming_of_models (hL : IsLocallyFramed e L)
    (hm : HasSwitchModels e L Dm Dp)
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hb : IsPathFraming e L b) (hc : IsPathComplexFraming e L c) :
    ∃ R, IsGluedFraming e L b fα (switchEarly R) ∧ IsGluedFraming e L c fβ (switchLate R) := by
  obtain ⟨d, ⟨F, a, B, Xm, Xp, hB⟩, h⟩ :=
    ((hm 2 le_rfl).and (eventually_exists_isGluedFraming_near le_rfl hα hβ hb hc)).exists
  obtain ⟨R, ε, hε, h'⟩ := h F a B Xm Xp hB
  obtain ⟨-, -, hE, hT⟩ := h' L B hB fun j => by simpa using hε.le
  exact ⟨R, isGluedFraming_of_framings hL hm hE, isGluedFraming_of_framings hL hm hT⟩

end FarTopology.InstantonClosed

end
