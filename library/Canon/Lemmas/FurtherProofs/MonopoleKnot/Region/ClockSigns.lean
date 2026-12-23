/-
Signs for all families of equations on a cylinder which count trajectories with conditions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries

/-!
# Signs of trajectories with conditions

Trajectories with conditions are counted with signs which belong to the constant equations of the
cylinder.  These come from signs of operators, and they are continued to coherent signs for all
families of equations on the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Signs.AreGivenBy.sgn_eq`: the sign of a trajectory.
* `FurtherProofs.MonopoleKnot.CountedDatum.exists_signSystem`: **signs for all families**.
-/

open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

namespace SliceDatum

variable {D : SliceDatum} (hD : D.IsRegular) {ρ : D.LineSigns} {o o' : D.Signs}
  (h : o.AreGivenBy ρ) {C : Unit → (ℝ × D.Slice → PairSpace) → Φ}
include hD h

/-- **The sign of a trajectory with conditions** is that of its operator. -/
theorem Signs.AreGivenBy.sgn_eq {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : ((D.family Unit).problem C).IsLinearization ((), D.pathEquiv (0, z)) L)
    (hi : L.IsInvertible) :
    (o (limits x.toClass y.toClass)).sgn ((), D.pathEquiv (0, z)) L =
      ρ (.inl y) (.inl x) (bordered L) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  have ha := isAsymptotic_flowLine hz (hN x) (hN y)
  have h0 := hD.mem_between (Λ := Unit) (C := fun _ _ => ()) (l := ()) x.isRepresentedBy
    y.isRepresentedBy hz
  have h1 : ((), D.pathEquiv (0, z)) ∈ ((D.family Unit).problem fun _ _ => ()).solutions
      {z | z.1 ∈ univ ∧ z.2 ∈ D.cylinder.near fun | .inl _ => x | .inr _ => y} :=
    ⟨⟨h0.1, h0.2.1, rfl⟩, mem_univ _, SpincBundle.IsAsymptotic.mem_near
      ⟨ha.1, Sum.rec (fun _ => ha.2 (.inl ())) fun _ => ha.2 (.inr ())⟩⟩
  have h2 : corner (bordered L) = D.operator (D.pathEquiv (0, z)) := (corner_bordered L).trans
    (ContinuousLinearMap.ext fun J => fst_linearization_apply (hN x) (hN y) ha hL J)
  have h3 : corner (bordered L) ∈
      D.lines 1 (one_mul 1) (Label.term (.inl x)) (Label.term (.inl y)) :=
    (lines_of_neg (by norm_num) (one_mul 1) (neg_neg 1).symm _ _).superset
      ((congrArg (· ∈ _) h2).mpr (operator_mem_lines (hN x) (hN y) hz))
  obtain ⟨τ, -, hτ, h4⟩ := h x y
  refine (SpincBundle.Ends.sgn_nearSigns (o := o) (x := limits x.toClass y.toClass)
    (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) h1 L).symm.trans ((dif_pos h1).trans ?_)
  refine (h4.sign_eq (y := ⟨((), D.pathEquiv (0, z)), h1⟩) ?_ (isInvertible_bordered hi)).trans
    ((hτ _ h3 (isInvertible_bordered hi)).trans (one_mul _))
  exact (corner_bordered L).trans (SpincBundle.Family.fst_comp_eq_fieldOperator hL h0.1)

/-- The numbers of trajectories with conditions depend only on the signs of the operators. -/
private theorem Signs.AreGivenBy.number_eq (h' : o'.AreGivenBy ρ)
    (hC : D.spinc.theory.IsCondition C) {s t : D.CriticalClass}
    (hi : (o (limits s t)).IsInvariant) (hi' : (o' (limits s t)).IsInvariant)
    {K : Set (Unit × (ℝ × D.Slice → PairSpace))}
    (hK : ∀ z ∈ K, z.2 ∈ withLimits D.cylinder.toEnd (limits s t)) :
    ((D.family Unit).problem C).number K (o (limits s t)).sgn =
      ((D.family Unit).problem C).number K (o' (limits s t)).sgn := by
  refine finsum_congr fun c => ?_
  split_ifs with hr
  · have hu := c.out.2
    generalize c.out.1 = u at hr hu ⊢
    obtain ⟨⟨⟩, u⟩ := u
    have h0 : u ∈ D.cylinder.between (fun _ => s) fun _ => t :=
      (congrArg (fun a => u ∈ withLimits D.cylinder.toEnd a)
        (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp (hK _ hu.2)
    obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine hu.1.isField hu.1.equation_eq_zero h0
    have h1 := hD.mem_between (Λ := Unit) (C := fun _ _ => ()) (l := ()) hx hy hz
    have h2 : ((), u) ∈ (D.family Unit).solutions (withLimits D.cylinder.toEnd (limits s t)) :=
      ⟨⟨hu.1.isField, hu.1.equation_eq_zero, rfl⟩, hK _ hu.2⟩
    have h3 : ((), D.pathEquiv (0, z)) ∈
        (D.family Unit).solutions (withLimits D.cylinder.toEnd (limits s t)) :=
      ⟨⟨h1.1, h1.2.1, rfl⟩, huz.mem_withLimits h2.2⟩
    obtain ⟨x, rfl⟩ : ∃ x' : D.Monopole, x'.1 = x := ⟨⟨x, hx.isGenerator⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : D.Monopole, y'.1 = y := ⟨⟨y, hy.isGenerator⟩, rfl⟩
    obtain rfl := x.isRepresentedBy.eq hx
    obtain rfl := y.isRepresentedBy.eq hy
    obtain ⟨⟨L, hL, hLi⟩, h4⟩ := hi.sgn_eq hC h2 h3 rfl huz hr
    refine h4.trans (Eq.trans ?_ (hi'.sgn_eq hC h2 h3 rfl huz hr).2.symm)
    rw [hL.linearization_eq, h.sgn_eq hD hz hL hLi, h'.sgn_eq hD hz hL hLi]
  · rfl

end SliceDatum

/-- **The signs of trajectories with conditions** belong to coherent signs for all families. -/
theorem CountedDatum.exists_signSystem (N : CountedDatum) : ∃ r p o,
    ∃ σ : N.cylinder.SignSystem r p o, ∀ {h : (ℝ × N.Slice → PairSpace) → Φ},
      (N.spinc.theory.IsCondition fun _ : Unit => h) → ∀ b s t,
        N.clockEntries h b s t = ((N.family Unit).problem fun _ => h).number
          {z | z.2 ∈ withLimits N.cylinder.toEnd (SliceDatum.limits s t) ∧ b z.2 < 0}
            (σ.signs SliceDatum.isCylindrical_family (SliceDatum.limits s t)).sgn := by
  obtain ⟨o, σ, hσ, ho⟩ := SliceDatum.exists_signSystem N.isRegular N.orientation (fun _ => rfl)
    (N.normalSigns.isNormalLine (by norm_num))
  refine ⟨_, _, _, σ, fun hh b s t => ?_⟩
  have h1 := (σ.isCoherent (SliceDatum.isCylindrical_family (Λ := Unit))).isInvariant
  rw [hσ] at h1 ⊢
  exact N.normalSigns.areGivenBy.number_eq N.isRegular ho hh
    (N.isCoherent_normalSigns.isInvariant _) (h1 _) fun z hz => hz.1

end FurtherProofs.MonopoleKnot
