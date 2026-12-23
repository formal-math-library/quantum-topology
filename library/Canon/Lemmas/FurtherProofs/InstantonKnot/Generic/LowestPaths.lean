/-
Numbers of paths whose solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.RelativeRegular

/-!
# Numbers of paths whose solutions of low energy are known

We consider finitely many paths of metrics and terms whose solutions up to an energy `e` are known.
One small generic term makes all these paths regular.  Then the number of solutions with given
limits is not zero if there is a solution of low energy.  It is zero if there is none and all
solutions of dimension zero have low energy.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.exists_isPathNumber_of_hasLowest`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace Bordism

/-- Solutions are not regular where the family does not depend on the last parameter. -/
private theorem not_isRegular_of_eventually {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : Family F Λ} {z : (Λ × ℝ) × (M → FormSpace)}
    (hz : (R.problem fun _ _ => ()).IsSolution z) (h : ∀ᶠ m in 𝓝 z.1, R.AgreesAt m P m.1) :
    ¬(R.problem fun _ _ => ()).IsRegular z := by
  rintro ⟨L, hL, hi⟩
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst)
      (z.1.1, z.1.2) := h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h2 : (P.problem fun _ _ => ()).IsRegularTo {(z.1.1, z.2)} (-1) :=
    h1.isRegularTo_iff.1 fun z' hz' L' hL' _ _ => by
      obtain rfl := hz'.2
      rw [hL'.eq hL]
      exact hi.bijective.2
  have h3 := h1.hasDimension_iff.1 ((neg_add_cancel (1 : ℤ)).symm ▸
    Problem.IsRegular.hasDimension ⟨L, hL, hi⟩)
  linarith [h2.nonneg (z := (z.1.1, z.2)) ⟨h1.isSolution_iff.1 hz, rfl⟩ h3 le_rfl]

/-- There is no number of solutions if none is regular. -/
private theorem number_eq_zero_of_forall {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Problem F.theory Λ Unit} {K : Set (Λ × (M → FormSpace))}
    (h : ∀ z ∈ P.solutions K, ¬P.IsRegular z)
    {σ : Λ × (M → FormSpace) → (Λ × F.theory.bundle.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Unit) → ℤ} : P.number K σ = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun c => if_neg (h _ c.out.2)

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {ι κ : Type}
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} [Fintype ι] [Fintype κ]
  [∀ k, ConnectedSpace (slice N N' k).Slice] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [SecondCountableTopology V]

/-- **Paths whose solutions of low energy are known.**  One small generic term makes finitely many
paths regular.  Their numbers are not zero where there is a solution of low energy.  They are zero
where there is none and all solutions of dimension zero have low energy. -/
theorem exists_isPathNumber_of_hasLowest (σ : SignSystem W Q o₀ r r')
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (slice N N' k).term.IsRegular) (hE : finrank ℝ E = 4)
    (hi : ∀ k B, (slice N N' k).term.IsCritical B → (slice N N' k).bundle.IsIrreducible B)
    {e : ℝ} {η : Type} [Finite η] {P : η → Family F (Unit × ℝ)} (hP : ∀ i, (P i).IsOver W Q)
    (hP0 : ∀ i, ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), (P i).AgreesAt m (P i) ((), -1))
    (hP1 : ∀ i, ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), (P i).AgreesAt m (P i) ((), 1))
    {X : η → Set (∀ k, (slice N N' k).CriticalClass)}
    (hX : ∀ i, W.HasLowest ((P i).problem fun _ _ => ()) e (X i)) {D : PerturbationSpace F V}
    (hPD : ∀ i, Disjoint (P i).core D.domain) (hDW : ∀ i, (D.term i).IsLocalOver W.time)
    (hD : ∀ i, (P i).IsUniversallyRegular D W univ)
    (h𝒟 : ∀ i l v, ((P i).metric l, fun A => (P i).term l A + (D.perturbation v).toFun A) ∈ 𝒟) :
    ∃ v : V, ∀ i, ∃ a : Entries N N', (∀ p q : Family F Unit,
      p.metric () = (P i).metric ((), -1) →
      (∀ A, p.term () A = (P i).term ((), -1) A + (D.perturbation v).toFun A) →
      q.metric () = (P i).metric ((), 1) →
      (∀ A, q.term () A = (P i).term ((), 1) A + (D.perturbation v).toFun A) →
        IsPathNumber σ 𝒟 p q a ∧
          ∀ x, (p.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 ∧
            (q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) ∧
      (∀ x y, limits x y ∈ X i → a x y ≠ 0) ∧ ∀ x y, limits x y ∉ X i →
        (∀ (R : Family F (Unit × ℝ)) (z), R.IsOver W Q → z ∈ (R.problem fun _ _ => ()).solutions
          {z | z.2 ∈ W.withLimits (limits x y)} → (R.problem fun _ _ => ()).HasDimension z 0 →
            W.limitEnergy (limits x y) (F.charge z.2) ≤ e) → a x y = 0 := by
  classical
  have (k : ι ⊕ κ) : Finite (slice N N' k).CriticalClass :=
    (slice N N' k).term.finite_criticalClass (hN k)
  have hb : ∀ i : Unit, ContDiff ℝ ∞ fun _ : Unit × ℝ => (1 : ℝ) := fun _ => contDiff_const
  -- one perturbation for all paths and for small multiples
  choose G hG hGd h1 using fun i => Family.exists_isGδ_of_surjective (W := W)
    (f := fun _ : Unit × ℝ => ()) (hPD i) hb (hP i).isAdapted hW hN contDiff_const
      fun z hz ⟨_, hi⟩ x hx L hL => hD i _ hb z hz (mem_univ _) hi x hx L hL
  have hn (n : ℕ) : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero n.cast_add_one_ne_zero
  obtain ⟨w, hw⟩ := (dense_iInter_of_Gδ (fun j : η × ℕ =>
    (hG j.1).preimage (continuous_const_smul (j.2 + 1 : ℝ)⁻¹)) fun j =>
      (hGd j.1).preimage (isOpenMap_smul₀ (hn j.2))).nonempty
  let R (i : η) : Family F ((Unit × ℝ) × ℝ) := Family.withMultiples (hPD i) hb w
  have hR (i : η) : (R i).IsOver W Q := (hP i).withMultiples (hPD i) hb w hDW
  have hRt (i : η) (l : Unit × ℝ) (t : ℝ) (A : M → FormSpace) : (R i).term (l, t) A =
      (P i).term l A + (D.perturbation (t • w ())).toFun A := by
    rw [Family.withMultiples_term, D.perturbation_smul, mul_one]
  let U : Set (Unit × ℝ) := {z | |z.2| < 1}
  have hU : IsOpen U := isOpen_lt continuous_snd.abs continuous_const
  have hU' : IsCompact (closure U) := by
    refine (isCompact_closedBall (0 : Unit × ℝ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => ?_) isClosed_closedBall)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Subsingleton.elim z.1 0, norm_zero,
      Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
    exact (show |z.2| < 1 from hz).le
  -- regular solutions do not lie where the path is constant
  have h2 (i : η) (t : ℝ) {z} (hz : (((R i).comp (f := fun l => (l, t)) (by fun_prop)).problem
      fun _ _ => ()).IsSolution z) (hr : (((R i).comp (f := fun l => (l, t)) (by fun_prop)).problem
        fun _ _ => ()).IsRegular z) : z.1 ∈ U := by
    by_contra hc
    have h3 : ∃ s : ℝ, ∀ᶠ m in 𝓝 z.1, (P i).AgreesAt m (P i) ((), s) := by
      rcases le_abs.1 (not_lt.1 (show ¬|z.1.2| < 1 from hc)) with hc | hc
      · exact ⟨1, hP1 i z.1.2 hc⟩
      · exact ⟨-1, hP0 i z.1.2 (le_neg_of_le_neg hc)⟩
    obtain ⟨s, hs⟩ := h3
    refine not_isRegular_of_eventually (P := (R i).comp (f := fun _ : Unit => (((), s), t))
      contDiff_const) hz (hs.mono fun m hm => ⟨hm.1, funext fun A => ?_⟩) hr
    exact (hRt i m t A).trans ((congrArg (· + _) (congrFun hm.2 A)).trans (hRt i ((), s) t A).symm)
  have h3 (i : η) : ((R i).comp (f := fun l => (l, (0 : ℝ))) (by fun_prop)).problem
      (fun _ _ => ()) = (P i).problem fun _ _ => () := by
    have h3 : ((R i).comp (f := fun l => (l, (0 : ℝ))) (by fun_prop)).term = (P i).term := by
      funext l A
      refine (Family.withMultiples_term (hPD i) hb w l 0 A).trans ?_
      rw [zero_mul, zero_smul, add_zero]
    exact congrArg (fun q => (⟨(P i).metric, q, fun _ _ => ()⟩ : Problem F.theory _ Unit)) h3
  have h4 (i : η) := (hR i).toIsCylindrical.eventually_of_hasLowest hW hN hE (by simp) hi
    (w₀ := (0 : ℝ)) ((h3 i).symm ▸ hX i) hU hU' fun x z hz he =>
      h2 i 0 hz.1 ((((h3 i).symm ▸ hX i).of_le hz he).2.2)
  obtain ⟨n, hn'⟩ := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (eventually_all.2 h4))).exists
  rw [one_div] at hn'
  set t := (n + 1 : ℝ)⁻¹
  have h5 (i : η) (x) : (((R i).comp (f := fun l => (l, t)) (by fun_prop)).problem
      fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
    rw [Family.withMultiples_problem (hPD i) hb w]
    exact (h1 i _ (mem_iInter.1 hw (i, n)) x).mono fun z hz => ⟨hz, (), one_ne_zero⟩
  have hRo (i : η) : ((R i).comp (f := fun l => (l, t)) (by fun_prop)).IsOver W Q :=
    (hR i).comp (by fun_prop)
  -- where the path is constant it agrees with the data at its ends
  have h6 (i : η) {p : Family F Unit} {s : ℝ} (hp : p.metric () = (P i).metric ((), s))
      (hp' : ∀ A, p.term () A = (P i).term ((), s) A + (D.perturbation (t • w ())).toFun A)
      {m : Unit × ℝ} (hm : (P i).AgreesAt m (P i) ((), s)) :
      ((R i).comp (f := fun l => (l, t)) (by fun_prop)).AgreesAt m p () :=
    ⟨hm.1.trans hp.symm, funext fun A => (hRt i m t A).trans ((congrArg (· + _)
      (congrFun hm.2 A)).trans (hp' A).symm)⟩
  have h7 (i : η) (x) {p : Family F Unit} {s : ℝ} (h : ∀ᶠ m in 𝓝 ((), s),
      ((R i).comp (f := fun l => (l, t)) (by fun_prop)).AgreesAt m p ()) :
      (p.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 := by
    intro z hz
    have h7 : (((R i).comp (f := fun l => (l, t)) (by fun_prop)).problem fun _ _ => ()).AgreesNear
        ((p.problem fun _ _ => ()).comp Prod.fst) ((), s) := h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
    exact h7.isRegularTo_iff (k := 0) (A := z.2) |>.1 ((h5 i x).mono (singleton_subset_iff.2 hz.2))
      z ⟨hz.1, rfl⟩
  have h8 (i : η) (x) : σ.number (hRo i) univ x = σ.number (hRo i) U x :=
    σ.number_congr (hRo i) fun z hz h0 =>
      iff_of_true (mem_univ _) (h2 i t hz.1 ((h5 i x).isRegular hz h0 zero_le_one))
  refine ⟨t • w (), fun i => ⟨fun x y => (σ.number (hRo i) univ (limits x y) : ℂ),
    fun p q hp hp' hq hq' => ⟨⟨_, ⟨⟨hRo i, fun l => ?_⟩, h5 i⟩,
      fun s hs => (hP0 i s hs).mono fun m => h6 i hp hp',
        fun s hs => (hP1 i s hs).mono fun m => h6 i hq hq', rfl⟩, fun x => ⟨?_, ?_⟩⟩,
          fun x y hx => ?_, fun x y hx he => ?_⟩⟩
  · exact (congrArg (fun q => ((P i).metric l, q) ∈ 𝒟) (funext (hRt i l t))).mpr (h𝒟 i l _)
  · exact h7 i x ((hP0 i (-1) le_rfl).mono fun m => h6 i hp hp')
  · exact h7 i x ((hP1 i 1 le_rfl).mono fun m => h6 i hq hq')
  · have h9 := (hn' i (limits x y)).2 hx (σ.signs (hRo i) _) ((σ.isCoherent (hRo i)).isInvariant _)
    refine Int.cast_ne_zero.2 fun h10 => zero_ne_one (α := ℤ) ?_
    exact (abs_zero.symm.trans (congrArg _ (h10.symm.trans (h8 i _)))).trans h9
  · refine Int.cast_eq_zero.2 ((h8 i _).trans (number_eq_zero_of_forall fun z hz hr => ?_))
    exact ((hn' i (limits x y)).1 hx z.1 (subset_closure hz.2.2) z.2
      ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩).not_ge
        (he _ z (hRo i) ⟨hz.1, hz.2.1⟩ hr.hasDimension)

end Bordism

end FurtherProofs.InstantonKnot
