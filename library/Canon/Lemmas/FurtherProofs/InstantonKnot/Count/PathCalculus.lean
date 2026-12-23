/-
The numbers of solutions along paths of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Pasted

/-!
# The calculus of paths

Two regular data on a bordism, each a metric and a perturbation, are joined by regular paths.  The
number of solutions on a path is a matrix.  Its boundary is the difference of the numbers of the two
data.  Up to homotopy the number depends only on the data, and the numbers of two paths, one after
another, are added.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.IsRegularIn P W Q 𝒟 k`: families with values in `𝒟` which
  are regular up to the dimension `k`.
* `FurtherProofs.InstantonKnot.Bordism.IsPathNumber σ 𝒟 p q a`: the matrix `a` belongs to a path
  from `p` to `q`.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_isPathNumber`: paths exist.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.number_sub_eq`: the boundary.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_add_sub_eq`: the sum.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The metrics and perturbations of the family `P` belong to `𝒟`, and the solutions are regular up
to the dimension `k`. -/
structure Family.IsRegularIn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) (W : F.Ends N ε) (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (k : ℤ) : Prop
    extends P.IsIn W Q 𝒟 where
  isRegularTo (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} k

namespace Bordism

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {ι κ : Type}
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- The matrix `a` is the number of solutions on a regular path from `p` to `q`. -/
def IsPathNumber (σ : SignSystem W Q o₀ r r')
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (p q : Family F Unit)
    (a : Entries N N') : Prop :=
  ∃ (P : Family F (Unit × ℝ)) (hP : P.IsRegularIn W Q 𝒟 1),
    (∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m p ()) ∧
      (∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m q ()) ∧
        a = fun x y => (σ.number hP.toIsOver univ (limits x y) : ℂ)

private theorem norm_eq_abs (z : Unit × ℝ) : ‖z‖ = |z.2| := by
  rw [Prod.norm_def, Subsingleton.elim z.1 0, norm_zero, Real.norm_eq_abs]
  exact max_eq_right (abs_nonneg _)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Where a regular family does not depend on the last parameter it has no solutions of dimension
zero. -/
theorem not_hasDimension_zero {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : Family F Λ} {S : Set (M → FormSpace)}
    (hR : (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} 1) {z : (Λ × ℝ) × (M → FormSpace)}
    (hz : z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ S})
    (h : ∀ᶠ m in 𝓝 z.1, R.AgreesAt m P m.1) : ¬(R.problem fun _ _ => ()).HasDimension z 0 := by
  intro hd
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst)
      (z.1.1, z.1.2) := h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h2 := h1.isRegularTo_iff (k := 0) (A := z.2) |>.1 (hR.mono (singleton_subset_iff.2 hz.2))
  have h3 := h1.hasDimension_iff.1 ((sub_add_cancel (0 : ℤ) 1).symm ▸ hd)
  linarith [h2.nonneg (z := (z.1.1, z.2)) ⟨h1.isSolution_iff.1 hz.1, rfl⟩ h3 (by norm_num)]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The parameters of the solutions of dimension zero on a path. -/
private theorem abs_lt_one {P : Family F (Unit × ℝ)} {p q : Family F Unit}
    (hP : P.IsRegularIn W Q 𝒟 1) (hp : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m p ())
    (hq : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m q ()) {x} {z}
    (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
    (h0 : (P.problem fun _ _ => ()).HasDimension z 0) : |z.1.2| < 1 := by
  by_contra! hc
  rcases le_abs.1 hc with hc | hc
  · exact not_hasDimension_zero (hP.isRegularTo x) hz (hq _ hc) h0
  · exact not_hasDimension_zero (hP.isRegularTo x) hz (hp _ (le_neg_of_le_neg hc)) h0

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : SignSystem W Q o₀ r r'}
  (h : ComparisonLaws σ 𝒟) {p q s : Family F Unit}
include h

namespace ComparisonLaws

/-- **Two regular data are joined by a regular path.** -/
theorem exists_isPathNumber (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) :
    ∃ a, IsPathNumber σ 𝒟 p q a := by
  obtain ⟨R₀, hR₀, hR₀'⟩ := Family.exists_homotopy h.isPathClosed hp.toIsIn hq.toIsIn le_rfl
    fun u hu => absurd hu (by simp [Subsingleton.elim u 0])
  -- the ends of the path
  have hp0 {z : Unit × ℝ} (hz : z.2 < -1 / 2) : ∀ᶠ m in 𝓝 z, R₀.AgreesAt m p m.1 :=
    (continuous_snd.continuousAt.eventually_lt_const hz).mono fun m hm =>
      (hR₀' m.1 m.2).1 (.inl (le_of_lt hm))
  have hq0 {z : Unit × ℝ} (hz : 1 / 2 < z.2) : ∀ᶠ m in 𝓝 z, R₀.AgreesAt m q m.1 :=
    (continuous_snd.continuousAt.eventually_const_lt hz).mono fun m hm =>
      (hR₀' m.1 m.2).2 (.inl (le_of_lt hm))
  have hr {R : Family F (Unit × ℝ)} {z : Unit × ℝ} (hz : 1 / 2 < ‖z‖)
      (hR : ∀ᶠ m in 𝓝 z, R.AgreesAt m R₀ m) {x} {A : M → FormSpace} (hA : A ∈ W.withLimits x) :
      (R.problem fun _ _ => ()).IsRegularTo {(z, A)} 1 := by
    rw [norm_eq_abs] at hz
    rcases lt_abs.1 hz with hz | hz
    · exact isRegularTo_singleton (k := 0) (hR.mp ((hq0 hz).mono fun m h1 h2 => h2.trans h1))
        (hq.isRegularTo x) hA
    · exact isRegularTo_singleton (k := 0)
        (hR.mp ((hp0 (by linarith)).mono fun m h1 h2 => h2.trans h1)) (hp.isRegularTo x) hA
  obtain ⟨R, hR, ⟨K, hKU, hK, hRK⟩, hRr⟩ := h.exists_isRegularTo hR₀ (k := 1)
    (isOpen_ball (x := 0) (ε := 3 / 4)) isBounded_ball.isCompact_closure
    (V := (closedBall 0 (1 / 2))ᶜ) isClosed_closedBall.isOpen_compl (fun z hz => by
      have h1 := frontier_ball_subset_sphere hz
      rw [mem_compl_iff, mem_closedBall, mem_sphere.1 h1]
      norm_num) le_rfl fun x z hz => hr (by simpa using hz.2.2) (.of_forall fun m => ⟨rfl, rfl⟩)
        hz.2.1 z ⟨hz.1, rfl⟩
  have hRK' {z : Unit × ℝ} (hz : 3 / 4 ≤ ‖z‖) : ∀ᶠ m in 𝓝 z, R.AgreesAt m R₀ m := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hc =>
      (mem_ball_zero_iff.1 (hKU hc)).not_ge hz] using hRK
  refine ⟨_, R, ⟨hR, fun x z hz => ?_⟩, fun t ht => ?_, fun t ht => ?_, rfl⟩
  · by_cases hzU : ‖z.1‖ < 3 / 4
    · exact hRr x z ⟨hz.1, hz.2, subset_closure (mem_ball_zero_iff.2 hzU)⟩
    · exact hr (by linarith) (hRK' (not_lt.1 hzU)) hz.2 z ⟨hz.1, rfl⟩
  · refine (hRK' ?_).mp ((hp0 (z := ((), t)) (by dsimp only; linarith)).mono
      fun m h1 h2 => h2.trans h1)
    rw [norm_eq_abs, abs_of_neg (by dsimp only; linarith)]
    dsimp only
    linarith
  · refine (hRK' ?_).mp ((hq0 (z := ((), t)) (by dsimp only; linarith)).mono
      fun m h1 h2 => h2.trans h1)
    rw [norm_eq_abs, abs_of_pos (by dsimp only; linarith)]
    dsimp only
    linarith

/-- **The boundary of a path** is the difference of the numbers of the two data. -/
theorem number_sub_eq (hp : p.IsOver W Q) (hq : q.IsOver W Q) {a : Entries N N'}
    (ha : IsPathNumber σ 𝒟 p q a) (x y) :
    (σ.number hq univ (limits x y) : ℂ) - σ.number hp univ (limits x y) =
      homotopySign Unit * (a.differentialRight r x y + a.differentialLeft r' x y) := by
  obtain ⟨R, hR, hRp, hRq, rfl⟩ := ha
  obtain ⟨P, rfl, rfl⟩ : ∃ P : ℤˣ → Family F Unit, P (-1) = p ∧ P 1 = q :=
    ⟨fun i => if i = 1 then q else p, if_neg (by decide), if_pos rfl⟩
  have hP (i : ℤˣ) : (P i).IsOver W Q := by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [hq, hp]
  have h2 := (h.sub_eq_of_homotopy hR.toIsOver hP (fun i _ => ?_) hR.isRegularTo one_pos
    (fun x z hz d hd hzd => ?_) (fun x z hz h0 => abs_lt_one hR hRp hRq hz h0) x y).2
  · have h3 : (-1 : ℂ) ^ finrank ℝ Unit = 1 := by rw [finrank_zero_of_subsingleton, pow_zero]
    exact h2.trans (congrArg (_ * ·) (congrArg (_ + ·) ((congrArg (· * _) h3).trans (one_mul _))))
  · rcases Int.units_eq_one_or i with rfl | rfl
    · simpa using hRq 1 le_rfl
    · simpa using hRp (-1) le_rfl
  · rw [Subsingleton.elim z.1.1 0, norm_zero]
    exact one_pos

/-- The solutions of dimension zero of a regular family can be counted if their parameters are
bounded. -/
theorem isCounted {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) {ρ : ℝ}
    (hd : ∀ x, ∀ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (P.problem fun _ _ => ()).HasDimension z 0 → ‖z.1‖ ≤ ρ) (x y) :
    (P.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits (limits x y)} fun z =>
      (σ.signs hP (limits x y)).sgn z ((P.problem fun _ _ => ()).linearization z) := by
  have h2 (z : Λ × ℝ) : ∀ᶠ m in 𝓝 z, (P.comp contDiff_fst).AgreesAt m P m.1 :=
    .of_forall fun m => P.agreesAt_comp contDiff_fst m
  have h3 (z : Λ × ℝ) : ((P.comp contDiff_fst).problem fun _ _ => ()).AgreesNear
      ((P.problem fun _ _ => ()).comp Prod.fst) (z.1, z.2) :=
    (h2 z).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  refine (h.sub_eq_of_homotopy (R := P.comp contDiff_fst) (hP.comp contDiff_fst)
    (P := fun _ => P) (fun _ => hP) (fun _ l => h2 _) (fun x z hz => isRegularTo_singleton (k := 0)
      (h2 z.1) (hr x) hz.2 z ⟨hz.1, rfl⟩) (ρ := max ρ 0 + 1) (by positivity)
        (fun x z hz d hd1 hzd => ?_) (fun x z hz h0 => ?_) x y).1 1
  · have h4 := (h3 z.1).hasDimension_iff.1 ((sub_add_cancel d 1).symm ▸ hzd)
    have h5 : (z.1.1, z.2) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} :=
      ⟨(h3 z.1).isSolution_iff.1 hz.1, hz.2⟩
    obtain rfl : d = 1 := by linarith [(hr x).nonneg h5 h4 (by linarith)]
    exact ((hd x _ h5 h4).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  · have h4 := (h3 z.1).hasDimension_iff.1 ((sub_add_cancel (0 : ℤ) 1).symm ▸ h0)
    linarith [(hr x).nonneg (z := (z.1.1, z.2)) ⟨(h3 z.1).isSolution_iff.1 hz.1, hz.2⟩ h4
      (by norm_num)]

/-- **Two paths, one after another.** -/
private theorem exists_pasted {P : Bool → Family F (Unit × ℝ)} (hP : ∀ i, (P i).IsRegularIn W Q 𝒟 1)
    (hp : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), (P false).AgreesAt m p ())
    (hq : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), (P false).AgreesAt m q ())
    (hq' : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), (P true).AgreesAt m q ())
    (hs : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), (P true).AgreesAt m s ()) :
    ∃ (R : Family F (Unit × ℝ)) (hR : R.IsRegularIn W Q 𝒟 1),
      (∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), R.AgreesAt m p ()) ∧
        (∀ t ≥ 5, ∀ᶠ m in 𝓝 ((), t), R.AgreesAt m s ()) ∧ ∀ x y,
          σ.number hR.toIsOver univ (limits x y) =
            ∑ i, σ.number (hP i).toIsOver univ (limits x y) := by
  let v (i : Bool) : Unit × ℝ := ((), bif i then 4 else 0)
  have hf : ContDiff ℝ ∞ fun z : Unit × ℝ => z - v true := by fun_prop
  obtain ⟨R, hR, hR0, hR1⟩ := Family.exists_pasted h.isPathClosed (hP false).toIsIn
    ((hP true).toIsIn.comp hf) (u := fun l => l.2 - 2) (by fun_prop) fun l hl => by
      rw [abs_lt] at hl
      exact (hq l.2 (by linarith)).self_of_nhds.trans ((((P true).agreesAt_comp hf l).trans
        (hq' (l - v true).2 (by simp [v]; linarith)).self_of_nhds).symm)
  -- near its solutions the path is one of the two
  have h1 (i : Bool) {l : Unit × ℝ} (hl : bif i then -3 < l.2 else l.2 < 3) :
      ∀ᶠ m in 𝓝 l, R.AgreesAt (m + v i) (P i) m := by
    cases i
    · filter_upwards [continuous_snd.continuousAt.eventually_lt_const (show l.2 < 3 from hl)]
        with m hm
      rw [show v false = 0 from rfl, add_zero]
      exact hR0 m (by linarith)
    · filter_upwards [continuous_snd.continuousAt.eventually_const_lt (show -3 < l.2 from hl)]
        with m hm
      have h1 := (hR1 (m + v true) (by simp [v]; linarith)).trans ((P true).agreesAt_comp hf _)
      rwa [add_sub_cancel_right] at h1
  have h2 (i : Bool) {l : Unit × ℝ} (hl : bif i then -3 < l.2 else l.2 < 3) :
      ((R.problem fun _ _ => ()).comp (· + v i)).AgreesNear ((P i).problem fun _ _ => ()) l :=
    (h1 i hl).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h3 (z : Unit × ℝ) : ∃ i, bif i then -3 < (z - v i).2 else (z - v i).2 < 3 := by
    rcases lt_or_ge z.2 2 with h | h
    · exact ⟨false, by simp [v]; linarith⟩
    · exact ⟨true, by simp [v]; linarith⟩
  have h4 (i : Bool) {x z} (hz : z ∈ ((P i).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x}) (h0 : ((P i).problem fun _ _ => ()).HasDimension z 0) :
      |z.1.2| < 1 := by
    cases i
    exacts [abs_lt_one (hP _) hp hq hz h0, abs_lt_one (hP _) hq' hs hz h0]
  have h5 {l : Unit × ℝ} (hl : |l.2| < 1) (i : Bool) : bif i then -3 < l.2 else l.2 < 3 := by
    rw [abs_lt] at hl
    cases i
    exacts [show l.2 < 3 by linarith, show -3 < l.2 by linarith]
  refine ⟨R, ⟨hR, fun x z hz L hL hF hk => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun x y => ?_⟩
  · obtain ⟨i, hi⟩ := h3 z.1
    have h6 := h2 i hi
    have h7 := (Problem.isLinearization_iff_of_agreesNear h6 (A := z.2) (L := L)).1
      (by rwa [sub_add_cancel])
    have h8 : (R.problem fun _ _ => ()).IsSolution (z.1 - v i + v i, z.2) := by
      rw [sub_add_cancel]
      exact hz.1
    exact (hP i).isRegularTo x (z.1 - v i, z.2) ⟨h6.isSolution ⟨h8.1, h8.2, h8.3⟩, hz.2⟩ L h7 hF hk
  · filter_upwards [hp t ht, continuous_snd.continuousAt.eventually_lt_const
      (show ((), t).2 < 3 by dsimp only; linarith)] with m h6 h7
    exact (hR0 m (by linarith)).trans h6
  · have h6 : Tendsto (· - v true) (𝓝 ((), t)) (𝓝 ((), t - 4)) :=
      (continuous_sub_right (v true)).tendsto ((), t)
    filter_upwards [h6.eventually (hs (t - 4) (by linarith)),
      continuous_snd.continuousAt.eventually_const_lt (show 1 < ((), t).2 by dsimp only; linarith)]
        with m h7 h8
    exact (hR1 m (by linarith)).trans (((P true).agreesAt_comp hf m).trans h7)
  · have h6 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
        {P : Family F Λ} (hP : P.IsOver W Q) : σ.number hP univ (limits x y) =
          (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits (limits x y)}
            (σ.signs hP (limits x y)).sgn :=
      congrArg ((P.problem fun _ _ => ()).number · _) (ext fun z => and_iff_left (mem_univ z.1))
    rw [h6]
    simp only [h6]
    refine Problem.number_eq_sum_number v (fun i => h.isCounted (hP i).toIsOver
      (fun x z hz L hL hF hk => (hP i).isRegularTo x z hz L hL hF (hk.trans zero_le_one)) (ρ := 1)
        (fun x z hz h0 => ?_) x y)
      (fun i z hz hr => ⟨h2 i (h5 (h4 i hz hr.hasDimension) i), fun L hL hi => ?_⟩)
      (fun z hz hr => (h3 z.1).imp fun i hi => h2 i hi) fun i z hz hr j w hw hr' hzw => ?_
    · rw [norm_eq_abs]
      exact (h4 i hz h0).le
    · refine (dif_pos hz.2).trans (Eq.trans ?_ (dif_pos hz.2).symm)
      exact σ.sign_eq hR.toIsOver (hP i).toIsOver
        (h1 i (h5 (h4 i hz hr.hasDimension) i)).self_of_nhds _ hz.2 _
    · have h7 := abs_lt.1 (h4 i hz hr.hasDimension)
      have h8 := abs_lt.1 (h4 j hw hr'.hasDimension)
      have h9 : z.1.2 + (bif i then 4 else 0) = w.1.2 + (bif j then 4 else 0) :=
        congrArg Prod.snd hzw
      cases i <;> cases j <;> simp at h9 ⊢ <;> linarith

/-- **The numbers of two paths, one after another, are added**, up to homotopy. -/
theorem exists_add_sub_eq {a b c : Entries N N'} (ha : IsPathNumber σ 𝒟 p q a)
    (hb : IsPathNumber σ 𝒟 q s b) (hc : IsPathNumber σ 𝒟 p s c) :
    ∃ K : Entries N N', a + b - c = K.differentialRight r - K.differentialLeft r' := by
  obtain ⟨P, hP, hp, hq, rfl⟩ := ha
  obtain ⟨P', hP', hq', hs, rfl⟩ := hb
  obtain ⟨P'', hP'', hp'', hs'', rfl⟩ := hc
  obtain ⟨R, hR, hRp, hRs, hRn⟩ := h.exists_pasted (P := fun i => bif i then P' else P)
    (Bool.rec hP hP') hp hq hq' hs
  obtain ⟨S, rfl, rfl⟩ : ∃ S : ℤˣ → Family F (Unit × ℝ), S (-1) = P'' ∧ S 1 = R :=
    ⟨fun i => if i = 1 then R else P'', if_neg (by decide), if_pos rfl⟩
  have hS (i : ℤˣ) : (S i).IsRegularIn W Q 𝒟 1 ∧
      (∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), (S i).AgreesAt m p ()) ∧
        ∀ t ≥ 5, ∀ᶠ m in 𝓝 ((), t), (S i).AgreesAt m s () := by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [⟨hR, hRp, hRs⟩, ⟨hP'', hp'', fun t ht => hs'' t (by linarith)⟩]
  have h1 {l : Unit × ℝ} (hl : 5 < ‖l‖) : (S (-1)).AgreesAt l (S 1) l := by
    rw [norm_eq_abs] at hl
    rcases lt_abs.1 hl with hl | hl
    · exact ((hS (-1)).2.2 l.2 hl.le).self_of_nhds.trans ((hS 1).2.2 l.2 hl.le).self_of_nhds.symm
    · exact ((hS (-1)).2.1 l.2 (by linarith)).self_of_nhds.trans
        ((hS 1).2.1 l.2 (by linarith)).self_of_nhds.symm
  have h2 (i : ℤˣ) {x z} (hz : z ∈ ((S i).problem fun _ _ => ()).solutions
      {z | z.2 ∈ W.withLimits x}) (h0 : ((S i).problem fun _ _ => ()).HasDimension z 0) :
      ‖z.1‖ ≤ 5 := by
    by_contra! hc
    rw [norm_eq_abs] at hc
    rcases lt_abs.1 hc with hc | hc
    · exact not_hasDimension_zero ((hS i).1.isRegularTo x) hz ((hS i).2.2 _ hc.le) h0
    · exact not_hasDimension_zero ((hS i).1.isRegularTo x) hz ((hS i).2.1 _ (by linarith)) h0
  obtain ⟨K, hK⟩ := h.exists_sub_eq (fun i => (hS i).1.toIsIn) (ρ := 5) (by norm_num)
    (fun l => h1) (fun i x z hz L hL hF hk => (hS i).1.isRegularTo x z hz L hL hF
      (hk.trans zero_le_one)) fun i x z => h2 i
  refine ⟨K, funext₂ fun x y => ?_⟩
  have h3 : (-1 : ℂ) ^ finrank ℝ (Unit × ℝ) = -1 := by
    rw [finrank_prod, finrank_zero_of_subsingleton, zero_add, finrank_self, pow_one]
  have h4 := hRn x y
  rw [Fintype.sum_bool, add_comm] at h4
  refine Eq.trans ?_ ((hK x y).trans ((congrArg (_ + ·) (congrArg (· * _) h3)).trans ?_))
  · exact congrArg (fun n : ℂ => n - _) ((Int.cast_add _ _).symm.trans (congrArg Int.cast h4.symm))
  · exact (congrArg (_ + ·) (neg_one_mul _)).trans (sub_eq_add_neg _ _).symm

end ComparisonLaws

end Bordism

end FurtherProofs.InstantonKnot
