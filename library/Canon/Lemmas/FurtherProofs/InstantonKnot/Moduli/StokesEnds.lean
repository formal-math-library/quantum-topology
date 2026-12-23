/-
Stokes' theorem on spaces of solutions on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.OtherClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.CompactOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CompactStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ContinuousValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CutForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FarFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryIntegral

/-!
# Stokes' theorem on manifolds with cylindrical ends

The solutions of a problem which is regular up to the dimension `k + 1` are not compact:
trajectories may be lost on the ends.  The forms are cut off at eight late times of each end, so
that they vanish at all solutions which are near another class at one of these times.  The others
are compact.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.integral_extDeriv_eq`: Stokes'
  theorem, with a term for each end.
-/

open scoped ContDiff Topology
open Set Function MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

/-- **Limits one after the other**.  Let the values of `G` not change in the limit when an element
is cut at a late time.  If `G` vanishes for all elements cut `m` times each, at times far from each
other, then it is zero. -/
private theorem eq_zero_of_forall_cut {κ X : Type*} [Finite κ] {G : X → ℂ} {D : Set X}
    {cut : κ → ℝ → X → X} {Z : κ → ℝ → Set X} (m : ℕ)
    (hG : ∀ x ∈ D, ∀ e, Tendsto (fun t => G (cut e t x)) atTop (𝓝 (G x)))
    (hD : ∀ x ∈ D, ∀ e, ∀ᶠ t in atTop, cut e t x ∈ D)
    (hZ : ∀ e t x, cut e t x ∈ Z e t) (hZ' : ∀ e t, ∀ x ∈ Z e t, ∀ e' t', cut e' t' x ∈ Z e t)
    (h : ∃ L : ℝ, ∀ S : κ → Finset ℝ, (∀ e, (S e).card = m) → (∀ e, ∀ t ∈ S e, L ≤ t) →
      (∀ e, (S e : Set ℝ).Pairwise fun t t' => L ≤ |t - t'|) →
        ∀ x ∈ D, (∀ e, ∀ t ∈ S e, x ∈ Z e t) → G x = 0) {x : X} (hx : x ∈ D) : G x = 0 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨L, hL⟩ := h
  suffices key : ∀ (n : ℕ) (S : κ → Finset ℝ), ∑ e, (m - (S e).card) = n → (∀ e, (S e).card ≤ m) →
      (∀ e, ∀ t ∈ S e, L ≤ t) → (∀ e, (S e : Set ℝ).Pairwise fun t t' => L ≤ |t - t'|) →
        ∀ x ∈ D, (∀ e, ∀ t ∈ S e, x ∈ Z e t) → G x = 0 from
    key _ (fun _ => ∅) rfl (by simp) (by simp) (by simp) x hx (by simp)
  intro n
  induction n with
  | zero =>
    intro S hS hSm h1 h2 x hx h3
    refine hL S (fun e => (hSm e).antisymm ?_) h1 h2 x hx h3
    exact Nat.sub_eq_zero_iff_le.1 (Finset.sum_eq_zero_iff.1 hS e (Finset.mem_univ e))
  | succ n ih =>
    intro S hS hSm h1 h2 x hx h3
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hS.trans_ne n.succ_ne_zero)
    refine tendsto_nhds_unique (hG x hx e) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hD x hx e, eventually_ge_atTop L, (S e).eventually_all.2 fun t' _ =>
      eventually_ge_atTop (t' + |L| + 1)] with t hxt ht ht'
    have htS : t ∉ S e := fun h => by linarith [ht' t h, abs_nonneg L]
    refine (ih (update S e (insert t (S e))) ?_ (fun e' => ?_) (fun e' => ?_) (fun e' => ?_) _ hxt
      fun e' => ?_).symm
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)] at hS ⊢
      rw [update_self, Finset.card_insert_of_notMem htS, Finset.sum_congr rfl fun e' he' => by
        rw [update_of_ne (Finset.ne_of_mem_erase he')]]
      omega
    all_goals
      rcases eq_or_ne e' e with rfl | he'
      swap
      · rw [update_of_ne he']
        first
        | exact hSm e'
        | exact h1 e'
        | exact h2 e'
        | exact fun t ht => hZ' _ _ _ (h3 e' t ht) _ _
      rw [update_self]
    · rw [Finset.card_insert_of_notMem htS]
      omega
    · exact fun t' h => (Finset.mem_insert.1 h).elim (fun h => h ▸ ht) (h1 e' t')
    · rw [Finset.coe_insert]
      refine (h2 e').insert fun t' ht'' _ => ?_
      have := ht' t' ht''
      have h3 : L ≤ |t - t'| := by
        rw [abs_of_nonneg (by linarith [abs_nonneg L])]
        linarith [le_abs_self L]
      exact ⟨h3, abs_sub_comm t t' ▸ h3⟩
    · exact fun t' h => (Finset.mem_insert.1 h).elim (fun h => h ▸ hZ _ _ _)
        fun h => hZ' _ _ _ (h3 e' t' h) _ _

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {x : ∀ k, (N k).CriticalClass}

omit [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] in
/-- The integral of a form which vanishes at all solutions. -/
theorem integral_eq_zero [BoundarylessManifold I M] {k : ℕ}
    (o : (P.family Unit).Signs (W.withLimits x)) {Ω : SectionForm M FormSpace k}
    (h : ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k), Ω z.field = 0) :
    W.integral o Ω = 0 := by
  have h1 : P.problem.integral (W.ofDimension P.problem x k) o.sgn (Ω.onPairs Unit) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun q => ?_)
    exact (congrArg (_ * ·) (DFunLike.congr_fun (h q.exists_mk_eq.choose) _)).trans (mul_zero _)
  rw [integral, h1, Complex.ofReal_zero]

/-- Forms which vanish near other classes at eight late times of each end have no defect. -/
private theorem IsRegularUpTo.exists_forall_defect_eq_zero (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {k : ℕ} (hW : W.IsRegularUpTo P (k + 1 : ℕ)) (hP : P.IsSmoothTerm) (hk : k + 1 ≤ 7)
    {o₀ : ∀ e, (N e).Signs} {n : ∀ e, (N e).CriticalClass → (N e).CriticalClass → ℂ}
    (hn : ∀ e, SliceDatum.IsCount (o₀ e) (n e)) (hn0 : ∀ e s, n e s s = 0)
    (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2) (a : ℂ)
    {o : ∀ x, (P.family Unit).Signs (W.withLimits x)} (ho : (o x).IsInvariant)
    {S : ∀ e, SliceTerm (N e).bundle} (hS : ∀ e, (N e).IsClock (S e) (x e))
    (hS' : ∀ e s, ∃ S, (N e).IsClock S s) :
    ∃ L : ℝ, ∀ R : κ → Finset ℝ, (∀ e, (R e).card = 8) → (∀ e, ∀ t ∈ R e, L ≤ t) →
      (∀ e, (R e : Set ℝ).Pairwise fun t t' => L ≤ |t - t'|) →
        ∀ {Ω : SectionForm M FormSpace k} {Ω'}, F.IsIntegrand (W.solutions P) Ω Ω' →
          (∀ e, ∀ t ∈ R e, ∀ A ∈ W.solutions P, Ω A ≠ 0 → W.cutoff (S e) t A ≠ 0) →
            W.defect r d o n a x Ω Ω' = 0 := by
  classical
  have (e : κ) : Finite (N e).CriticalClass := (hW.isMorse e).finite
  obtain ⟨c₀, c, δ, hg, hδ, hδn⟩ := hW.exists_isDegree hE hE' (by positivity)
  have hlim {u : ∀ k, (N k).CriticalClass} {m : ℕ} (z : ℕ → Unit × (M → FormSpace))
      (hz : ∀ n, z n ∈ P.problem.solutions (W.ofDimension P.problem u m)) :=
    hW.exists_isBrokenLimit hM hg hz
  choose η₀ hη₀ hηS using id hS
  obtain ⟨η, hηη₀, hη⟩ : ∃ η, (∀ e, η ≤ η₀ e) ∧ 0 < η :=
    ((eventually_all.2 fun e => (eventually_le_nhds (hη₀ e)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have key (p : (∀ e, (N e).CriticalClass) × Fin 8 × Fin 8 × κ) : ∃ L : ℝ, p.1 p.2.2.2 ≠ x p.2.2.2 →
      ((p.2.2.1 : ℕ) : ZMod 8) = (if 0 < ε p.2.2.2 then
        δ p.2.2.2 (p.1 p.2.2.2) - δ p.2.2.2 (x p.2.2.2) else
          δ p.2.2.2 (x p.2.2.2) - δ p.2.2.2 (p.1 p.2.2.2)) → (p.2.1 + p.2.2.1 : ℕ) < 8 →
      ∀ r : Fin 8 → ℝ, (∀ i, L ≤ r i) → (∀ i j, i ≠ j → L ≤ |r i - r j|) →
        ∀ z ∈ P.problem.solutions (W.ofDimension P.problem p.1 (p.2.1 : ℕ)), ∃ i, ∃ s ≠ x p.2.2.2,
          (N p.2.2.2).IsNear (η / 2) ((W.toEnd p.2.2.2).slice z.2 (ε p.2.2.2 * r i)) s := by
    by_cases h : p.1 p.2.2.2 ≠ x p.2.2.2 ∧ ((p.2.2.1 : ℕ) : ZMod 8) = (if 0 < ε p.2.2.2 then
        δ p.2.2.2 (p.1 p.2.2.2) - δ p.2.2.2 (x p.2.2.2) else
          δ p.2.2.2 (x p.2.2.2) - δ p.2.2.2 (p.1 p.2.2.2)) ∧ (p.2.1 + p.2.2.1 : ℕ) < 8
    · exact (hg.exists_forall_exists_isNear hlim (hδ p.2.2.2) h.1 h.2.1 h.2.2 (half_pos hη)).imp
        fun _ h _ _ _ => h
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose L hL using key
  obtain ⟨L₀, hL₀⟩ := (finite_range L).bddAbove
  refine ⟨max L₀ 1, fun R hR hRL hRp Ω Ω' hΩ hΩR => ?_⟩
  set r' : ∀ e, Fin 8 ↪o ℝ := fun e => (R e).orderEmbOfFin (hR e)
  have hr' (e : κ) (i : Fin 8) : r' e i ∈ R e := Finset.orderEmbOfFin_mem _ _ _
  have hr0 (e : κ) (i : Fin 8) : 0 < r' e i :=
    one_pos.trans_le ((le_max_right _ _).trans (hRL e _ (hr' e i)))
  have hnear (u : ∀ k, (N k).CriticalClass) (m' n : ℕ) (k : κ) (h1 : u k ≠ x k) (h2 : (n : ZMod 8) =
      (if 0 < ε k then δ k (u k) - δ k (x k) else δ k (x k) - δ k (u k))) (h3 : m' + n < 8)
      (z) (hz : z ∈ P.problem.solutions (W.ofDimension P.problem u m')) : ∃ i, ∃ s ≠ x k,
          (N k).IsNear (η / 2) ((W.toEnd k).slice z.2 (ε k * r' k i)) s := by
    have h4 := hL₀ (mem_range_self (u, ⟨m', by omega⟩, ⟨n, by omega⟩, k))
    exact hL (u, ⟨m', by omega⟩, ⟨n, by omega⟩, k) h1 h2 h3 (r' k)
      (fun i => h4.trans ((le_max_left _ _).trans (hRL k _ (hr' k i))))
      (fun i j hij => h4.trans ((le_max_left _ _).trans (hRp k (hr' k i) (hr' k j)
        fun h => hij ((r' k).injective h)))) z hz
  -- where the form vanishes
  have hΩ0 {A : M → FormSpace} (hA : A ∈ W.solutions P) {e : κ} {i : Fin 8}
      {s : (N e).CriticalClass} (hs : s ≠ x e)
      (h : (N e).IsNear η ((W.toEnd e).slice A (ε e * r' e i)) s) : Ω A = 0 := by
    by_contra h0
    obtain ⟨y, hy⟩ := hA
    have hε : ε e * (ε e * r' e i) = r' e i := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact hΩR e _ (hr' e i) A ⟨y, hy⟩ h0 (sub_eq_zero.2 ((hηS e _
      ((W.toEnd e).isConnection_slice hy.1.isField.1 (hε.symm ▸ hr0 e i))).2 s hs
        (h.mono (hηη₀ e))).symm)
  have hsol {m : ℕ} {y : ∀ k, (N k).CriticalClass}
      (z : P.problem.SolutionSpace (W.ofDimension P.problem y m)) : z.field ∈ W.solutions P :=
    ⟨y, z.isSolution, z.mem.1⟩
  have h1 : W.integral (o x) Ω' = 0 := by
    refine hW.integral_eq_zero_of_isCompact hP hE hM ho hΩ
      (Problem.SolutionSpace.isCompact_closure (S := {z | ∀ e i, ∀ s ≠ x e,
        ¬(N e).IsNear η ((W.toEnd e).slice z.field (ε e * r' e i)) s}) fun z hz => ?_)
          fun z hz => ?_
    · obtain ⟨φ, hφ, z', hz', h1⟩ := hg.exists_tendsto_of_not_isNear (m := k + 1) hlim (by omega)
        hδ hη hr0 hnear (z := fun n => (z n).1) (fun n => (z n).2) hz
      exact ⟨φ, hφ, ⟨z', hz'⟩, tendsto_const_nhds, h1⟩
    · by_contra h0
      refine hz (subset_closure ⟨z, fun e i s hs h => h0 (hΩ0 (hsol z) hs h), rfl⟩)
  rw [defect, h1, zero_sub, neg_eq_zero]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _
    ((finsum_congr fun s => ?_).trans finsum_zero))
  by_cases h0 : (if ε e = 1 then n e s (x e) else n e (x e) s) = 0
  · rw [h0, mul_zero, zero_mul]
  have hs : s ≠ x e := by
    rintro rfl
    simp [hn0] at h0
  have h2 : ((1 : ℕ) : ZMod 8) = if 0 < ε e then δ e s - δ e (x e) else δ e (x e) - δ e s := by
    rw [Nat.cast_one]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self e) with hε | hε
    · rw [if_pos hε] at h0
      rw [if_pos (hε ▸ one_pos), hδn e (hn e) (hS e) hs h0]
    · rw [if_neg (by rw [hε]; norm_num)] at h0
      obtain ⟨S', hS'⟩ := hS' e s
      rw [if_neg (by rw [hε]; norm_num), hδn e (hn e) hS' hs.symm h0]
  beta_reduce
  rw [integral_eq_zero, mul_zero]
  intro z
  obtain ⟨i, s', hs', h3⟩ := hnear (update x e s) k 1 e (by rwa [update_self])
    (by rwa [update_self]) (by omega) z.1 z.2
  exact hΩ0 (hsol z) hs' (h3.mono (half_le_self hη.le))

/-- **Stokes' theorem** on spaces of solutions on a manifold with cylindrical ends.  The solutions
lose trajectories on the ends, which are counted by `n`. -/
theorem IsRegularUpTo.integral_extDeriv_eq (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {k : ℕ}
    (hW : W.IsRegularUpTo P (k + 1 : ℕ)) (hP : P.IsSmoothTerm)
    (hP' : ∀ e, (N e).perturbation.IsSmoothTerm) (hk : k + 1 ≤ 7)
    {o₀ : ∀ e, (N e).Signs} (ho₀ : ∀ e s t, (o₀ e (SliceDatum.limits s t)).IsInvariant)
    {n : ∀ e, (N e).CriticalClass → (N e).CriticalClass → ℂ}
    (hn : ∀ e, SliceDatum.IsCount (o₀ e) (n e)) (hn0 : ∀ e s, n e s s = 0)
    (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2)
    {o : ∀ x, (P.family Unit).Signs (W.withLimits x)} (ho : ∀ y, (o y).IsInvariant)
    (hS' : ∀ e s, ∃ S, (N e).IsClock S s ∧ S.IsSmoothTerm) {c : ℂ}
    (h6 : ∀ {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)},
      F.IsIntegrand (W.solutions P) Ω Ω' → ∀ {e : κ} {S : SliceTerm (N e).bundle}, S.IsSmoothTerm →
      Tendsto (fun t : ℝ => W.integral (o x) (Ω.wedge
      (S.differential.comap (sliceForm (W.endAt e).map (ε e * t))))) atTop
        (𝓝 (c * ((if ε e = 1 then (-1) ^ k else 1) * W.act r d e
          (SliceDatum.integral (o₀ e) S.differential) (fun y => W.integral (o y) Ω) x))))
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') : W.integral (o x) Ω' =
      c * basisSign oneCoordinate * ∑ e, (if ε e = 1 then 1 else (-1) ^ (k + 1)) *
        W.act r d e (n e) (fun y => W.integral (o y) Ω) x := by
  have hi {i : ℕ} {Ω : SectionForm M FormSpace i} {Ω' : SectionForm M FormSpace (i + 1)}
      (hik : i ≤ k + 1) (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') (y : ∀ e, (N e).CriticalClass) :
      W.IsIntegrable (o y) Ω :=
    IsRegularUpTo.integrable_value (hW.of_le (by exact_mod_cast hik)) hP hE hM (ho y) hΩ
      (hik.trans hk) hE'
  have hJ {e : κ} {S : SliceTerm (N e).bundle} (y : (N e).CriticalClass) (hS : S.IsSmoothTerm)
      (hSy : (N e).IsClock S y) (s t : (N e).CriticalClass) :=
    SliceDatum.integral_differential_eq hE' ((hW.cylinder e).of_le (by norm_cast; omega)) (hP' e)
      (ho₀ e s t) (hn e) hS hSy.isIndicator
  refine sub_eq_zero.1 ?_
  change W.defect r d o n (c * basisSign oneCoordinate) x Ω Ω' = 0
  choose S hS hSs using fun e => hS' e (x e)
  obtain ⟨R, hR⟩ := hW.exists_isIntegrand_cutoff
  obtain ⟨L, hL⟩ := hW.exists_forall_defect_eq_zero hE hE' hM hP hk hn hn0 r d
    (c * basisSign oneCoordinate) (ho x) hS fun e s => (hS' e s).imp fun _ h => h.1
  refine eq_zero_of_forall_cut (X := SectionForm M FormSpace k × SectionForm M FormSpace (k + 1))
    (G := fun p => W.defect r d o n (c * basisSign oneCoordinate) x p.1 p.2)
    (D := {p | F.IsIntegrand (W.solutions P) p.1 p.2})
    (cut := fun e t p => (W.cutoff (S e) t • p.1, W.cutoff (S e) t • p.2 + (-1 : ℝ) ^ k •
      p.1.wedge (W.cutoffDifferential (S e) t)))
    (Z := fun e t => {p | ∀ A ∈ W.solutions P, p.1 A ≠ 0 → W.cutoff (S e) t A ≠ 0}) 8 ?_ ?_ ?_ ?_ ?_
    (x := (Ω, Ω')) hΩ
  · intro p hp e
    exact tendsto_defect hW hi (hSs e) (hS e) hn0 (hJ _ (hSs e) (hS e)) hp (h6 hp (hSs e))
  · intro p hp e
    filter_upwards [eventually_gt_atTop R] with t ht
    exact (hR t ht (hSs e)).smul hp
  · rintro e t p A - h0 h
    exact h0 (by change W.cutoff (S e) t A • p.1 A = 0; rw [h, zero_smul])
  · intro e t p hp e' t' A hA h0
    refine hp A hA fun h => h0 ?_
    change W.cutoff (S e') t' A • p.1 A = 0
    rw [h, smul_zero]
  · exact ⟨L, fun R h1 h2 h3 p hp h4 => hL R h1 h2 h3 hp h4⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
