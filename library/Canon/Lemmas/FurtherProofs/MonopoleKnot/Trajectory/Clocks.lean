/-
Official signs count the trajectories with clocks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transitions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Number

/-!
# Clocks on trajectories

The clock of a function which tells the critical classes apart shows a value near the size of its
window at exactly one time of each trajectory along which the function changes.  So signs which are
coherent and official for the linearised equations count the trajectories with clocks as the complex
does.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.isCount`
* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.isOfficial`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A function which changes once also does so at other times. -/
private theorem exists_isTransition_comp {r u v ε : ℝ} {g : ℝ → ℝ} (h : IsTransition r u v g)
    (hε : ε = 1 ∨ ε = -1) : ∃ u' v', IsTransition r u' v' (fun t => g (ε * t + ε)) ∧
      (u' = u ∧ v' = v ∧ ε = 1 ∨ u' = v ∧ v' = u ∧ ε = -1) := by
  obtain ⟨s, hu, hv⟩ := h.exists_eq
  rcases hε with rfl | rfl
  · exact ⟨u, v, ⟨h.continuous.comp (by fun_prop), fun t => h.abs_le _, s - 1,
      fun t ht => hu _ (by linarith), fun t ht => hv _ (by linarith)⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨v, u, ⟨h.continuous.comp (by fun_prop), fun t => h.abs_le _, -1 - s,
      fun t ht => hv _ (by linarith), fun t ht => hu _ (by linarith)⟩, .inr ⟨rfl, rfl, rfl⟩⟩

namespace SliceDatum

/-- The slices of a path at the ends of the cylinder. -/
private theorem slice_pathEquiv (D : SliceDatum) (w : ℝ → MonopoleFloer.Field D.Slice) (t : ℝ) :
    (D.cylinder.toEnd (.inr ())).slice (D.pathEquiv (0, w)) t = w (t + 1) ∧
      (D.cylinder.toEnd (.inl ())).slice (D.pathEquiv (0, w)) t = w (t + -1) := by
  have h (a : ℝ) : D.pathEquiv.symm (fun p => D.pathEquiv (0, w) (translate D.Slice a p)) =
      (fun t => (0 : ℝ → D.Slice → ℝ) (t + a), fun t => w (t + a)) := by
    rw [D.pathEquiv_symm_translate, Equiv.symm_apply_apply]
  exact ⟨congrFun (congrArg Prod.snd (h 1)) t, congrFun (congrArg Prod.snd (h (-1))) t⟩

variable {D : SliceDatum} (hD : D.IsRegular) {f : MonopoleFloer.Field D.Slice → ℝ}
  (hf : D.IsInvariantFunction f) {Z : Set D.CriticalClass} (hZ : D.IsIndicator f Z)
  {C : ℝ → ℝ → (ℝ × D.Slice → PairSpace) → ℝ}
  (hC : ∀ ρ R, ρ < R → D.spinc.theory.IsCondition fun _ : Unit => C ρ R) {ε : ℝ}
  (hε : ε = 1 ∨ ε = -1) (h : ∀ (ρ R : ℝ) (w v : ℝ → MonopoleFloer.Field D.Slice) (τ : ℝ),
    C ρ R (D.pathEquiv (0, w) + τ • D.pathEquiv (0, v)) =
      clock ρ R fun t => f (w (ε * t + ε) + τ • v (ε * t + ε)))

include hf hε h in
/-- Clocks along a trajectory along which the function changes. -/
private theorem isLocalCut_clock {s t : D.CriticalClass} {r ρ R x : ℝ} {c : ℤˣ}
    (hc : c = 1 ∧ s ∈ Z ∧ t ∉ Z ∨ c = -1 ∧ s ∉ Z ∧ t ∈ Z)
    (hr : ∀ x y z, s.IsRepresentedBy x → t.IsRepresentedBy y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → D.flow x y ≤ 1 →
        IsTransition r (Z.indicator 1 s) (Z.indicator 1 t) fun τ => f (z τ))
    (hρ : ∀ {u v : ℝ}, u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1 → ∀ g, IsTransition r u v g →
      ∃ s, clock ρ R (fun t => g (t + s)) = x ∧
        HasDerivAt (fun s => clock ρ R fun t => g (t + s)) (v - u) s ∧
        ∀ s', clock ρ R (fun t => g (t + s')) = x → s' = s) :
    D.IsLocalCut s t (fun u => C ρ R u - x) (fun _ => -1) c ∧
      ∀ y y' w, s.IsRepresentedBy y → t.IsRepresentedBy y' →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation y y' w → D.flow y y' ≤ 1 →
          ∃ τ : ℝ, C ρ R (D.pathEquiv (0, fun θ => w (θ + τ))) - x = 0 := by
  have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h0 (w : ℝ → MonopoleFloer.Field D.Slice) : C ρ R (D.pathEquiv (0, w)) =
      clock ρ R fun t => f (w (ε * t + ε)) := by
    have h1 := h ρ R w 0 0
    simpa only [zero_smul, add_zero] using h1
  have h1 {y y' w} (hy : s.IsRepresentedBy y) (hy' : t.IsRepresentedBy y')
      (hw : IsFlowLine D.isLocalFrameOn D.field D.perturbation y y' w) (hf : D.flow y y' ≤ 1) :
      ∃ s, clock ρ R (fun t => f (w (ε * (t + s) + ε))) = x ∧
        HasDerivAt (fun s => clock ρ R fun t => f (w (ε * (t + s) + ε))) (-c * ε) s ∧
        ∀ s', clock ρ R (fun t => f (w (ε * (t + s') + ε))) = x → s' = s := by
    obtain ⟨u, v, h1, h2⟩ := exists_isTransition_comp (hr _ _ _ hy hy' hw hf) hε
    have h3 : (u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1) ∧ v - u = -c * ε := by
      rcases hc with ⟨rfl, hs, ht⟩ | ⟨rfl, hs, ht⟩ <;>
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hs, ht]
    obtain ⟨s, h4, h5, h6⟩ := hρ h3.1 _ h1
    exact ⟨s, h4, h3.2 ▸ h5, h6⟩
  have h2 (t τ : ℝ) : ε * (t + ε * τ) + ε = ε * t + ε + τ := by linear_combination τ * hε'
  have h3 {w : ℝ → MonopoleFloer.Field D.Slice} {s τ : ℝ}
      (h4 : ∀ s', clock ρ R (fun t => f (w (ε * (t + s') + ε))) = x → s' = s)
      (hτ : C ρ R (D.pathEquiv (0, fun θ => w (θ + τ))) - x = 0) : ε * τ = s := by
    refine h4 _ (Eq.trans ?_ ((h0 _).symm.trans (sub_eq_zero.1 hτ)))
    exact congrArg (clock ρ R) (funext fun t => congrArg (fun θ => f (w θ)) (h2 t τ))
  refine ⟨⟨fun _ => by norm_num, fun {w τ} hw hτ => ?_, fun {w} hw => ?_⟩,
    fun y y' w hy hy' hw hf => ?_⟩
  · obtain ⟨y, y', hy, hy', hyy, hf'⟩ := hw.exists_isFlowLine
    obtain ⟨s, -, -, h4⟩ := h1 hy hy' hyy hf'
    have h5 := (h3 h4 hτ.eq_zero).trans (h3 (τ := 0) h4 (by
      simpa only [add_zero] using hw.eq_zero)).symm
    rcases hε with rfl | rfl <;> simpa using h5
  · obtain ⟨y, y', hy, hy', hyy, hf'⟩ := hw.exists_isFlowLine
    obtain ⟨s, h4, h5, h6⟩ := h1 hy hy' hyy hf'
    obtain rfl : 0 = s := by
      simpa using h3 (τ := 0) h6 (by simpa only [add_zero] using hw.eq_zero)
    obtain ⟨a, h7, h8⟩ := hf.exists_hasDerivAt_clock hyy.smooth (φ := fun t => ε * t + ε)
      (by fun_prop) ρ R
    have h9 : HasDerivAt (fun τ : ℝ => clock ρ R fun t => f (w (ε * (t + ε * τ) + ε)))
        (-c * ε * ε) 0 := by
      have h9 := (hasDerivAt_id (0 : ℝ)).const_mul ε
      rw [← mul_zero ε] at h5
      exact (h5.comp 0 h9).congr_deriv (by ring)
    simp only [h2] at h9
    have h10 : a = -c := (h8.unique h9).trans (by rw [mul_assoc, hε', mul_one])
    refine ⟨a, ?_, (h7.sub_const x).congr_of_eventuallyEq (.of_forall fun τ =>
      congrArg (· - x) (h ρ R w (timeDeriv 1 w) τ))⟩
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [h10]
  · obtain ⟨s, h3, -⟩ := h1 hy hy' hw hf
    refine ⟨ε * s, sub_eq_zero.2 ((h0 _).trans (Eq.trans ?_ h3))⟩
    exact congrArg (clock ρ R) (funext fun t => congrArg (fun θ => f (w θ)) (by ring))

variable {d : D.OrientationData} {o : D.Signs} (ho : D.HasOfficialSigns d o)
  (hi : ∀ x, (o x).IsInvariant)

include hD hf hZ hC hε h ho hi in
/-- Clocks count the trajectories along which the function changes. -/
private theorem eventually_hasNumber_clock : ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
    ∀ s t, D.HasNumber o s t (fun u => C ρ R u - x)
      ((Z.indicator 1 s - Z.indicator 1 t) * integralRigid d s t) := by
  have := hD.finite_criticalClass
  suffices h0 : ∀ s t, ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
      D.HasNumber o s t (fun u => C ρ R u - x)
        ((Z.indicator 1 s - Z.indicator 1 t) * integralRigid d s t) from
    (eventually_all.2 fun s => eventually_all.2 (h0 s)).mono fun ρ h x hx R hR s t =>
      h s t x hx R hR
  intro s t
  obtain ⟨r, hr⟩ := hD.exists_forall_isTransition hf hZ s t
  have hC' {ρ R : ℝ} (hR : ρ < R) (x : ℝ) :
      D.spinc.theory.IsCondition fun (_ : Unit) u => C ρ R u - x :=
    (hC ρ R hR).comp (f := fun z : Unit × ℝ => z.2 - x) (contDiff_snd.sub contDiff_const)
  have h1 {u : ℝ} (hu : u = 0 ∨ u = 1) (hs : Z.indicator 1 s = u) (ht : Z.indicator 1 t = u) :
      ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
        D.HasNumber o s t (fun u => C ρ R u - x) 0 :=
    (eventually_forall_clock_ne r hu).mono fun ρ h1 x hx R hR => hasNumber_zero hD (hC' hR x) o
      fun y y' w hy hy' hw hf' => by
        obtain ⟨u', v', h2, h3⟩ := exists_isTransition_comp (hr _ _ _ hy hy' hw hf') hε
        have h4 : u' = u ∧ v' = u := by
          rcases h3 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [hs, ht]
        rw [h4.1, h4.2] at h2
        have h5 := h ρ R w 0 0
        simp only [zero_smul, add_zero] at h5
        exact sub_ne_zero.2 (h5.trans_ne (h1 _ h2 x hx R))
  have h2 {c : ℤˣ} (hc : c = 1 ∧ s ∈ Z ∧ t ∉ Z ∨ c = -1 ∧ s ∉ Z ∧ t ∈ Z) :
      ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
        D.HasNumber o s t (fun u => C ρ R u - x) (c * integralRigid d s t) :=
    ((eventually_forall_exists_clock_eq r (.inl ⟨rfl, rfl⟩)).and
      (eventually_forall_exists_clock_eq r (.inr ⟨rfl, rfl⟩))).mono fun ρ h2 x hx R hR => by
        obtain ⟨h3, h4⟩ := isLocalCut_clock hf hε h hc hr fun {u v} huv g hg => by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h2.1 g hg x hx R, h2.2 g hg x hx R]
        exact h3.hasNumber hD (hC' hR x) ho h4 hi
  by_cases hs : s ∈ Z <;> by_cases ht : t ∈ Z
  · simpa [hs, ht] using h1 (.inr rfl) (by simp [hs]) (by simp [ht])
  · simpa [hs, ht] using h2 (.inl ⟨rfl, hs, ht⟩)
  · simpa [hs, ht] using h2 (.inr ⟨rfl, hs, ht⟩)
  · simpa [hs, ht] using h1 (.inl rfl) (by simp [hs]) (by simp [ht])

include hD ho hi in
/-- **Official signs** count the trajectories with clocks as the differential does. -/
theorem IsRegular.isCount : D.IsCount o fun a b => integralRigid d a b where
  outgoing {f _} hf hZ := eventually_hasNumber_clock hD hf hZ (ε := 1)
    (fun _ _ hR => D.cylinder.isCondition_clock (k := .inr ()) hf hR Unit) (.inl rfl)
    (fun ρ R w v τ => congrArg (clock ρ R) (funext fun _ => congrArg f
      (((D.cylinder.toEnd (.inr ())).toNeck.slice_add_smul _ _ τ _).trans
        (congrArg₂ (· + τ • ·) (D.slice_pathEquiv w _).1 (D.slice_pathEquiv v _).1)))) ho hi
  incoming {f _} hf hZ := eventually_hasNumber_clock hD hf hZ (ε := -1)
    (fun _ _ hR => D.cylinder.isCondition_clock (k := .inl ()) hf hR Unit) (.inr rfl)
    (fun ρ R w v τ => congrArg (clock ρ R) (funext fun _ => congrArg f
      (((D.cylinder.toEnd (.inl ())).toNeck.slice_add_smul _ _ τ _).trans
        (congrArg₂ (· + τ • ·) (D.slice_pathEquiv w _).2 (D.slice_pathEquiv v _).2)))) ho hi

end SliceDatum

/-- Coherent signs which are official for the linearised equations count the trajectories with
clocks as the complex does. -/
theorem FramedSlice.FloerData.isOfficial {Y : FramedSlice} (N : Y.FloerData)
    {o : N.toSliceDatum.Signs} (ho : N.toSliceDatum.HasOfficialSigns N.orientation o)
    (hc : SliceDatum.IsCoherent N.parity o) : N.IsOfficial o :=
  ⟨N.isRegular.isCount ho hc.isInvariant, hc⟩

end FurtherProofs.MonopoleKnot
