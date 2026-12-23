/-
Good perturbations which do not change a non-degenerate critical connection.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Nondegenerate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodPerturbations

/-!
# Good perturbations away from one critical connection

Let a critical connection of a combination of cylinder functions be non-degenerate, and let it stay
critical when the coefficients change.  Cylinder functions which vanish near this connection see the
kernels at all critical connections.  So for some coefficients near the given ones such functions
make all critical connections non-degenerate, and then further ones make the perturbation good.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.norm_toForm_le_of_isWithin`: the norm of a one-form.
* `FurtherNotions.InstantonFloer.LinkedTubes.detects_vanishesNear`: the functions that see the kernels.
* `FurtherNotions.InstantonFloer.LinkedTubes.exists_isNondegenerate_append`: non-degenerate critical
  connections.
* `FurtherNotions.InstantonFloer.LinkedTubes.exists_isGoodUpTo_near`: good perturbations.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts
open GaugeAnalysis.BifoldConnection (isBundleIso_refl isCompatible_refl carries_refl)
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FarTopology.Excision.ParallelFrame (spinCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- Combinations of terms which vanish near zero vanish near zero. -/
private theorem exists_combination_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
    {T : MetricFrame I N 3} {F : QuaternionBundle T} {n : ℕ} {R : Fin n → SliceTerm F}
    (h : ∀ j, ∃ r > 0, ∀ X, F.IsConnection X → (∀ p, ‖X p‖ ≤ r) → (R j).toFun X = 0)
    (a : Fin n → ℝ) : ∃ r > 0, ∀ X, F.IsConnection X → (∀ p, ‖X p‖ ≤ r) →
      (SliceTerm.combination R a).toFun X = 0 := by
  choose r hr h using h
  obtain ⟨s, hs, hs0⟩ := ((eventually_all.2 fun j => nhdsWithin_le_nhds (ge_mem_nhds (hr j))).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨s, hs0, fun X hX hle => ?_⟩
  rw [SliceTerm.combination_toFun]
  exact Finset.sum_eq_zero fun j _ => by rw [h j X hX fun p => (hle p).trans (hs j), smul_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} {L : SpinLift P (univ \ (∅ ∪ w))}
  {π π' : InstantonWeb.Perturbation A univ w} {B : FrameOneForm A}

/-- **The norm of a one-form** is bounded by its values on vectors of length at most one. -/
theorem norm_toForm_le_of_isWithin (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    {b : FrameOneForm A} {r : ℝ} (hb : IsWithin g r b) (p : M) :
    ‖toForm (I := 𝓡 3) g ho hA b p‖ ≤ 3 * ‖spinCLM‖ * r := by
  have hp := mem_baseChart (I := 𝓡 3) g ho hA p
  let i := baseChart (I := 𝓡 3) g ho hA p
  let G := g.gram i (inv A i p)
  let e : Matrix (Fin 3) (Fin 3) ℝ := fun j μ =>
    coordinates A i p ((frameCover (I := 𝓡 3) g ho hA).toMetricFrame.frame j p) μ
  have h1 : eᵀ * e = G⁻¹ := Matrix.ext fun μ ν => sum_coordinates_frame (I := 𝓡 3) g ho hA hp μ ν
  have hG : IsUnit G.det := isUnit_iff_ne_zero.2 (g.posDef_gram i _ (inv_spec hp).1).det_pos.ne'
  have h2 : e * (G * eᵀ) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, h1, Matrix.mul_nonsing_inv _ hG]
  have h3 (j : Fin 3) : ‖toForm (I := 𝓡 3) g ho hA b p j‖ ≤ ‖spinCLM‖ * r := by
    refine (spinCLM.le_opNorm (formValue b i p _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [formValue_apply]
    refine hb i _ (inv_spec hp).1 (WithLp.toLp 2 (e j)) (le_of_eq ?_)
    refine Eq.trans ?_ ((congrFun (congrFun h2 j) j).trans (Matrix.one_apply_eq j))
    simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h4 : 0 ≤ ‖spinCLM‖ * r := (norm_nonneg _).trans (h3 0)
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (by linarith)]
  refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h3 j) 2).trans ?_
  rw [Fin.sum_univ_three]
  nlinarith

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- Functions see the kernels of perturbations with the same gradient. -/
private theorem detects_congr {T : Set (CylinderDatum A univ w)}
    (h : ∀ B', P.IsConnection B' → π'.gradient g L B' = π.gradient g L B')
    (hB : P.IsConnection B) (hd : Detects g π L B T) : Detects g π' L B T := by
  refine fun u hu hu0 => hd u hu fun i x hx => ⟨(hu0 i x hx).1, Eq.trans
    (congrArg (fun v : FrameOneForm A => (starTwo g (covCurl B u.2) + v - covDeriv B u.1) i x) ?_)
      (hu0 i x hx).2⟩
  refine funext fun i => funext fun x => funext fun μ => congrArg (deriv · 0) (funext fun s => ?_)
  rw [h _ (isConnection_add hB (isOneForm_smul s hu.2))]

variable [T2Space M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {θ : M → ℂ}
  (hw : IsTransverseCurve (𝓡 3) θ w)

include e ho hw in
/-- **Functions which vanish near a non-degenerate critical connection** see the kernels at the
connections without parallel sections. -/
theorem detects_vanishesNear {β : FrameOneForm A} (hβ : P.IsConnection β)
    (hn : IsNondegenerate g π L β) (hB : P.IsConnection B) (hirr : HasNoParallel P B) :
    Detects g π L B {D | VanishesNear g L {β} D} := by
  by_cases h : ∃ τ, P.IsBundleIso P τ ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ Carries τ B β
  · obtain ⟨τ, hτ, hL, hc⟩ := h
    exact Detects.of_carries hτ hL hc hB hβ fun u hu hu0 _ => hn u hu.1 hu.2 hu0
  rintro ⟨γ, b⟩ hu hu0 hT
  obtain rfl : b = 0 := eq_zero_of_deriv_eval_of_vanishesNear e ho hw hB hirr
    (isCompactUpToIso_of_finite (finite_singleton β)) (fun γ hγ => hγ ▸ hβ)
    (fun γ hγ τ hτ hL hc => h ⟨τ, hτ, hL, hγ ▸ hc⟩) hu.2
    (fun i x hx => neg_eq_zero.1 (hu0 i x hx).1) hT
  refine Prod.ext (hirr γ hu.1 fun i x hx μ => ?_) rfl
  have h2 : starTwo g (covCurl B 0) i x μ + π.gradientDeriv g L B 0 i x μ -
    covDeriv B γ i x μ = 0 := congrFun (hu0 i x hx).2 μ
  simpa [starTwo, covCurl, pderiv, InstantonWeb.Perturbation.gradientDeriv] using h2

variable (c : MarkedConnection A univ w) {N : ℕ} (D : Fin N → CylinderDatum A univ w)
  (a₀ : Fin N → ℝ)
  (hirr : ∀ B ∈ criticalForms g (combination D a₀) c.spin, HasNoParallel c.bundle B)
  (h0 : ∀ᶠ a in 𝓝 a₀, c.form ∈ criticalForms g (combination D a) c.spin)
  (hn : IsNondegenerate g (combination D a₀) c.spin c.form) {O : Set (Fin N → ℝ)} (hO : O ∈ 𝓝 a₀)

include e ho hA hw hirr h0 hn hO

/-- **Non-degenerate critical connections near a combination**: the further functions vanish near
the given critical connection. -/
theorem exists_isNondegenerate_append : ∃ a ∈ O,
    c.form ∈ criticalForms g (combination D a) c.spin ∧
      ∃ (n : ℕ) (D' : Fin n → CylinderDatum A univ w) (b : Fin n → ℝ),
        (∀ j, VanishesNear g c.spin {c.form} (D' j)) ∧
          ∀ B ∈ criticalForms g (List.append (combination D a) (combination D' b)) c.spin,
            IsNondegenerate g (List.append (combination D a) (combination D' b)) c.spin B := by
  obtain ⟨T, hTF, hfin, hT⟩ := exists_finite_detects ho hA D a₀ hw c.isMarking fun B hB =>
    detects_vanishesNear e ho hw c.isConnection hn hB.1 (hirr B hB)
  obtain ⟨n, D', -, rfl⟩ := hfin.fin_param
  have h1 (a : Fin (N + n) → ℝ) : combination (Fin.append D D') a =
      List.append (combination D fun j => a (Fin.castAdd n j))
        (combination D' fun j => a (Fin.natAdd N j)) := by
    refine Eq.trans (congrArg List.ofFn (funext fun j => ?_)) (List.ofFn_fin_append _ _)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  let c₀ : Fin (N + n) → ℝ := Fin.append a₀ 0
  have h2 (B) (hB : c.bundle.IsConnection B) : (combination (Fin.append D D') c₀).gradient g
      c.spin B = (combination D a₀).gradient g c.spin B := by
    rw [h1, gradient_append g hB, gradient_combination g c.spin D' _ hB]
    simp [c₀]
  have h3 := eventually_forall_detects ho hA (Fin.append D D') c₀ hw c.isMarking (T := range D')
    fun B hB => detects_congr h2 hB.1 (hT B ⟨hB.1, fun i x hx => by
      rw [vectorField, ← h2 B hB.1]
      exact hB.2 i x hx⟩)
  have h4 : Tendsto (fun (a : Fin (N + n) → ℝ) j => a (Fin.castAdd n j)) (𝓝 c₀) (𝓝 a₀) := by
    have h : Continuous fun (a : Fin (N + n) → ℝ) j => a (Fin.castAdd n j) := by fun_prop
    exact h.tendsto' _ _ (funext fun j => Fin.append_left _ _ j)
  obtain ⟨a, ha, ⟨haO, hac⟩, hdet⟩ := (Measure.dense_of_ae (ae_forall_isNondegenerate ho hA
    (Fin.append D D') c.spin)).inter_nhds_nonempty
      ((h4.eventually ((eventually_mem_set.2 hO).and h0)).and h3)
  refine ⟨_, haO, hac, n, D', fun j => a (Fin.natAdd N j), fun j => hTF (mem_range_self j), ?_⟩
  rw [← h1]
  exact fun B hB => ha B hB ((hdet B hB).mono (range_subset_iff.2 fun j =>
    ⟨Fin.natAdd N j, Fin.append_right _ _ j⟩))

/-- **Good perturbations near a combination**: the further functions vanish near the given critical
connection. -/
theorem exists_isGoodUpTo_near (k : ℤ) : ∃ a ∈ O, ∃ π : InstantonWeb.Perturbation A univ w,
    IsGoodUpTo g (List.append (combination D a) π) k ∧
      ∃ r > 0, ∀ B, c.bundle.IsConnection B → IsWithin g r (B - c.form) →
        π.gradient g c.spin B = 0 := by
  borelize M
  obtain ⟨a, haO, hac, n, D', b, hD', hreg⟩ :=
    exists_isNondegenerate_append e ho hA hw c D a₀ hirr h0 hn hO
  have hz : toForm (I := 𝓡 3) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_sub (I := 𝓡 3) g ho hA 0 0
  have hinj {b : FrameOneForm A} (hb : c.bundle.IsOneForm b)
      (h : toForm (I := 𝓡 3) g ho hA b = 0) : b = 0 := by
    rw [← ofForm_toForm g ho hA c.isConnection hb, h, ← hz,
      ofForm_toForm g ho hA c.isConnection isOneForm_zero]
  have hform {B} (hB : c.bundle.IsConnection B) :=
    isConnection_toForm (I := 𝓡 3) g ho hA c.isConnection (isOneForm_sub hB c.isConnection)
  -- the first functions vanish near the connection
  choose Q hQ using fun j => exists_isTermOf (I := 𝓡 3) g ho hA [(1, D' j)] c.spin c.isConnection
  obtain ⟨r, hr, h1⟩ := exists_combination_eq_zero (R := Q) (fun j => by
    obtain ⟨r, hr, h⟩ := exists_toFun_eq_zero_of_vanishesNear ho hA c.isConnection
      (isCompactUpToIso_of_finite (finite_singleton c.form)) (fun γ hγ => hγ ▸ c.isConnection)
      (hD' j) (hQ j)
    refine ⟨r, hr, fun X hX hle => h c.form c.isConnection ⟨_, rfl, _, isBundleIso_refl _,
      isCompatible_refl _, carries_refl _⟩ X hX ?_⟩
    simpa [hz] using hle) b
  have h2 {B} (hB : c.bundle.IsConnection B)
      (hle : ∀ p, ‖toForm (I := 𝓡 3) g ho hA (B - c.form) p‖ ≤ r) :
      (combination D' b).gradient g c.spin B = 0 :=
    hinj (isOneForm_gradient _ g c.spin hB) ((isTermOf_combination g ho hA c.spin D' b
      c.isConnection hQ B hB).symm.trans (h1 _ (hform hB) hle))
  -- the others are directions
  obtain ⟨S, ⟨hs, -⟩, hS⟩ := exists_isSmoothTerm g ho hA
    (List.append (combination D a) (combination D' b)) c.spin c.isConnection
  obtain ⟨π, _, -, ⟨⟨m, R, a', hR, rfl⟩, -, -⟩, -, hgood, hπ, -⟩ :=
    exists_isTermOf_isGoodUpTo_append e ho hA hw (K := ∅) (θ' := θ) (by rwa [union_empty])
      (List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ => notMem_empty _) c hreg hs hS
      (p := fun _ => True) trivial (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => .of_forall fun _ => trivial) k
  have h3 : S.IsCritical 0 := by
    have h : InstantonWeb.Perturbation.gradient (List.append (combination D a) (combination D' b)) g
        c.spin c.form = (combination D a).gradient g c.spin c.form :=
      (gradient_append g c.isConnection).trans (by
        rw [h2 c.isConnection fun p => by simpa [hz] using hr.le, add_zero])
    have h := (isCritical_toForm_iff g ho hA c.isConnection hS c.isConnection).2
      ⟨c.isConnection, fun i x hx => Eq.trans (congrArg (fun v : FrameOneForm A =>
        (starTwo g (curvature c.form) + v) i x) h) (hac.2 i x hx)⟩
    rwa [sub_self, hz] at h
  obtain ⟨r', hr', h4⟩ := exists_combination_eq_zero (R := R) (fun j => by
    obtain ⟨r, hr, h⟩ := (hR j).exists_toFun_eq_zero
    exact ⟨r, hr, fun X hX hle => h 0 X h3 hX (by simpa using hle)⟩) a'
  refine ⟨a, haO, List.append (combination D' b) π,
    (congrArg (IsGoodUpTo g · k) (List.append_assoc ..)).mp hgood,
    min r r' / (3 * ‖spinCLM‖ + 1), by positivity, fun B hB hBr => ?_⟩
  have hle (p : M) : ‖toForm (I := 𝓡 3) g ho hA (B - c.form) p‖ ≤ min r r' := by
    refine (norm_toForm_le_of_isWithin ho hA hBr p).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    nlinarith [lt_min hr hr']
  have h5 := (hπ B hB).trans (congrArg (toForm (I := 𝓡 3) g ho hA) (gradient_append g hB))
  rw [toForm_add, ← hS B hB] at h5
  rw [gradient_append g hB, h2 hB fun p => (hle p).trans (min_le_left _ _), zero_add]
  exact hinj (isOneForm_gradient _ g c.spin hB) ((add_left_cancel h5).symm.trans
    (h4 _ (hform hB) fun p => (hle p).trans (min_le_right _ _)))

end FurtherNotions.InstantonFloer.LinkedTubes
