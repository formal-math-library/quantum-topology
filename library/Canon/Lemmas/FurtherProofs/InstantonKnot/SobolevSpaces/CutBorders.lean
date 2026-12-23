/-
Borders with compact support lie on the pieces of a cylinder which is cut late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionMaps
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart

/-!
# Borders with compact support on a cylinder which is cut late

The vectors and the functions of a border of smooth sections with compact support only see bounded
times.  If a cylinder is cut late, the border lies on the first piece, and after a translation it
lies on the second one.  The weight `exp (δ t)` turns the translation into a positive factor.

## Main results

* `FurtherProofs.InstantonKnot.Official.isPlaced_laterPieces`: the first piece.
* `FurtherProofs.InstantonKnot.Official.isPlaced_laterPieces_swap`: the second piece.
-/

open scoped ContDiff
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Cut

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M] {n : ℕ} {T : MetricFrame J M (n + 1)} {Ψ : T.End I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle Ψ.frame V) (a : ℝ) (i : Ioi (0 : ℝ)) (K : F.cylinder.jets)
  (f : Lp V 2 Ψ.frame.cylinder.volume)

/-- The first part of a section. -/
private theorem jetValue_fst_cut :
    F.cylinder.jetValue ((laterPieces V F.isIdentification_translate a i).cut K).1 =
      (Ψ.laterNeck a i.2).isSharedCutoff.cutLp V (F.cylinder.jetValue K) :=
  (Ψ.laterNeck a i.2).isSharedCutoff.jetValue_cutJets (F.cylinder.isIdentification_ofSet _) K

/-- The second part of a section. -/
private theorem jetValue_snd_cut :
    F.cylinder.jetValue ((laterPieces V F.isIdentification_translate a i).cut K).2 =
      (Ψ.laterNeck a i.2).swap.isSharedCutoff.cutLp V (F.cylinder.jetValue K) :=
  (Ψ.laterNeck a i.2).swap.isSharedCutoff.jetValue_cutJets
    ((F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const)) K

/-- A section over the first piece is glued in. -/
private theorem glueF_fst : (laterPieces V F.isIdentification_translate a i).glueF (f, 0) =
    (Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V f :=
  (congrArg ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V f + ·)
    (map_zero ((Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V))).trans (add_zero _)

/-- A section over the second piece is glued in. -/
private theorem glueF_snd : (laterPieces V F.isIdentification_translate a i).glueF (0, f) =
    (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V f :=
  (congrArg (· + (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V f)
    (map_zero ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V))).trans (zero_add _)

end Cut

end FurtherProofs.InstantonKnot

namespace FurtherProofs.InstantonKnot.Official

section Forms

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {q : FramePairPath A → ℝ} {u v : FramePairPath A} {ε K : ℝ} {θ : ℝ → ℝ}

/-- A form only sees the sections at bounded times, and it is homogeneous. -/
private theorem exists_eq_mul (hq : q ∈ testForms A) : ∃ R : ℝ, ∀ (a : ℝ) (u v : FramePairPath A),
    (∀ t, |t| ≤ R → u t = a • v t) → q u = a * q v := by
  refine testForms_induction (p := fun q => ∃ R : ℝ, ∀ (a : ℝ) (u v : FramePairPath A),
    (∀ t, |t| ≤ R → u t = a • v t) → q u = a * q v) (fun i φ hφ => ?_)
    ⟨0, fun a _ _ _ => (mul_zero a).symm⟩ (fun q r ⟨R, hR⟩ ⟨R', hR'⟩ => ?_)
    (fun c q ⟨R, hR⟩ => ⟨R, fun a u v h => ?_⟩) hq
  · obtain ⟨R, hR⟩ := hφ.hasCompactSupport.isCompact.isBounded.exists_norm_le
    refine ⟨R, fun a u v h => ?_⟩
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport φ
    · have h1 := h p.1 ((le_max_left _ _).trans (hR p hp))
      rw [← smul_eq_mul, ← map_smul, valueAt, h1]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hp]
      exact (mul_zero a).symm
  · refine ⟨max R R', fun a u v h => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, hR a u v fun t ht => h t (ht.trans (le_max_left _ _)),
      hR' a u v fun t ht => h t (ht.trans (le_max_right _ _)), mul_add]
  · rw [Pi.smul_apply, Pi.smul_apply, hR a u v h, mul_smul_comm]

private theorem smul_mem_nullPaths (hu : u ∈ nullPaths A) (θ : ℝ → ℝ) :
    (fun t => θ t • u t) ∈ nullPaths A := fun i => by
  filter_upwards [hu i] with z hz
  exact (congrArg (θ z.1 • ·) hz).trans (smul_zero _)

/-- The norm of sections which are cut off in time. -/
private theorem normSq_smul_le (hK : ∀ t, |θ t| ≤ K) (i : A.Index) (C : Set (Coord 3))
    (u : FramePairPath A) : normSq ε 0 i C (fun t => θ t • u t) ≤
      ENNReal.ofReal K ^ 2 * normSq ε 0 i C u := by
  have h0 (u : FramePairPath A) : normSq ε 0 i C u =
      ∫⁻ z in univ ×ˢ C, ‖Real.exp (ε * z.1) • valueAt u i z‖ₑ ^ 2 := by
    rw [normSq, zero_add, Finset.range_one, Finset.sum_singleton]
    exact lintegral_congr fun z => congrArg (· ^ 2) <|
      enorm_eq_iff_norm_eq.2 norm_iteratedFDeriv_zero
  rw [h0, h0, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ 2
  change ‖Real.exp (ε * z.1) • θ z.1 • valueAt u i z‖ₑ ≤ _
  rw [smul_comm, enorm_smul, ← ofReal_norm (θ z.1)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hK _)) _

/-- **Sections in a weighted Sobolev space** are cut off in time. -/
private theorem mk_smul_mem [CompactSpace M]
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSubmodule P ε 0) (hθ : ContDiff ℝ ∞ θ)
    (hK : ∀ t, |θ t| ≤ K) :
    (Submodule.Quotient.mk fun t => θ t • u t : SectionClass A) ∈ sobolevSubmodule P ε 0 := by
  obtain ⟨v, φ, hv, hφ, h⟩ := hu
  refine ⟨fun t => θ t • v t, fun n t => θ t • φ n t, (Submodule.Quotient.eq _).2 <|
    (congrArg (· ∈ nullPaths A) (funext fun t => ?_)).mp
      (smul_mem_nullPaths ((Submodule.Quotient.eq _).1 hv) θ),
    fun n => ⟨fun t => (pairForms P).smul_mem (θ t) ((hφ n).1 t), fun i =>
      (hθ.comp contDiff_fst).contDiffOn.smul ((hφ n).2.1 i), ?_⟩,
    tendsToIn_iff.2 ⟨fun i => ?_, fun i C hC hC' => ?_⟩⟩
  · exact smul_sub _ _ _
  · obtain ⟨R, hR⟩ := (hφ n).2.2
    exact ⟨R, fun t ht => (congrArg _ (hR t ht)).trans (smul_zero _)⟩
  · filter_upwards [h.1 i] with z hz using hz.const_smul (θ z.1)
  · have h3 := ENNReal.Tendsto.const_mul (h.tendsto_normSq hC hC')
      (.inr (ENNReal.pow_ne_top (n := 2) (ENNReal.ofReal_ne_top (r := K))))
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun n => (congrArg (normSq ε 0 i C) (funext fun t => ?_)).trans_le
        (normSq_smul_le hK i C (φ n.1 - φ n.2))
    exact (smul_sub _ _ _).symm

/-- Classes are moved by moving a representative. -/
private theorem mapClass_shift_mk (P : BifoldBundle A) (r : ℝ) (u : FramePairPath A) :
    mapClass (shift r) (Submodule.Quotient.mk u) = Submodule.Quotient.mk (shift r u) :=
  (Submodule.Quotient.eq _).2 ((isSectionChange_shift P r).isSectionMap.mem_nullPaths
    ((Submodule.Quotient.eq (nullPaths A)).1 (Submodule.Quotient.mk u).out_eq))

end Forms

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [CompactSpace M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} {hB : P.IsConnection B} {δ : ℝ}

private theorem weightedPair_smul (θ : ℝ → ℝ) (v : FramePairPath A) (p : ℝ × M) :
    weightedPair (I := I) g ho hA δ (fun t => θ t • v t) p =
      θ p.1 • weightedPair (I := I) g ho hA δ v p := by
  have h1 : toPair (I := I) g ho hA (θ p.1 • v p.1) p.2 =
      θ p.1 • toPair (I := I) g ho hA (v p.1) p.2 :=
    Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext (congrFun (toSection_smul g ho hA _ _) p.2)
      (congrFun (toForm_smul g ho hA _ _) p.2)
  rw [weightedPair, weightedPair, h1, smul_comm]

private theorem weightedPair_eq_zero {v : FramePairPath A} {p : ℝ × M} (h : v p.1 = 0) :
    weightedPair (I := I) g ho hA δ v p = 0 := by
  have h1 := weightedPair_smul (I := I) g ho hA (δ := δ) 0 v p
  simp only [Pi.zero_apply, zero_smul] at h1
  rw [← h1, weightedPair, weightedPair, h]

/-- The weight turns translations into factors. -/
private theorem weightedPair_shift (r : ℝ) (v : FramePairPath A) (p : ℝ × M) :
    weightedPair (I := I) g ho hA δ (shift r v) p =
      Real.exp (δ * r) • weightedPair (I := I) g ho hA δ v (p.1 - r, p.2) := by
  rw [weightedPair, weightedPair, smul_smul, ← Real.exp_add, ← mul_add, add_sub_cancel]
  rfl

variable {R : Realisation (sobolevSubmodule P δ 1) (sobolevSubmodule P δ 0) (classForms A)
    (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)}
  (hR : ∀ (v : FramePairPath A) (h : Submodule.Quotient.mk v ∈ sobolevSubmodule P δ 0),
    R.tgt ⟨_, h⟩ =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
      weightedPair (I := I) g ho hA δ v)

include hR in
/-- The section of a class. -/
private theorem coeFn_tgt (u : sobolevSubmodule P δ 0) {v : FramePairPath A}
    (hv : Submodule.Quotient.mk v = u.1) :
    R.tgt u =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
      weightedPair (I := I) g ho hA δ v := by
  obtain ⟨_, hu⟩ := u
  subst hv
  exact hR v hu

section Cut

variable [I.Boundaryless] {j : OpenPartialHomeomorph (ℝ × M) (ℝ × M)} {η c r : ℝ}
  {χ χ' : ℝ × M → ℝ} (h : (frameCover (I := I) g ho hA).toMetricFrame.cylinder.IsSharedCutoff
    (frameCover (I := I) g ho hA).toMetricFrame.cylinder j η χ χ')
  (hc : ∀ p ∈ j.source, j p = (p.1 + c, p.2)) (hr : ∀ p : ℝ × M, |p.1| ≤ r → χ p = 1)
  {f f' : PairValues (I := I) g ho hA} {v w : FramePairPath A}

include hc hr

/-- **Sections with compact support** are glued in by a translation. -/
private theorem smul_cutLp_symm_ae_eq (hv : ∀ t, r < |t| → v t = 0)
    (hf : f =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
      weightedPair (I := I) g ho hA δ v) :
    (Real.exp (δ * c) • h.symm.cutLp _ f : PairValues (I := I) g ho hA)
      =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
        weightedPair (I := I) g ho hA δ (shift c v) := by
  filter_upwards [Lp.coeFn_smul (Real.exp (δ * c)) (h.symm.cutLp _ f), h.symm.coeFn_cutLp f,
    h.symm.toIsIdentification.ae_comp hf] with y h1 h2 h3
  rw [h1, Pi.smul_apply, h2, weightedPair_shift]
  congr 1
  have h5 (hy : y ∈ j.target) : j.symm y = (y.1 - c, y.2) := by
    have h6 := hc _ (j.map_target hy)
    rw [j.right_inv hy] at h6
    exact Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst h6).symm) (congrArg Prod.snd h6).symm
  by_cases hy : |y.1 - c| ≤ r
  · have h6 : χ (y.1 - c, y.2) = 1 := hr _ hy
    have h7 : (y.1 - c, y.2) ∈ j.source := not_not.1 fun h' => by simp [h.eq_zero h'] at h6
    have h8 : j (y.1 - c, y.2) = y := (hc _ h7).trans (Prod.ext (sub_add_cancel _ _) rfl)
    have h9 := h.apply_eq _ h7
    have h10 := j.map_source h7
    rw [h8] at h9 h10
    rw [h9, h6, one_smul, h3 h10, h5 h10]
  · have h6 : weightedPair (I := I) g ho hA δ v (y.1 - c, y.2) = 0 :=
      weightedPair_eq_zero g ho hA (hv _ (not_le.1 hy))
    rw [h6]
    by_cases h7 : y ∈ j.target
    · rw [h3 h7, h5 h7, h6, smul_zero]
    · rw [h.symm.eq_zero h7, zero_smul]

/-- **Sections at bounded times** are cut off by a translation. -/
private theorem weightedPair_ae_eq_of_cutLp {θ : ℝ → ℝ} (hθ : ∀ t, r < |t| → θ t = 0)
    (hf : f =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
      weightedPair (I := I) g ho hA δ v)
    (hf' : h.cutLp _ f =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
      weightedPair (I := I) g ho hA δ w) :
    weightedPair (I := I) g ho hA δ (fun t => θ t • w t)
      =ᵐ[(frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume]
        weightedPair (I := I) g ho hA δ
          fun t => θ t • (Real.exp (δ * c) • shift (-c) v : FramePairPath A) t := by
  filter_upwards [h.coeFn_cutLp f, hf', h.toIsIdentification.ae_comp hf] with p h1 h2 h3
  rw [weightedPair_smul, weightedPair_smul]
  by_cases hp : |p.1| ≤ r
  · have h4 : p ∈ j.source := not_not.1 fun h' => by simpa [h.eq_zero h'] using hr p hp
    rw [hr p hp, one_smul, h2, h3 h4, hc p h4] at h1
    have h5 := weightedPair_smul (I := I) g ho hA (δ := δ) (fun _ => Real.exp (δ * c))
      (shift (-c) v) p
    rw [weightedPair_shift, smul_smul, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero,
      one_smul, sub_neg_eq_add, ← h1] at h5
    exact congrArg _ h5.symm
  · rw [hθ _ (not_le.1 hp), zero_smul, zero_smul]

include hR

/-- **A form at bounded times** sees a section which is cut off as a translate. -/
private theorem exp_mul_eq {q : FramePairPath A → ℝ} {r' : ℝ} (hr' : |r'| + 2 ≤ r)
    (hq : q ∈ testForms A)
    (hqr : ∀ (a : ℝ) (u v : FramePairPath A), (∀ t, |t| ≤ r' → u t = a • v t) → q u = a * q v)
    {u v : sobolevSubmodule P δ 0} (huv : h.cutLp _ (R.tgt u) = R.tgt v) :
    Real.exp (δ * c) * q (mapClass (shift (-c)) u.1).out = q v.1.out := by
  let θ : ContDiffBump (0 : ℝ) := ⟨r - 1, r, by linarith [abs_nonneg r'], by linarith⟩
  have h1 (t : ℝ) (ht : |t| ≤ r') : θ t = 1 := θ.one_of_mem_closedBall <|
    mem_closedBall_zero_iff.2 <| ht.trans <| (le_abs_self r').trans <|
      show |r'| ≤ r - 1 by linarith
  have h2 (t : ℝ) : |θ t| ≤ 1 := abs_le.2 ⟨by linarith [θ.nonneg (x := t)], θ.le_one⟩
  have hu (u : sobolevSubmodule P δ 0) : Submodule.Quotient.mk u.1.out = u.1 := u.1.out_eq
  have hm (u : sobolevSubmodule P δ 0) : Submodule.Quotient.mk u.1.out ∈ sobolevSubmodule P δ 0 :=
    (hu u).symm ▸ u.2
  have h3 := mk_smul_mem (hm v) θ.contDiff h2
  have h4 := mk_smul_mem (u := (Real.exp (δ * c) • shift (-c) u.1.out : FramePairPath A))
    ((sobolevSubmodule P δ 0).smul_mem _ ((isSectionChange_shift P (-c)).classEquiv_mem (hm u)))
    θ.contDiff h2
  have h5 := weightedPair_ae_eq_of_cutLp g ho hA h hc hr (θ := θ)
    (fun t ht => θ.zero_of_le_dist (by simpa using ht.le)) (coeFn_tgt g ho hA hR _ (hu u))
    (huv ▸ coeFn_tgt g ho hA hR _ (hu v))
  have h6 := congrArg Subtype.val (R.tgt_injective (a₁ := ⟨_, h3⟩) (a₂ := ⟨_, h4⟩)
    (Lp.ext ((hR _ h3).trans (h5.trans (hR _ h4).symm))))
  have h7 := testForms_congr hq ((Submodule.Quotient.eq _).1 h6)
  have h8 := testForms_congr hq ((Submodule.Quotient.eq (nullPaths A)).1
    (mapClass (shift (-c)) u.1).out_eq)
  have h9 := hqr 1 (fun t => θ t • v.1.out t) v.1.out fun t ht => by rw [h1 t ht]
  have h10 := hqr (Real.exp (δ * c))
    (fun t => θ t • (Real.exp (δ * c) • shift (-c) u.1.out : FramePairPath A) t)
    (shift (-c) u.1.out) fun t ht => by
      rw [h1 t ht, one_smul]
      rfl
  rw [h8]
  exact h10.symm.trans (h7.symm.trans (h9.trans (one_mul _)))

end Cut

omit [TopologicalSpace M] [CompactSpace M] in
/-- The places of a cut move away. -/
private theorem eventually_neckLeft_eq {f : ℝ × M → ℝ} {K : ℝ} (hf : ∀ p, f p ≤ |p.1| + K) (r : ℝ) :
    ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × M, |p.1| ≤ r → neckLeft (f p / i - 1) = 1 := by
  filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (2 * (r + K)))] with i hi p hp
  have h1 : f p / i ≤ 1 / 2 := by
    rw [div_le_iff₀ i.2]
    linarith [hf p, show 2 * (r + K) ≤ i from hi]
  exact neckLeft_eq_one (by linarith)

variable [I.Boundaryless]
  (hJ : ∀ u, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue (R.emb u) =
    R.tgt ⟨u, sobolevSubmodule_anti P δ zero_le_one u.2⟩)
  {b : Border (FramePairPath A) (FramePairPath A)} (hb : IsTestBorder P b)

include hR hJ hb

/-- **Borders with compact support** lie on the first pieces if these are cut far away. -/
private theorem isPlaced {ι : Type*} {l : Filter ι}
    {j : ι → OpenPartialHomeomorph (ℝ × M) (ℝ × M)} {η c : ι → ℝ} {χ χ' : ι → ℝ × M → ℝ}
    {Q : ι → Pieces (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)
      (PairJets (I := I) g ho hA hB × PairJets (I := I) g ho hA hB)
      (PairValues (I := I) g ho hA × PairValues (I := I) g ho hA)}
    (h : ∀ i, (frameCover (I := I) g ho hA).toMetricFrame.cylinder.IsSharedCutoff
      (frameCover (I := I) g ho hA).toMetricFrame.cylinder (j i) (η i) (χ i) (χ' i))
    (hc : ∀ i, ∀ p ∈ (j i).source, j i p = (p.1 + c i, p.2))
    (hs : ∀ r, ∀ᶠ i in l, ∀ p : ℝ × M, |p.1| ≤ r → χ i p = 1)
    (hQF : ∀ i f, (Q i).glueF (f, 0) = (h i).symm.cutLp _ f)
    (hQ : ∀ i J, (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue
      ((Q i).cut J).1 = (h i).cutLp _
        ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.jetValue J)) :
    R.IsPlaced R l Q (fun i => mapClass (shift (c i))) (fun i => mapClass (shift (-c i)))
      (fun i => Real.exp (δ * c i)) (classBorder b) := by
  refine .of_eventually_eq (fun _ => Real.exp_pos _) (fun j => ?_) fun k => ?_
  · obtain ⟨r, hr⟩ := (hb.1 j).2.2
    filter_upwards [hs r] with i hi
    have h1 : mapClass (shift (c i)) (Submodule.Quotient.mk (b.ψ j)) =
        Submodule.Quotient.mk (shift (c i) (b.ψ j)) := mapClass_shift_mk P _ _
    have h2 : (Submodule.Quotient.mk (b.ψ j) : SectionClass A) ∈ sobolevSubmodule P δ 0 :=
      (testClass P δ 0 ⟨_, hb.1 j⟩).2
    have h3 : mapClass (shift (c i)) (Submodule.Quotient.mk (b.ψ j)) ∈ sobolevSubmodule P δ 0 :=
      h1 ▸ (testClass P δ 0 ⟨_, shift_mem_testSections (hb.1 j) (c i)⟩).2
    refine ⟨h3, h2, Lp.ext ?_⟩
    rw [hQF]
    exact (coeFn_tgt g ho hA hR ⟨_, h3⟩ h1.symm).trans (smul_cutLp_symm_ae_eq g ho hA (h i) (hc i)
      hi hr (hR _ h2)).symm
  · obtain ⟨r, hr⟩ := exists_eq_mul (hb.2 k)
    filter_upwards [hs (|r| + 2)] with i hi u v huv
    refine exp_mul_eq g ho hA hR (h i) (hc i) hi le_rfl (hb.2 k) hr
      (u := ⟨u, sobolevSubmodule_anti P δ zero_le_one u.2⟩)
      (v := ⟨v, sobolevSubmodule_anti P δ zero_le_one v.2⟩) ?_
    exact (congrArg ((h i).cutLp _) (hJ u).symm).trans ((hQ i _).symm.trans
      ((congrArg _ huv.symm).trans (hJ v)))

variable [T2Space M] (a : ℝ)

/-- **Borders with compact support** stay on the first piece of a cylinder which is cut late. -/
theorem isPlaced_laterPieces :
    R.IsPlaced R atTop
      (MetricFrame.End.laterPieces (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a)
      (fun _ => mapClass (shift 0)) (fun _ => mapClass (shift (-0))) (fun _ => 1)
      (classBorder b) := by
  let Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd
  have h1 := isPlaced g ho hA hR hJ hb (c := fun _ => 0) (l := atTop)
    (Q := MetricFrame.End.laterPieces (Ψ := Ψ)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a)
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).isSharedCutoff)
    (fun i p _ => by rw [add_zero]; rfl)
    (eventually_neckLeft_eq (f := fun p => -1 * p.1 + 2 * a) (K := 2 * a) fun p => by
      linarith [neg_abs_le p.1])
    (glueF_fst (Ψ := Ψ) (quaternionBundle (I := I) g ho hA hB).imaginaryPairs a)
    (jetValue_fst_cut (Ψ := Ψ) (quaternionBundle (I := I) g ho hA hB).imaginaryPairs a)
  simp only [mul_zero, Real.exp_zero] at h1
  exact h1

/-- **Moved borders with compact support** lie on the second piece. -/
theorem isPlaced_laterPieces_swap :
    R.IsPlaced R atTop
      (fun i : Ioi (0 : ℝ) => (MetricFrame.End.laterPieces
        (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a i).swap)
      (fun i => mapClass (shift (-(2 * i - 2 * a)))) (fun i => mapClass (shift (2 * i - 2 * a)))
      (fun i => Real.exp (-(δ * (2 * i - 2 * a)))) (classBorder b) := by
  let Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd
  have h1 := isPlaced g ho hA hR hJ hb (c := fun i : Ioi (0 : ℝ) => -(2 * i - 2 * a)) (l := atTop)
    (Q := fun i => (MetricFrame.End.laterPieces (Ψ := Ψ)
        (pairsIn imaginary (valuesIn 3 imaginary))
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate a i).swap)
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).swap.isSharedCutoff)
    (fun i p _ => Prod.ext (congrArg (p.1 + ·) (neg_one_mul (2 * i - 2 * a : ℝ))) rfl)
    (eventually_neckLeft_eq (f := fun p => - -1 * p.1) (K := 0) fun p => by
      linarith [le_abs_self p.1])
    (glueF_snd (Ψ := Ψ) (quaternionBundle (I := I) g ho hA hB).imaginaryPairs a)
    (jetValue_snd_cut (Ψ := Ψ) (quaternionBundle (I := I) g ho hA hB).imaginaryPairs a)
  simp only [neg_neg, mul_neg] at h1
  exact h1

end FurtherProofs.InstantonKnot.Official
