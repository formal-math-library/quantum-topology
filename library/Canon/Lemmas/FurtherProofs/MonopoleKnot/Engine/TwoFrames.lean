/-
The spinors of a vector field on the cylinder, for two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch

/-!
# The spinors for two frames

Two frames of a three-manifold with vector fields of the same direction have the same spinors.  So
the spin-c structures which they give on the cylinder agree where both are taken for the same
metric.

## Main results

* `FurtherProofs.MonopoleKnot.toSpinor_congr`: the spinors.
* `FurtherProofs.MonopoleKnot.form_cylinderSpinors_stretch`: the connection for another metric.
* `FurtherProofs.MonopoleKnot.isIdentification_stretch_of_isIdentification`: two frames and a
  change of the times.
* `FurtherProofs.MonopoleKnot.isIdentification_stretch_stretch`: two frames.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (direction spinCoeff)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}

/-- Bundles with the same gauges and connections. -/
private theorem isIdentification_of_forall {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}
    {j : OpenPartialHomeomorph M M} (hj : T'.IsIdentification T j) (g : T'.Index → T.Index)
    (h : ∀ k, ∀ x ∈ j.source, x ∈ T'.source k → j x ∈ T.source (g k) ∧
      F.turn (g k) (j x) = F'.turn k x ∧ ∀ i, F.form (g k) i (j x) = F'.form k i x) :
    F'.IsIdentification F j := by
  have h1 (k : T.Index) (l : T'.Index) {x : M} (hx : x ∈ j.source) (hl : x ∈ T'.source l) :
      F'.transition F j k l =ᶠ[𝓝 x] F.change k (g l) ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx, (T'.isOpen_source l).mem_nhds hl] with y hy hyl
    rw [Function.comp_apply, MetricBundle.change, (h l y hy hyl).2.1]
    rfl
  refine ⟨hj, fun {k l x} hx hk hl => ((F.contMDiffAt_change hk (h l x hx hl).1).comp x
    (hj.contMDiffAt hx)).congr_of_eventuallyEq (h1 k l hx hl), fun {k l x} i p hx hk hl => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h l x hx hl
  have h5 := (F.contMDiffAt_change hk h2).mdifferentiableAt (by simp)
  have h6 := F.turn_form k (g l) i (j x) p hk h2
  rw [h3, h4, ← hj.frameDeriv_comp hx i (f := fun y => F.turn k y ((F.turn (g l) y).symm p))
    (h5.clm_apply (mdifferentiableAt_const (c := p)))] at h6
  have h7 := (h5.comp x ((hj.contMDiffAt hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq
    (h1 k l hx hl)
  refine h6.trans (congrArg (· + F.form k i (j x) (F'.transition F j k l x p)) ?_)
  refine Eq.trans ?_ (frameDeriv_fun_apply_const T'.frame i h7 p)
  refine congrArg (fun L : TangentSpace I x →L[ℝ] V => L (T'.frame i x))
    (Filter.EventuallyEq.mfderiv_eq ?_)
  filter_upwards [h1 k l hx hl] with y hy using congrArg (fun L : V →L[ℝ] V => L p) hy.symm

/-- A spin-c structure is the same for two metrics where these agree. -/
theorem SpincBundle.isIdentification_stretch [CompleteSpace E] {T : MetricFrame I M 4}
    (S : SpincBundle T) {G : T.Stretch} {O : Set M} (hO : IsOpen O) (h : ∀ x ∈ O, G.toFun x = 1) :
    S.plus.IsIdentification (S.stretch G).plus (.ofSet O hO) ∧
      S.minus.IsIdentification (S.stretch G).minus (.ofSet O hO) := by
  have h1 : T.IsIdentification (T.stretch G) (.ofSet O hO) :=
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i x hx => by
      show mfderiv I I id x (T.frame i x) = ∑ j, G.toFun x i j • T.frame j x
      rw [h x hx, mfderiv_id]
      simp [Matrix.one_apply]⟩
  have h2 {x : M} (hx : x ∈ O) (i : Fin 4) : stretchForm G i x = 0 := stretchForm_eq_zero
    (Filter.eventually_of_mem (hO.mem_nhds hx) h) i
  constructor
  · refine MetricBundle.isIdentification_of_gauge h1 id (fun _ _ _ hk => hk) (fun _ _ _ => rfl)
      fun k i x hx => ?_
    show ∑ j, G.toFun x i j • S.plus.form k j x + (S.plus.turn k x).toLinearEquiv.conj
      (-(LinearMap.mul ℝ ℍ[ℝ] (leftPart (stretchForm G i x)))) = S.plus.form k i x
    simp [h x hx, h2 hx, Matrix.one_apply]
  · refine MetricBundle.isIdentification_of_gauge h1 id (fun _ _ _ hk => hk) (fun _ _ _ => rfl)
      fun k i x hx => ?_
    show ∑ j, G.toFun x i j • S.minus.form k j x + (S.minus.turn k x).toLinearEquiv.conj
      (-(LinearMap.mul ℝ ℍ[ℝ] (rightPart (stretchForm G i x)))) = S.minus.form k i x
    simp [h x hx, h2 hx, Matrix.one_apply]

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u u' : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)
  (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (h0' : ∀ x, u' x ≠ 0)

/-- The changes of gauges depend only on the direction. -/
private theorem change_congr {y : Y} (h : direction he' u' y = direction he u y) (k l : Bool) :
    (sliceSpinors he' hu' h0').change k l y = (sliceSpinors he hu h0).change k l y := by
  simp only [sliceSpinors]
  exact congrArg (Unitary.mulRight ℝ) (congrArg₂ (· * ·) (congrArg star (congrArg (hopfLift l) h))
    (congrArg (hopfLift k) h))

private theorem mem_source_congr (h : direction he' u' = direction he u) {b : Bool} {y : Y} :
    y ∈ (sliceCover he' hu' h0').source b ↔ y ∈ (sliceCover he hu h0).source b := by
  show IsLifted b (direction he' u' y) ↔ IsLifted b (direction he u y)
  rw [h]

private theorem rank_eq (b : Bool) :
    (sliceCover he hu h0).rank b = (Countable.exists_injective_nat Bool).choose b := rfl

/-- The first gauge depends only on the direction. -/
private theorem first_congr (h : direction he' u' = direction he u) (y : Y) :
    (sliceCover he' hu' h0').first y = (sliceCover he hu h0).first y := by
  have h1 (l : Bool) := mem_source_congr he he' hu h0 hu' h0' h (b := l) (y := y)
  obtain ⟨c, hc⟩ : ∃ c : Bool, (sliceCover he hu h0).first y = c := ⟨_, rfl⟩
  have h2 := (sliceCover he hu h0).first_eq_iff.1 hc
  exact Eq.trans ((sliceCover he' hu' h0').first_eq_iff.2
    ⟨(h1 c).2 h2.1, fun (l : Bool) hl hy => h2.2 l
      ((rank_eq he hu h0 l).trans_lt (((rank_eq he' hu' h0' l).symm.trans_lt hl).trans_eq
        ((rank_eq he' hu' h0' c).trans (rank_eq he hu h0 c).symm))) ((h1 l).1 hy)⟩) hc.symm

/-- The gauges of the spinors depend only on the direction. -/
private theorem turn_congr (h : direction he' u' = direction he u) {b : Bool} {y : Y}
    (hb : y ∈ (sliceCover he hu h0).source b) :
    (sliceSpinors he' hu' h0').turn b y = (sliceSpinors he hu h0).turn b y := by
  rw [(sliceSpinors he hu h0).turn_of_mem hb, (sliceSpinors he' hu' h0').turn_of_mem
    ((mem_source_congr he he' hu h0 hu' h0' h).2 hb), first_congr he he' hu h0 hu' h0' h]
  exact change_congr he he' hu h0 hu' h0' (congrFun h y) b _

/-- **The spinors** depend only on the direction of the field. -/
theorem toSpinor_congr (h : direction he' u' = direction he u) (Φ : Y → ℍ[ℝ]) :
    toSpinor he' hu' h0' Φ = toSpinor he hu h0 Φ := funext fun y =>
  congrArg₂ (fun (b : Bool) n => Φ y * hopfLift b n) (first_congr he he' hu h0 hu' h0' h y)
    (congrFun h y)

/-- The rate of a lift of the direction. -/
def liftRate (u : (x : Y) → TangentSpace (𝓡 3) x) (b : Bool) (y : Y) :
    TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ :=
  (innerₛₗ ℝ ((hopfLift b (direction he u y) : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]))) ∘ₗ
    (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => (hopfLift b (direction he u z) : ℍ[ℝ])) y).toLinearMap

/-- The potentials. -/
private theorem form_eq (b : Bool) (i : Fin 3) (y : Y) (p : ℍ[ℝ]) :
    (sliceSpinors he hu h0).toMetricBundle.form b i y p =
      (1 / 2 : ℝ) • (spinCoeff he i y * p) - liftRate he u b y (e i y) • phase Complex.I p := by
  have h1 : (sliceSpinors he hu h0).toMetricBundle.form b i y =
    (∑ j, (he.coeff j y).smulRight ((1 / 2 : ℝ) • LinearMap.mulLeft ℝ (spinCoeff he j y) -
      liftRate he u b y (e j y) • phase Complex.I)) (e i y) := rfl
  rw [h1, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [he.coeff_self (mem_univ y)]
  · intro j _ hj
    simp [he.coeff_self (mem_univ y), hj.symm]
  · simp

/-- The Levi-Civita connection of the cylinder acts on both spinors as that of the slice. -/
private theorem parts_connection {b : Bool} {p : ℝ × Y}
    (hb : p.2 ∈ (sliceCover he hu h0).source b) (i : Fin 3) :
    leftPart ((sliceCover he hu h0).toMetricFrame.cylinder.connection b i.succ p) =
      -((1 / 2 : ℝ) • spinCoeff he i p.2) ∧
    rightPart ((sliceCover he hu h0).toMetricFrame.cylinder.connection b i.succ p) =
      -((1 / 2 : ℝ) • spinCoeff he i p.2) := by
  set T := (sliceCover he hu h0).toMetricFrame
  set B := T.cylinder.connection b i.succ p
  have h0 (j : Fin 4) : B 0 j = 0 ∧ B j 0 = 0 :=
    ⟨T.cylinder_connection_left_zero (p := p) hb _ j, T.cylinder_connection_right_zero hb _ j⟩
  have h1 (j m : Fin 3) : B j.succ m.succ = frameLeviCivitaCoeff he i j m p.2 :=
    (T.cylinder_connection_succ hb i j m).trans (sliceCover_connection he hu _ hb i j m)
  have h2 (j m : Fin 3) : frameLeviCivitaCoeff he i j m p.2 = -frameLeviCivitaCoeff he i m j p.2 :=
    (h1 j m).symm.trans ((T.cylinder.connection_swap b i.succ j.succ m.succ p).trans
      (congrArg Neg.neg (h1 m j)))
  have hl : (leftPart B).re = 0 ∧ (leftPart B).imI = 2⁻¹ * (B 1 0 + B 3 2) ∧
      (leftPart B).imJ = 2⁻¹ * (B 2 0 + B 1 3) ∧ (leftPart B).imK = 2⁻¹ * (B 3 0 + B 2 1) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hr : (rightPart B).re = 0 ∧ (rightPart B).imI = 2⁻¹ * (B 3 2 - B 1 0) ∧
      (rightPart B).imJ = 2⁻¹ * (B 1 3 - B 2 0) ∧ (rightPart B).imK = 2⁻¹ * (B 2 1 - B 3 0) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hs : (spinCoeff he i p.2).re = 0 ∧
    (spinCoeff he i p.2).imI = frameLeviCivitaCoeff he i 1 2 p.2 ∧
    (spinCoeff he i p.2).imJ = frameLeviCivitaCoeff he i 2 0 p.2 ∧
      (spinCoeff he i p.2).imK = frameLeviCivitaCoeff he i 0 1 p.2 := ⟨rfl, rfl, rfl, rfl⟩
  have h3 : B 3 2 = -frameLeviCivitaCoeff he i 1 2 p.2 := (h1 2 1).trans (h2 2 1)
  have h4 : B 1 3 = -frameLeviCivitaCoeff he i 2 0 p.2 := (h1 0 2).trans (h2 0 2)
  have h5 : B 2 1 = -frameLeviCivitaCoeff he i 0 1 p.2 := (h1 1 0).trans (h2 1 0)
  constructor <;> ext <;> simp [hl, hr, hs, h0, h3, h4, h5]

/-- **The connections for another metric** in terms of its frame. -/
theorem form_cylinderSpinors_stretch
    (G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch) {b : Bool} {p : ℝ × Y}
    (hb : p.2 ∈ (sliceCover he hu h0).source b) (i : Fin 4) (q : ℍ[ℝ]) :
    ((cylinderSpinors he hu h0).stretch G).plus.form b i p q = -(liftRate he u b p.2
      (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).frame i p :
        ℝ × EuclideanSpace ℝ (Fin 3)).2 • phase Complex.I q) -
          leftPart (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).connection b i p) * q ∧
    ((cylinderSpinors he hu h0).stretch G).minus.form b i p q = -(liftRate he u b p.2
      (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).frame i p :
        ℝ × EuclideanSpace ℝ (Fin 3)).2 • phase Complex.I q) -
          rightPart (((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).connection b i p) *
            q := by
  let T := (sliceCover he hu h0).toMetricFrame.cylinder
  let F := (sliceSpinors he hu h0).toMetricBundle
  have h1 : (((T.stretch G).frame i p : ℝ × EuclideanSpace ℝ (Fin 3)).2 : TangentSpace (𝓡 3) p.2) =
      ∑ j, G.toFun p i (Fin.succ j) • e j p.2 :=
    congrArg Prod.snd (sum_smul_cylinderFrame (e := e) (G.toFun p i) p)
  have h2 : T.connection b 0 p = 0 :=
    Matrix.ext (MetricFrame.cylinder_connection_zero _ (p := p) hb)
  have h3 : gaugeStretchForm G b i p = (T.stretch G).connection b i p -
      ∑ j : Fin 3, G.toFun p i j.succ • T.connection b j.succ p :=
    congrArg ((T.stretch G).connection b i p - ·)
      ((Fin.sum_univ_succ _).trans (by rw [h2, smul_zero, zero_add]))
  have h4 := (cylinderSpinors he hu h0).form_twist_left (G := G) (k := b) (x := p) hb i q
  have h5 := (cylinderSpinors he hu h0).form_twist_right (G := G) (k := b) (x := p) hb i q
  have h6 : ∑ j : Fin 4, G.toFun p i j • F.cylinder.form b j p q =
      ∑ j : Fin 3, G.toFun p i j.succ • F.form b j p.2 q := by
    refine (Fin.sum_univ_succ _).trans ((congrArg (· + _) (smul_zero _)).trans (zero_add _))
  have h7 (j : Fin 3) : F.form b j p.2 q = -(leftPart (T.connection b j.succ p) * q) -
      liftRate he u b p.2 (e j p.2) • phase Complex.I q ∧ F.form b j p.2 q =
        -(rightPart (T.connection b j.succ p) * q) -
          liftRate he u b p.2 (e j p.2) • phase Complex.I q := by
    obtain ⟨h, h'⟩ := parts_connection he hu h0 hb j
    rw [show leftPart (T.connection b j.succ p) = _ from h,
      show rightPart (T.connection b j.succ p) = _ from h', neg_mul, neg_neg, smul_mul_assoc]
    exact ⟨form_eq he hu h0 b j p.2 q, form_eq he hu h0 b j p.2 q⟩
  constructor
  · refine h4.trans ((congrArg (· - _) h6).trans ?_)
    rw [h3, h1]
    simp only [fun j => (h7 j).1, map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_smul,
      mul_smul, smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_mul,
      Finset.sum_mul, smul_mul_assoc]
    abel
  · refine h5.trans ((congrArg (· - _) h6).trans ?_)
    rw [h3, h1]
    simp only [fun j => (h7 j).2, map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_smul,
      mul_smul, smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sub_mul,
      Finset.sum_mul, smul_mul_assoc]
    abel

/-- The components along the slices are carried along if a map changes the times only. -/
private theorem snd_frame {T T' : MetricFrame (𝓘(ℝ).prod (𝓡 3)) (ℝ × Y) 4}
    {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)} (hj : T'.IsIdentification T j)
    (hj' : ∀ p ∈ j.source, (j p).2 = p.2) {p : ℝ × Y} (hp : p ∈ j.source) (i : Fin 4) :
    (T.frame i (j p) : ℝ × EuclideanSpace ℝ (Fin 3)).2 =
      (T'.frame i p : ℝ × EuclideanSpace ℝ (Fin 3)).2 := by
  have h1 : Prod.snd ∘ j =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [j.open_source.mem_nhds hp] with q hq using hj' q hq
  have h2 := h1.mfderiv_eq (I := 𝓘(ℝ).prod (𝓡 3)) (I' := 𝓡 3)
  rw [mfderiv_comp p mdifferentiableAt_snd ((hj.contMDiffAt hp).mdifferentiableAt (by simp)),
    mfderiv_snd, mfderiv_snd] at h2
  exact (congrArg Prod.snd (hj.mfderiv_frame i p hp)).symm.trans
    (congrArg (fun L => L (T'.frame i p)) h2)

/-- **Two frames** in which the fields have the same direction give the same spin-c structure where
a change of the times carries one metric to the other. -/
theorem isIdentification_stretch_of_isIdentification (h : direction he' u' = direction he u)
    {G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch}
    {G' : (sliceCover he' hu' h0').toMetricFrame.cylinder.Stretch}
    {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)}
    (hj : ((sliceCover he' hu' h0').toMetricFrame.cylinder.stretch G').IsIdentification
      ((sliceCover he hu h0).toMetricFrame.cylinder.stretch G) j)
    (hj' : ∀ p ∈ j.source, (j p).2 = p.2) :
    ((cylinderSpinors he' hu' h0').stretch G').plus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).plus j ∧
      ((cylinderSpinors he' hu' h0').stretch G').minus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).minus j := by
  let T := (sliceCover he hu h0).toMetricFrame.cylinder.stretch G
  let T' := (sliceCover he' hu' h0').toMetricFrame.cylinder.stretch G'
  have hs {b : Bool} {p : ℝ × Y} (hp : p ∈ j.source) :
      p.2 ∈ (sliceCover he' hu' h0').source b ↔ (j p).2 ∈ (sliceCover he hu h0).source b := by
    rw [hj' p hp]
    exact mem_source_congr he he' hu h0 hu' h0' h
  have ht (b : Bool) (p q : ℝ × Y) : T.turn b q = T'.turn b p :=
    (congrArg cylinderTurn (sliceCover_turn he hu h0 b q.2)).trans
      (congrArg cylinderTurn (sliceCover_turn he' hu' h0' b p.2)).symm
  have h1 (b : Bool) {p : ℝ × Y} (hp : p ∈ j.source) (i : Fin 4) :
      T'.connection b i p = T.connection b i (j p) := by
    refine hj.connection_eq hp ?_ (fun q _ => ht b q (j q)) i
    exact hs hp
  have h2 (b : Bool) {p : ℝ × Y} (hp : p ∈ j.source) (i : Fin 4) :
      liftRate he u b (j p).2 (T.frame i (j p) : ℝ × EuclideanSpace ℝ (Fin 3)).2 =
        liftRate he' u' b p.2 (T'.frame i p : ℝ × EuclideanSpace ℝ (Fin 3)).2 := by
    have h3 {y y' : Y} (hy : y = y') (v : EuclideanSpace ℝ (Fin 3)) :
        liftRate he u b y v = liftRate he' u' b y' v := by
      subst hy
      unfold liftRate
      rw [h]
    exact (congrArg (liftRate he u b (j p).2) (snd_frame hj hj' hp i)).trans (h3 (hj' p hp) _)
  have h3 {b : Bool} {p : ℝ × Y} (hp : p ∈ j.source)
      (hb : p.2 ∈ (sliceCover he' hu' h0').source b) : (sliceSpinors he hu h0).turn b (j p).2 =
        (sliceSpinors he' hu' h0').turn b p.2 :=
    (congrArg ((sliceSpinors he hu h0).turn b) (hj' p hp)).trans (turn_congr he he' hu h0 hu' h0' h
      ((mem_source_congr he he' hu h0 hu' h0' h).1 hb)).symm
  constructor
  · refine isIdentification_of_forall hj (id : Bool → Bool) fun (b : Bool) p hp hb => ?_
    have hb' := (hs hp).1 hb
    refine ⟨hb', h3 hp hb, fun i => LinearMap.ext fun q => ?_⟩
    refine (form_cylinderSpinors_stretch he hu h0 G hb' i q).1.trans (Eq.trans ?_
      (form_cylinderSpinors_stretch he' hu' h0' G' hb i q).1.symm)
    rw [h2 b hp, h1 b hp]
  · refine isIdentification_of_forall hj (id : Bool → Bool) fun (b : Bool) p hp hb => ?_
    have hb' := (hs hp).1 hb
    refine ⟨hb', h3 hp hb, fun i => LinearMap.ext fun q => ?_⟩
    refine (form_cylinderSpinors_stretch he hu h0 G hb' i q).2.trans (Eq.trans ?_
      (form_cylinderSpinors_stretch he' hu' h0' G' hb i q).2.symm)
    rw [h2 b hp, h1 b hp]

/-- Two frames in which the fields have the same direction give the same spin-c structure where
their metrics are changed into the same one. -/
theorem isIdentification_stretch_stretch (h : direction he' u' = direction he u)
    {G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch}
    {G' : (sliceCover he' hu' h0').toMetricFrame.cylinder.Stretch} {O : Set (ℝ × Y)} (hO : IsOpen O)
    (hG : ∀ p ∈ O, ∀ i, ((sliceCover he' hu' h0').toMetricFrame.cylinder.stretch G').frame i p =
      ((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).frame i p) :
    ((cylinderSpinors he' hu' h0').stretch G').plus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).plus (.ofSet O hO) ∧
      ((cylinderSpinors he' hu' h0').stretch G').minus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).minus (.ofSet O hO) := by
  refine isIdentification_stretch_of_isIdentification he he' hu h0 hu' h0' h
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i p hp => ?_⟩ fun _ _ => rfl
  refine Eq.trans ?_ (hG p hp i)
  show mfderiv _ _ id p _ = _
  rw [mfderiv_id]
  rfl

/-- Two frames in which the fields have the same direction give the same spin-c structure where the
metric of the second one is changed into that of the first one. -/
theorem isIdentification_cylinderSpinors_stretch (h : direction he' u' = direction he u)
    {G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch} {O : Set (ℝ × Y)} (hO : IsOpen O)
    (hG : ∀ p ∈ O, ∀ i, ((sliceCover he hu h0).toMetricFrame.cylinder.stretch G).frame i p =
      cylinderFrame e' i p) :
    (cylinderSpinors he' hu' h0').plus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).plus (.ofSet O hO) ∧
      (cylinderSpinors he' hu' h0').minus.IsIdentification
        ((cylinderSpinors he hu h0).stretch G).minus (.ofSet O hO) := by
  obtain ⟨h1, h2⟩ := (cylinderSpinors he' hu' h0').isIdentification_stretch (G := 1) hO
    fun _ _ => rfl
  obtain ⟨h3, h4⟩ := isIdentification_stretch_stretch he he' hu h0 hu' h0' h (G := G) (G' := 1) hO
    fun p hp i => Eq.trans (by
      show ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • cylinderFrame e' j p = cylinderFrame e' i p
      simp [Matrix.one_apply]) (hG p hp i).symm
  have h5 : OpenPartialHomeomorph.ofSet O hO ≈ (OpenPartialHomeomorph.ofSet O hO).trans
      (.ofSet O hO) := ⟨by simp, fun _ _ => rfl⟩
  exact ⟨(h1.trans h3).of_eqOnSource h5, (h2.trans h4).of_eqOnSource h5⟩

end FurtherProofs.MonopoleKnot
