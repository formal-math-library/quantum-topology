/-
Bifold bundles in more charts.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.FurtherProofs.FoamMaps.LiftParts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameChange
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnedForms

/-!
# Bifold bundles in more charts

A bifold bundle may be given in the charts of an atlas, or in those of a part of the atlas whose
charts cover.  So its connections and isomorphisms extend to all charts, and the pieces of a lift to
determinant one may be taken in the charts of the part.

## Main results

* `InstantonWeb.BifoldBundle.IsPart.exists_isConnection`: the connections.
* `InstantonWeb.BifoldBundle.IsPart.exists_isBundleIso`: the isomorphisms.
* `InstantonWeb.SpinLift.exists_pieces`: the pieces of a lift.
* `InstantonWeb.MarkedConnection.IsPart.exists_iso_iff`: isomorphisms of marked bundles.
-/

open scoped ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (lifts_mul lifts_star unit_mul_star)

set_option maxSynthPendingDepth 3

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A B : BifoldAtlas n I M S} {f : A.Index → B.Index}

/-- Near each point a chart of `B` is carried to a chart of `A`. -/
private theorem exists_isLift (hf : A.IsPart B f) {j : B.Index} {x : Coord n}
    (hx : x ∈ B.domain j) : ∃ i V ψ, x ∈ V ∧ B.IsLift j (f i) V ψ := by
  obtain ⟨i, y, hy, e⟩ := A.exists_chart (B.chart j x)
  obtain ⟨V, ψ, hV, hxV, hVd, -, h⟩ := B.exists_lift j (f i) x hx y (hf.domain_eq i ▸ hy)
    (by rw [hf.chart_eq, e])
  exact ⟨i, V, ψ, hxV, hV, hVd, h⟩

/-- Continuous functions on open sets which agree at the free points are parts of one function. -/
private theorem exists_forall_eqOn {ι F : Type*} [TopologicalSpace F] [T2Space F] [Inhabited F]
    {T : Finset (Fin n)} {V : ι → Set (Coord n)} {g : ι → Coord n → F} (hV : ∀ k, IsOpen (V k))
    (hg : ∀ k, ContinuousOn (g k) (V k))
    (h : ∀ k l, ∀ x ∈ V k ∩ V l, IsFree T x → g k x = g l x) :
    ∃ G : Coord n → F, ∀ k, EqOn G (g k) (V k) := by
  classical
  refine ⟨fun x => if hx : ∃ k, x ∈ V k then g hx.choose x else default, fun k x hx => ?_⟩
  have hx' : ∃ k, x ∈ V k := ⟨k, hx⟩
  dsimp only
  rw [dif_pos hx']
  exact eqOn_of_isFree ((hV _).inter (hV k)) ((hg _).mono inter_subset_left)
    ((hg k).mono inter_subset_right) (h _ _) ⟨hx'.choose_spec, hx⟩

private theorem isFrameChange_refl (R : BifoldBundle B) (j : B.Index) :
    IsFrameChange R j j (B.domain j) id fun _ => 1 :=
  ⟨⟨B.isOpen_domain _, Subset.rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩, contDiffOn_const,
    fun hr hf => (R.transition_self _ _ ⟨hr, hf⟩).symm⟩

section Connection

variable {P : BifoldBundle A} {R : BifoldBundle B} {C : FrameOneForm A} {j l m : B.Index}
  {V V' : Set (Coord n)} {ψ φ : Coord n → Coord n} {h k : Coord n → End3} {x : Coord n}

/-- The form `Y` of a connection at `ψ x` in the frames which are carried along the map `ψ`. -/
private def pull (ψ : Coord n → Coord n) (h : Coord n → End3) (x : Coord n)
    (Y : Coord n →L[ℝ] End3) : Coord n →L[ℝ] End3 :=
  turnForm (fun y => star (h y)) x (Y.comp (fderiv ℝ ψ x))

private theorem differentiableAt_star (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (fun y => star (h y)) x :=
  (contDiff_star.differentiable (by simp)).differentiableAt.comp x hh

private theorem differentiableAt (H : IsFrameChange R j l V ψ h) (hx : x ∈ V) :
    DifferentiableAt ℝ h x :=
  (H.contDiffOn.contDiffAt (H.isLift.1.mem_nhds hx)).differentiableAt (by simp)

private theorem turnForm_one (X : Coord n →L[ℝ] End3) : turnForm (fun _ => 1) x X = X := by
  ext v
  simp [turnForm_apply]

/-- The form of a connection in the new frames determines that in the old ones. -/
private theorem turnForm_pull (H : IsFrameChange R j l V ψ h) (hx : x ∈ V)
    (Y : Coord n →L[ℝ] End3) : turnForm h x (pull ψ h x Y) = Y.comp (fderiv ℝ ψ x) := by
  have h1 := differentiableAt H hx
  rw [pull, ← turnForm_mul (differentiableAt_star h1) h1
    (by rw [star_star]; exact (H.isRotation hx).1), turnForm_congr (b := fun _ => 1), turnForm_one]
  filter_upwards [H.isLift.1.mem_nhds hx] with y hy
    using (Marking.isRotation_iff_isRot.1 (H.isRotation hy)).self_mul_star

private theorem pull_eq_of_turnForm (H : IsFrameChange R j l V ψ h) (hx : x ∈ V)
    {X Y : Coord n →L[ℝ] End3} (e : turnForm h x X = Y.comp (fderiv ℝ ψ x)) : pull ψ h x Y = X := by
  have h1 := differentiableAt H hx
  rw [pull, ← e, ← turnForm_mul h1 (differentiableAt_star h1)
    (Marking.isRotation_iff_isRot.1 (H.isRotation hx)).self_mul_star,
    turnForm_congr (b := fun _ => 1), turnForm_one]
  filter_upwards [H.isLift.1.mem_nhds hx] with y hy using (H.isRotation hy).1

/-- Two changes of charts after each other. -/
private theorem pull_pull (H : IsFrameChange R j l V ψ h) (K : IsFrameChange R l m V' φ k)
    (hx : x ∈ V) (hx' : ψ x ∈ V') (Y : Coord n →L[ℝ] End3) :
    pull ψ h x (pull φ k (ψ x) Y) = pull (φ ∘ ψ) (fun y => k (ψ y) * h y) x Y := by
  have h1 := differentiableAt H hx
  have h2 := differentiableAt_star (differentiableAt K hx')
  have h3 := (H.contDiffAt hx).differentiableAt (by simp)
  have h4 := (K.contDiffAt hx').differentiableAt (by simp)
  rw [pull, pull, ← turnForm_comp h3 h2, ← turnForm_mul (a := fun z => star (k (ψ z)))
    (h2.comp x h3) (differentiableAt_star h1) (by rw [star_star]; exact (K.isRotation hx').1), pull,
    fderiv_comp x h4 h3]
  simp only [star_mul]
  rfl

/-- The form of a connection of `P` in a chart of `B` does not depend on the chart of `A`. -/
private theorem pull_form_eq (hf : A.IsPart B f) (hP : P.IsPart R f) (hC : P.IsConnection C)
    {i i' : A.Index} (H : IsFrameChange R j (f i) V ψ h) (K : IsFrameChange R j (f i') V' φ k)
    (hx : x ∈ V) (hx' : x ∈ V') (hxf : IsFree (B.axes j) x) :
    pull ψ h x (formPotential C i (ψ x)) = pull φ k x (formPotential C i' (φ x)) := by
  obtain ⟨W, χ, hW, hxW, hWd, hχ, h1⟩ := B.exists_lift (f i) (f i') (ψ x) (H.isLift.2.2.1 hx) (φ x)
    (K.isLift.2.2.1 hx') ((H.isLift.2.2.2.2 x hx).trans (K.isLift.2.2.2.2 x hx').symm)
  have hl : B.IsLift (f i) (f i') W χ := ⟨hW, hWd, h1⟩
  obtain ⟨q, L⟩ := exists_isFrameChange R hl
  have L' : IsFrameChange P i i' W χ q := ⟨hf.isLift_iff.1 hl, L.contDiffOn, fun hr hr' => by
    rw [L.apply_eq hr (hf.axes_eq i ▸ hr'), hP]⟩
  have h2 := H.trans L
  have h3 := eventuallyEq_of_isFree h2.isLift K.isLift ⟨hx, hxW⟩ hx' hxf hχ
  have h4 : (fun y => q (ψ y) * h y) =ᶠ[𝓝 x] k := by
    filter_upwards [h3, h2.isLift.1.mem_nhds ⟨hx, hxW⟩, K.isLift.1.mem_nhds hx',
      (isOpen_setOf_isFree (B.axes j)).mem_nhds hxf] with y h5 h6 h7 h8
    rw [h2.apply_eq h6 h8, h5, K.apply_eq h7 h8]
  have h5 : pull χ q (ψ x) (formPotential C i' (χ (ψ x))) = formPotential C i (ψ x) :=
    pull_eq_of_turnForm L hxW ((turnForm_eq_iff (L.isRotation hxW)).2 (L'.mul_connection hC hxW))
  rw [← h5, pull_pull H L hx hxW, pull, pull, h3.fderiv_eq, ← hχ]
  exact turnForm_congr (h4.mono fun y hy => congrArg star hy) _

private theorem contDiffAt_pull (hf : A.IsPart B f) (hC : P.IsConnection C) {i : A.Index}
    (H : IsFrameChange R j (f i) V ψ h) (hx : x ∈ V) :
    ContDiffAt ℝ ∞ (fun x => pull ψ h x (formPotential C i (ψ x))) x := by
  have h1 := H.isLift.1.mem_nhds hx
  have h2 : ContDiffOn ℝ ∞ (fun x => formPotential C i (ψ x)) V :=
    contDiffOn_formPotential (B := fun _ => C) (f := ψ) fun μ =>
      (hC.1 i μ).comp H.isLift.2.2.2.1 fun y hy => hf.domain_eq i ▸ H.isLift.2.2.1 hy
  exact contDiffAt_turnForm (contDiff_star.contDiffAt.comp x (H.contDiffOn.contDiffAt h1))
    ((h2.contDiffAt h1).clm_comp ((H.contDiffAt hx).fderiv_right (by simp)))

/-- **Connections extend to more charts.** -/
theorem InstantonWeb.BifoldBundle.IsPart.exists_isConnection (hf : A.IsPart B f)
    (hP : P.IsPart R f) (hC : P.IsConnection C) :
    ∃ C', R.IsConnection C' ∧ ∀ i, C' (f i) = C i := by
  classical
  -- the forms in the charts of `B`
  have h1 (j : B.Index) : ∃ G : Coord n → Coord n →L[ℝ] End3, ∀ i V ψ h,
      IsFrameChange R j (f i) V ψ h → EqOn G (fun x => pull ψ h x (formPotential C i (ψ x))) V := by
    let κ := {d : A.Index × Set (Coord n) × (Coord n → Coord n) × (Coord n → End3) //
      IsFrameChange R j (f d.1) d.2.1 d.2.2.1 d.2.2.2}
    obtain ⟨G, hG⟩ := exists_forall_eqOn (ι := κ) (T := B.axes j) (V := fun d => d.1.2.1)
      (g := fun d x => pull d.1.2.2.1 d.1.2.2.2 x (formPotential C d.1.1 (d.1.2.2.1 x)))
      (fun d => d.2.isLift.1)
      (fun d x hx => (contDiffAt_pull hf hC d.2 hx).continuousAt.continuousWithinAt)
      fun d d' x hx hxf => pull_form_eq hf hP hC d.2 d'.2 hx.1 hx.2 hxf
    exact ⟨G, fun i V ψ h H => hG ⟨(i, V, ψ, h), H⟩⟩
  choose G hG using h1
  have h2 {j : B.Index} {x : Coord n} (hx : x ∈ B.domain j) :
      ∃ i V ψ h, x ∈ V ∧ IsFrameChange R j (f i) V ψ h := by
    obtain ⟨i, V, ψ, hxV, hl⟩ := exists_isLift hf hx
    obtain ⟨h, H⟩ := exists_isFrameChange R hl
    exact ⟨i, V, ψ, h, hxV, H⟩
  let C' : FrameOneForm B := fun j x μ =>
    if x ∈ B.domain j then G j x (EuclideanSpace.single μ 1) else 0
  have hC' {j : B.Index} {x : Coord n} (hx : x ∈ B.domain j) : formPotential C' j x = G j x :=
    ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (formPotential_single _ _ _ _).trans (if_pos hx))
  refine ⟨C', ⟨fun j μ x hx => ?_, fun j x hx => funext fun μ => if_neg hx, fun j x μ => ?_,
    fun j j' W φ hl r hr hf' => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, V, ψ, h, hxV, H⟩ := h2 hx
    refine (((contDiffAt_pull hf hC H hxV).clm_apply (contDiffAt_const
      (c := EuclideanSpace.single μ 1))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [H.isLift.1.mem_nhds hxV] with y hy
    exact (if_pos (H.isLift.2.1 hy)).trans (by rw [hG j i V ψ h H hy])
  · show star (ite _ _ _) = -ite _ _ _
    split_ifs with hx
    · obtain ⟨i, V, ψ, h, hxV, H⟩ := h2 hx
      rw [hG j i V ψ h H hxV]
      refine star_turnForm (differentiableAt_star (differentiableAt H hxV)) ?_ (fun v => ?_) _
      · filter_upwards [H.isLift.1.mem_nhds hxV] with y hy
        rw [star_star]
        exact (H.isRotation hy).1
      · rw [ContinuousLinearMap.comp_apply, formPotential_apply, star_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun μ _ => by rw [star_smul, star_trivial, hC.2.2.1, smul_neg]
    · exact (star_zero End3).trans neg_zero.symm
  · obtain ⟨k, K⟩ := exists_isFrameChange R hl
    obtain ⟨i, V, ψ, h, hrV, H⟩ := h2 (hl.2.2.1 hr)
    have h3 : k =ᶠ[𝓝 r] fun t => R.transition j j' t (φ t) := by
      filter_upwards [hl.1.mem_nhds hr, (isOpen_setOf_isFree (B.axes j)).mem_nhds hf'] with t ht htf
        using K.apply_eq ht htf
    refine (turnForm_eq_iff (h := fun t => R.transition j j' t (φ t))
      (K.apply_eq hr hf' ▸ K.isRotation hr)).1 ?_
    rw [hC' (hl.2.1 hr), hC' (hl.2.2.1 hr), ← turnForm_congr h3, hG j i _ _ _ (K.trans H) ⟨hr, hrV⟩,
      hG j' i V ψ h H hrV]
    exact (congrArg _ (pull_pull K H hr hrV _).symm).trans (turnForm_pull K hr _)
  · funext x μ
    by_cases hx : x ∈ B.domain (f i)
    · refine (if_pos hx).trans ?_
      rw [hG (f i) i _ _ _ (isFrameChange_refl R _) hx]
      simp [pull, turnForm_one, formPotential_single]
    · exact (if_neg hx).trans (congrFun (hC.2.1 i x (hf.domain_eq i ▸ hx)) μ).symm

end Connection

section Iso

variable {P P' : BifoldBundle A} {R R' : BifoldBundle B} {τ : FrameZeroForm A}

/-- An isomorphism in a chart of `B` does not depend on the chart of `A`. -/
private theorem conj_eq (hf : A.IsPart B f) (h : P.IsPart R f) (h' : P'.IsPart R' f)
    (hτ : P.IsBundleIso P' τ) {i i' : A.Index} {j : B.Index} {x y y' : Coord n}
    (hx : B.IsRegularPoint j x) (hy : B.IsRegularPoint (f i) y)
    (hy' : B.IsRegularPoint (f i') y') (e : B.chart j x = B.chart (f i) y)
    (e' : B.chart j x = B.chart (f i') y') :
    star (R'.transition j (f i) x y) * τ i y * R.transition j (f i) x y =
      star (R'.transition j (f i') x y') * τ i' y' * R.transition j (f i') x y' := by
  have h1 := e.symm.trans e'
  have h2 := hτ.2.2 i i' y y' ((hf.isRegularPoint_iff (subset_univ _)).1 hy)
    ((hf.isRegularPoint_iff (subset_univ _)).1 hy') (by rwa [hf.chart_eq, hf.chart_eq] at h1)
  rw [← h, ← h'] at h2
  rw [← R.transition_comp j (f i) (f i') x y y' hx hy hy' e h1,
    ← R'.transition_comp j (f i) (f i') x y y' hx hy hy' e h1, star_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (τ i' y'), ← h2, mul_assoc, ← mul_assoc (star _) (R'.transition (f i) _ _ _),
    (R'.isRotation _ _ _ _ hy hy' h1).1, one_mul]

/-- **Isomorphisms extend to more charts.** -/
theorem InstantonWeb.BifoldBundle.IsPart.exists_isBundleIso (hf : A.IsPart B f)
    (h : P.IsPart R f) (h' : P'.IsPart R' f) (hτ : P.IsBundleIso P' τ) :
    ∃ σ, R.IsBundleIso R' σ ∧ ∀ i, EqOn (σ (f i)) (τ i) (A.domain i) := by
  have hd {i : A.Index} {j : B.Index} {V : Set (Coord n)} {ψ : Coord n → Coord n}
      {q q' : Coord n → End3} (H : IsFrameChange R j (f i) V ψ q)
      (H' : IsFrameChange R' j (f i) V ψ q') :
      ContDiffOn ℝ ∞ (fun x => star (q' x) * τ i (ψ x) * q x) V :=
    ((contDiff_star.comp_contDiffOn H'.contDiffOn).clm_comp ((hτ.1 i).comp H.isLift.2.2.2.1
      fun x hx => hf.domain_eq i ▸ H.isLift.2.2.1 hx)).clm_comp H.contDiffOn
  have h1 (j : B.Index) : ∃ σ : Coord n → End3, ∀ i V ψ q q', IsFrameChange R j (f i) V ψ q →
      IsFrameChange R' j (f i) V ψ q' → ∀ x ∈ V, σ x = star (q' x) * τ i (ψ x) * q x := by
    let κ := {d : A.Index × Set (Coord n) × (Coord n → Coord n) × (Coord n → End3) ×
      (Coord n → End3) // IsFrameChange R j (f d.1) d.2.1 d.2.2.1 d.2.2.2.1 ∧
        IsFrameChange R' j (f d.1) d.2.1 d.2.2.1 d.2.2.2.2}
    obtain ⟨σ, hσ⟩ := exists_forall_eqOn (ι := κ) (T := B.axes j) (V := fun d => d.1.2.1)
      (g := fun d x => star (d.1.2.2.2.2 x) * τ d.1.1 (d.1.2.2.1 x) * d.1.2.2.2.1 x)
      (fun d => d.2.1.isLift.1) (fun d => (hd d.2.1 d.2.2).continuousOn) fun d d' x hx hxf => by
        have h2 (d : κ) (hx : x ∈ d.1.2.1) := (isFree_iff_of_isLift d.2.1.isLift hx).2 hxf
        rw [d.2.1.apply_eq hx.1 hxf, d.2.2.apply_eq hx.1 hxf, d'.2.1.apply_eq hx.2 hxf,
          d'.2.2.apply_eq hx.2 hxf]
        exact conj_eq hf h h' hτ ⟨d.2.1.isLift.2.1 hx.1, hxf⟩
          ⟨d.2.1.isLift.2.2.1 hx.1, h2 d hx.1⟩ ⟨d'.2.1.isLift.2.2.1 hx.2, h2 d' hx.2⟩
            (d.2.1.isLift.2.2.2.2 x hx.1).symm (d'.2.1.isLift.2.2.2.2 x hx.2).symm
    exact ⟨σ, fun i V ψ q q' H H' x hx => hσ ⟨(i, V, ψ, q, q'), H, H'⟩ hx⟩
  choose σ hσ using h1
  have h2 {j : B.Index} {x : Coord n} (hx : x ∈ B.domain j) : ∃ i V ψ q q', x ∈ V ∧
      IsFrameChange R j (f i) V ψ q ∧ IsFrameChange R' j (f i) V ψ q' := by
    obtain ⟨i, V, ψ, hxV, hl⟩ := exists_isLift hf hx
    obtain ⟨q, H⟩ := exists_isFrameChange R hl
    obtain ⟨q', H'⟩ := exists_isFrameChange R' hl
    exact ⟨i, V, ψ, q, q', hxV, H, H'⟩
  have h3 {i : A.Index} {j : B.Index} {x y : Coord n} (hx : B.IsRegularPoint j x)
      (hy : B.IsRegularPoint (f i) y) (e : B.chart j x = B.chart (f i) y) :
      σ j x = star (R'.transition j (f i) x y) * τ i y * R.transition j (f i) x y := by
    obtain ⟨i', V, ψ, q, q', hxV, H, H'⟩ := h2 hx.1
    rw [hσ j i' V ψ q q' H H' x hxV, H.apply_eq hxV hx.2, H'.apply_eq hxV hx.2]
    exact conj_eq hf h h' hτ hx ⟨H.isLift.2.2.1 hxV, (isFree_iff_of_isLift H.isLift hxV).2 hx.2⟩ hy
      (H.isLift.2.2.2.2 x hxV).symm e
  refine ⟨σ, ⟨fun j x hx => ?_, fun j x hx => ?_, fun j j' x x' hx hx' e => ?_⟩, fun i x hx => ?_⟩
  · obtain ⟨i, V, ψ, q, q', hxV, H, H'⟩ := h2 hx
    have h4 := H.isLift.1.mem_nhds hxV
    exact (((hd H H').contDiffAt h4).congr_of_eventuallyEq (eventuallyEq_of_mem h4
      (hσ j i V ψ q q' H H'))).contDiffWithinAt
  · obtain ⟨i, V, ψ, q, q', hxV, H, H'⟩ := h2 hx
    rw [hσ j i V ψ q q' H H' x hxV]
    exact isRotation_mul (isRotation_mul (isRotation_star (H'.isRotation hxV))
      (hτ.2.1 i _ (hf.domain_eq i ▸ H.isLift.2.2.1 hxV))) (H.isRotation hxV)
  · obtain ⟨i, V, ψ, hxV, hl⟩ := exists_isLift hf hx.1
    have hy : B.IsRegularPoint (f i) (ψ x) := ⟨hl.2.2.1 hxV, (isFree_iff_of_isLift hl hxV).2 hx.2⟩
    have e' := (hl.2.2.2.2 x hxV).symm
    rw [h3 hx hy e', h3 hx' hy (e.symm.trans e'), ← R.transition_comp j j' (f i) x x' _ hx hx' hy e
      (e.symm.trans e'), ← R'.transition_comp j j' (f i) x x' _ hx hx' hy e (e.symm.trans e'),
      star_mul]
    simp only [← mul_assoc]
    rw [mul_star_of_isRotation (R'.isRotation _ _ _ _ hx hx' e), one_mul]
  · rw [hσ (f i) i _ _ _ _ (isFrameChange_refl R _) (isFrameChange_refl R' _) x
      (hf.domain_eq i ▸ hx), star_one, one_mul, mul_one]
    rfl

end Iso

/-- **The pieces of a lift** may be taken in given charts. -/
theorem InstantonWeb.SpinLift.exists_pieces {R : BifoldBundle B} {N : Set M} (L : SpinLift R N)
    {J : Set B.Index} (hJ : ∀ m ∈ N, ∃ i ∈ J, ∃ x ∈ B.domain i, B.chart i x = m) :
    ∃ L' : SpinLift R N, L'.IsCompatible L N (fun _ _ => 1) ∧ ∀ p ∈ L'.pieces, p.1 ∈ J := by
  let Z : Set (B.Index × Set (Coord n)) := {q | q.1 ∈ J ∧ ∃ (p : B.Index × Set (Coord n))
    (ψ : Coord n → Coord n) (ξ : Coord n → ℍ[ℝ]), p ∈ L.pieces ∧ B.IsLift q.1 p.1 q.2 ψ ∧
      MapsTo ψ q.2 p.2 ∧ ContinuousOn ξ q.2 ∧
        ∀ x ∈ q.2, LiftsRotation (ξ x) (R.transition q.1 p.1 x (ψ x))}
  choose! p ψ ξ hp hψ hm hξ hl using fun q (hq : q ∈ Z) => hq.2
  have hreg {q} (hq : q ∈ Z) {x} (hx : x ∈ q.2) : B.IsRegularPoint q.1 x :=
    ⟨(hψ q hq).2.1 hx, (isFree_iff_of_isLift (hψ q hq) hx).1
      ((L.isOpen_piece _ (hp q hq)).2 _ (hm q hq hx)).1.2⟩
  have hch {q} (hq : q ∈ Z) {x} (hx : x ∈ q.2) : B.chart (p q).1 (ψ q x) = B.chart q.1 x :=
    (hψ q hq).2.2.2.2 x hx
  have hreg' {q} (hq : q ∈ Z) {x} (hx : x ∈ q.2) : B.IsRegularPoint (p q).1 (ψ q x) :=
    ((L.isOpen_piece _ (hp q hq)).2 _ (hm q hq hx)).1
  -- the quaternions between the pieces
  have hu {q} (hq : q ∈ Z) {o} (ho : o ∈ L.pieces) {x} (hx : x ∈ q.2) {y} (hy : y ∈ o.2)
      (e : B.chart q.1 x = B.chart o.1 y) :
      LiftsRotation (L.lift (p q) o (ψ q x) y * ξ q x) (R.transition q.1 o.1 x y) := by
    have e' := (hch hq hx).trans e
    rw [← R.transition_comp _ _ _ _ _ _ (hreg hq hx) (hreg' hq hx) ((L.isOpen_piece o ho).2 y hy).1
      (hch hq hx).symm e']
    exact lifts_mul (L.liftsRotation _ (hp q hq) _ ho _ (hm q hq hx) _ hy e') (hl q hq x hx)
  refine ⟨⟨Z, fun q hq => ⟨(hψ q hq).1, fun x hx => ⟨hreg hq hx, ?_⟩⟩, fun m hmN => ?_,
    fun q q' x y => star (ξ q' y) * (L.lift (p q) (p q') (ψ q x) (ψ q' y) * ξ q x),
      fun q hq q' hq' x hx y hy e => ?_, fun q hq q' hq' q'' hq'' x hx y hy z hz e e' => ?_,
        fun q hq q' hq' W φ hφ => ?_⟩, ⟨fun q o x y => L.lift (p q) o (ψ q x) y * ξ q x,
          fun q hq o ho x hx y hy e _ => ?_, ?_, fun q hq o ho W φ hφ => ?_⟩, fun q hq => hq.1⟩
  · exact hch hq hx ▸ ((L.isOpen_piece _ (hp q hq)).2 _ (hm q hq hx)).2
  · obtain ⟨i, hi, x, hx, e⟩ := hJ m hmN
    obtain ⟨o, ho, y, hy, rfl⟩ := L.exists_piece m hmN
    obtain ⟨V, φ, hV, hxV, hVd, rfl, h⟩ :=
      B.exists_lift i o.1 x hx y ((L.isOpen_piece o ho).2 y hy).1.1 e
    obtain ⟨k, K⟩ := exists_isFrameChange R (⟨hV, hVd, h⟩ : B.IsLift i o.1 V φ)
    have h1 := h.2.1.continuousOn.isOpen_inter_preimage hV (L.isOpen_piece o ho).1
    obtain ⟨W, ξ, hW, hxW, hWV, hξ, hl⟩ := Marking.exists_continuousOn_lifts h1
      (K.contDiffOn.continuousOn.mono inter_subset_left) (fun z hz => K.isRotation hz.1) ⟨hxV, hy⟩
    have h2 := K.mono hW fun z hz => (hWV hz).1
    refine ⟨(i, W), ⟨hi, o, φ, ξ, ho, h2.isLift, fun z hz => (hWV hz).2, hξ, fun z hz => ?_⟩, x,
      hxW, e⟩
    rw [← h2.apply_eq hz ((isFree_iff_of_isLift h2.isLift hz).1
      ((L.isOpen_piece o ho).2 _ (hWV hz).2).1.2)]
    exact hl z hz
  · have e' := e.trans (hch hq' hy).symm
    have h1 := lifts_mul (lifts_star (hl q' hq' y hy)).1 (hu hq (hp q' hq') hx (hm q' hq' hy) e')
    rwa [← R.transition_comp _ _ _ _ _ _ (hreg hq hx) (hreg hq' hy) (hreg' hq' hy) e
      (hch hq' hy).symm, ← mul_assoc (star (R.transition _ _ _ _)), (R.isRotation _ _ _ _
        (hreg hq' hy) (hreg' hq' hy) (hch hq' hy).symm).1, one_mul] at h1
  · rw [← L.lift_comp _ (hp q hq) _ (hp q' hq') _ (hp q'' hq'') _ (hm q hq hx) _ (hm q' hq' hy) _
      (hm q'' hq'' hz) ((hch hq hx).trans (e.trans (hch hq' hy).symm))
        ((hch hq' hy).trans (e'.trans (hch hq'' hz).symm))]
    simp only [mul_assoc]
    rw [← mul_assoc (ξ q' y), (unit_mul_star (hl q' hq' y hy).1).1, one_mul]
  · have h1 : ContinuousOn φ {r ∈ W ∩ q.2 | φ r ∈ q'.2} :=
      hφ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1
    exact ((hξ q' hq').comp h1 fun r hr => hr.2).star.mul (((continuousOn_lift_pairs L (hp q hq)
      (hp q' hq')).comp (((hψ q hq).2.2.2.1.continuousOn.mono fun r hr => hr.1.2).prodMk
        ((hψ q' hq').2.2.2.1.continuousOn.comp h1 fun r hr => hr.2)) fun r hr =>
          ⟨hm q hq hr.1.2, hm q' hq' hr.2, (hch hq hr.1.2).trans ((hφ.2.2.2.2 r hr.1.1).symm.trans
            (hch hq' hr.2).symm)⟩).mul ((hξ q hq).mono fun r hr => hr.1.2))
  · rw [mul_one]
    exact hu hq ho hx hy e
  · intro q hq q' hq' o ho o' ho' x hx x' hx' y hy y' hy' e e' e'' _
    have h1 := (hch hq hx).trans (e.trans (hch hq' hx').symm)
    have h2 := (hch hq' hx').trans (e.symm.trans e'')
    have h3 := (hch hq hx).trans e'
    rw [← mul_assoc (L.lift o o' y y'), L.lift_comp _ (hp q hq) _ ho _ ho' _ (hm q hq hx) _ hy _ hy'
      h3 (e'.symm.trans e''), ← L.lift_comp _ (hp q hq) _ (hp q' hq') _ ho' _ (hm q hq hx) _
        (hm q' hq' hx') _ hy' h1 h2]
    simp only [mul_assoc]
    rw [← mul_assoc (ξ q' x'), (unit_mul_star (hl q' hq' x' hx').1).1, one_mul]
  · have h1 : ContinuousOn φ {r ∈ W ∩ q.2 | φ r ∈ o.2 ∧ B.chart q.1 r ∈ N} :=
      hφ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1
    exact ((continuousOn_lift_pairs L (hp q hq) ho).comp (((hψ q hq).2.2.2.1.continuousOn.mono
      fun r hr => hr.1.2).prodMk h1) fun r hr => ⟨hm q hq hr.1.2, hr.2.1,
        (hch hq hr.1.2).trans (hφ.2.2.2.2 r hr.1.1).symm⟩).mul ((hξ q hq).mono fun r hr => hr.1.2)

/-- **Isomorphisms of marked bundles** extend to more charts, and they restrict to fewer. -/
theorem InstantonWeb.MarkedConnection.IsPart.exists_iso_iff (hf : A.IsPart B f)
    {c d : MarkedConnection A U w} {R T : MarkedConnection B U w} (h : c.IsPart R f)
    (h' : d.IsPart T f) :
    (∃ τ, c.bundle.IsBundleIso d.bundle τ ∧ c.spin.IsCompatible d.spin (U \ (S ∪ w)) τ) ↔
      ∃ τ, R.bundle.IsBundleIso T.bundle τ ∧ R.spin.IsCompatible T.spin (U \ (S ∪ w)) τ := by
  have key {τ : FrameZeroForm A} {σ : FrameZeroForm B} (hσ : R.bundle.IsBundleIso T.bundle σ)
      (hτ : ∀ i, EqOn (σ (f i)) (τ i) (A.domain i)) :=
    SpinLift.IsPart.isCompatible_iff hf (subset_univ _) h'.bundle (L := c.spin) (L' := R.spin)
      ⟨h.mem_pieces, h.lift_eq⟩ (K := d.spin) (K' := T.spin) ⟨h'.mem_pieces, h'.lift_eq⟩ Subset.rfl
        Subset.rfl hσ hτ
  refine ⟨fun ⟨τ, hτ, hc⟩ => ?_, fun ⟨σ, hσ, hc⟩ => ⟨fun i => σ (f i), ⟨fun i => ?_,
    fun i x hx => hσ.2.1 _ x (hf.domain_eq i ▸ hx), fun i j x y hx hy e => ?_⟩,
      (key hσ fun _ _ _ => rfl).2 hc⟩⟩
  · obtain ⟨σ, hσ, hστ⟩ := h.bundle.exists_isBundleIso hf h'.bundle hτ
    exact ⟨σ, hσ, (key hσ hστ).1 hc⟩
  · exact hf.domain_eq i ▸ hσ.1 (f i)
  · rw [← h.bundle, ← h'.bundle]
    exact hσ.2.2 _ _ x y ((hf.isRegularPoint_iff (subset_univ _)).2 hx)
      ((hf.isRegularPoint_iff (subset_univ _)).2 hy) (by rwa [hf.chart_eq, hf.chart_eq])
