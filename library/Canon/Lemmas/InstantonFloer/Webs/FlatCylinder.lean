/-
The line times space as a bifold: flat metric, trivial bundle, connections that are constant on
each slice.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The flat cylinder

The line times three-space is a bifold without singular points, with charts over windows of time
that may reverse coordinates.  On it the connections `f(t) J dx` on the trivial bundle, `J` a
generator of the rotations, serve the tests of instantons on cobordisms.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter

namespace FlatCylinder

open FlatModel CylinderModel

/-- The model of the line times space. -/
abbrev flatModel :
    ModelWithCorners ℝ (ℝ × Coord 3) (ModelProd ℝ (Coord 3)) :=
  𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)

/-- The signs by which a chart changes the coordinates. -/
abbrev Signs : Type := Fin 4 → ℤˣ

/-- A chart: time and place after a change of signs. -/
def flatChart (σ : Signs) (z : Coord 4) : ℝ × Coord 3 := splitTime (signAct σ z)

/-- Changes of signs compose. -/
theorem signAct_signAct (σ τ : Signs) (z : Coord 4) :
    signAct σ (signAct τ z) = signAct (σ * τ) z :=
  coord_ext fun k => by simp [mul_assoc]

/-- A change of signs undoes itself. -/
theorem signAct_self (σ : Signs) (z : Coord 4) : signAct σ (signAct σ z) = z := by
  rw [signAct_signAct, show σ * σ = 1 from funext fun k => Int.units_mul_self (σ k), signAct_one]

/-- A change of signs is smooth. -/
theorem contDiff_signAct (σ : Signs) : ContDiff ℝ ∞ (signAct σ) :=
  contDiff_euclidean.2 fun k => by
    simp only [signAct_apply]
    exact contDiff_const.mul (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ))

/-- A chart is smooth. -/
theorem contMDiff_flatChart (σ : Signs) : ContMDiff 𝓘(ℝ, Coord 4) flatModel ∞ (flatChart σ) :=
  (((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := (0 : Fin 4))).comp
      (contDiff_signAct σ)).contMDiff).prodMk
    ((spaceProj.contDiff.comp (contDiff_signAct σ)).contMDiff)

/-- The derivative of a chart is bijective. -/
theorem bijective_mfderiv_flatChart (σ : Signs) (z : Coord 4) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) flatModel (flatChart σ) z) := by
  let G : ℝ × Coord 3 → Coord 4 := fun p => signAct σ (joinTime p.1 p.2)
  have hG : ContMDiffAt flatModel 𝓘(ℝ, Coord 4) ∞ G (flatChart σ z) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × Coord 3)) (f := fun p : ℝ × Coord 3 => (p.1, p.2))
      (g := fun p : ℝ × Coord 3 => signAct σ (joinTime p.1 p.2)) (flatChart σ z)
      ((contDiff_signAct σ).comp contDiff_joinTime).contDiffAt.contMDiffAt ?_
    exact (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Coord 3))).prodMk_space contMDiffAt_snd
  have e : G ∘ flatChart σ = id := funext fun y => by
    change signAct σ (joinTime (signAct σ y 0) (spaceProj (signAct σ y))) = y
    rw [show joinTime (signAct σ y 0) (spaceProj (signAct σ y)) = signAct σ y from
      splitTime.left_inv (signAct σ y), signAct_self]
  have hid : (mfderiv flatModel 𝓘(ℝ, Coord 4) G (flatChart σ z)).comp
      (mfderiv 𝓘(ℝ, Coord 4) flatModel (flatChart σ) z) =
        ContinuousLinearMap.id ℝ (Coord 4) := by
    rw [← mfderiv_comp z (hG.mdifferentiableAt (by simp))
      ((contMDiff_flatChart σ z).mdifferentiableAt (by simp)), e, mfderiv_id]
    rfl
  have inj : Function.Injective (mfderiv 𝓘(ℝ, Coord 4) flatModel (flatChart σ) z) :=
    Function.LeftInverse.injective (g := mfderiv flatModel 𝓘(ℝ, Coord 4) G (flatChart σ z))
      fun v => DFunLike.congr_fun hid v
  refine ⟨inj, ?_⟩
  let L : Coord 4 →L[ℝ] ℝ × Coord 3 := mfderiv 𝓘(ℝ, Coord 4) flatModel (flatChart σ) z
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 inj

/-- A chart is injective. -/
theorem flatChart_injective (σ : Signs) : Function.Injective (flatChart σ) := fun x y h => by
  rw [← signAct_self σ x, ← signAct_self σ y, splitTime.injective h]

/-- The part of four-space over a window of times is convex. -/
theorem convex_window (o : Option Bool) :
    Convex ℝ {z : Coord 4 | z 0 ∈ window o ∧ spaceProj z ∈ univ} := by
  have h : Convex ℝ (window o) := by
    rcases o with _ | (_ | _)
    exacts [convex_univ, convex_Iio 0, convex_Ioi 1]
  exact (h.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap).inter
    convex_univ

variable {J : Type} (σ : J → Signs) (o : J → Option Bool) (hσ : ∀ j, σ j 0 = 1)
  (hcover : ∃ j, o j = none)

/-- The atlas of the line times space with a chart for each `j`: over the window `o j`, with the
signs `σ j`, which keep time. -/
def flatAtlas : BifoldAtlas 4 flatModel (ℝ × Coord 3) ∅ where
  Index := J
  axes _ := ∅
  card_axes _ := by simp
  domain j := {z | z 0 ∈ window (o j) ∧ spaceProj z ∈ univ}
  isOpen_domain j := ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter isOpen_univ
  stable_domain j s hs z hz := by
    rw [mem_signGroup_empty.1 hs, signAct_one]
    exact hz
  chart j := flatChart (σ j)
  continuousOn_chart j := (contMDiff_flatChart _).continuous.continuousOn
  isOpen_image j U hU _ := by
    have h : IsOpenMap (signAct (σ j)) := IsOpenMap.of_inverse
      (contDiff_signAct (σ j)).continuous (signAct_self (σ j)) (signAct_self (σ j))
    exact (splitTime.isOpenMap.comp h) U hU
  chart_eq_iff j x _ y _ := by
    constructor
    · exact fun h => ⟨1, ⟨fun _ _ => rfl, by simp⟩, by rw [signAct_one, flatChart_injective _ h]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff j x _ := iff_of_false id fun h => h (isFree_empty x)
  exists_chart p := by
    obtain ⟨j, hj⟩ := hcover
    refine ⟨j, signAct (σ j) (joinTime p.1 p.2), ⟨by rw [hj]; trivial, trivial⟩, ?_⟩
    rw [flatChart, signAct_self]
    exact splitTime.right_inv p
  contMDiffAt_chart j z _ _ := contMDiff_flatChart _ z
  bijective_mfderiv j z _ _ := bijective_mfderiv_flatChart _ z
  exists_lift i j x hx y hy h := by
    have time : ∀ r : Coord 4, signAct (σ j * σ i) r 0 = r 0 := fun r => by simp [hσ]
    have hy' : signAct (σ j * σ i) x = y := flatChart_injective (σ j) (by
      rw [← h, flatChart, ← signAct_signAct, signAct_self]
      rfl)
    refine ⟨{r | r 0 ∈ window (o i) ∧ r 0 ∈ window (o j)}, signAct (σ j * σ i), ?_, ⟨hx.1, ?_⟩,
      fun r hr => ⟨hr.1, trivial⟩, hy', fun r hr => ⟨?_, trivial⟩,
      (contDiff_signAct _).contDiffOn, fun r _ => ?_⟩
    · exact ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0))
    · rw [← time x, hy']
      exact hy.1
    · rw [time r]
      exact hr.2
    · rw [flatChart, ← signAct_signAct, signAct_self]
      rfl

/-- A change of signs is the diagonal matrix of the signs. -/
theorem jacobian_signAct (τ : Signs) (r : Coord 4) :
    jacobian (signAct τ) r = Matrix.diagonal fun k => ((τ k : ℤ) : ℝ) := by
  ext ν μ
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp r
    (((contDiff_signAct τ).differentiable (by simp) r).hasFDerivAt)).fderiv
  have h' : HasFDerivAt (fun q : Coord 4 => ((τ ν : ℤ) : ℝ) * q ν)
      (((τ ν : ℤ) : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) ν : Coord 4 →L[ℝ] ℝ)) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.const_mul _
  have := DFunLike.congr_fun (h.symm.trans h'.fderiv) (EuclideanSpace.single μ 1)
  rw [jacobian, Matrix.of_apply]
  refine this.trans ?_
  simp [Matrix.diagonal_apply]

/-- A change of charts is a change of signs. -/
theorem lift_eq {i j : J} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : (flatAtlas σ o hσ hcover).IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ψ r = signAct (σ j * σ i) r ∧ jacobian ψ r = jacobian (signAct (σ j * σ i)) r := by
  have e : ∀ q ∈ U, ψ q = signAct (σ j * σ i) q := fun q hq => flatChart_injective (σ j) (by
    refine (hl.2.2.2.2 q hq).trans ?_
    change flatChart (σ i) q = flatChart (σ j) _
    rw [flatChart, flatChart, ← signAct_signAct, signAct_self])
  refine ⟨e r hr, ?_⟩
  have ev : ψ =ᶠ[𝓝 r] signAct (σ j * σ i) := by
    filter_upwards [hl.1.mem_nhds hr] with q hq using e q hq
  simp only [jacobian, ev.fderiv_eq]

/-- The flat metric. -/
def flatLineMetric : BifoldMetric (flatAtlas σ o hσ hcover) where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    rw [(lift_eq σ o hσ hcover hl hr).2, jacobian_signAct, Matrix.mul_one, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact SphereModel.sign_mul_self _ k

/-- The charts of the cylinder: all times and the two ends, with the standard signs. -/
abbrev lineSigns : Option Bool → Signs := fun _ => 1

/-- The atlas of the flat cylinder. -/
abbrev lineCharts : BifoldAtlas 4 flatModel (ℝ × Coord 3) ∅ :=
  flatAtlas lineSigns id (fun _ => rfl) ⟨none, rfl⟩

/-- Its flat metric. -/
abbrev lineFlat : BifoldMetric lineCharts := flatLineMetric lineSigns id (fun _ => rfl) ⟨none, rfl⟩

/-- The changes of charts of the flat cylinder do nothing. -/
theorem lineCharts_lift {i j : Option Bool} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : lineCharts.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) : ψ r = r ∧ jacobian ψ r = 1 := by
  obtain ⟨e, e'⟩ := lift_eq lineSigns id (fun _ => rfl) ⟨none, rfl⟩ hl hr
  refine ⟨by simpa [lineSigns] using e, ?_⟩
  rw [e', jacobian_signAct]
  ext a b
  simp [lineSigns, Matrix.diagonal_apply, Matrix.one_apply]

/-- It is oriented. -/
theorem isOriented_lineCharts : lineCharts.IsOriented := fun i j V ψ hl r hr => by
  rw [(lineCharts_lift hl hr).2, Matrix.det_one]
  exact one_pos

/-- The trivial bundle on the flat cylinder. -/
def lineTrivial : BifoldBundle lineCharts where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  exists_extension i j U ψ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action i x _ s hs hne := absurd (mem_signGroup_empty.1 hs) hne

open Classical in
/-- The form `(c + f(t)) J dx` on the cylinder, `x` the first coordinate of space. -/
def pathForm (f : ℝ → ℝ) (c : ℝ) : FrameOneForm lineCharts :=
  fun j z μ => if z 0 ∈ window j ∧ μ = 1 then (c + f (z 0)) • generator else 0

/-- It is a connection on the trivial bundle. -/
theorem isConnection_pathForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    lineTrivial.IsConnection (pathForm f c) := by
  refine ⟨fun j μ => ?_, fun j z hz => funext fun μ => if_neg fun h => hz ⟨h.1, trivial⟩,
    fun j z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hμ : μ = 1
    · refine (ContDiffOn.congr (f := fun z : Coord 4 => (c + f (z 0)) • generator) ?_
        fun z hz => if_pos ⟨hz.1, hμ⟩)
      exact ((contDiff_const.add (hf.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
        (E := fun _ : Fin 4 => ℝ)))).smul contDiff_const).contDiffOn
    · exact contDiffOn_const.congr fun z _ => if_neg fun h => hμ h.2
  · unfold pathForm
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e, e'⟩ := lineCharts_lift hl hr
    have hi : r 0 ∈ window i := (hl.2.1 hr).1
    have hj : r 0 ∈ window j := e ▸ (hl.2.2.1 hr).1
    rcases eq_or_ne μ 1 with rfl | hμ
    · simp [e, e', pathForm, hi, hj, lineTrivial, pderiv, Matrix.one_apply, zero_smul_end]
    · simp [e, e', pathForm, hi, hj, lineTrivial, pderiv, Matrix.one_apply, zero_smul_end, hμ,
        hμ.symm]

/-- The trivial lift, one piece for each chart. -/
def lineLift : SpinLift lineTrivial ((univ : Set (ℝ × Coord 3)) \ (∅ ∪ ∅)) where
  pieces := range fun j => (j, {z : Coord 4 | z 0 ∈ window j ∧ spaceProj z ∈ univ})
  isOpen_piece p hp := by
    obtain ⟨j, rfl⟩ := hp
    exact ⟨lineCharts.isOpen_domain j, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := ⟨_, ⟨none, rfl⟩, joinTime m.1 m.2, ⟨trivial, trivial⟩, by
    change flatChart 1 (joinTime m.1 m.2) = m
    rw [flatChart, signAct_one]
    exact splitTime.right_inv m⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The marked connection of a form `(c + f(t)) J dx`. -/
def pathMarked {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    MarkedConnection lineCharts univ ∅ where
  bundle := lineTrivial
  form := pathForm f c
  isConnection := isConnection_pathForm hf c
  spin := lineLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- The marked flat connection `c J dx` of space. -/
def spaceMarked (c : ℝ) : MarkedConnection (smoothAtlas 3) univ ∅ where
  bundle := trivialBundle
  form _ _ μ := if μ = 0 then c • generator else 0
  isConnection := by
    refine ⟨fun _ _ => contDiffOn_const, fun _ x hx => absurd trivial hx, fun _ x μ => ?_,
      fun i j U ψ hl r hr _ μ => ?_⟩
    · simp only
      split
      · rw [star_smul, star_generator, star_trivial, smul_neg]
      · rw [star_zero_end, neg_zero]
    · have e : ψ =ᶠ[𝓝 r] id := by
        filter_upwards [hl.1.mem_nhds hr] with q hq
        exact hl.2.2.2.2 q hq
      have e' : jacobian ψ r = 1 := by
        rw [← jacobian_id r]
        simp only [jacobian, e.fderiv_eq]
      rcases eq_or_ne μ 0 with rfl | hμ
      · simp [e', trivialBundle, pderiv, Matrix.one_apply, zero_smul_end]
      · simp [e', trivialBundle, pderiv, Matrix.one_apply, zero_smul_end, hμ, hμ.symm]
  spin := flatLift (by simp)
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- It is a critical point without perturbation. -/
theorem spaceMarked_critical (c : ℝ) :
    (spaceMarked c).form ∈
      criticalForms flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) (spaceMarked c).spin := by
  refine ⟨(spaceMarked c).isConnection, fun i x _ => funext fun μ => ?_⟩
  have hF : ∀ a b, curvature (spaceMarked c).form i x a b = 0 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [curvature, spaceMarked, pderiv]
  simp only [vectorField, gradient_nil_eq, add_zero]
  simp [starTwo, hF, smul_zero_end]

/-- A bump in time inside `(0, 1)`. -/
def timeBump (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

/-- It is smooth. -/
theorem contDiff_timeBump : ContDiff ℝ ∞ timeBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- It vanishes outside `(1/4, 3/4)`. -/
theorem timeBump_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : timeBump t = 0 := by
  rcases h with h | h
  · rw [timeBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [timeBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]

/-- Somewhere between its derivative does not vanish. -/
theorem exists_deriv_timeBump : ∃ t ∈ Icc (0 : ℝ) 1, deriv timeBump t ≠ 0 := by
  have h1 : timeBump (1 / 2) = 1 := by
    rw [timeBump, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope timeBump (show (0 : ℝ) < 1 / 2 by norm_num)
    contDiff_timeBump.continuous.continuousOn
    (contDiff_timeBump.differentiable (by simp)).differentiableOn
  refine ⟨t, ⟨ht.1.le, by linarith [ht.2]⟩, ?_⟩
  rw [e, h1, timeBump_eq_zero (Or.inl (by norm_num))]
  norm_num

/-- The curvature of a constant form along one direction vanishes. -/
theorem curvature_spaceForm (a : ℝ) (i : (smoothAtlas 3).Index) (x : Coord 3) (μ ν : Fin 3) :
    curvature (A := smoothAtlas 3) (fun _ _ κ => if κ = 0 then a • generator else 0) i x μ ν = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [curvature, pderiv]

/-- A path that is zero on an open set of times is exponentially small there. -/
theorem isExpSmall_of_eventually {u : ℝ → FramePair (smoothAtlas 3)} {O T' : Set ℝ} (hO : IsOpen O)
    (hT : T' ⊆ O) (h : ∀ t ∈ O, ∀ i x, (u t).1 i x = 0 ∧ ∀ μ, (u t).2 i x μ = 0) :
    IsExpSmall T' u := by
  refine ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t ht x _ => ⟨?_, fun μ => ?_⟩⟩⟩
  · have e : (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds (hT ht)] with p hp using (h _ hp i _).1
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  · have e : (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds (hT ht)] with p hp using
        (h _ hp i _).2 μ
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

/-- The components with a time index of the curvature of a path form. -/
theorem curvature_pathForm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (j : Option Bool)
    {z : Coord 4} (hz : z 0 ∈ window j) (μ ν : Fin 4) :
    curvature (pathForm f c) j z μ ν =
      ((if μ = 0 ∧ ν = 1 then deriv f (z 0) else 0) -
        (if ν = 0 ∧ μ = 1 then deriv f (z 0) else 0)) • generator := by
  have hd : ∀ κ : Fin 4, pderiv κ (fun y => pathForm f c j y 1) z =
      (if κ = 0 then deriv f (z 0) else 0) • generator := fun κ => by
    have ev : (fun y => pathForm f c j y 1) =ᶠ[𝓝 z] fun y => (c + f (y 0)) • generator := by
      filter_upwards [((isOpen_window j).preimage (PiLp.continuous_apply 2 _ 0)).mem_nhds hz] with
        y hy using if_pos ⟨hy, rfl⟩
    have h := ((((hf.differentiable (by simp)) (z 0)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).const_add c).smul_const generator
    rw [pderiv, ev.fderiv_eq]
    erw [h.fderiv]
    rcases eq_or_ne κ 0 with rfl | hκ
    · simp
    · simp [hκ, hκ.symm, zero_smul_end]
  have h0 : ∀ κ : Fin 4, κ ≠ 1 → (fun y => pathForm f c j y κ) = fun _ => (0 : End3) :=
    fun κ hκ => funext fun y => if_neg fun h => hκ h.2
  have hB : ∀ κ, pathForm f c j z κ = (if κ = 1 then c + f (z 0) else 0) • generator := fun κ => by
    rcases eq_or_ne κ 1 with rfl | hκ
    · simp [pathForm, hz]
    · simp [pathForm, hκ, zero_smul_end]
  have hp : ∀ κ l : Fin 4, pderiv κ (fun y => pathForm f c j y l) z =
      (if κ = 0 ∧ l = 1 then deriv f (z 0) else 0) • generator := fun κ l => by
    rcases eq_or_ne l 1 with rfl | hl
    · simp [hd]
    · simp [h0 l hl, pderiv, hl, zero_smul_end]
  simp only [curvature, hp, hB]
  rcases eq_or_ne μ 1 with rfl | hμ <;> rcases eq_or_ne ν 1 with rfl | hν <;>
    simp [*, zero_smul_end] <;> split_ifs <;> module

/-- The charts of the flat cylinder with one more that reflects a coordinate of space. -/
def mirroredSigns : Option (Option Bool) → Signs
  | some _ => 1
  | none => ![1, -1, 1, 1]

/-- Their windows. -/
def mirroredWindows : Option (Option Bool) → Option Bool
  | some o => o
  | none => none

/-- Every chart keeps time. -/
theorem mirroredSigns_time : ∀ j, mirroredSigns j 0 = 1
  | some _ => rfl
  | none => rfl

/-- The atlas with the reflected chart. -/
abbrev mirroredCharts : BifoldAtlas 4 flatModel (ℝ × Coord 3) ∅ :=
  flatAtlas mirroredSigns mirroredWindows mirroredSigns_time ⟨none, rfl⟩

end FlatCylinder

end InstantonWeb

end
