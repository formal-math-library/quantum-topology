/-
Variations and obstructions on the product cylinder as paths of pairs.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.SelfDual

/-!
# Variations and obstructions as paths

On the product cylinder a 1-form is a path of pairs of a section and a 1-form of space, its time
part and its space part, and a function with a self-dual 2-form is such a path by minus the
function and twice the time part of the form.  At a connection constant in time this identifies
the variations and the obstructions with the smooth decaying sections over the cylinder.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.timePath`, `GaugeAnalysis.WebProductCylinder.ofPath`: 1-forms as paths.
* `GaugeAnalysis.WebProductCylinder.targetPath`, `GaugeAnalysis.WebProductCylinder.ofTarget`: functions
  and self-dual 2-forms as paths.

## Main results

* `GaugeAnalysis.WebProductCylinder.timePath_mem`, `GaugeAnalysis.WebProductCylinder.ofPath_mem`,
  `GaugeAnalysis.WebProductCylinder.targetPath_mem`, `GaugeAnalysis.WebProductCylinder.ofTarget_mem`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-! ### Changes of charts -/

/-- A window chart changes to the chart over all times by the identity. -/
theorem isLift_window (o : Option Bool) (i : A.Index) :
    (atlas A).IsLift (o, i) (none, i) ((atlas A).domain (o, i)) id :=
  ⟨(atlas A).isOpen_domain _, subset_rfl, fun _ h => ⟨trivial, h.2⟩, contDiffOn_id,
    fun _ _ => rfl⟩

/-- A change of the charts of space is one of the charts over all times. -/
theorem isLift_joinTime {i j : A.Index} {V : Set (Coord 3)} {φ : Coord 3 → Coord 3}
    (hl : A.IsLift i j V φ) :
    (atlas A).IsLift (none, i) (none, j) {z | spaceProj z ∈ V}
      fun z => joinTime (z 0) (φ (spaceProj z)) :=
  ⟨hl.1.preimage spaceProj.continuous, fun _ hz => ⟨trivial, hl.2.1 hz⟩,
    fun z hz => ⟨trivial, (spaceProj_joinTime (z 0) (φ (spaceProj z))).symm ▸ hl.2.2.1 hz⟩,
    contDiff_joinTime.comp_contDiffOn ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk
        (hl.2.2.2.1.comp spaceProj.contDiff.contDiffOn fun _ hz => hz)),
    fun _ hz => Prod.ext rfl ((congrArg (A.chart j) (spaceProj_joinTime _ _)).trans
      (hl.2.2.2.2 _ hz))⟩

/-- The Jacobian of the identity. -/
theorem jacobian_id_four (z : Coord 4) : jacobian (id : Coord 4 → Coord 4) z = 1 := by
  ext a b
  simp [jacobian, Matrix.one_apply]

variable {P : BifoldBundle A}

/-- A frame over a window is the frame over all times. -/
theorem transition_window {o : Option Bool} {i : A.Index} {z : Coord 4}
    (hz : (atlas A).IsRegularPoint (o, i) z) :
    (bundle P).transition (o, i) (none, i) z z = 1 :=
  P.transition_self i _ (isRegularPoint_snd hz)

/-- A 1-form over a window is the one over all times. -/
theorem oneForm_window {u : FrameOneForm (atlas A)} (hu : (bundle P).IsOneForm u)
    {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q) :
    u q z = u (none, q.2) z := by
  obtain ⟨o, i⟩ := q
  funext μ
  have hl := isLift_window (A := A) o i
  refine BifoldConnection.eqOn_domain (A := atlas A) (i := (o, i)) (hu.1 (o, i) μ).continuousOn
    ((hu.1 (none, i) μ).continuousOn.comp continuousOn_id hl.2.2.1) (fun r hr => ?_) hz
  have h := hu.2.2.2 _ _ _ _ hl r hr.1 hr.2 μ
  rw [jacobian_id_four, id_eq, transition_window hr] at h
  simpa [Matrix.one_apply, ite_smul, zero_smul_end] using h.symm

/-- A section over a window is the one over all times. -/
theorem zeroForm_window {a : FrameZeroForm (atlas A)} (ha : (bundle P).IsZeroForm a)
    {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q) :
    a q z = a (none, q.2) z := by
  obtain ⟨o, i⟩ := q
  have hl := isLift_window (A := A) o i
  refine BifoldConnection.eqOn_domain (A := atlas A) (i := (o, i)) (ha.1 (o, i)).continuousOn
    ((ha.1 (none, i)).continuousOn.comp continuousOn_id hl.2.2.1) (fun r hr => ?_) hz
  have h := ha.2.2.2 _ _ _ _ hl r hr.1 hr.2
  rw [id_eq, transition_window hr] at h
  simpa using h.symm

/-- A 2-form over a window is the one over all times. -/
theorem twoForm_window {v : FrameTwoForm (atlas A)} (hv : (bundle P).IsTwoForm v)
    {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q) :
    v q z = v (none, q.2) z := by
  obtain ⟨o, i⟩ := q
  funext μ ν
  have hl := isLift_window (A := A) o i
  refine BifoldConnection.eqOn_domain (A := atlas A) (i := (o, i)) (hv.1 (o, i) μ ν).continuousOn
    ((hv.1 (none, i) μ ν).continuousOn.comp continuousOn_id hl.2.2.1) (fun r hr => ?_) hz
  have h := hv.2.2.2.2 _ _ _ _ hl r hr.1 hr.2 μ ν
  rw [jacobian_id_four, id_eq, transition_window hr] at h
  simpa [Matrix.one_apply, ite_smul, mul_ite, zero_smul_end] using h.symm

/-- The space part of the law of a path of pairs along a change of the product charts. -/
theorem slice_spec {p q : (atlas A).Index} {V : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : (atlas A).IsLift p q V ψ) {r : Coord 4} (hr : r ∈ V)
    (hf : IsFree ((atlas A).axes p) r) :
    ∃ φ : Coord 3 → Coord 3, ∃ W, A.IsLift p.2 q.2 W φ ∧ spaceProj r ∈ W ∧
      IsFree (A.axes p.2) (spaceProj r) ∧ spaceProj (ψ r) = φ (spaceProj r) ∧ ψ r 0 = r 0 ∧
      jacobian ψ r = blockOne (jacobian φ (spaceProj r)) :=
  ⟨fun y => spaceProj (ψ (joinTime (r 0) y)), _, isLift_slice hl (r 0),
    (joinTime_spaceProj r).symm ▸ hr, isFree_map.1 hf, by simp only [joinTime_spaceProj],
    lift_time hl hr, jacobian_lift hl hr⟩

/-! ### 1-forms -/

/-- The time part and the space part of a 1-form, as a path. -/
def timePath : FrameOneForm (atlas A) →ₗ[ℝ] ℝ → FramePair A where
  toFun u t := (fun i x => u (none, i) (joinTime t x) 0,
    fun i x k => u (none, i) (joinTime t x) k.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
/-- The 1-form of a path of pairs. -/
def ofPath : (ℝ → FramePair A) →ₗ[ℝ] FrameOneForm (atlas A) where
  toFun u q z μ := if z 0 ∈ window q.1 then
    Fin.cases ((u (z 0)).1 q.2 (spaceProj z)) ((u (z 0)).2 q.2 (spaceProj z)) μ else 0
  map_add' u v := by
    funext q z μ
    cases μ using Fin.cases <;> by_cases h : z 0 ∈ window q.1 <;> simp [h]
  map_smul' r u := by
    funext q z μ
    cases μ using Fin.cases <;> by_cases h : z 0 ∈ window q.1 <;> simp [h, smul_zero_end]

/-- The 1-form of a path on a chart. -/
theorem ofPath_apply (u : ℝ → FramePair A) {q : (atlas A).Index} {z : Coord 4}
    (hz : z 0 ∈ window q.1) : ofPath u q z 0 = (u (z 0)).1 q.2 (spaceProj z) ∧
      ∀ k : Fin 3, ofPath u q z k.succ = (u (z 0)).2 q.2 (spaceProj z) k := by
  simp [ofPath, hz]

/-- A path is that of its 1-form. -/
@[simp] theorem timePath_ofPath (u : ℝ → FramePair A) : timePath (ofPath u) = u := by
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun k => ?_)
  · change ofPath u (none, i) (joinTime t x) 0 = _
    rw [(ofPath_apply u (q := (none, i)) (z := joinTime t x) trivial).1]
    simp
  · change ofPath u (none, i) (joinTime t x) k.succ = _
    rw [(ofPath_apply u (q := (none, i)) (z := joinTime t x) trivial).2]
    simp

/-- A 1-form is that of its path. -/
theorem ofPath_timePath {u : FrameOneForm (atlas A)} (hu : (bundle P).IsOneForm u) :
    ofPath (timePath u) = u := by
  funext q z μ
  by_cases h : z ∈ (atlas A).domain q
  · rw [oneForm_window hu h]
    cases μ using Fin.cases with
    | zero =>
      rw [(ofPath_apply _ h.1).1]
      change u (none, q.2) (joinTime (z 0) (spaceProj z)) 0 = _
      rw [joinTime_spaceProj]
    | succ k =>
      rw [(ofPath_apply _ h.1).2]
      change u (none, q.2) (joinTime (z 0) (spaceProj z)) k.succ = _
      rw [joinTime_spaceProj]
  · rw [congrFun (hu.2.1 q z h) μ]
    by_cases hw : z 0 ∈ window q.1
    · have hn : joinTime (z 0) (spaceProj z) ∉ (atlas A).domain (none, q.2) := fun hd =>
        h ⟨hw, by simpa using hd.2⟩
      cases μ using Fin.cases with
      | zero =>
        rw [(ofPath_apply _ hw).1]
        exact congrFun (hu.2.1 _ _ hn) 0
      | succ k =>
        rw [(ofPath_apply _ hw).2]
        exact congrFun (hu.2.1 _ _ hn) k.succ
    · simp [ofPath, hw]

/-- Time and place joined, in a chart over all times. -/
theorem mapsTo_joinTime (i : A.Index) :
    MapsTo (fun p : ℝ × Coord 3 => joinTime p.1 p.2) (univ ×ˢ A.domain i)
      ((atlas A).domain (none, i)) := fun p hp =>
  ⟨trivial, (spaceProj_joinTime p.1 p.2).symm ▸ hp.2⟩

/-- A form over all times, at time and place. -/
theorem contDiffOn_joined {i : A.Index} {f : Coord 4 → End3}
    (hf : ContDiffOn ℝ ∞ f ((atlas A).domain (none, i))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => f (joinTime p.1 p.2)) (univ ×ˢ A.domain i) :=
  hf.comp contDiff_joinTime.contDiffOn (mapsTo_joinTime i)

/-- A function of time and place in a window chart. -/
theorem contDiffOn_split {q : (atlas A).Index} {f : ℝ × Coord 3 → End3}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain q.2)) :
    ContDiffOn ℝ ∞ (fun z : Coord 4 => f (z 0, spaceProj z)) ((atlas A).domain q) :=
  hf.comp ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk
    spaceProj.contDiff.contDiffOn) fun _ hz => ⟨trivial, hz.2⟩

/-- The path of a 1-form is smooth and consists of forms. -/
theorem timePath_spec {u : FrameOneForm (atlas A)} (hu : (bundle P).IsOneForm u) :
    (∀ t, P.IsZeroForm (timePath u t).1 ∧ P.IsOneForm (timePath u t).2) ∧
      IsSmoothPath univ (timePath u) := by
  have hj : ∀ t, ContDiff ℝ ∞ fun x : Coord 3 => joinTime t x := fun t =>
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  have hmaps : ∀ t i, MapsTo (fun x : Coord 3 => joinTime t x) (A.domain i)
      ((atlas A).domain (none, i)) := fun t i x hx => ⟨trivial, by simpa using hx⟩
  have hout : ∀ t i, ∀ x ∉ A.domain i, u (none, i) (joinTime t x) = 0 := fun t i x hx =>
    hu.2.1 _ _ fun h => hx (by simpa using h.2)
  have hlaw : ∀ t {i j : A.Index} {V : Set (Coord 3)} {φ : Coord 3 → Coord 3},
      A.IsLift i j V φ → ∀ x ∈ V, IsFree (A.axes i) x → ∀ μ,
        (∑ ν, blockOne (jacobian φ x) ν μ • u (none, j) (joinTime t (φ x)) ν) *
            P.transition i j x (φ x) =
          P.transition i j x (φ x) * u (none, i) (joinTime t x) μ := by
    intro t i j V φ hl x hx hf μ
    have hd : DifferentiableAt ℝ φ x :=
      (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hx)).differentiableAt (by simp)
    have h := hu.2.2.2 _ _ _ _ (isLift_joinTime hl) (joinTime t x) (by simpa using hx)
      (isFree_map.2 (by simpa using hf)) μ
    rw [jacobian_joinTime (by simpa using hd)] at h
    simpa [bundle] using h
  refine ⟨fun t => ⟨⟨fun i => (hu.1 _ 0).comp (hj t).contDiffOn (hmaps t i),
    fun i x hx => congrFun (hout t i x hx) 0, fun i x => hu.2.2.1 _ _ 0,
    fun i j V φ hl x hx hf => ?_⟩, fun i μ => (hu.1 _ μ.succ).comp (hj t).contDiffOn (hmaps t i),
    fun i x hx => funext fun μ => congrFun (hout t i x hx) μ.succ, fun i x μ => hu.2.2.1 _ _ _,
    fun i j V φ hl x hx hf μ => ?_⟩,
    fun i => ⟨contDiffOn_joined (hu.1 _ 0), fun μ => contDiffOn_joined (hu.1 _ μ.succ)⟩⟩
  · have h := hlaw t hl x hx hf 0
    rw [Fin.sum_univ_succ] at h
    simpa [timePath, blockOne, zero_smul_end] using h
  · have h := hlaw t hl x hx hf μ.succ
    rw [Fin.sum_univ_succ] at h
    simpa [timePath, blockOne, zero_smul_end] using h

/-- The 1-form of a smooth path of forms is a form. -/
theorem isOneForm_ofPath {u : ℝ → FramePair A}
    (hu : ∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) (hs : IsSmoothPath univ u) :
    (bundle P).IsOneForm (ofPath u) := by
  refine ⟨fun q μ => ?_, fun q z hz => funext fun μ => ?_, fun q z μ => ?_,
    fun p q V ψ hl r hr hf μ => ?_⟩
  · cases μ using Fin.cases with
    | zero => exact (contDiffOn_split (hs q.2).1).congr fun z hz => (ofPath_apply u hz.1).1
    | succ k =>
      exact (contDiffOn_split ((hs q.2).2 k)).congr fun z hz => (ofPath_apply u hz.1).2 k
  · change ofPath u q z μ = 0
    by_cases h : z 0 ∈ window q.1
    · have hn : spaceProj z ∉ A.domain q.2 := fun hd => hz ⟨h, hd⟩
      cases μ using Fin.cases with
      | zero => exact ((ofPath_apply u h).1).trans ((hu _).1.2.1 _ _ hn)
      | succ k => exact ((ofPath_apply u h).2 k).trans (congrFun ((hu _).2.2.1 _ _ hn) k)
    · simp [ofPath, h]
  · by_cases h : z 0 ∈ window q.1
    · cases μ using Fin.cases with
      | zero => rw [(ofPath_apply u h).1]; exact (hu _).1.2.2.1 _ _
      | succ k => rw [(ofPath_apply u h).2]; exact (hu _).2.2.2.1 _ _ _
    · simp [ofPath, h, star_zero_end]
  · obtain ⟨φ, W, hW, hrW, hf', hφ, h0, hJ⟩ := slice_spec hl hr hf
    obtain ⟨a0, as⟩ := ofPath_apply u (hl.2.1 hr).1
    obtain ⟨b0, bs⟩ := ofPath_apply u (hl.2.2.1 hr).1
    change (∑ ν, jacobian ψ r ν μ • ofPath u q (ψ r) ν) *
        P.transition p.2 q.2 (spaceProj r) (spaceProj (ψ r)) = _ * ofPath u p r μ
    rw [hJ, Fin.sum_univ_succ, hφ]
    rw [hφ, h0] at b0 bs
    cases μ using Fin.cases with
    | zero =>
      have h := (hu (r 0)).1.2.2.2 _ _ _ _ hW _ hrW hf'
      simpa [blockOne, a0, b0, zero_smul_end, bundle, hφ] using h
    | succ k =>
      have h := (hu (r 0)).2.2.2.2 _ _ _ _ hW _ hrW hf' k
      simpa [blockOne, as, b0, bs, zero_smul_end, bundle, hφ] using h

/-! ### Functions and self-dual 2-forms -/

/-- Minus a function and twice the time part of a 2-form, as a path. -/
def targetPath : FrameZeroForm (atlas A) × FrameTwoForm (atlas A) →ₗ[ℝ] ℝ → FramePair A where
  toFun v t := (fun i x => (-1 : ℝ) • v.1 (none, i) (joinTime t x),
    fun i x k => (2 : ℝ) • v.2 (none, i) (joinTime t x) 0 k.succ)
  map_add' v v' := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun k => ?_)
    · change (-1 : ℝ) • (v.1 (none, i) (joinTime t x) + v'.1 (none, i) (joinTime t x)) =
        (-1 : ℝ) • v.1 (none, i) (joinTime t x) + (-1 : ℝ) • v'.1 (none, i) (joinTime t x)
      module
    · change (2 : ℝ) • (v.2 (none, i) (joinTime t x) 0 k.succ +
        v'.2 (none, i) (joinTime t x) 0 k.succ) = (2 : ℝ) • v.2 (none, i) (joinTime t x) 0 k.succ +
          (2 : ℝ) • v'.2 (none, i) (joinTime t x) 0 k.succ
      module
  map_smul' r v := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun k => ?_)
    · change (-1 : ℝ) • (r • v.1 (none, i) (joinTime t x)) =
        r • ((-1 : ℝ) • v.1 (none, i) (joinTime t x))
      module
    · change (2 : ℝ) • (r • v.2 (none, i) (joinTime t x) 0 k.succ) =
        r • ((2 : ℝ) • v.2 (none, i) (joinTime t x) 0 k.succ)
      module

/-- The alternating form on four coordinates with the time part `e` and the space part that makes
it self-dual. -/
def twoFromTime (G : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → End3) →ₗ[ℝ] Fin 4 → Fin 4 → End3 where
  toFun e μ ν := Fin.cases (Fin.cases 0 e ν)
    (fun k => Fin.cases (-e k) (fun l => ∑ d, spaceSign k l d • spaceFromTime G e d) ν) μ
  map_add' e f := by
    funext μ ν
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp [spaceFromTime, Fin.sum_univ_three] <;> module
  map_smul' r e := by
    funext μ ν
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp [spaceFromTime, Fin.sum_univ_three, smul_zero_end]
    module

/-- Its components. -/
theorem twoFromTime_spec (G : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → End3) :
    (∀ k : Fin 3, twoFromTime G e 0 k.succ = e k) ∧
      (∀ d : Fin 3, twoFromTime G e (d + 1).succ (d + 2).succ = spaceFromTime G e d) ∧
      ∀ μ ν, twoFromTime G e ν μ = -twoFromTime G e μ ν := by
  refine ⟨fun k => rfl, fun d => ?_, fun μ ν => ?_⟩
  · change ∑ c, spaceSign (d + 1) (d + 2) c • spaceFromTime G e c = _
    fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      norm_num [spaceSign, arrangementSign, Fin.sum_univ_three, zero_smul_end,
        show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
        show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
        show Fin.succ (2 : Fin 3) = 3 from rfl]
  · have hsgn : ∀ k l d, spaceSign l k d = -spaceSign k l d := by
      have : ∀ k l d : Fin 3, arrangementSign 0 l.succ k.succ d.succ =
          -arrangementSign 0 k.succ l.succ d.succ := by decide
      intro k l d
      rw [spaceSign, spaceSign, this k l d, Int.cast_neg]
    cases μ using Fin.cases with
    | zero => cases ν using Fin.cases <;> simp [twoFromTime]
    | succ k =>
      cases ν using Fin.cases with
      | zero => simp [twoFromTime]
      | succ l =>
        simp only [twoFromTime, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ, hsgn k l,
          neg_smul_end, Finset.sum_neg_distrib]

variable (g : BifoldMetric A)

open Classical in
/-- The function and the self-dual 2-form of a path. -/
def ofTarget : (ℝ → FramePair A) →ₗ[ℝ] FrameZeroForm (atlas A) × FrameTwoForm (atlas A) where
  toFun y := (fun q z => if z 0 ∈ window q.1 then (-1 : ℝ) • (y (z 0)).1 q.2 (spaceProj z) else 0,
    fun q z => if z 0 ∈ window q.1 then
      (2 : ℝ)⁻¹ • twoFromTime (g.gram q.2 (spaceProj z)) ((y (z 0)).2 q.2 (spaceProj z)) else 0)
  map_add' y y' := by
    refine Prod.ext (funext fun q => funext fun z => ?_) (funext fun q => funext fun z => ?_) <;>
      by_cases h : z 0 ∈ window q.1 <;> simp [h, smul_add]
    module
  map_smul' r y := by
    refine Prod.ext (funext fun q => funext fun z => ?_) (funext fun q => funext fun z => ?_) <;>
      by_cases h : z 0 ∈ window q.1 <;> simp [h, smul_comm _ r]
    all_goals first
      | exact (funext fun μ => funext fun ν => (smul_zero_end r).symm)
      | exact (smul_zero_end r).symm

variable {g}

/-- The function and the form of a path on a chart. -/
theorem ofTarget_apply (y : ℝ → FramePair A) {q : (atlas A).Index} {z : Coord 4}
    (hz : z 0 ∈ window q.1) :
    (ofTarget g y).1 q z = (-1 : ℝ) • (y (z 0)).1 q.2 (spaceProj z) ∧
      (ofTarget g y).2 q z = (2 : ℝ)⁻¹ •
        twoFromTime (g.gram q.2 (spaceProj z)) ((y (z 0)).2 q.2 (spaceProj z)) := by
  simp [ofTarget, hz]

/-- A path is that of its function and form. -/
@[simp] theorem targetPath_ofTarget (y : ℝ → FramePair A) : targetPath (ofTarget g y) = y := by
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun k => ?_)
  · change (-1 : ℝ) • (ofTarget g y).1 (none, i) (joinTime t x) = _
    rw [(ofTarget_apply y (q := (none, i)) (z := joinTime t x) trivial).1]
    simp only [spaceProj_joinTime, joinTime_time]
    module
  · change (2 : ℝ) • (ofTarget g y).2 (none, i) (joinTime t x) 0 k.succ = _
    rw [(ofTarget_apply y (q := (none, i)) (z := joinTime t x) trivial).2, Pi.smul_apply,
      Pi.smul_apply, (twoFromTime_spec _ _).1]
    simp [smul_smul]

/-- The form of a path is alternating, and self-dual for the product metric. -/
theorem ofTarget_selfDual (y : ℝ → FramePair A) {q : (atlas A).Index} {z : Coord 4}
    (hz : z ∈ (atlas A).domain q) :
    (∀ μ ν, (ofTarget g y).2 q z ν μ = -(ofTarget g y).2 q z μ ν) ∧
      ∀ μ ν, selfDualPart (metric g) (ofTarget g y).2 q z μ ν = (ofTarget g y).2 q z μ ν := by
  obtain ⟨-, e⟩ := ofTarget_apply (g := g) y hz.1
  obtain ⟨ht, hs, ha⟩ :=
    twoFromTime_spec (g.gram q.2 (spaceProj z)) ((y (z 0)).2 q.2 (spaceProj z))
  have hG := g.posDef_gram q.2 _ hz.2
  have hanti : ∀ μ ν, (ofTarget g y).2 q z ν μ = -(ofTarget g y).2 q z μ ν := fun μ ν => by
    simp only [e, Pi.smul_apply, ha μ ν, smul_neg_end]
  refine ⟨hanti, selfDual_of_space (g := metric g) (i := q) (z := z) rfl hG.1 hG.det_pos hanti
    fun d => ?_⟩
  simp only [e, Pi.smul_apply, hs, ht, spaceFromTime, Fin.sum_univ_three]
  module

/-- The determinant root of the Gram matrices of space is smooth, and so are the entries of their
adjugates. -/
theorem contDiffOn_gram_aux (i : A.Index) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (g.gram i x).det) (A.domain i) ∧
      ∀ a b, ContDiffOn ℝ ∞ (fun x => (g.gram i x).adjugate a b) (A.domain i) := by
  have h := g.contDiffOn_gram i
  refine ⟨?_, fun a b => ?_⟩
  · refine ContDiffOn.sqrt ?_ fun x hx => (g.posDef_gram i x hx).det_pos.ne'
    simp only [Matrix.det_fin_three]
    fun_prop
  · simp only [Matrix.adjugate_fin_three]
    fin_cases a <;> fin_cases b <;> simp <;> fun_prop

/-- The space components made from smooth time components are smooth. -/
theorem contDiffOn_spaceFromTime {q : (atlas A).Index} {e : Coord 4 → Fin 3 → End3}
    (he : ∀ c, ContDiffOn ℝ ∞ (fun z => e z c) ((atlas A).domain q)) (d : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => spaceFromTime (g.gram q.2 (spaceProj z)) (e z) d)
      ((atlas A).domain q) := by
  have hp : MapsTo spaceProj ((atlas A).domain q) (A.domain q.2) := fun _ hz => hz.2
  obtain ⟨hr, had⟩ := contDiffOn_gram_aux (g := g) q.2
  exact ((hr.comp spaceProj.contDiff.contDiffOn hp).inv fun z hz =>
      (Real.sqrt_pos.2 (g.posDef_gram q.2 _ hz.2).det_pos).ne').smul
    (ContDiffOn.sum fun c _ => ((had d c).comp spaceProj.contDiff.contDiffOn hp).smul (he c))

/-- The adjoint of a sum of endomorphisms. -/
theorem star_add_end3 (a b : End3) : star (a + b) = star a + star b :=
  map_add ContinuousLinearMap.adjoint a b

/-- The adjoint of a negative endomorphism. -/
theorem star_neg_end (a : End3) : star (-a) = -star a :=
  map_neg ContinuousLinearMap.adjoint a

/-- The product with a negative endomorphism on the left. -/
theorem neg_mul_end3 (a b : End3) : -a * b = -(a * b) :=
  ContinuousLinearMap.ext fun v => by simp

/-- The product with a negative endomorphism on the right. -/
theorem mul_neg_end (a b : End3) : a * -b = -(a * b) :=
  ContinuousLinearMap.ext fun v => by simp

/-- An endomorphism times a multiple is the multiple of the product. -/
theorem mul_smul_end3 (c : ℝ) (a b : End3) : a * (c • b) = c • (a * b) :=
  ContinuousLinearMap.ext fun v => by simp

/-- Multiples of multiples: a law of space and time components passes to the space components. -/
theorem mul_spaceFromTime {G : Matrix (Fin 3) (Fin 3) ℝ} {T : End3} {e f : Fin 3 → End3}
    (h : ∀ c, e c * T = T * f c) (d : Fin 3) :
    spaceFromTime G e d * T = T * spaceFromTime G f d := by
  simp only [spaceFromTime, Fin.sum_univ_three, GaugeAnalysis.smul_mul_end3, mul_smul_end3,
    add_mul, mul_add, h]

/-- The function and form of a smooth path of forms are a section and a 2-form. -/
theorem isForms_ofTarget (hA : A.IsOriented) {y : ℝ → FramePair A}
    (hy : ∀ t, P.IsZeroForm (y t).1 ∧ P.IsOneForm (y t).2) (hs : IsSmoothPath univ y) :
    (bundle P).IsZeroForm (ofTarget g y).1 ∧ (bundle P).IsTwoForm (ofTarget g y).2 := by
  have hout : ∀ q : (atlas A).Index, ∀ z ∉ (atlas A).domain q,
      (ofTarget g y).1 q z = 0 ∧ ∀ μ ν, (ofTarget g y).2 q z μ ν = 0 := fun q z hz => by
    by_cases h : z 0 ∈ window q.1
    · have hn : spaceProj z ∉ A.domain q.2 := fun hd => hz ⟨h, hd⟩
      obtain ⟨e1, e2⟩ := ofTarget_apply (g := g) y h
      have h1 : (y (z 0)).2 q.2 (spaceProj z) = 0 := (hy _).2.2.1 _ _ hn
      refine ⟨by rw [e1, (hy _).1.2.1 _ _ hn, smul_zero_end], fun μ ν => ?_⟩
      rw [e2, h1, map_zero]
      simp [smul_zero_end]
    · simp [ofTarget, h]
  have hanti : ∀ q z μ ν, (ofTarget g y).2 q z ν μ = -(ofTarget g y).2 q z μ ν := fun q z μ ν => by
    by_cases hz : z ∈ (atlas A).domain q
    · exact (ofTarget_selfDual y hz).1 μ ν
    · simp [(hout q z hz).2]
  have hstar : ∀ {r : ℝ} {a : End3}, star a = -a → star (r • a) = -(r • a) := fun {r a} h => by
    rw [star_smul, star_trivial, h, smul_neg_end]
  refine ⟨⟨fun q => ?_, fun q z hz => (hout q z hz).1, fun q z => ?_,
    fun p q V ψ hl r hr hf => ?_⟩, fun q μ ν => ?_,
    fun q z hz => funext fun μ => funext fun ν => (hout q z hz).2 μ ν, fun q z μ ν => ?_, hanti,
    fun p q V ψ hl r hr hf μ ν => ?_⟩
  · exact ((contDiffOn_split (hs q.2).1).const_smul (-1 : ℝ)).congr
      fun z hz => (ofTarget_apply y hz.1).1
  · by_cases hz : z ∈ (atlas A).domain q
    · rw [(ofTarget_apply y hz.1).1]
      exact hstar ((hy _).1.2.2.1 _ _)
    · rw [(hout q z hz).1, star_zero_end, neg_zero]
  · obtain ⟨φ, W, hW, hrW, hf', hφ, h0, -⟩ := slice_spec hl hr hf
    rw [(ofTarget_apply y (hl.2.1 hr).1).1, (ofTarget_apply y (hl.2.2.1 hr).1).1]
    change _ * P.transition p.2 q.2 (spaceProj r) (spaceProj (ψ r)) =
      P.transition p.2 q.2 (spaceProj r) (spaceProj (ψ r)) * _
    rw [hφ, h0, GaugeAnalysis.smul_mul_end3, mul_smul_end3,
      (hy (r 0)).1.2.2.2 _ _ _ _ hW _ hrW hf']
  · have ht : ∀ c : Fin 3, ContDiffOn ℝ ∞ (fun z : Coord 4 => (y (z 0)).2 q.2 (spaceProj z) c)
        ((atlas A).domain q) := fun c => contDiffOn_split ((hs q.2).2 c)
    have hsp := contDiffOn_spaceFromTime (g := g) (q := q) ht
    refine ContDiffOn.congr ?_ fun z hz => congrFun (congrFun (ofTarget_apply y hz.1).2 μ) ν
    simp only [Pi.smul_apply]
    refine ContDiffOn.const_smul _ ?_
    cases μ using Fin.cases with
    | zero =>
      cases ν using Fin.cases with
      | zero => exact contDiffOn_const.congr fun _ _ => rfl
      | succ k => exact ht k
    | succ k =>
      cases ν using Fin.cases with
      | zero => exact (ht k).neg
      | succ l => exact (ContDiffOn.sum (s := Finset.univ) fun d _ =>
          (hsp d).const_smul (spaceSign k l d)).congr fun _ _ => rfl
  · by_cases hz : z ∈ (atlas A).domain q
    · rw [congrFun (congrFun (ofTarget_apply y hz.1).2 μ) ν]
      refine hstar ?_
      have hT : ∀ c, star ((y (z 0)).2 q.2 (spaceProj z) c) = -(y (z 0)).2 q.2 (spaceProj z) c :=
        fun c => (hy _).2.2.2.1 _ _ c
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact star_zero_end.trans neg_zero.symm
        | succ k => exact hT k
      | succ k =>
        cases ν using Fin.cases with
        | zero => exact (star_neg_end _).trans (congrArg _ (hT k))
        | succ l =>
          have hadd : ∀ {a b : End3}, star a = -a → star b = -b → star (a + b) = -(a + b) :=
            fun {a b} ha hb => by rw [star_add_end3, ha, hb, neg_add]
          change star (∑ d, spaceSign k l d • spaceFromTime _ _ d) =
            -∑ d, spaceSign k l d • spaceFromTime _ _ d
          simp only [spaceFromTime, Fin.sum_univ_three]
          exact hadd
            (hadd (hstar (hstar (hadd (hadd (hstar (hT 0)) (hstar (hT 1))) (hstar (hT 2)))))
              (hstar (hstar (hadd (hadd (hstar (hT 0)) (hstar (hT 1))) (hstar (hT 2))))))
            (hstar (hstar (hadd (hadd (hstar (hT 0)) (hstar (hT 1))) (hstar (hT 2)))))
    · rw [(hout q z hz).2, star_zero_end, neg_zero]
  · obtain ⟨φ, W, hW, hrW, hf', hφ, h0, hJ⟩ := slice_spec hl hr hf
    set J := jacobian φ (spaceProj r) with hJdef
    set T := P.transition p.2 q.2 (spaceProj r) (φ (spaceProj r)) with hT
    set β := (ofTarget g y).2 p r with hβ
    set β' := (ofTarget g y).2 q (ψ r) with hβ'
    obtain ⟨ht, hsp, -⟩ := twoFromTime_spec (g.gram p.2 (spaceProj r))
      ((y (r 0)).2 p.2 (spaceProj r))
    obtain ⟨ht', hsp', -⟩ := twoFromTime_spec (g.gram q.2 (φ (spaceProj r)))
      ((y (r 0)).2 q.2 (φ (spaceProj r)))
    have eβ : β = (2 : ℝ)⁻¹ • twoFromTime (g.gram p.2 (spaceProj r))
        ((y (r 0)).2 p.2 (spaceProj r)) := (ofTarget_apply y (hl.2.1 hr).1).2
    have eβ' : β' = (2 : ℝ)⁻¹ • twoFromTime (g.gram q.2 (φ (spaceProj r)))
        ((y (r 0)).2 q.2 (φ (spaceProj r))) := by
      rw [hβ', (ofTarget_apply y (hl.2.2.1 hr).1).2, hφ, h0]
    have hlaw : ∀ k, (∑ a, J a k • (y (r 0)).2 q.2 (φ (spaceProj r)) a) * T =
        T * (y (r 0)).2 p.2 (spaceProj r) k := (hy (r 0)).2.2.2.2 _ _ _ _ hW _ hrW hf'
    let L : Fin 4 → Fin 4 → End3 := fun μ ν =>
      (∑ a, ∑ b, (blockOne J a μ * blockOne J b ν) • β' a b) * T - T * β μ ν
    suffices hL : L μ ν = 0 by
      have e : (bundle P).transition p q r (ψ r) = T := by rw [hT, ← hφ]; rfl
      rw [hJ, e]
      exact sub_eq_zero.1 hL
    refine alternating_eq_zero (fun a b => ?_) (fun k => ?_) (fun d => ?_) μ ν
    · have e1 : ∑ i, ∑ j, (blockOne J i b * blockOne J j a) • β' i j =
          -∑ i, ∑ j, (blockOne J i a * blockOne J j b) • β' i j := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hβ', hanti q (ψ r) i j, smul_neg_end, mul_comm]
      simp only [L, hβ, hanti p r a b, e1, neg_mul_end3, mul_neg_end]
      abel
    · have e : ∑ a, ∑ b, (blockOne J a 0 * blockOne J b k.succ) • β' a b =
          (2 : ℝ)⁻¹ • ∑ a, J a k • (y (r 0)).2 q.2 (φ (spaceProj r)) a := by
        simp [Fin.sum_univ_succ (n := 3), blockOne, eβ', ht', zero_smul_end, smul_zero_end,
          Finset.smul_sum,
          smul_comm _ (2 : ℝ)⁻¹]
      simp only [L, e, eβ, Pi.smul_apply, ht]
      rw [GaugeAnalysis.smul_mul_end3, mul_smul_end3, hlaw k, sub_self]
    · have hJd : 0 < J.det := hA _ _ _ _ hW _ hrW
      have key : ∑ a, ∑ b, (J a (d + 1) * J b (d + 2)) • β' a.succ b.succ =
          (2 : ℝ)⁻¹ • spaceFromTime (g.gram p.2 (spaceProj r))
            (fun k => ∑ a, J a k • (y (r 0)).2 q.2 (φ (spaceProj r)) a) d := by
        rw [pullback_space J (fun a b => β' a.succ b.succ) (fun a b => hanti q (ψ r) _ _) d,
          ← spaceFromTime_natural hJd (g.posDef_gram _ _ (hW.2.2.1 hrW)).det_pos
            (g.gram_lift _ _ _ _ hW _ hrW) ((y (r 0)).2 q.2 (φ (spaceProj r))) d]
        simp [eβ', hsp', Finset.smul_sum, smul_comm _ (2 : ℝ)⁻¹]
      have e : ∑ a, ∑ b, (blockOne J a (d + 1).succ * blockOne J b (d + 2).succ) • β' a b =
          ∑ a, ∑ b, (J a (d + 1) * J b (d + 2)) • β' a.succ b.succ := by
        simp [Fin.sum_univ_succ (n := 3), blockOne, zero_smul_end]
      simp only [L, e, key, eβ, Pi.smul_apply, hsp]
      rw [GaugeAnalysis.smul_mul_end3, mul_smul_end3, mul_spaceFromTime hlaw, sub_self]

end GaugeAnalysis.WebProductCylinder

end
