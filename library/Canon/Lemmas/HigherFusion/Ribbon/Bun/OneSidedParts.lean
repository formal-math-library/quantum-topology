import Canon.Lemmas.HigherFusion.Ribbon.Bun.FibreBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.OneSidedProducts

/-!
# One-sided parts of manifolds with walls

A set of points of a family of manifolds with walls is one-sided if near each of its points it is in
the walls, or it can be pushed off them.  The closed sides of the walls are such sets.  So a
function that is smooth on every one-sided set is smooth on either side of the walls.

## Main definitions

* `HigherFusion.FramedFamily.IsOneSided`

## Main results

* `HigherFusion.FramedFamily.isSmoothOnSides_of_contDiffOn`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

/-- The closed sides of the wall in a standard manifold with a wall. -/
theorem inter_mem_wallModels {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) (h0 : m.2.Nonempty) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    m.2 = {0} ∧ (m.1 ∩ {h | 0 ≤ ε * h}, {0}) ∈ wallModels ∧
      (m.1 ∩ {h | 0 ≤ ε * h} = {0} ∨ {h | 0 ≤ ε * h} ⊆ m.1) := by
  have h1 : {h : ℝ | 0 ≤ h} = Ici 0 := rfl
  have h2 : {h : ℝ | h ≤ 0} = Iic 0 := rfl
  have h3 : Ici (0 : ℝ) ∩ Iic 0 = {0} := by rw [Ici_inter_Iic, Icc_self]
  have h4 : Iic (0 : ℝ) ∩ Ici 0 = {0} := by rw [inter_comm, h3]
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact absurd h0 not_nonempty_empty
  all_goals rcases hε with rfl | rfl <;> simp [wallModels, h1, h2, h3, h4]

namespace FramedFamily

section

variable {Q : ParameterSpace} {W : FramedFamily Q} {C : Set Q.Point} {m : Set ℝ × Set ℝ}
  {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- Charts of a part of the manifolds that is given by heights. -/
theorem IsChartAt.inter {w : Q.Points W.dim} (h : W.IsChartAt C w m φ κ)
    {T : Set (Q.Points W.dim)} {m' : Set ℝ × Set ℝ} (hm' : m' ∈ wallModels)
    (hm : ∀ᶠ z in 𝓝 w, φ (Q.toVec z) 2 ∈ m'.1 → φ (Q.toVec z) 2 ∈ m.1)
    (hT : ∀ᶠ z in 𝓝 w, z ∈ W.space → (z ∈ T ↔ φ (Q.toVec z) 2 ∈ m'.1) ∧
      (z ∈ T → (z ∈ W.wall ↔ φ (Q.toVec z) 2 ∈ m'.2))) :
    (W.inter T).IsChartAt C w m' φ κ := by
  refine ⟨hm', h.contDiffAt, h.contDiffAt_symm, h.left_inv, ?_, ?_⟩
  · filter_upwards [h.mem_space, hm, hT] with z h1 h2 h3
    exact ⟨fun h => ⟨(h1.1 h.1).1, (h3 h.1).1.1 h.2, (h1.1 h.1).2.2⟩, fun h =>
      have hz := h1.2 ⟨h.1, h2 h.2.1, h.2.2⟩
      ⟨hz, (h3 hz).1.2 h.2.1⟩⟩
  · filter_upwards [h.mem_wall, hT] with z h1 h2
    exact ⟨fun h => ⟨⟨(h1.1 h.1).1, h.2⟩, ((h2 (h1.1 h.1).1).2 h.2).1 h.1⟩,
      fun h => ⟨((h2 h.1.1).2 h.1.2).2 h.2, h.1.2⟩⟩

/-- Near each of its points a set `S` of points of the family is in the walls, or it can be pushed
off them. -/
def IsOneSided (W : FramedFamily Q) (S : Set (Q.Points W.dim)) : Prop :=
  ∀ x ∈ S, (∀ᶠ y in 𝓝[S] x, y ∈ W.wall) ∨
    ∃ d : ((Fin W.dim → ℝ) × Q.Vec) × ℝ → Fin W.dim → ℝ,
      (∀ᶠ v in 𝓝 (Q.toVec x, 0), ContDiffAt ℝ ∞ d v) ∧
        ∀ᶠ z in 𝓝[S] x ×ˢ 𝓝[≥] (0 : ℝ), (d (Q.toVec z.1, z.2), z.1.2) ∈ W.space ∧
          (z.2 = 0 → d (Q.toVec z.1, z.2) = z.1.1) ∧
            ((d (Q.toVec z.1, z.2), z.1.2) ∈ W.wall → z.2 = 0)

/-- The closed sides of the walls can be pushed off them. -/
theorem isOneSided_of_isChartAt (h0 : m.2.Nonempty) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {S : Set (Q.Points W.dim)} (hS : ∀ w ∈ S, w ∈ W.space ∧ W.IsChartAt C w m φ κ ∧
      0 ≤ ε * φ (Q.toVec w) 2) : W.IsOneSided S := by
  intro x hx
  obtain ⟨hxW, h, hxε⟩ := hS x hx
  obtain ⟨hm, -, hs | hs⟩ := inter_mem_wallModels h.mem_wallModels h0 hε
  · refine .inl (eventually_nhdsWithin_iff.2 (h.mem_wall.mono fun y hy hyS => ?_))
    obtain ⟨hyW, h', hyε⟩ := hS y hyS
    exact hy.2 ⟨hyW, hm ▸ hs ▸ ⟨(h'.mem_space.self_of_nhds.1 hyW).2.1, hyε⟩⟩
  obtain ⟨hxC, -, hκ⟩ := h.mem_space.self_of_nhds.1 hxW
  let u : ((Fin W.dim → ℝ) × Q.Vec) × ℝ → (Fin 3 → ℝ) × Q.Vec := fun v =>
    (φ v.1 + (ε * v.2) • Pi.single 2 1, v.1.2)
  have hu : ∀ᶠ v in 𝓝 (Q.toVec x, (0 : ℝ)), ContDiffAt ℝ ∞ u v := by
    filter_upwards [h.contDiffAt.prod_inl_nhds 0] with v hv
    exact ((hv.comp v contDiffAt_fst).add (by fun_prop)).prodMk (by fun_prop)
  have hux : u (Q.toVec x, 0) = (φ (Q.toVec x), Q.vec x.2) := by simp [u, ParameterSpace.toVec]
  have hut : Tendsto u (𝓝 (Q.toVec x, 0)) (𝓝 (φ (Q.toVec x), Q.vec x.2)) :=
    hux ▸ hu.self_of_nhds.continuousAt.tendsto
  refine .inr ⟨fun v => κ (u v), ?_, ?_⟩
  · filter_upwards [hu, hut.eventually h.contDiffAt_symm] with v h1 h2 using h2.comp v h1
  · have h1 : Tendsto (fun z : Q.Points W.dim × ℝ => (Q.toVec z.1, z.2)) (𝓝[S] x ×ˢ 𝓝[≥] 0)
        (𝓝 (Q.toVec x, 0)) :=
      ((ParameterSpace.continuous_toVec.tendsto x).comp
        (tendsto_fst.mono_right nhdsWithin_le_nhds)).prodMk_nhds
          (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have h2 : Tendsto (fun z : Q.Points W.dim × ℝ => (κ (u (Q.toVec z.1, z.2)), z.1.2))
        (𝓝[S] x ×ˢ 𝓝[≥] 0) (𝓝 x) := by
      have h3 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp (hut.comp h1)
      rw [hκ] at h3
      exact h3.prodMk_nhds ((continuous_snd.tendsto x).comp
        (tendsto_fst.mono_right nhdsWithin_le_nhds))
    filter_upwards [(hut.comp h1).eventually h.left_inv, h2.eventually h.mem_space,
      h2.eventually h.mem_wall, prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin]
      with z h3 h4 h5 ⟨h6, h7⟩
    obtain ⟨h8, h9, h10⟩ := hS _ h6
    obtain ⟨h11, -, h12⟩ := h9.mem_space.self_of_nhds.1 h8
    have h7 : 0 ≤ z.2 := h7
    have e : φ (Q.toVec (κ (u (Q.toVec z.1, z.2)), z.1.2)) 2 = φ (Q.toVec z.1) 2 + ε * z.2 :=
      (congrFun h3 2).trans (by simp [u])
    have e' : ε * (φ (Q.toVec z.1) 2 + ε * z.2) = ε * φ (Q.toVec z.1) 2 + z.2 := by
      rcases hε with rfl | rfl <;> ring
    rw [e] at h4 h5
    refine ⟨h4.2 ⟨h11, hs ((add_nonneg h10 h7).trans_eq e'.symm),
      congrArg (fun y => κ (y, Q.vec z.1.2)) h3⟩, fun h => ?_, fun h => ?_⟩
    · simpa [u, h, ParameterSpace.toVec] using h12
    · have h13 := (h5.1 h).2
      rw [hm, mem_singleton_iff] at h13
      rw [h13, mul_zero] at e'
      linarith

end

variable {P : ParameterSpace} [FiniteDimensional ℝ P.Vec] {j : ℕ}
  {W : FramedFamily (P.prod (cube j))}

/-- **Functions that are smooth on one-sided sets are smooth on either side of the walls.** -/
theorem isSmoothOnSides_of_contDiffOn
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (hsub : W.wall ⊆ W.space)
    {O : Set (P.prod (cube j)).Point} (hO : IsOpen O) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : (P.prod (cube j)).Points W.dim → F}
    (hf : ∀ S ⊆ {w ∈ W.space | w.2 ∈ O}, W.IsOneSided S →
      ContDiffOn ℝ ∞ (fun v => f ((P.prod (cube j)).ofVec v)) ((P.prod (cube j)).ofVec ⁻¹' S)) :
    (P.prod (cube j)).IsSmoothOnSides f {w ∈ W.space | w.2 ∈ O} W.wall := by
  have key {T : Set ((P.prod (cube j)).Points W.dim)}
      (hT : ∀ w ∈ W.space ∩ T, ∃ m φ κ, (W.inter T).IsChartAt (overCube P j) w m φ κ)
      (hT' : W.IsOneSided {w ∈ W.space ∩ T | w.2 ∈ O}) :
      (P.prod (cube j)).IsSmoothOn f {w ∈ W.space ∩ T | w.2 ∈ O} :=
    isSmoothOn_of_isOpen (W := W.inter T) hT hO (hf _ (fun w hw => ⟨hw.1.1, hw.2⟩) hT')
  rintro x ⟨hx, hxO⟩
  obtain ⟨m, φ, κ, h⟩ := hW x hx
  have hφ {y m φ κ} (h : W.IsChartAt (overCube P j) y m φ κ) :
      ContinuousAt (fun z => φ ((P.prod (cube j)).toVec z) 2) y :=
    (continuous_apply 2).continuousAt.comp
      (h.contDiffAt.self_of_nhds.continuousAt.comp ParameterSpace.continuous_toVec.continuousAt)
  by_cases hxw : x ∈ W.wall
  · have h0 := (h.mem_wall.self_of_nhds.1 hxw).2
    let ε : Bool → ℝ := fun i => bif i then 1 else -1
    have hε (i : Bool) : ε i = 1 ∨ ε i = -1 := by cases i <;> simp [ε]
    have hm : m.2 = {0} := (inter_mem_wallModels h.mem_wallModels ⟨_, h0⟩ (hε true)).1
    have h0' {y} (h : W.IsChartAt (overCube P j) y m φ κ) (hy : y ∈ W.space) :
        y ∈ W.wall ↔ φ ((P.prod (cube j)).toVec y) 2 = 0 := by
      rw [h.mem_wall.self_of_nhds, hm, mem_singleton_iff, and_iff_right hy]
    let T (i : Bool) := {w | W.IsChartAt (overCube P j) w m φ κ ∧
      0 ≤ ε i * φ ((P.prod (cube j)).toVec w) 2}
    have h1 (i : Bool) : (P.prod (cube j)).IsSmoothOn f {w ∈ W.space ∩ T i | w.2 ∈ O} := by
      refine key (fun w hw => ⟨_, φ, κ, hw.2.1.inter (inter_mem_wallModels h.mem_wallModels
        ⟨_, h0⟩ (hε i)).2.1 (.of_forall fun z hz => hz.1) ?_⟩)
          (isOneSided_of_isChartAt ⟨_, h0⟩ (hε i) fun w hw => ⟨hw.1.1, hw.1.2⟩)
      filter_upwards [hw.2.1.eventually_isChartAt] with z hz hzW
      have h2 := (hz.mem_space.self_of_nhds.1 hzW).2.1
      exact ⟨⟨fun h => ⟨h2, h.2⟩, fun h => ⟨hz, h.2⟩⟩, fun _ => h0' hz hzW⟩
    have hT {y} (h : W.IsChartAt (overCube P j) y m φ κ) (hy : y ∈ W.wall) (i : Bool) :
        y ∈ W.space ∩ T i := ⟨hsub hy, h, by rw [(h0' h (hsub hy)).1 hy, mul_zero]⟩
    choose g hg hfg using fun i => h1 i x ⟨hT h hxw i, hxO⟩
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_le_nhds
      (eventually_all.2 fun i => eventually_nhdsWithin_iff.1 (hfg i)).eventually_nhds,
        nhdsWithin_le_nhds h.eventually_isChartAt.eventually_nhds, self_mem_nhdsWithin]
      with y h2 h3 hy
    have h4 := h3.self_of_nhds
    refine ⟨fun hyw i => h2.self_of_nhds i ⟨hT h4 hyw i, hy.2⟩, fun hyw => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < ε i * φ ((P.prod (cube j)).toVec y) 2 := by
      rcases lt_or_gt_of_ne fun h => hyw ((h0' h4 hy.1).2 h) with h | h
      exacts [⟨false, by simpa [ε] using h⟩, ⟨true, by simpa [ε] using h⟩]
    refine ⟨i, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (((hφ h4).const_mul (ε i)).eventually (lt_mem_nhds hi))] with z h5 h6 hz h7
    exact h5 i ⟨⟨hz.1, h6, h7.le⟩, hz.2⟩
  · have hoff {y m φ κ} (h : W.IsChartAt (overCube P j) y m φ κ) (hy : y ∈ W.space)
        (hyw : y ∉ W.wall) : ∀ᶠ z in 𝓝 y, φ ((P.prod (cube j)).toVec z) 2 ∈ m.1 \ m.2 :=
      (hφ h).eventually_mem ((isOpen_diff_of_mem_wallModels h.mem_wallModels).1.mem_nhds
        ⟨(h.mem_space.self_of_nhds.1 hy).2.1, fun h' =>
          hyw (h.mem_wall.self_of_nhds.2 ⟨hy, h'⟩)⟩)
    obtain ⟨g, hg, hfg⟩ := key (T := W.wallᶜ) (fun w hw => by
      obtain ⟨m, φ, κ, h⟩ := hW w hw.1
      have h1 := hoff h hw.1 hw.2
      refine ⟨_, φ, κ, h.inter (m' := (univ, ∅)) (.inl rfl) (h1.mono fun z hz _ => hz.1) ?_⟩
      filter_upwards [h1, h.mem_wall] with z hz hz' hzW
      exact ⟨iff_of_true (fun h => hz.2 (hz'.1 h).2) trivial, fun h => iff_of_false h id⟩)
        (fun y hy => .inr ⟨fun v => v.1.1, .of_forall fun v => by fun_prop, by
          filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with z hz
          exact ⟨hz.1.1.1, fun _ => rfl, fun h => absurd h hz.1.1.2⟩⟩) x ⟨⟨hx, hxw⟩, hxO⟩
    refine ⟨fun _ => g, fun _ => hg, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ W.space → y.2 ∈ O → f y = g ((P.prod (cube j)).toVec y) ∧
        y ∉ W.wall := by
      filter_upwards [eventually_nhdsWithin_iff.1 hfg, hoff h hx hxw, h.mem_wall]
        with y h1 h2 h3 hy hyO
      have h4 : y ∉ W.wall := fun h => h2.2 (h3.1 h).2
      exact ⟨h1 ⟨⟨hy, h4⟩, hyO⟩, h4⟩
    filter_upwards [nhdsWithin_le_nhds h1.eventually_nhds, self_mem_nhdsWithin] with y h2 hy
    refine ⟨fun h => absurd h (h2.self_of_nhds hy.1 hy.2).2, fun _ => ⟨true, ?_⟩⟩
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z h3 hz
      using (h3 hz.1 hz.2).1

end FramedFamily

end HigherFusion

end
