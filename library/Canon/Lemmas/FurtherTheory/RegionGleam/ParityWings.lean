/-
The two functions of the turning laws at a boundary point of the surface.
-/
import Canon.Lemmas.HandleCalculus.LineField.AxisTurn
import Canon.Lemmas.HandleCalculus.LineField.LineGerm
import Canon.Lemmas.FurtherTheory.RegionGleam.JoinNear
import Canon.Lemmas.FurtherTheory.RegionGleam.EdgeTransition

/-!
# The wings and the core

Near an interior point the functions of the turning laws of the two sides differ by a constant off
the polyhedron.  At a boundary point that constant is the difference of their values on the two
wings: at a general nearby point of the triple line the change of charts is a homogeneous map
across the line, and the turnings from the wings to a point near the sheet have equal excesses.

## Main results

* `FurtherTheory.RegionGleam.exists_axisFrame`: the coordinates at a point of a triple line.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_lawDiff`: the constant near an interior point.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_wing_difference`: its value at a boundary point.
-/

noncomputable section

open Set Metric Filter Topology Function Geometry Geometry.SimplicialComplex
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- At an edge point other than a vertex an exchange of coordinates shows the side coordinates as
those at a triple line along the second axis. -/
theorem exists_axisFrame {κ : Fin 3} {u : ℂ} (hu : sideFun κ u = 0) (hn : u ∉ sheetCore κ)
    (hv : κ = 2 → u ≠ 0) :
    ∃ (i : Fin 4 → Fin 4) (t : ℝ), Involutive i ∧ sheetPoint u ∘ i = t • ![0, 1, 0, 0] ∧
      ∀ᶠ q in 𝓝 (sheetPoint u), (∀ σ, sideCoord κ σ q = axisSideCoord σ (q ∘ i)) ∧
        (planeCoord q ∈ sheetCore κ ↔ 0 < q (i 0)) := by
  rcases (sideFun_eq_zero_iff _ _).1 hu with hκ | ⟨rfl, hre⟩ | ⟨rfl, hre, him⟩
  · exact absurd (Or.inl hκ) hn
  · have h0 : u.re = 0 := le_antisymm (not_lt.1 fun h' => hn (.inr (.inl ⟨rfl, h'⟩))) hre
    refine ⟨id, u.im, fun _ => rfl, ?_, Eventually.of_forall fun q => ⟨fun σ => ?_, ?_⟩⟩
    · ext j; fin_cases j <;> simp [sheetPoint, h0]
    · simp [sideCoord, axisSideCoord, sideFun, planeCoord]
    · simp [sheetCore, planeCoord]
  · rcases hre.eq_or_lt with h0 | h0
    · have h1 : 0 < u.im := him.lt_of_ne fun e => hv rfl (Complex.ext h0.symm e.symm)
      refine ⟨id, u.im, fun _ => rfl, ?_, ?_⟩
      · ext j; fin_cases j <;> simp [sheetPoint, ← h0]
      · filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually_lt_const
            (show sheetPoint u 0 < u.im / 2 by simp [sheetPoint, ← h0]; linarith),
          (continuous_apply (1 : Fin 4)).continuousAt.eventually_const_lt
            (show u.im / 2 < sheetPoint u 1 by simp [sheetPoint]; linarith)] with q ha hb
        have hle : q 0 ≤ q 1 := by linarith
        refine ⟨fun σ => by simp [sideCoord, axisSideCoord, sideFun, planeCoord, min_eq_left hle],
          ?_⟩
        simp [sheetCore, planeCoord]
        intro _
        linarith
    · have h1 : u.im = 0 := le_antisymm (not_lt.1 fun h' => hn (.inr (.inr ⟨rfl, h0, h'⟩))) him
      refine ⟨![1, 0, 2, 3], u.re, fun j => by fin_cases j <;> rfl, ?_, ?_⟩
      · ext j; fin_cases j <;> simp [sheetPoint, h1]
      · filter_upwards [(continuous_apply (1 : Fin 4)).continuousAt.eventually_lt_const
            (show sheetPoint u 1 < u.re / 2 by simp [sheetPoint, h1]; linarith),
          (continuous_apply (0 : Fin 4)).continuousAt.eventually_const_lt
            (show u.re / 2 < sheetPoint u 0 by simp [sheetPoint]; linarith)] with q ha hb
        have hle : q 1 ≤ q 0 := by linarith
        refine ⟨fun σ => by simp [sideCoord, axisSideCoord, sideFun, planeCoord, min_eq_right hle],
          ?_⟩
        simp [sheetCore, planeCoord]
        intro _
        linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {N N' : Set (Fin k → ℝ)}
  {v z : Fin k → ℝ} {U : Set E} {η m σ τ : ℝ} {Λ Λ' : E → ℝ}

namespace IsSheetChart

omit [DecidableEq E] in
/-- Near a point the map of the surface tends to the image within the manifold. -/
theorem tendsto_map (h : IsCutSurface X (regionAt X x₀) C f) (hXW : X ⊆ W.space)
    (hz : z ∈ C.space) : Tendsto f (𝓝[C.space] z) (𝓝[W.space] f z) :=
  tendsto_nhdsWithin_iff.2 ⟨h.continuousOn z hz,
    eventually_mem_nhdsWithin.mono fun _ hw => hXW (map_mem_of_mem_space h hw)⟩

/-- Points off the polyhedron come arbitrarily near an interior point. -/
theorem frequently_notMem (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hz : z ∈ N) (hzB : z ∉ (C.boundary 2).space) :
    ∃ᶠ e in 𝓝[W.space] f z, e ∉ X := by
  obtain ⟨-, hg, -, hn⟩ := hc.param_spec hz
  set u := sheetParam g f z
  have hcore : u ∈ sheetCore κ := not_not.1 fun hc' => hzB ((hc.mem_boundary_iff h hz).2 hc')
  refine frequently_iff.2 fun {U} hU => ?_
  have hlim : Tendsto (fun t : ℝ => (![u.re, u.im, t, 0] : Fin 4 → ℝ)) (𝓝[>] 0)
      (𝓝 (sheetPoint u)) := by
    refine (Continuous.tendsto' (continuous_pi fun i => ?_) 0 _ rfl).mono_left nhdsWithin_le_nhds
    fin_cases i <;> simp <;> fun_prop
  obtain ⟨t, ⟨hb, -, hU'⟩, ht⟩ := ((hlim.eventually_mem (hc.exists_coord_nhds hz hU)).and
    self_mem_nhdsWithin).exists
  refine ⟨_, hU', fun hX => ?_⟩
  obtain ⟨-, hm⟩ := (hc.patch.mem_iff _ (closedBall_zero_one_eq ▸ ball_subset_closedBall hb)).1 hX
  rcases hm with e | ⟨rfl, -, e⟩
  · change |t| = -sideFun κ u at e
    rw [sideFun_eq_zero_of_mem_sheetCore hcore, neg_zero, abs_eq_zero] at e
    exact (mem_Ioi.1 ht).ne' e
  · change |t| ≤ -2 * u.re at e
    rcases hcore with e' | ⟨e', -⟩ | ⟨-, e', -⟩
    · exact absurd e' (by decide)
    · exact absurd e' (by decide)
    · linarith [abs_nonneg t]

/-- **Near an interior point the functions of the two laws differ by a constant** off the
polyhedron. -/
theorem exists_lawDiff (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hz : z ∈ N) (hz' : z ∈ N') (hzB : z ∉ (C.boundary 2).space) (hU : U ∈ 𝓝[W.space] f z)
    (hl : TurnLaw g g' κ κ' 1 (η * 1) m U Λ) (hl' : TurnLaw g g' κ κ' (-1) (η * -1) m U Λ') :
    ∃ K : ℝ, ∀ᶠ e in 𝓝[W.space] f z, e ∉ X → Λ e - Λ' e = K := by
  obtain ⟨U', hU', hjoin⟩ := hc.exists_joined_off h hz hzB
    (inter_mem (inter_mem hU (inter_mem (hc.coreRegion_mem_nhds h hz hzB)
      (hc'.coreRegion_mem_nhds h hz' hzB)))
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hc.patch.isOpen.mem_nhds (hc.mem z hz).1.1))
        self_mem_nhdsWithin))
  obtain ⟨e₀, he₀X, he₀⟩ := ((hc.frequently_notMem h hz hzB).and_eventually hU').exists
  refine ⟨Λ e₀ - Λ' e₀, ?_⟩
  filter_upwards [hU'] with e he heX
  have hj := hjoin e₀ ⟨he₀, he₀X⟩ e ⟨he, heX⟩
  have hmem := hj.somePath_mem
  have hne : ∀ {σ : ℝ}, |σ| = 1 → ∀ t, sideValue g κ σ (hj.somePath t) ≠ 0 := fun hσ t =>
    hc.patch.sideValue_ne (hmem t).1.2 (hmem t).2 hσ
  have e1 := hl.turn _ hj.somePath.continuous fun t => ⟨(hmem t).1.1.1, hne abs_one t⟩
  have e2 := hl'.turn _ hj.somePath.continuous fun t => ⟨(hmem t).1.1.1, hne (by simp) t⟩
  have s1 : sideTurn g' κ' (η * 1) hj.somePath = sideTurn g' κ' (η * -1) hj.somePath :=
    sideTurn_congr fun t => by
      rw [sideValue_eq_normalCoord (hmem t).1.1.2.2, sideValue_eq_normalCoord (hmem t).1.1.2.2]
  have s2 : sideTurn g κ 1 hj.somePath = sideTurn g κ (-1) hj.somePath :=
    sideTurn_congr fun t => by
      rw [sideValue_eq_normalCoord (hmem t).1.1.2.1, sideValue_eq_normalCoord (hmem t).1.1.2.1]
  rw [s1, s2, Path.source, Path.target] at e1
  rw [Path.source, Path.target] at e2
  linarith

/-- The constant is the same over a connected part of the interior. -/
theorem lawDiff_of_isPreconnected (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hl : TurnLaw g g' κ κ' 1 (η * 1) m U Λ) (hl' : TurnLaw g g' κ κ' (-1) (η * -1) m U Λ')
    {S : Set (Fin k → ℝ)} (hS : IsPreconnected S)
    (hSsub : ∀ w ∈ S, w ∈ N ∧ w ∈ N' ∧ w ∉ (C.boundary 2).space ∧ U ∈ 𝓝[W.space] f w)
    {y : Fin k → ℝ} (hy : y ∈ S) (hz : z ∈ S) {K : ℝ}
    (hK : ∀ᶠ e in 𝓝[W.space] f y, e ∉ X → Λ e - Λ' e = K) :
    ∀ᶠ e in 𝓝[W.space] f z, e ∉ X → Λ e - Λ' e = K := by
  let P : (Fin k → ℝ) → ℝ → Prop := fun w K => ∀ᶠ e in 𝓝[W.space] f w, e ∉ X → Λ e - Λ' e = K
  have huniq : ∀ w ∈ S, ∀ K K', P w K → P w K' → K = K' := fun w hw K K' h1 h2 => by
    obtain ⟨e, he, h1', h2'⟩ :=
      ((hc.frequently_notMem h (hSsub w hw).1 (hSsub w hw).2.2.1).and_eventually (h1.and h2)).exists
    exact (h1' he).symm.trans (h2' he)
  suffices P y K ↔ P z K from this.1 hK
  refine hS.induction₂ (fun a b => P a K ↔ P b K) (fun w hw => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h1 => h1.symm) hy hz
  obtain ⟨hwN, hwN', hwB, hwU⟩ := hSsub w hw
  obtain ⟨K₀, hK₀⟩ := hc.exists_lawDiff hc' h hwN hwN' hwB hwU hl hl'
  have hSC : S ⊆ C.space := fun x hx => hc.subset (hSsub x hx).1
  filter_upwards [((tendsto_map h hc.patch.subset (hc.subset hwN)).mono_left
      (nhdsWithin_mono w hSC)).eventually (eventually_eventually_nhdsWithin.2 hK₀),
    self_mem_nhdsWithin] with w' hw' hw'S
  constructor <;> intro hP
  · rwa [huniq w hw K K₀ hP hK₀]
  · rwa [huniq w' hw'S K K₀ hP hw']

/-- Along a wing the function of a law is constant. -/
theorem law_eq_of_joined (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (hUO : U ⊆ O ∩ O' ∩ W.space)
    (hl : TurnLaw g g' κ κ' σ τ m U Λ) {e e' : E}
    (hj : JoinedIn {x | x ∈ U ∧ x ∈ X ∧ x ∈ O ∧ sideValue g κ σ x ≠ 0} e e') : Λ e' = Λ e := by
  have hmem := hj.somePath_mem
  have him : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} (σ : ℝ), IsSidePatch ω X g κ O →
      ∀ x ∈ O ∩ W.space, x ∈ X → (sideValue g κ σ x).im = 0 := fun σ hp x hx hxX => by
    obtain ⟨hgx, -, hxc⟩ := hp.coord_spec hx
    exact ((hp.mem_iff _ hxc).1 (hgx.symm ▸ hxX)).1
  have hOW : ∀ t, hj.somePath t ∈ O ∩ W.space ∧ hj.somePath t ∈ O' ∩ W.space := fun t =>
    ⟨⟨(hUO (hmem t).1).1.1, (hUO (hmem t).1).2⟩, (hUO (hmem t).1).1.2, (hUO (hmem t).1).2⟩
  simpa using hl.eq_of_real hj.somePath.continuous (fun t => ⟨(hmem t).1, (hmem t).2.2.2⟩)
    ((hc.patch.continuousOn_sideValue σ).comp_continuous hj.somePath.continuous
      fun t => (hOW t).1)
    ((hc'.patch.continuousOn_sideValue τ).comp_continuous hj.somePath.continuous
      fun t => (hOW t).2)
    (fun t => him σ hc.patch _ (hOW t).1 (hmem t).2.1)
    fun t => him τ hc'.patch _ (hOW t).2 (hmem t).2.1

/-- **The constant at a boundary point.**  Near it the functions of the two laws differ, off the
polyhedron over the interior, by the difference of their values at any points of the two wings. -/
theorem exists_wing_difference (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hv : v ∈ N) (hv' : v ∈ N') (hvB : v ∈ (C.boundary 2).space) (hη : η = 1 ∨ η = -1)
    (hmatch : SidesMatch g g' κ κ' (sheetParam g f v) η) (hUO : U ⊆ O ∩ O' ∩ W.space)
    (hU : U ∈ 𝓝[W.space] f v) (hl : TurnLaw g g' κ κ' 1 (η * 1) m U Λ)
    (hl' : TurnLaw g g' κ κ' (-1) (η * -1) m U Λ') :
    ∃ M ∈ 𝓝[C.space] v, ∃ V ∈ 𝓝[W.space] f v, ∀ z ∈ M, z ∉ (C.boundary 2).space →
      ∀ a ∈ V ∩ X, ∀ b ∈ V ∩ X, sideValue g κ 1 a ≠ 0 → sideValue g κ (-1) b ≠ 0 →
        ∀ᶠ e in 𝓝[W.space] f z, e ∉ X → Λ e - Λ' e = Λ a - Λ' b := by
  classical
  have hvC : v ∈ C.space := hc.subset hv
  set e₁ : Fin 4 → ℝ := ![0, 1, 0, 0] with he₁
  -- the interior near the point
  have hM₁ : ∀ᶠ w in 𝓝[C.space] v, w ∈ N ∧ w ∈ N' ∧ U ∈ 𝓝[W.space] f w :=
    Eventually.and (hc.mem_nhds v hv) (Eventually.and (hc'.mem_nhds v hv')
      ((tendsto_map h hc.patch.subset hvC).eventually (eventually_eventually_nhdsWithin.2 hU)))
  obtain ⟨G, hG, hvG, hGsub⟩ := mem_nhdsWithin.1 hM₁
  obtain ⟨U₀, hU₀, hvU₀, hU₀G, hconn⟩ :=
    exists_nhds_isPreconnected_interior h.manifold hvB (hG.mem_nhds hvG)
  set M := C.space ∩ U₀
  have hM : M ∈ 𝓝[C.space] v := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hU₀.mem_nhds hvU₀))
  have hMN : ∀ w ∈ M, w ∈ N ∧ w ∈ N' ∧ U ∈ 𝓝[W.space] f w := fun w hw =>
    hGsub ⟨hU₀G hw.2, hw.1⟩
  -- the wings
  obtain ⟨V₁, hV₁, hjoin⟩ := hc.exists_joined_wing h hv hvB hU abs_one
  obtain ⟨V₂, hV₂, hjoin'⟩ := hc.exists_joined_wing h hv hvB hU (σ := -1) (by norm_num)
  refine ⟨M, hM, V₁ ∩ V₂, inter_mem hV₁ hV₂, fun z hz hzB a ha b hb ha0 hb0 => ?_⟩
  -- a general point of the triple line near the point
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hv hM
  obtain ⟨hm, -⟩ := hc.transition_param hc' hv hv'
  set u := sheetParam g f v
  have hQ : ∀ᶠ q in 𝓝 (sheetPoint u), q ∈ overlap g O O' ∧ (g q ∈ U ∧ g q ∈ V₁ ∩ V₂) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (sideCoord κ σ q = 0 ↔ sideCoord κ' (η * σ) (sideTransition g g' q) = 0)) ∧
      planeCoord q ∈ ball u r := by
    filter_upwards [(hc.patch.isOpen_overlap hc'.patch).mem_nhds hm,
      hc.exists_coord_nhds hv (inter_mem hU (inter_mem hV₁ hV₂)), hmatch 1 abs_one,
      hmatch (-1) (by norm_num), continuous_planeCoord.continuousAt.preimage_mem_nhds
        (by rw [planeCoord_sheetPoint]; exact ball_mem_nhds _ hr)] with q h1 h2 h3 h4 h5
    refine ⟨h1, ⟨h2.2.2.1, h2.2.2.2⟩, ?_, h5⟩
    rintro σ (rfl | rfl) <;> assumption
  obtain ⟨Q, hQsub, hQo, huQ⟩ := _root_.mem_nhds_iff.1 hQ
  have hu0 := (hc.param_spec hv).2.2.1
  have hun := (hc.mem_boundary_iff h hv).1 hvB
  obtain ⟨u₁, hu₁Q, hu₁0, hu₁n, hu₁v⟩ : ∃ u₁ : ℂ, sheetPoint u₁ ∈ Q ∧ sideFun κ u₁ = 0 ∧
      u₁ ∉ sheetCore κ ∧ (κ = 2 → u₁ ≠ 0) := by
    by_cases hcor : κ = 2 → u ≠ 0
    · exact ⟨u, huQ, hu0, hun, hcor⟩
    obtain ⟨rfl, hz0⟩ := Classical.not_imp.1 hcor
    have hi0 : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((0 : ℝ), t))).congr
          fun t => by apply Complex.ext <;> simp
    have hlim : Tendsto (fun t : ℝ => sheetPoint (⟨0, t⟩ : ℂ)) (𝓝[>] 0) (𝓝 (sheetPoint u)) := by
      refine ((continuous_sheetPoint.comp hi0).tendsto' 0 (sheetPoint u) ?_).mono_left
        nhdsWithin_le_nhds
      rw [not_ne_iff.1 hz0]
      rfl
    obtain ⟨t, ht, ht0⟩ :=
      ((hlim.eventually_mem (hQo.mem_nhds huQ)).and (eventually_mem_nhdsWithin :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
    replace ht0 : 0 < t := ht0
    exact ⟨⟨0, t⟩, ht, by simp [sideFun, ht0.le], by simp [sheetCore],
      fun _ e => ht0.ne' (congrArg Complex.im e)⟩
  obtain ⟨y, ⟨hyN, hyM⟩, hyu⟩ := hcov u₁ (by simpa using (hQsub hu₁Q).2.2.2) hu₁0
  have hyN' := (hMN y hyM).2.1
  have hyB : y ∈ (C.boundary 2).space := (hc.mem_boundary_iff h hyN).2 (hyu ▸ hu₁n)
  obtain ⟨hmy, hey⟩ := hc.transition_param hc' hyN hyN'
  -- the frames of the two charts there
  obtain ⟨i, t, hi, hit, hframe⟩ := exists_axisFrame hu₁0 hu₁n hu₁v
  obtain ⟨i', t', hi', -, hframe'⟩ := exists_axisFrame (hc'.param_spec hyN').2.2.1
    ((hc'.mem_boundary_iff h hyN').1 hyB) fun e1 e2 => by
      obtain ⟨e3, e4⟩ := hc'.corner_of_corner hc h hyN' hyN e1 e2
      exact hu₁v e3 (hyu ▸ e4)
  have hinv : ∀ {j : Fin 4 → Fin 4}, Involutive j → ∀ q : Fin 4 → ℝ, (q ∘ j) ∘ j = q :=
    fun hj q => funext fun l => congrArg q (hj l)
  have hcube : ∀ {j : Fin 4 → Fin 4} {q : Fin 4 → ℝ}, q ∈ Icc (-1 : Fin 4 → ℝ) 1 →
      q ∘ j ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun {j q} hq => ⟨fun l => hq.1 (j l), fun l => hq.2 (j l)⟩
  have hnorm : ∀ {j : Fin 4 → Fin 4} (q : Fin 4 → ℝ), ‖q ∘ j‖ ≤ ‖q‖ := fun q =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun l => norm_le_pi_norm q _
  have hPL : ∀ {g : (Fin 4 → ℝ) → E} {j : Fin 4 → Fin 4}, Involutive j →
      IsPLEmbeddingOn (Icc (-1) 1) g → IsPLEmbeddingOn (Icc (-1) 1) fun q => g (q ∘ j) :=
    fun {g j} hj hg => hg.comp (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _)
      (LinearMap.funLeft ℝ ℝ j).toAffineMap fun a _ b _ e => by
        rw [← hinv hj a, ← hinv hj b]
        exact congrArg (· ∘ j) (e : a ∘ j = b ∘ j)) fun q hq => hcube hq
  have hev : ∀ᶠ q in 𝓝 (sheetPoint u₁), q ∈ Q ∧
      ((∀ σ, sideCoord κ σ q = axisSideCoord σ (q ∘ i)) ∧
        (planeCoord q ∈ sheetCore κ ↔ 0 < q (i 0))) ∧
      ((∀ σ, sideCoord κ' σ (sideTransition g g' q) =
          axisSideCoord σ (sideTransition g g' q ∘ i')) ∧
        (planeCoord (sideTransition g g' q) ∈ sheetCore κ' ↔
          0 < sideTransition g g' q (i' 0))) := by
    rw [← hyu] at hframe hu₁Q ⊢
    exact (hQo.eventually_mem hu₁Q).and (hframe.and
      (hc.patch.eventually_comp hc'.patch hmy (hey ▸ hframe')))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hB : ∀ p : Fin 4 → ℝ, ‖p - t • e₁‖ < δ →
      (p ∘ i ∈ overlap g O O' ∧ p ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
        g (p ∘ i) ∈ U ∧ g (p ∘ i) ∈ V₁ ∩ V₂ ∧ planeCoord (p ∘ i) ∈ ball u r) ∧
      (∀ σ, sideCoord κ σ (p ∘ i) = axisSideCoord σ p) ∧
      (planeCoord (p ∘ i) ∈ sheetCore κ ↔ 0 < p 0) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (sideCoord κ σ (p ∘ i) = 0 ↔ sideCoord κ' (η * σ) (sideTransition g g' (p ∘ i)) = 0)) ∧
      (∀ σ, sideCoord κ' σ (sideTransition g g' (p ∘ i)) =
        axisSideCoord σ (sideTransition g g' (p ∘ i) ∘ i')) ∧
      (planeCoord (sideTransition g g' (p ∘ i)) ∈ sheetCore κ' ↔
        0 < sideTransition g g' (p ∘ i) (i' 0)) := fun p hp => by
    have hd : dist (p ∘ i) (sheetPoint u₁) < δ := by
      rw [dist_eq_norm, show sheetPoint u₁ = (t • e₁) ∘ i by rw [← hit, hinv hi]]
      exact lt_of_le_of_lt (hnorm (j := i) (p - t • e₁)) hp
    obtain ⟨hq, ⟨f1, f2⟩, f3, f4⟩ := hball hd
    obtain ⟨ho, ⟨hqU, hqV⟩, hz', hqr⟩ := hQsub hq
    refine ⟨⟨ho, ?_, hqU, hqV, hqr⟩, fun σ => (f1 σ).trans (by rw [hinv hi]), ?_, hz', f3, f4⟩
    · have := hcube (j := i) (mem_cube_of_mem_overlap ho)
      rwa [hinv hi] at this
    · rw [f2, comp_apply, hi]
  have he₁n : ∀ τ : ℝ, ‖τ • e₁‖ = |τ| := fun τ => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg τ)).2 fun l => ?_) ?_
    · fin_cases l <;> simp [e₁]
    · simpa [e₁] using norm_le_pi_norm (τ • e₁) 1
  have hτ : ∀ {τ : ℝ}, |τ - t| < δ → ‖τ • e₁ - t • e₁‖ < δ := fun h' => by
    rwa [← sub_smul, he₁n]
  -- the germ of the change of charts
  have hin : ∀ τ ∈ Ioo (t - δ / 2) (t + δ / 2), ∀ᶠ p in 𝓝 (τ • e₁),
      p ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g (p ∘ i) ∈ (fun q => g' (q ∘ i')) '' Icc (-1) 1 := by
    intro τ hτI
    have h1 : |τ - t| < δ := abs_lt.2 ⟨by linarith [hτI.1], by linarith [hτI.2]⟩
    filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).norm)
      continuous_const).mem_nhds (hτ h1)] with p hp
    obtain ⟨⟨ho, hpc, -⟩, -⟩ := hB p hp
    obtain ⟨h1, h2, -, -⟩ := hc.patch.transition_spec hc'.patch ho
    exact ⟨hpc, sideTransition g g' (p ∘ i) ∘ i', hcube (mem_cube_of_mem_overlap h2),
      by simp only [hinv hi', h1]⟩
  have hline : ∀ τ ∈ Ioo (t - δ / 2) (t + δ / 2), ∃ τ' : ℝ, τ' • e₁ ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      g' ((τ' • e₁) ∘ i') = g ((τ • e₁) ∘ i) := by
    intro τ hτI
    have h1 : |τ - t| < δ := abs_lt.2 ⟨by linarith [hτI.1], by linarith [hτI.2]⟩
    obtain ⟨⟨ho, -, -, -, hqr⟩, f1, f2, -, f3, f4⟩ := hB _ (hτ h1)
    set q := (τ • e₁) ∘ i
    have hz1 : sideCoord κ 1 q = 0 ∧ sideCoord κ (-1) q = 0 := by
      constructor <;> rw [f1] <;> simp [axisSideCoord, e₁, Complex.ext_iff]
    have hS : InSheet κ q := by
      obtain ⟨a1, a3⟩ := sideCoord_eq_zero_iff.1 hz1.1
      obtain ⟨a2, -⟩ := sideCoord_eq_zero_iff.1 hz1.2
      exact ⟨by linarith, a3, by linarith⟩
    obtain ⟨w, ⟨hwN, hwM⟩, hwu⟩ := hcov _ hqr hS.2.2
    have hwB : w ∈ (C.boundary 2).space :=
      (hc.mem_boundary_iff h hwN).2 (by rw [hwu, f2]; simp [e₁])
    obtain ⟨hwo, hwe⟩ := hc.transition_param hc' hwN (hMN w hwM).2.1
    rw [hwu, ← hS.eq_sheetPoint] at hwe hwo
    set p' := sideTransition g g' q ∘ i' with hp'
    have hn0 : ¬0 < p' 0 := fun h0 => (hc'.mem_boundary_iff h (hMN w hwM).2.1).1 hwB <| by
      have := f4.2 h0
      rwa [hwe, planeCoord_sheetPoint] at this
    have hz' : ∀ σ, axisSideCoord σ p' = 0 := fun σ => by
      rw [hp', ← f3 σ, hwe]
      exact (inSheet_sheetPoint (hc'.param_spec (hMN w hwM).2.1).2.2.1).sideCoord_eq_zero σ
    have k1 := hz' 1
    have k2 := hz' (-1)
    simp [axisSideCoord, Complex.ext_iff, min_eq_right (not_lt.1 hn0)] at k1 k2
    have hp'e : p' = p' 1 • e₁ := by
      ext l
      fin_cases l <;> simp [e₁] <;> linarith [k1.1, k1.2, k2]
    obtain ⟨g1, g2, -, -⟩ := hc.patch.transition_spec hc'.patch ho
    refine ⟨p' 1, ?_, ?_⟩
    · rw [← hp'e]; exact hcube (mem_cube_of_mem_overlap g2)
    · show g' ((p' 1 • e₁) ∘ i') = g q
      rw [← hp'e, hp', hinv hi', g1]
  obtain ⟨t₀, ht₀, ρ, hρ, τ₀, c, Y, hc0, hYc, hYi, hYh, -, hgerm⟩ :=
    exists_line_germ (g := fun q => g' (q ∘ i')) (h := fun q => g (q ∘ i))
      (hPL hi' hc'.patch.isPositive.1) (hPL hi hc.patch.isPositive.1)
      (e := e₁) (fun e => by simpa [e₁] using congrFun e 1)
      (a := t - δ / 2) (b := t + δ / 2) (by linarith) hin hline
  set ρ' := min (ρ / 2) (δ / 4)
  have hρ' : 0 < ρ' := lt_min (half_pos hρ) (by linarith)
  have hsub : closedBall (0 : Fin 4 → ℝ) ρ' ⊆ closedBall 0 ρ :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hρ.le))
  have hnear : ∀ p ∈ closedBall (0 : Fin 4 → ℝ) ρ', ‖(t₀ • e₁ + p) - t • e₁‖ < δ := fun p hp => by
    rw [show t₀ • e₁ + p - t • e₁ = (t₀ - t) • e₁ + p by module]
    refine (norm_add_le _ _).trans_lt ?_
    rw [he₁n]
    have : |t₀ - t| < δ / 2 := abs_lt.2 ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    linarith [mem_closedBall_zero_iff.1 hp, min_le_right (ρ / 2) (δ / 4)]
  have hZ : ∀ p ∈ closedBall (0 : Fin 4 → ℝ) ρ',
      sideTransition g g' ((t₀ • e₁ + p) ∘ i) ∘ i' = τ₀ • e₁ + Y p := fun p hp => by
    obtain ⟨-, hc1, he⟩ := hgerm 0 (by simpa using hρ.le) p (hsub hp)
    simp only [add_zero, mul_zero] at hc1 he
    rw [sideTransition, he, hc'.patch.coord_apply (hcube hc1), hinv hi']
  have hax : ∀ (σ s : ℝ) (p : Fin 4 → ℝ), axisSideCoord σ (s • e₁ + p) = axisSideCoord σ p :=
    fun σ s p => by simp [axisSideCoord, e₁]
  have hYe : ∀ p k, p ∈ closedBall (0 : Fin 4 → ℝ) ρ' →
      p + k • e₁ ∈ closedBall (0 : Fin 4 → ℝ) ρ' → Y (p + k • e₁) = Y p + (c * k) • e₁ := by
    intro p k hp hpk
    have hk : |k| ≤ ρ := by
      rw [← he₁n, show k • e₁ = (p + k • e₁) - p by abel]
      refine (norm_sub_le _ _).trans ?_
      linarith [mem_closedBall_zero_iff.1 hp, mem_closedBall_zero_iff.1 hpk,
        min_le_left (ρ / 2) (δ / 4)]
    obtain ⟨-, hc1, he⟩ := hgerm k hk p (hsub hp)
    obtain ⟨-, hc2, he'⟩ := hgerm 0 (by simpa using hρ.le) _ (hsub hpk)
    rw [show (t₀ + k) • e₁ + p = (t₀ + 0) • e₁ + (p + k • e₁) by module] at he
    have := (hPL hi' hc'.patch.isPositive.1).1 hc2 hc1 (he'.symm.trans he)
    rw [show (τ₀ + c * k) • e₁ + Y p = (τ₀ + c * 0) • e₁ + (Y p + (c * k) • e₁) by module] at this
    exact add_left_cancel this
  have hside : ∀ p ∈ closedBall (0 : Fin 4 → ℝ) ρ', ∀ σ,
      sideValue g κ σ (g ((t₀ • e₁ + p) ∘ i)) = axisSideCoord σ p ∧
        sideValue g' κ' σ (g ((t₀ • e₁ + p) ∘ i)) = axisSideCoord σ (Y p) := fun p hp σ => by
    obtain ⟨⟨ho, -⟩, f1, -, -, f3, -⟩ := hB _ (hnear p hp)
    refine ⟨?_, ?_⟩
    · rw [sideValue, hc.patch.coord_apply (mem_cube_of_mem_overlap ho), f1, hax]
    · rw [show sideValue g' κ' σ (g ((t₀ • e₁ + p) ∘ i)) =
        sideCoord κ' σ (sideTransition g g' ((t₀ • e₁ + p) ∘ i)) from rfl, f3, hZ p hp, hax]
  obtain ⟨mY, ⟨θ, hθc, hθ01, hθm, hθ1, hθ2⟩, hfar⟩ :=
    exists_axis_turn hc0 hρ' hη (hYc.mono hsub) (hYi.mono hsub) (fun p hp => hYh p (hsub hp)) hYe
      fun p hp σ hσ => by
        obtain ⟨-, f1, -, f2, f3, -⟩ := hB _ (hnear p hp)
        rw [← hax σ t₀ p, ← f1, f2 σ hσ, f3, hZ p hp, hax]
  -- turnings of curves across the line
  let γ : (unitInterval → Fin 4 → ℝ) → unitInterval → E := fun α s =>
    g ((t₀ • e₁ + α s) ∘ i)
  have hγc : ∀ {α : unitInterval → Fin 4 → ℝ}, Continuous α → (∀ s, α s ∈ closedBall 0 ρ') →
      Continuous (γ α) := fun {α} hα hm =>
    hc.patch.isPositive.1.continuousOn.comp_continuous
      (continuous_pi fun l => (continuous_apply (i l)).comp (continuous_const.add hα))
      fun s => mem_cube_of_mem_overlap (hB _ (hnear _ (hm s))).1.1
  have hlaw : ∀ {σ : ℝ} {L : E → ℝ}, TurnLaw g g' κ κ' σ (η * σ) m U L →
      ∀ {α : unitInterval → Fin 4 → ℝ}, Continuous α →
      (∀ s, α s ∈ closedBall 0 ρ' ∧ axisSideCoord σ (α s) ≠ 0) →
      axisSideTurn (η * σ) (fun s => Y (α s)) =
        m * axisSideTurn σ α + (L (γ α 1) - L (γ α 0)) := by
    intro σ L hL α hα hm
    have h := hL.turn (γ α) (hγc hα fun s => (hm s).1) fun s =>
      ⟨(hB _ (hnear _ (hm s).1)).1.2.2.1, by
        show sideValue g κ σ (g _) ≠ 0
        rw [(hside _ (hm s).1 σ).1]; exact (hm s).2⟩
    have e1 : sideTurn g' κ' (η * σ) (γ α) = axisSideTurn (η * σ) fun s => Y (α s) := by
      simp only [sideTurn, axisSideTurn, γ, (hside _ (hm _).1 _).2]
    have e2 : sideTurn g κ σ (γ α) = axisSideTurn σ α := by
      simp only [sideTurn, axisSideTurn, γ, (hside _ (hm _).1 _).1]
    rwa [e1, e2] at h
  have hmY : (mY : ℝ) = m := by
    have h1 := hlaw hl hθc hθm
    rw [mul_one, hθ2, hθ1, show γ θ 1 = γ θ 0 by simp only [γ, hθ01], sub_self, add_zero] at h1
    exact mul_right_cancel₀ (by positivity) h1
  -- the point of the sheet far out
  set pfar : Fin 4 → ℝ := ρ' • ![1, 0, 0, 0] with hpfar
  have hpfarm : pfar ∈ closedBall (0 : Fin 4 → ℝ) ρ' := by
    rw [mem_closedBall_zero_iff, hpfar, norm_smul, Real.norm_of_nonneg hρ'.le]
    refine mul_le_of_le_one_right hρ'.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_)
    fin_cases l <;> simp
  obtain ⟨⟨hofar, -, -, -, hrfar⟩, f1, f2, -⟩ := hB _ (hnear pfar hpfarm)
  set qfar := (t₀ • e₁ + pfar) ∘ i
  have hcore : planeCoord qfar ∈ sheetCore κ := f2.2 (by simp [pfar, e₁, hρ'])
  have hSfar : qfar = sheetPoint (planeCoord qfar) := by
    have k := f1 0
    simp [axisSideCoord, sideCoord, Complex.ext_iff, pfar, e₁] at k
    refine InSheet.eq_sheetPoint (κ := κ) ⟨k.1, k.2, sideFun_eq_zero_of_mem_sheetCore hcore⟩
  obtain ⟨w, ⟨hwN, hwM⟩, hwu⟩ := hcov _ hrfar (sideFun_eq_zero_of_mem_sheetCore hcore)
  have hwB : w ∉ (C.boundary 2).space := fun hb' =>
    (hc.mem_boundary_iff h hwN).1 hb' (hwu ▸ hcore)
  obtain ⟨K, hK⟩ := hc.exists_lawDiff hc' h hwN (hMN w hwM).2.1 hwB (hMN w hwM).2.2 hl hl'
  have hlim : Tendsto (fun R : ℝ => g ((t₀ • e₁ + ρ' • axisStereoInv R) ∘ i)) atTop
      (𝓝[W.space] f w) := by
    have hfw : g qfar = f w := by rw [hSfar, ← hwu]; exact (hc.param_spec hwN).2.1
    have hm' : ∀ R : ℝ, ρ' • axisStereoInv R ∈ closedBall (0 : Fin 4 → ℝ) ρ' := fun R => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'.le]
      exact mul_le_of_le_one_right hρ'.le (norm_axisStereoInv_le _)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun R => (hUO
      (hB _ (hnear _ (hm' R))).1.2.2.1).2⟩
    rw [← hfw]
    refine (hc.patch.isPositive.1.continuousOn qfar (mem_cube_of_mem_overlap hofar)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun R =>
        mem_cube_of_mem_overlap (hB _ (hnear _ (hm' R))).1.1⟩)
    exact ((continuous_pi fun l => (continuous_apply (i l)).comp (continuous_const.add
      (continuous_id.const_smul ρ'))).tendsto _).comp tendsto_axisStereoInv_atTop
  obtain ⟨R, ⟨hR, hR1⟩, α, β, hα, hβ, hαm, hβm, hα0, hβ0, hα1, hβ1, heq⟩ :=
    (((hlim.eventually hK).and (eventually_gt_atTop (1 : ℝ))).and hfar).exists
  -- the two wings
  have hwing : ∀ {σ : ℝ}, |σ| = 1 → ∀ {α : unitInterval → Fin 4 → ℝ},
      (∀ s, α s ∈ closedBall 0 ρ') → axisSideCoord σ (α 0) = 0 →
      γ α 0 ∈ X ∧ γ α 0 ∈ V₁ ∩ V₂ := by
    intro σ hσ α hm h0
    obtain ⟨⟨ho, -, -, hV, -⟩, f1, -⟩ := hB _ (hnear _ (hm 0))
    exact ⟨(hc.patch.mem_iff _ (mem_cube_of_mem_overlap ho)).2
      (inModel_of_sideCoord hσ (by rw [f1, hax, h0])), hV⟩
  obtain ⟨haX, haV⟩ := hwing (σ := -1) (by norm_num) (fun s => (hαm s).1) hα0
  obtain ⟨hbX, hbV⟩ := hwing (σ := 1) abs_one (fun s => (hβm s).1) hβ0
  have hLa : Λ (γ α 0) = Λ a := hc.law_eq_of_joined hc' hUO hl
    (hjoin a ⟨ha.1.1, ha.2⟩ _ ⟨haV.1, haX⟩ ha0
      (by rw [show γ α 0 = g _ from rfl, (hside _ (hαm 0).1 1).1]; exact (hαm 0).2))
  have hLb : Λ' (γ β 0) = Λ' b := hc.law_eq_of_joined hc' hUO hl'
    (hjoin' b ⟨hb.1.2, hb.2⟩ _ ⟨hbV.2, hbX⟩ hb0
      (by rw [show γ β 0 = g _ from rfl, (hside _ (hβm 0).1 (-1)).1]; exact (hβm 0).2))
  have k1 := hlaw hl hα hαm
  have k2 := hlaw hl' hβ hβm
  set e := g ((t₀ • e₁ + ρ' • axisStereoInv R) ∘ i)
  rw [show γ α 1 = e by simp only [γ, hα1, e], hLa, mul_one] at k1
  rw [show γ β 1 = e by simp only [γ, hβ1, e], hLb] at k2
  rw [hmY] at heq
  have heX : e ∉ X := fun hX => by
    obtain ⟨⟨ho, -⟩, f1, f2, -⟩ := hB _ (hnear _ (hα1 ▸ (hαm 1).1))
    set p : Fin 4 → ℝ := t₀ • e₁ + ρ' • axisStereoInv R
    have hpos : 0 < p 0 := by
      simp [p, e₁, axisStereoInv_ofReal]
      exact mul_pos hρ' (div_pos (by nlinarith) (by positivity))
    obtain ⟨hq3, hmod⟩ := (hc.patch.mem_iff _ (mem_cube_of_mem_overlap ho)).1 hX
    have hS := InModel.inSheet ⟨hq3, hmod⟩ (sideFun_eq_zero_of_mem_sheetCore (f2.2 hpos))
    have k := f1 0
    rw [hS.sideCoord_eq_zero] at k
    simp [axisSideCoord, Complex.ext_iff, p, e₁, axisStereoInv_ofReal] at k
    rcases k with k | k | k <;> nlinarith
  have hKab : K = Λ a - Λ' b := by rw [← hR heX]; linarith
  exact hc.lawDiff_of_isPreconnected hc' h hl hl' hconn
    (fun x hx => ⟨(hMN x ⟨hx.1.1, hx.2⟩).1, (hMN x ⟨hx.1.1, hx.2⟩).2.1, hx.1.2,
      (hMN x ⟨hx.1.1, hx.2⟩).2.2⟩)
    ⟨⟨hwM.1, hwB⟩, hwM.2⟩ ⟨⟨hz.1, hzB⟩, hz.2⟩ (hKab ▸ hK)

end IsSheetChart

end FurtherTheory.RegionGleam

end
