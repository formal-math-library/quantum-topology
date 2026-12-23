/-
Parallel families of vectors on regular cells and the loops of the space.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.Gauge.CellTorsion.CellTransitions
import Canon.Lemmas.Gauge.SeifertTorsion.AdjointAxis
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Parallel families on regular cells

For a cocycle `v` on regular cells a family of vectors on the nodes that agrees along the edges
extends to a family on all cells.  When the cocycle consists of the adjoint matrices of the
inverse transports inside the closed cells, such a family is carried to itself by the transport
along every path between centres of cells, in particular around every loop.

* `Gauge.CellTorsion.exists_family_of_edges`: the extension.
* `Gauge.CellTorsion.adjointMatrix_mulVec_family`: the transports along all paths keep it.
* `Gauge.CellTorsion.family_eq_zero_of_not_commute`: it is zero if the holonomy is not abelian.
-/

open scoped Topology Matrix Matrix.Norms.L2Operator

open Set Metric

open Matrix (specialUnitaryGroup)

noncomputable section

namespace Topology.RegularCells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Finite C] (R : RegularCells X C)

/-- Near a point there are only cells whose closed cells contain it. -/
theorem eventually_mem_image_closedBall (y : X) :
    ∀ᶠ x in 𝓝 y, ∀ c, x ∈ R.cell c '' closedBall 0 1 → y ∈ R.cell c '' closedBall 0 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y ∈ R.cell c '' closedBall 0 1
  · exact Filter.Eventually.of_forall fun _ _ => h
  · filter_upwards [(R.isClosed_image_closedBall c).isOpen_compl.mem_nhds h] with x hx hx'
    exact absurd hx' hx

omit [T2Space X] [Finite C] in
/-- The carrier of a point of a closed cell is the cell or lies below it. -/
theorem carrier_eq_or_below {c : C} {x : X} (h : x ∈ R.cell c '' closedBall 0 1) :
    R.carrier x = c ∨ R.Below (R.carrier x) c := by
  obtain ⟨w, hw, rfl⟩ := h
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
  · exact Or.inl (R.carrier_cell (mem_ball_zero_iff.2 h1))
  · exact Or.inr (R.carrier_sphere (mem_sphere_zero_iff_norm.2 h1)).2

omit [T2Space X] [Finite C] in
/-- An edge has two cells below it. -/
theorem eq_or_eq_of_below {c f g h : C} (hc : R.dim c = 1) (hf : R.Below f c) (hg : R.Below g c)
    (hh : R.Below h c) (hgh : g ≠ h) : f = g ∨ f = h := by
  have key : ∀ {x}, R.Below x c → ∃ r : ℝ, |r| = 1 ∧ R.cell c (fun _ => r) = R.cell x 0 := by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := hx ⟨0, mem_ball_self one_pos, rfl⟩
    refine ⟨w ⟨0, by omega⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hw
      refine le_antisymm ((norm_le_pi_norm w _).trans hw.le) (hw.symm.le.trans ?_)
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => le_of_eq ?_
      rw [show i = ⟨0, by omega⟩ from Fin.ext (by have := i.isLt; omega), Real.norm_eq_abs]
    · rw [show (fun _ => w ⟨0, by omega⟩) = w from funext fun i => by
        rw [show i = ⟨0, by omega⟩ from Fin.ext (by have := i.isLt; omega)], hwx]
  have hinj : ∀ {x y}, R.cell x 0 = R.cell y 0 → x = y := fun {x y} h => by
    rw [← R.carrier_cell (c := x) (mem_ball_self one_pos), h,
      R.carrier_cell (mem_ball_self one_pos)]
  obtain ⟨r, hr, hrf⟩ := key hf
  obtain ⟨r₁, hr₁, hrg⟩ := key hg
  obtain ⟨r₂, hr₂, hrh⟩ := key hh
  have hne : r₁ ≠ r₂ := fun h => hgh (hinj (hrg.symm.trans (h ▸ hrh)))
  rcases (abs_eq zero_le_one).1 hr₁ with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hr₂ with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hr with rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact Or.inl (hinj (hrf.symm.trans hrg))
    | exact Or.inr (hinj (hrf.symm.trans hrh))

end Topology.RegularCells

namespace Gauge.CellTorsion

open IsReidemeisterTorsion Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M] {C : Type*} [Fintype C]
  {R : Topology.RegularCells M C} {v : C → C → Matrix (Fin 3) (Fin 3) ℝ}

/-- **A family on the nodes that agrees along the edges extends to all cells.** -/
theorem exists_family_of_edges
    (hcoc : ∀ a b c, R.Below a b → R.Below b c → v b c * v a b = v a c) (W₀ : C → Fin 3 → ℝ)
    (hedge : ∀ c, R.dim c = 1 → ∀ f, R.Below f c → v f c *ᵥ W₀ f = W₀ c) :
    ∃ W : C → Fin 3 → ℝ, (∀ c, R.dim c ≤ 1 → W c = W₀ c) ∧
      ∀ f c, R.Below f c → v f c *ᵥ W f = W c := by
  classical
  have step : ∀ k, ∃ W : C → Fin 3 → ℝ, (∀ c, R.dim c ≤ 1 → W c = W₀ c) ∧
      ∀ f c, R.dim c ≤ k + 1 → R.Below f c → v f c *ᵥ W f = W c := by
    intro k
    induction k with
    | zero =>
      refine ⟨W₀, fun _ _ => rfl, fun f c hc hfc => hedge c ?_ f hfc⟩
      have := hfc.dim_lt
      omega
    | succ k ih =>
      obtain ⟨W, hW, hWc⟩ := ih
      have hcol : ∀ c, R.dim c = k + 2 → ∃ L, ∀ f, R.Below f c → v f c *ᵥ W f = L := by
        intro c hc
        let S := sphere (0 : Fin (R.dim c) → ℝ) 1
        have hpre : IsPreconnected S := isPreconnected_sphere (by
          rw [rank_fin_fun]
          exact_mod_cast (show 1 < R.dim c by omega)) 0 1
        have : PreconnectedSpace S := Subtype.preconnectedSpace hpre
        have hcont : Continuous fun w : S => R.cell c w.1 :=
          ((R.continuousOn_cell c).mono sphere_subset_closedBall).comp_continuous
            continuous_subtype_val fun w => w.2
        let h : S → Fin 3 → ℝ := fun w =>
          v (R.carrier (R.cell c w.1)) c *ᵥ W (R.carrier (R.cell c w.1))
        have hloc : IsLocallyConstant h := by
          refine (IsLocallyConstant.iff_eventually_eq h).2 fun w₀ => ?_
          filter_upwards [(hcont.tendsto w₀).eventually (R.eventually_mem_image_closedBall _)]
            with w hw
          set f := R.carrier (R.cell c w.1)
          obtain ⟨hd, hfc⟩ := R.carrier_sphere w.2
          rcases R.carrier_eq_or_below (hw f (image_mono ball_subset_closedBall
            (R.mem_carrier _))) with h0 | h0
          · simp only [h]
            rw [h0]
          · simp only [h]
            have := (show R.Below f c from hfc).dim_lt
            rw [← hWc _ f (by omega) h0, Matrix.mulVec_mulVec, hcoc _ _ _ h0 hfc]
        obtain ⟨w₁, hw₁⟩ : S.Nonempty := by
          obtain ⟨i⟩ : Nonempty (Fin (R.dim c)) := ⟨⟨0, by omega⟩⟩
          exact ⟨fun _ => 1, mem_sphere_zero_iff_norm.2 (le_antisymm
            ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)
            (by simpa using norm_le_pi_norm (fun _ : Fin (R.dim c) => (1 : ℝ)) i))⟩
        refine ⟨h ⟨w₁, hw₁⟩, fun f hfc => ?_⟩
        obtain ⟨w, hw, hwf⟩ := hfc ⟨0, mem_ball_self one_pos, rfl⟩
        rw [← hloc.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w₁, hw₁⟩]
        simp only [h]
        rw [hwf, R.carrier_cell (mem_ball_self one_pos)]
      choose L hL using hcol
      refine ⟨fun c => if h : R.dim c = k + 2 then L c h else W c, fun c hc => ?_,
        fun f c hc hfc => ?_⟩
      · dsimp only
        rw [dif_neg (by omega)]
        exact hW c hc
      · have := hfc.dim_lt
        dsimp only
        rw [dif_neg (by omega : ¬R.dim f = k + 2)]
        split_ifs with h
        exacts [hL c h f hfc, hWc f c (by omega) hfc]
  obtain ⟨W, hW, hWc⟩ := step (Finset.univ.sup R.dim)
  exact ⟨W, hW, fun f c => hWc f c
    ((Finset.le_sup (f := R.dim) (Finset.mem_univ c)).trans (Nat.le_succ _))⟩

variable [CompactSpace M] [DecidableEq C] {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {W : C → Fin 3 → ℝ}
  (hpath : ∀ a c, a = c ∨ R.Below a c → ∀ p : Path (R.cell a 0) (R.cell c 0),
    (∀ t, p t ∈ R.cell c '' closedBall 0 1) →
      v a c = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ))
  (hW : ∀ f c, R.Below f c → v f c *ᵥ W f = W c)

include hpath hW in
/-- **The transports keep a parallel family**, along every path between centres of cells. -/
theorem adjointMatrix_mulVec_family {a b : C} (γ : Path (R.cell a 0) (R.cell b 0)) :
    adjointMatrix ((τ.toFun γ)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) *ᵥ W a = W b := by
  classical
  let Ad : specialUnitaryGroup (Fin 2) ℂ → Matrix (Fin 3) (Fin 3) ℝ := fun g =>
    adjointMatrix (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hmul : ∀ g h x, Ad (g * h) *ᵥ x = Ad g *ᵥ (Ad h *ᵥ x) := fun g h x => by
    rw [Matrix.mulVec_mulVec, show Ad (g * h) = Ad g * Ad h from adjointMatrix_mul g h]
  have hone : ∀ x, Ad 1 *ᵥ x = x := fun x => by simp [Ad, adjointMatrix_one]
  have hmem : ∀ c, R.cell c 0 ∈ R.cell c '' closedBall 0 1 := fun c =>
    mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  have hjoin : ∀ c x, x ∈ R.cell c '' closedBall 0 1 →
      JoinedIn (R.cell c '' closedBall 0 1) (R.cell c 0) x := fun c x hx =>
    (R.isSimplyConnected_image_closedBall c).isPathConnected.joinedIn _ (hmem c) _ hx
  let s : M → Fin 3 → ℝ := fun x => Ad (τ.toFun (hjoin (R.carrier x) x
    (image_mono ball_subset_closedBall (R.mem_carrier x))).somePath)⁻¹ *ᵥ W (R.carrier x)
  -- inside a closed cell the section is transported from its centre
  have hcell : ∀ c x (q : Path (R.cell c 0) x), (∀ t, q t ∈ R.cell c '' closedBall 0 1) →
      Ad (τ.toFun q)⁻¹ *ᵥ W c = s x := by
    intro c x q hq
    have hx : x ∈ R.cell c '' closedBall 0 1 := by simpa using hq 1
    have : SimplyConnectedSpace (R.cell c '' closedBall 0 1) :=
      R.isSimplyConnected_image_closedBall c
    obtain ⟨w, hw⟩ := τ.exists_isPotentialOn (R.cell c '' closedBall 0 1)
    set q' := (hjoin (R.carrier x) x
      (image_mono ball_subset_closedBall (R.mem_carrier x))).somePath
    have hq' : ∀ t, q' t ∈ R.cell (R.carrier x) '' closedBall 0 1 := JoinedIn.somePath_mem _
    rcases R.carrier_eq_or_below hx with h | h
    · have hq'' : ∀ t, q' t ∈ R.cell c '' closedBall 0 1 := fun t => h ▸ hq' t
      show Ad (τ.toFun q)⁻¹ *ᵥ W c = Ad (τ.toFun q')⁻¹ *ᵥ W (R.carrier x)
      rw [hw q hq, hw q' hq'', h]
    · have hsub : ∀ t, q' t ∈ R.cell c '' closedBall 0 1 := fun t =>
        image_mono sphere_subset_closedBall (h.image_closedBall_subset (hq' t))
      have hp := (hjoin c _ (image_mono sphere_subset_closedBall
        (h ⟨0, mem_ball_self one_pos, rfl⟩))).symm
      show _ = Ad (τ.toFun q')⁻¹ *ᵥ W (R.carrier x)
      rw [← hW _ c h, hpath _ c (Or.inr h) hp.somePath hp.somePath_mem]
      show Ad (τ.toFun q)⁻¹ *ᵥ (Ad (τ.toFun hp.somePath)⁻¹ *ᵥ W (R.carrier x)) = _
      rw [← hmul, hw q hq, hw q' hsub, hw hp.somePath hp.somePath_mem]
      congr 2
      group
  obtain ⟨n, e, -⟩ : ∃ n, ∃ e : C ≃ Fin n, True := ⟨_, Fintype.equivFin C, trivial⟩
  set T := R.triangulation e
  have hopen : ∀ i, IsOpen (openStarB T {i}) := fun i => isOpen_openStar T _
  -- inside an open star the section is parallel
  have hstar : ∀ i x y (p : Path x y), (∀ t, p t ∈ openStarB T {i}) →
      Ad (τ.toFun p) *ᵥ s y = s x := by
    intro i x y p hp
    set U := openStarB T {i}
    have : SimplyConnectedSpace U := isSimplyConnected_openStarB_singleton T i
    obtain ⟨w, hw⟩ := τ.exists_isPotentialOn U
    let h : U → Fin 3 → ℝ := fun z => Ad (w z.1) *ᵥ s z.1
    have hloc : IsLocallyConstant h := by
      refine (IsLocallyConstant.iff_eventually_eq h).2 fun z₀ => ?_
      have hev : ∀ c, ∀ᶠ z in 𝓝 z₀.1, z ∈ R.cell c '' closedBall 0 1 →
          z₀.1 ∈ R.cell c '' closedBall 0 1 → ∃ q : Path z₀.1 z,
            ∀ t, q t ∈ R.cell c '' closedBall 0 1 ∧ q t ∈ U := by
        intro c
        by_cases hy : z₀.1 ∈ R.cell c '' closedBall 0 1
        swap
        · exact Filter.Eventually.of_forall fun _ _ h => absurd h hy
        obtain ⟨w₀, hw₀, hwy⟩ := hy
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          ((R.continuousOn_cell c w₀ hw₀).preimage_mem_nhdsWithin
            ((hopen i).mem_nhds (hwy ▸ z₀.2)))
        have hK : IsClosed (R.cell c '' (closedBall 0 1 \ ball w₀ δ)) :=
          (((isCompact_closedBall 0 1).diff isOpen_ball).image_of_continuousOn
            ((R.continuousOn_cell c).mono sdiff_subset)).isClosed
        have hnot : z₀.1 ∉ R.cell c '' (closedBall 0 1 \ ball w₀ δ) := by
          rintro ⟨w', hw', hw''⟩
          exact hw'.2 (R.injOn_cell c hw'.1 hw₀ (hw''.trans hwy.symm) ▸ mem_ball_self hδ)
        filter_upwards [hK.isOpen_compl.mem_nhds hnot] with z hz hzc _
        obtain ⟨w₁, hw₁, hwz⟩ := hzc
        have hw₁δ : w₁ ∈ ball w₀ δ := by_contra fun h => hz ⟨w₁, ⟨hw₁, h⟩, hwz⟩
        have hj : JoinedIn (closedBall (0 : Fin (R.dim c) → ℝ) 1 ∩ ball w₀ δ) w₀ w₁ :=
          (((convex_closedBall 0 1).inter (convex_ball w₀ δ)).isPathConnected
            ⟨w₀, hw₀, mem_ball_self hδ⟩).joinedIn _ ⟨hw₀, mem_ball_self hδ⟩ _ ⟨hw₁, hw₁δ⟩
        have hc : ContinuousOn (R.cell c) (closedBall 0 1 ∩ ball w₀ δ) :=
          (R.continuousOn_cell c).mono inter_subset_left
        refine ⟨(hj.somePath.map' (hc.mono fun w' hw' => ?_)).cast hwy.symm hwz.symm, fun t => ?_⟩
        · obtain ⟨t, rfl⟩ := hw'
          exact hj.somePath_mem t
        · exact ⟨mem_image_of_mem _ (hj.somePath_mem t).1,
            hball ⟨(hj.somePath_mem t).2, (hj.somePath_mem t).1⟩⟩
      filter_upwards [(continuous_subtype_val.tendsto z₀).eventually
        ((Filter.eventually_all.2 hev).and (R.eventually_mem_image_closedBall z₀.1))] with z hz
      set c := R.carrier z.1
      have hzc : z.1 ∈ R.cell c '' closedBall 0 1 :=
        image_mono ball_subset_closedBall (R.mem_carrier _)
      obtain ⟨q, hq⟩ := hz.1 c hzc (hz.2 c hzc)
      have hj := hjoin c _ (hz.2 c hzc)
      have hq₀ := hcell c _ hj.somePath hj.somePath_mem
      have hq₁ := hcell c _ (hj.somePath.trans q) fun t => by
        have ht := mem_range_self (f := hj.somePath.trans q) t
        rw [Path.trans_range] at ht
        rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩
        exacts [hr ▸ hj.somePath_mem r, hr ▸ (hq r).1]
      rw [τ.map_trans, mul_inv_rev, hmul, hq₀, hw q fun t => (hq t).2, mul_inv_rev, inv_inv] at hq₁
      show Ad (w z.1) *ᵥ s z.1 = Ad (w z₀.1) *ᵥ s z₀.1
      rw [← hq₁, ← hmul, ← mul_assoc, mul_inv_cancel, one_mul]
    have hx : x ∈ U := by simpa using hp 0
    have hy : y ∈ U := by simpa using hp 1
    have : Ad (w y) *ᵥ s y = Ad (w x) *ᵥ s x :=
      hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩
    rw [hw p hp, hmul, this, ← hmul, inv_mul_cancel, hone]
  -- along the path
  let F : unitInterval → Fin 3 → ℝ := fun t => Ad (τ.toFun (γ.subpath 0 t)) *ᵥ s (γ t)
  have hF : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).2 fun t₀ => ?_
    obtain ⟨i, hi⟩ : ∃ i, γ t₀ ∈ openStarB T {i} := by
      refine ⟨e (R.carrier (γ t₀)), T.toHomeomorph.symm (γ t₀), fun z hz => ?_, by simp⟩
      obtain rfl := Finset.mem_singleton.1 hz
      simpa [T, R.coe_symm_triangulation] using (R.bary_nonneg_pos (γ t₀)).2.ne'
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (γ.continuous.continuousAt.preimage_mem_nhds ((hopen i).mem_nhds hi))
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have hp : ∀ r, γ.subpath t₀ t r ∈ openStarB T {i} := by
      intro r
      have hr := mem_range_self (f := γ.subpath t₀ t) r
      rw [Path.range_subpath] at hr
      obtain ⟨r', hr', hrr⟩ := hr
      rw [← hrr]
      refine hball ?_
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hr') ht
    simp only [F]
    rw [← τ.map_subpath_mul γ 0 t₀ t, hmul, hstar i _ _ _ hp]
  have hFeq := hF.apply_eq_of_preconnectedSpace 1 0
  simp only [F] at hFeq
  rw [Path.subpath_zero_one, Path.subpath_self, PathTransport.map_cast, τ.map_refl, hone] at hFeq
  have hends : ∀ c, s (R.cell c 0) = W c := fun c => by
    rw [← hcell c _ (Path.refl _) fun _ => hmem c, τ.map_refl, inv_one, hone]
  rw [γ.source, γ.target, hends, hends] at hFeq
  show Ad (τ.toFun γ)⁻¹ *ᵥ W a = W b
  rw [← hFeq, ← hmul, inv_mul_cancel, hone]

include hpath hW in
/-- **A parallel family vanishes where the holonomy is not abelian.** -/
theorem family_eq_zero_of_not_commute {a : C} {γ δ : FundamentalGroup M (R.cell a 0)}
    (h : ¬Commute (τ.holonomyHom (R.cell a 0) γ) (τ.holonomyHom (R.cell a 0) δ)) : W a = 0 := by
  by_contra hne
  have hfix : ∀ η, adjointMatrix (τ.holonomyHom (R.cell a 0) η :
      specialUnitaryGroup (Fin 2) ℂ) *ᵥ W a = W a := fun η => by
    induction η using Quotient.inductionOn with
    | _ p => exact adjointMatrix_mulVec_family hpath hW p
  exact h (commute_of_adjointMatrix_mulVec hne (hfix γ) (hfix δ))

end Gauge.CellTorsion
