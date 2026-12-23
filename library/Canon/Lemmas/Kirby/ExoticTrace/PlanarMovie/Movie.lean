/-
The movie of a planar surface below a level.
-/
import Canon.Lemmas.Diagram.CrossinglessDisc
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.CollarIsotopy
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Extension
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Joined
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Morse
import Canon.Lemmas.Knot.Concordance.RegularSlab

/-!
# The movie of a planar surface

A planar surface below a level with `m` holes gives a connected movie of plane diagrams from a
closed curve without crossings to a diagram of its boundary link, of Euler characteristic `-m`.

## Main results

* `Kirby.ExoticTrace.IsPlanarEmbedding.exists_planeMovie`: the movie.
-/

open Set Filter Metric Topology Knot
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}
  {T : ℝ}

/-- Finitely many values between two numbers are separated by levels, of which the last is the
upper number and the first exceeds the lower number only if there is no value. -/
theorem exists_levels_separating {a b : ℝ} (hab : a < b) (V : Finset ℝ)
    (hV : ∀ x ∈ V, x ∈ Ioo a b) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (v : Fin N → ℝ), StrictMono t ∧ t (Fin.last N) = b ∧
      t 0 ∈ Icc a b ∧ (∀ x ∈ V, t 0 < x) ∧
      (∀ i, v i ∈ V ∧ v i ∈ Ioo (t i.castSucc) (t i.succ)) ∧ (∀ x ∈ V, ∃ i, v i = x) := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ => b, Fin.elim0, fun i j hij =>
      absurd hij (by simp [Subsingleton.elim (α := Fin 1) i j]),
      rfl, ⟨hab.le, le_rfl⟩, by simp, fun i => i.elim0, by simp⟩
  obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 :=
    ⟨V.card - 1, (Nat.succ_pred_eq_of_pos hne.card_pos).symm⟩
  set v : Fin (k + 1) → ℝ := ⇑(V.orderEmbOfFin hk) with hv
  have hvV : ∀ i, v i ∈ V := fun i => V.orderEmbOfFin_mem hk i
  have hd : 0 < b - a := sub_pos.2 hab
  obtain ⟨lev, hmono, h0, h1, hkey⟩ := BordismB.exists_strictMono_levels
    (fun i => (v i - a) / (b - a))
    (fun i j hij => div_lt_div_of_pos_right (sub_lt_sub_right
      ((V.orderEmbOfFin hk).strictMono hij) _) hd)
    fun i => ⟨div_pos (sub_pos.2 (hV _ (hvV i)).1) hd,
      (div_lt_one hd).2 (sub_lt_sub_right (hV _ (hvV i)).2 _)⟩
  refine ⟨k + 1, fun j => a + (b - a) * lev j, v, fun i j hij => ?_, by simp [h1],
    ⟨by simp [h0], by simp [h0, hab.le]⟩, fun x hx => by simpa [h0] using (hV x hx).1,
    fun i => ⟨hvV i, ?_⟩, fun x hx => ?_⟩
  · nlinarith [hmono hij]
  · obtain ⟨hl, hr⟩ := hkey i
    rw [lt_div_iff₀ hd] at hl
    rw [div_lt_iff₀ hd] at hr
    exact ⟨by nlinarith, by nlinarith⟩
  · have hx' : x ∈ Set.range (V.orderEmbOfFin hk) := by
      rw [V.range_orderEmbOfFin hk]
      exact hx
    exact hx'

namespace StripCuts

variable (D : StripCuts c r h T)

/-- **The lowest level is a graph.** -/
theorem exists_lowest_graph (hP : IsPlanarEmbedding c r f h) :
    ∃ U : ℝ → ℝ, Continuous U ∧ (∀ t, U t < D.u₂) ∧
      ∀ p, D.stripHeight p = D.t₀ ↔ p.2 = U p.1 := by
  have hc : ∀ t, Continuous fun u => D.stripHeight (t, u) := fun t =>
    D.contDiff_stripHeight.continuous.comp (continuous_const.prodMk continuous_id)
  have hmono : ∀ t, StrictMonoOn (fun u => D.stripHeight (t, u)) (Iic D.u₂) := fun t => by
    refine strictMonoOn_of_deriv_pos (convex_Iic _) (hc t).continuousOn fun u hu => ?_
    rw [interior_Iic] at hu
    have hd : HasDerivAt (fun u => D.stripHeight (t, u))
        (fderiv ℝ D.stripHeight (t, u) (0, 1)) u :=
      (D.contDiff_stripHeight.differentiable (by simp) (t, u)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u t).prodMk (hasDerivAt_id u))
    rw [hd.deriv]
    exact D.fderiv_stripHeight_pos_of_lt hu
  have hbelow : ∀ p, D.stripHeight p = D.t₀ → p.2 < D.u₂ := fun p hp => by
    obtain ⟨hmem, hh, -⟩ := D.eq_of_mem_Icc hP (p := p) (by rw [hp]; exact ⟨le_rfl, D.level_lt.le⟩)
    exact not_le.1 fun hle => absurd (D.above p hle hmem) (by rw [hh, hp]; exact lt_irrefl _)
  have htop : ∀ t, D.t₀ < D.stripHeight (t, D.u₂) := fun t => by
    obtain ⟨he, ⟨j, hj⟩ | ⟨hmem, hfar⟩⟩ := D.middle_cases (p := (t, D.u₂)) D.lt_two D.lt_three
    · rw [he.eq_of_nhds]
      exact D.level_lt.trans (D.filling_mem j _ hj).1
    · rw [he.eq_of_nhds, (D.filling_eq _ hfar).eq_of_nhds]
      exact D.above _ le_rfl hmem
  have hex : ∀ t, ∃ u ∈ Ioo D.u₁ D.u₂, D.stripHeight (t, u) = D.t₀ := fun t =>
    intermediate_value_Ioo D.lt_two.le (hc t).continuousOn
      ⟨D.stripHeight_lt (p := (t, D.u₁)) le_rfl, htop t⟩
  choose U hU using hex
  have huniq : ∀ p, D.stripHeight p = D.t₀ → p.2 = U p.1 := fun p hp =>
    (hmono p.1).injOn (hbelow p hp).le (hU p.1).1.2.le (hp.trans (hU p.1).2.symm)
  refine ⟨U, ?_, fun t => (hU t).1.2, fun p => ⟨huniq p, fun hp => ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun t => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hlt : D.stripHeight (t, a) < D.t₀ := (hU t).2 ▸
        hmono t (ha.le.trans (hU t).1.2.le) (hU t).1.2.le ha
      filter_upwards [(D.contDiff_stripHeight.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.eventually (gt_mem_nhds hlt)]
        with s hs
      by_contra hle
      have := (hmono s).monotoneOn (hU s).1.2.le (ha.le.trans (hU t).1.2.le) (not_lt.1 hle)
      simp only [(hU s).2] at this
      exact absurd hs this.not_gt
    · obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min ha (hU t).1.2)
      have hb : b ≤ D.u₂ := hb2.le.trans (min_le_right _ _)
      have hlt : D.t₀ < D.stripHeight (t, b) :=
        (hU t).2 ▸ hmono t (hU t).1.2.le hb hb1
      filter_upwards [(D.contDiff_stripHeight.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.eventually (lt_mem_nhds hlt)]
        with s hs
      refine lt_trans ?_ (hb2.trans_le (min_le_left _ _))
      by_contra hle
      have := (hmono s).monotoneOn hb (hU s).1.2.le (not_lt.1 hle)
      simp only [(hU s).2] at this
      exact absurd hs this.not_gt
  · obtain ⟨t, u⟩ := p
    obtain rfl : u = U t := hp
    exact (hU t).2

/-- **The lowest levels are one circle without crossings**: at a height above `t₀` with no
critical value in between there is a level link of one component with such a diagram. -/
theorem exists_levelDiagram_lowest (hP : IsPlanarEmbedding c r f h) {U : Set ℂ}
    (hU : ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), (∀ i s, L i s ∈ f '' U) →
      ∃ D₀ : Diagram.PlaneDiagram n, D₀.IsDiagramOf L ∧ D₀.crossings = ∅)
    (hDU : ∀ p : ℝ × ℝ, p.2 < D.u₂ → discPolar D.p₀ D.A D.B p ∈ U) {b : ℝ} (hb : b ∈ Icc D.t₀ T)
    (hreg : ∀ p, D.stripHeight p ∈ Icc D.t₀ b → fderiv ℝ D.stripHeight p ≠ 0) :
    ∃ (X : LevelDiagram (D.slabMap f) b) (D₀ : Diagram.PlaneDiagram 1),
      (⟨X.n, X.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₀⟩ ∧ D₀.crossings = ∅ := by
  have hF := D.isSlabMap hP
  obtain ⟨V, hV, hVlt, hgraph⟩ := D.exists_lowest_graph hP
  obtain ⟨n, L, γ, hL⟩ := hF.exists_isLevelLink (c := D.t₀) ⟨le_rfl, D.level_lt.le⟩
    fun p hp => hreg p ⟨hp.ge, hp.le.trans hb.1⟩
  have hLs : ∀ i s, L i s = f (discPolar D.p₀ D.A D.B (γ i s)) ∧ D.stripHeight (γ i s) = D.t₀ :=
    fun i s =>
    ⟨(hL.fst_apply i s).symm, hL.snd_apply i s⟩
  have hcar : L.carrier = range fun t => f (discPolar D.p₀ D.A D.B (t, V t)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      refine ⟨(γ i s).1, ?_⟩
      simp only [(hLs i s).1, ← (hgraph _).1 (hLs i s).2, Prod.eta]
    · rintro ⟨t, rfl⟩
      obtain ⟨i, s, k, hk⟩ := hL.surj (t, V t) ((hgraph (t, V t)).2 rfl)
      refine mem_iUnion.2 ⟨i, s, ?_⟩
      rw [(hLs i s).1]
      show f (discPolar D.p₀ D.A D.B (γ i s)) = f (discPolar D.p₀ D.A D.B (t, V t))
      rw [hk, discPolar_add_deck]
  obtain rfl := L.eq_one_of_isConnected_carrier (hcar ▸ isConnected_range
    (hP.contDiff_map.continuous.comp (contDiff_discPolar.continuous.comp
      (continuous_id.prodMk hV))))
  obtain ⟨D₀, hD₀, h0⟩ := hU 1 L fun i s => ⟨discPolar D.p₀ D.A D.B (γ i s), hDU _ (by
    rw [(hgraph _).1 (hLs i s).2]; exact hVlt _), (hLs i s).1.symm⟩
  obtain ⟨L', γ', hL', hiso, -⟩ :=
    hL.exists_isLevelLink_of_regular hF hb.1 (Icc_subset_Icc le_rfl hb.2) hreg
  exact ⟨⟨1, L', γ', D₀, hL', hD₀.of_isotopic hiso⟩, D₀, rfl, h0⟩

/-- The curves in the holed disc of a level link between `t₀` and `T` lie on the level, cover it
and run with the larger heights on the right. -/
theorem levelLink_image (hP : IsPlanarEmbedding c r f h) {t : ℝ} (ht : t ∈ Icc D.t₀ T)
    (hp₀ : ∀ w ∈ roundHoledDisc c r, h w = t → w ≠ D.p₀) {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hL : IsLevelLink (D.slabMap f) t L γ) :
    (∀ a s, discPolar D.p₀ D.A D.B (γ a s) ∈ roundHoledDisc c r ∧
        h (discPolar D.p₀ D.A D.B (γ a s)) = t ∧ L a s = f (discPolar D.p₀ D.A D.B (γ a s))) ∧
      (∀ w ∈ roundHoledDisc c r, h w = t → ∃ a s, discPolar D.p₀ D.A D.B (γ a s) = w) ∧
      ∀ a s, fderiv ℝ h (discPolar D.p₀ D.A D.B (γ a s)) 
        (Complex.I * deriv (fun s => discPolar D.p₀ D.A D.B (γ a s)) s) < 0 := by
  have hlev : ∀ a s, D.stripHeight (γ a s) = t := fun a s => hL.snd_apply a s
  refine ⟨fun a s => ?_, fun w hw hwt => ?_, fun a s => ?_⟩
  · obtain ⟨h1, h2, -⟩ := D.eq_of_mem_Icc hP ((hlev a s).symm ▸ ht)
    exact ⟨h1, h2.trans (hlev a s), (hL.fst_apply a s).symm⟩
  · obtain ⟨p, hp⟩ := exists_discPolar_eq (A := D.A) D.norm_lt D.speed_pos (hp₀ w hw hwt)
    obtain ⟨a, s, k, hk⟩ := hL.surj p
      ((D.stripHeight_eq (hp.symm ▸ hw) (by rw [hp, hwt]; exact ht)).trans (by rw [hp, hwt]))
    exact ⟨a, s, by rw [← hp, hk, discPolar_add_deck]⟩
  · obtain ⟨ρ, hρ, hd⟩ := hL.direction a s
    obtain ⟨-, -, he⟩ := D.eq_of_mem_Icc hP ((hlev a s).symm ▸ ht)
    have hc : HasDerivAt (fun s => discPolar D.p₀ D.A D.B (γ a s))
        (fderiv ℝ (discPolar D.p₀ D.A D.B) (γ a s) (deriv (γ a) s)) s :=
      (contDiff_discPolar.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hL.contDiff a).differentiable (by simp) s).hasDerivAt
    rw [hc.deriv, hd]
    have hh : hamiltonian (fun p => (D.slabMap f p).2) (γ a s) =
        hamiltonian (fun q => h (discPolar D.p₀ D.A D.B q)) (γ a s) := by
      show hamiltonian D.stripHeight (γ a s) = _
      simp only [hamiltonian, he.fderiv_eq]
    rw [hh, map_smul, mul_smul_comm, map_smul, smul_eq_mul]
    refine mul_neg_of_pos_of_neg hρ (apply_I_fderiv_discPolar_hamiltonian D.norm_lt D.speed_pos
      (hP.contDiff_height.differentiable (by simp) _) fun h0 => ?_)
    refine hL.fderiv_ne_zero (D.isSlabMap hP) (γ a s) (hlev a s) ?_
    show fderiv ℝ D.stripHeight (γ a s) = 0
    rw [he.fderiv_eq, fderiv_comp_discPolar (hP.contDiff_height.differentiable (by simp) _), h0,
      ContinuousLinearMap.zero_comp]

/-- **The highest level.**  Two of its points which are joined above it lie on one circle, as
each circle is alone in the collar of one boundary circle. -/
theorem slabJoined_highest (hP : IsPlanarEmbedding c r f h) {η : ℝ}
    (hw : IsCollarWidth c r h η)
    (hmid : ∀ z ∈ closedBall (0 : ℂ) (1 - η) \ ⋃ j, ball (c j) (r j + η), h z < T)
    (hpre : ∀ l, IsPreconnected
      {z | h z = T ∧ ∃ θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ)})
    (hreg : ∀ p, D.stripHeight p = T → fderiv ℝ D.stripHeight p ≠ 0)
    (hp₀ : ∀ w ∈ roundHoledDisc c r, h w = T → w ≠ D.p₀) {p q : ℝ × ℝ}
    (hp : D.stripHeight p = T) (hq : D.stripHeight q = T)
    (hjoin : SlabJoined D.stripHeight T 1 p q) : SlabJoined D.stripHeight T T p q := by
  have hF := D.isSlabMap hP
  have hTmem : T ∈ Icc D.t₀ T := ⟨D.level_lt.le, le_rfl⟩
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := hjoin
  set R : Fin (m + 1) → Set ℂ :=
    Fin.cases {z | 1 - η ≤ ‖z‖} fun j => closedBall (c j) (r j + η) with hR
  have hη := hw.pos
  have hRd : ∀ i j, i ≠ j → ∀ z, z ∈ R i → z ∉ R j := by
    intro i j hij z hi hj
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact hij rfl
      | succ j =>
        have hi' : 1 - η ≤ ‖z‖ := hi
        have hj' : ‖z - c j‖ ≤ r j + η := mem_closedBall_iff_norm.1 hj
        linarith [hw.norm_add_lt j, norm_le_insert' z (c j)]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        have hj' : 1 - η ≤ ‖z‖ := hj
        have hi' : ‖z - c i‖ ≤ r i + η := mem_closedBall_iff_norm.1 hi
        linarith [hw.norm_add_lt i, norm_le_insert' z (c i)]
      | succ j =>
        have h3 := hw.add_lt_dist (show i ≠ j from fun e => hij (congrArg Fin.succ e))
        have h4 := dist_triangle_left (c i) (c j) z
        linarith [mem_closedBall.1 hi, mem_closedBall.1 hj]
  have hRc : ∀ l, IsClosed (R l) := fun l => by
    induction l using Fin.cases with
    | zero => exact isClosed_le continuous_const continuous_norm
    | succ j => exact isClosed_closedBall
  have hcol : ∀ l, ∀ u ∈ Icc 0 η, ∀ θ, collarPoint c r l (u, θ) ∈ R l := fun l u hu θ => by
    induction l using Fin.cases with
    | zero =>
      show 1 - η ≤ ‖collarPoint c r 0 (u, θ)‖
      rw [hw.norm_collarPoint_zero hu]
      linarith [hu.2]
    | succ j =>
      show dist (collarPoint c r j.succ (u, θ)) (c j) ≤ r j + η
      rw [hw.dist_collarPoint_succ hu]
      linarith [hu.2]
  have hcover : ∀ x ∈ Icc (0 : ℝ) 1, discPolar D.p₀ D.A D.B (δ x) ∈ ⋃ l, R l := fun x hx => by
    by_contra hno
    simp only [mem_iUnion, not_exists] at hno
    have hz1 : ‖discPolar D.p₀ D.A D.B (δ x)‖ < 1 - η := not_le.1 (hno 0)
    have hz2 : ∀ j, r j + η < ‖discPolar D.p₀ D.A D.B (δ x) - c j‖ := fun j =>
      not_le.1 fun hle => hno j.succ (mem_closedBall_iff_norm.2 hle)
    have hz : discPolar D.p₀ D.A D.B (δ x) ∈ roundHoledDisc c r :=
      mem_roundHoledDisc_iff.2 ⟨by linarith, fun j => by linarith [hz2 j]⟩
    have hlow := hmid _ ⟨mem_closedBall_zero_iff.2 hz1.le, by
      simp only [mem_iUnion, mem_ball, not_exists, not_lt, dist_eq_norm]
      exact fun j => (hz2 j).le⟩
    linarith [D.le_apply_of_le_stripHeight hz (hmem x hx).1]
  have hsame : ∃ l, discPolar D.p₀ D.A D.B p ∈ R l ∧ discPolar D.p₀ D.A D.B q ∈ R l := by
    have hpre' : IsPreconnected ((fun x => discPolar D.p₀ D.A D.B (δ x)) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (contDiff_discPolar.continuous.comp hδ).continuousOn
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcover 0 (left_mem_Icc.2 zero_le_one))
    refine ⟨l, h0 ▸ hl, ?_⟩
    have hq' : discPolar D.p₀ D.A D.B (δ 1) = discPolar D.p₀ D.A D.B q := by
      rw [hk, discPolar_add_deck]
    rw [← hq']
    by_contra hne
    obtain ⟨l', hl'⟩ := mem_iUnion.1 (hcover 1 (right_mem_Icc.2 zero_le_one))
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hpre' (R l)
      (⋃ i : {i // i ≠ l}, R i) (hRc l) (isClosed_iUnion_of_finite fun i => hRc i)
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover x hx)
        by_cases hil : i = l
        · exact Or.inl (hil ▸ hi)
        · exact Or.inr (mem_iUnion.2 ⟨⟨i, hil⟩, hi⟩))
      ⟨discPolar D.p₀ D.A D.B (δ 0), mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), hl⟩
      ⟨discPolar D.p₀ D.A D.B (δ 1), mem_image_of_mem _ (right_mem_Icc.2 zero_le_one),
        mem_iUnion.2 ⟨⟨l', fun e => hne (e ▸ hl')⟩, hl'⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz2
    exact hRd _ _ i.2 z hi hz1
  obtain ⟨l, hlp, hlq⟩ := hsame
  have hS : ∀ x, D.stripHeight x = T → discPolar D.p₀ D.A D.B x ∈ R l →
      discPolar D.p₀ D.A D.B x ∈ {z | h z = T ∧ ∃ θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ)} :=
    fun x hx hxl => by
    obtain ⟨h1, h2, -⟩ := D.eq_of_mem_Icc hP (p := x) (by rw [hx]; exact hTmem)
    obtain ⟨l', θ, u, hu, he⟩ := exists_collarPoint (η := η) h1 fun hm => by
      linarith [hmid _ hm, h2, hx]
    have : l' = l := by
      by_contra hne
      exact hRd l' l hne _ (he ▸ hcol l' u hu θ) hxl
    subst this
    exact ⟨h2.trans hx, θ, u, hu, he⟩
  obtain ⟨n, L, γ, hL⟩ := hF.exists_isLevelLink hTmem hreg
  obtain ⟨himg, hcov, -⟩ := D.levelLink_image hP hTmem hp₀ hL
  have hLmem : ∀ z, h z = T ∧ (∃ θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ)) →
      ∃ a, f z ∈ range (L a) := by
    rintro z ⟨hzT, θ, u, hu, rfl⟩
    obtain ⟨a, s, he⟩ := hcov _ (hw.collarPoint_mem l hu θ) hzT
    exact ⟨a, s, by rw [(himg a s).2.2, he]⟩
  obtain ⟨a, s, kp, hkp⟩ := hL.surj p hp
  obtain ⟨b, s', kq, hkq⟩ := hL.surj q hq
  have hfa : f (discPolar D.p₀ D.A D.B p) = L a s := by rw [(himg a s).2.2, hkp, discPolar_add_deck]
  have hfb : f (discPolar D.p₀ D.A D.B q) = L b s' := by
    rw [(himg b s').2.2, hkq, discPolar_add_deck]
  have hLc : ∀ i, IsClosed (range (L i)) := fun i => by
    rw [L.range_eq_image_Icc i]
    exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed
  have hab : a = b := by
    by_contra hne
    obtain ⟨x, -, ⟨s₁, hs₁⟩, hx2⟩ := isPreconnected_closed_iff.1
      ((hpre l).image f hP.contDiff_map.continuous.continuousOn) (range (L a))
      (⋃ i : {i // i ≠ a}, range (L i)) (hLc a) (isClosed_iUnion_of_finite fun i => hLc i)
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨i, hi⟩ := hLmem z hz
        by_cases hia : i = a
        · exact Or.inl (hia ▸ hi)
        · exact Or.inr (mem_iUnion.2 ⟨⟨i, hia⟩, hi⟩))
      ⟨f (discPolar D.p₀ D.A D.B p), mem_image_of_mem _ (hS p hp hlp), ⟨s, hfa.symm⟩⟩
      ⟨f (discPolar D.p₀ D.A D.B q), mem_image_of_mem _ (hS q hq hlq),
        mem_iUnion.2 ⟨⟨b, Ne.symm hne⟩, ⟨s', hfb.symm⟩⟩⟩
    obtain ⟨i, s₂, hs₂⟩ := mem_iUnion.1 hx2
    exact i.2 (L.injective (hs₂.trans hs₁.symm)).1
  subst hab
  rw [hkp, hkq]
  have hdeck : ∀ x (k : ℤ), D.stripHeight (x + deck k) = D.stripHeight x := D.stripHeight_add_deck
  exact ((((hL.slabJoined ⟨le_rfl, le_rfl⟩ a s s').add_deck_right kq).symm
    hdeck).add_deck_right kp).symm hdeck

end StripCuts

/-- **The movie of a planar surface.**  A planar surface below a level gives a connected movie of
plane diagrams of Euler characteristic `-m` from a closed curve without crossings to a diagram of
its boundary link, up to the numbering of the components. -/
theorem IsPlanarEmbedding.exists_planeMovie (hP : IsPlanarEmbedding c r f h)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hk : ∀ l t, k l t = f (holeCircle c r l t)) :
    ∃ (M : Diagram.PlaneMovie) (D₀ : Diagram.PlaneDiagram 1)
      (D₁ : Diagram.PlaneDiagram (m + 1)) (σ : Equiv.Perm (Fin (m + 1))),
      D₀.crossings = ∅ ∧ M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨m + 1, D₁⟩ ∧
      D₁.IsDiagramOf (k.reindex σ) ∧ M.euler = -(m : ℤ) ∧ M.IsConnected := by
  classical
  obtain ⟨h', hM⟩ := hP.exists_isPlanarMorse
  have hP' := hM.toIsPlanarEmbedding
  obtain ⟨p₀, hp₀, hp₀c, hp₀loc, hmin⟩ := hM.exists_min
  have hp₀P := roundHoledDisc_inner_subset hp₀
  have hcfin := hP'.finite_critical hM.nondegenerate
  obtain ⟨δ₂, hδ₂, hiso⟩ := hP'.exists_forall_isotopic k hk
  obtain ⟨η', δ₃, hw', hδ₃, hcol⟩ := hP'.exists_collar
  obtain ⟨δ₁, hδ₁, -, -, hmid⟩ := hP'.exists_levelMargin hw'
  -- the highest level
  have hcmax : ∃ T ∈ Ioo (1 / 2 - min (min δ₁ δ₂) δ₃) (1 / 2 : ℝ),
      ∀ z ∈ roundHoledDisc c r, fderiv ℝ h' z = 0 → h' z < T := by
    obtain ⟨b, hb, hb1⟩ : ∃ b < (1 / 2 : ℝ),
        ∀ z ∈ roundHoledDisc c r, fderiv ℝ h' z = 0 → h' z ≤ b := by
      obtain ⟨z₁, hz₁, hle⟩ := hcfin.exists_maximalFor h' _ ⟨p₀, hp₀P, hp₀c⟩
      refine ⟨h' z₁, hP'.lt_half_of_fderiv_eq_zero hz₁.1 hz₁.2, fun z hz h0 => ?_⟩
      exact (le_total (h' z) (h' z₁)).elim id fun hge => hle ⟨hz, h0⟩ hge
    obtain ⟨T, hT1, hT2⟩ := exists_between
      (max_lt (sub_lt_self (1 / 2 : ℝ) (lt_min (lt_min hδ₁ hδ₂) hδ₃)) hb)
    exact ⟨T, ⟨(le_max_left _ _).trans_lt hT1, hT2⟩,
      fun z hz h0 => (hb1 z hz h0).trans_lt ((le_max_right _ _).trans_lt hT1)⟩
  obtain ⟨T, ⟨hTδ, hT⟩, hcrit⟩ := hcmax
  obtain ⟨hδa, hδb⟩ : min (min δ₁ δ₂) δ₃ ≤ min δ₁ δ₂ ∧ min (min δ₁ δ₂) δ₃ ≤ δ₃ :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  -- a neighbourhood of the lowest point
  obtain ⟨U, hU, hUd⟩ := Knot.exists_forall_isDiagramOf_crossings_eq_empty
    Complex.finrank_real_complex hP'.contDiff_map.contDiffAt (x₀ := p₀) (by
      refine (injective_iff_map_eq_zero _).2 fun v hv => hP'.injective_fderiv p₀ hp₀P ?_
      rw [map_zero, (hP'.contDiff_map.differentiable (by simp) p₀).hasFDerivAt.prodMk
        (hP'.contDiff_height.differentiable (by simp) p₀).hasFDerivAt |>.fderiv]
      simp [hv, hp₀c])
  obtain ⟨D, hDp₀, hDU⟩ := hM.exists_stripCuts hp₀ hmin hT hcrit hU
  have hF := D.isSlabMap hP'
  have hg := D.isMorseHeight hM
  -- the critical values and the levels
  obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, ∀ x, x ∈ V ↔
      x ∈ Ioo D.t₀ T ∧ ∃ z ∈ roundHoledDisc c r, fderiv ℝ h' z = 0 ∧ h' z = x := by
    refine ⟨(hcfin.image h').toFinset.filter fun x => x ∈ Ioo D.t₀ T, fun x => ?_⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_image, mem_inter_iff,
      mem_ofPred_eq, and_assoc]
    tauto
  obtain ⟨N, t, v, htmono, htN, ht0, ht0V, hv, hvsurj⟩ :=
    exists_levels_separating D.level_lt V fun x hx => ((hV x).1 hx).1
  have htI : ∀ j, t j ∈ Icc D.t₀ T := fun j =>
    ⟨ht0.1.trans (htmono.monotone (Fin.zero_le j)), (htmono.monotone (Fin.le_last j)).trans htN.le⟩
  have hcritV : ∀ p, fderiv ℝ D.stripHeight p = 0 → D.stripHeight p ≤ T →
      D.stripHeight p ∈ V := by
    intro p hp hle
    rcases D.critical_cases hP' hp with ⟨hI, hmem, h0⟩ | ⟨j, -, hjT⟩
    · exact (hV _).2 ⟨hI, _, hmem, h0, (D.eq_of_mem_Icc hP' (Ioo_subset_Icc_self hI)).2.1⟩
    · exact absurd hle hjT.not_ge
  have hsep : ∀ j, t j ∉ V := fun j hj => by
    obtain ⟨i, hi⟩ := hvsurj _ hj
    obtain ⟨-, h1, h2⟩ := hv i
    rw [hi] at h1 h2
    exact absurd (Fin.castSucc_lt_iff_succ_le.1 (htmono.lt_iff_lt.1 h1))
      (htmono.lt_iff_lt.1 h2).not_ge
  have hreg : ∀ j p, fderiv ℝ D.stripHeight p = 0 → D.stripHeight p ≠ t j := fun j p hp he =>
    hsep j (he ▸ hcritV p hp (he ▸ (htI j).2))
  have hne₀ : ∀ w, D.t₀ ≤ h' w → w ≠ D.p₀ := fun w hw he => by
    have h1 := hmin _ (D.bottom ((0 : ℝ), D.u₁) D.lt_two).1
      (hDp₀ ▸ discPolar_ne D.norm_lt _)
    have h2 := (D.below ((0 : ℝ), D.u₁) le_rfl).2
    rw [he, hDp₀] at hw
    linarith
  have hne : ∀ j w, w ∈ roundHoledDisc c r → h' w = t j → w ≠ D.p₀ := fun j w _ he =>
    hne₀ w (he.symm ▸ (htI j).1)
  have hex : ∀ i, ∃ p, fderiv ℝ D.stripHeight p = 0 ∧ D.stripHeight p = v i := by
    intro i
    obtain ⟨hI, z, hz, hz0, hzv⟩ := (hV _).1 (hv i).1
    obtain ⟨p, hp⟩ := exists_discPolar_eq (A := D.A) D.norm_lt D.speed_pos (z := z)
      (hne₀ z (hzv.symm ▸ hI.1.le))
    have hI' : h' (discPolar D.p₀ D.A D.B p) ∈ Icc D.t₀ T := by
      rw [hp, hzv]; exact Ioo_subset_Icc_self hI
    have hgv := D.stripHeight_eq (hp.symm ▸ hz) hI'
    refine ⟨p, ?_, by rw [hgv, hp, hzv]⟩
    rw [(D.eq_of_mem_Icc hP' (hgv ▸ hI')).2.2.fderiv_eq,
      fderiv_comp_discPolar (hP'.contDiff_height.differentiable (by simp) _), hp, hz0,
      ContinuousLinearMap.zero_comp]
  choose cp hcp using hex
  have hcp' : ∀ i, fderiv ℝ D.stripHeight (cp i) = 0 ∧
      D.stripHeight (cp i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ D.stripHeight p = 0 → D.stripHeight p ∈ Icc (t i.castSucc) (t i.succ) →
        ∃ k : ℤ, p = cp i + deck k := by
    intro i
    refine ⟨(hcp i).1, (hcp i).2.symm ▸ (hv i).2, fun p hp hpI => ?_⟩
    obtain ⟨j, hj⟩ := hvsurj _ (hcritV p hp (hpI.2.trans (htI _).2))
    have hji : j = i := by
      obtain ⟨-, h1, h2⟩ := hv j
      rw [hj] at h1 h2
      refine le_antisymm ?_ ?_
      · exact Fin.castSucc_lt_succ_iff.1 (htmono.lt_iff_lt.1 (h1.trans_le hpI.2))
      · exact Fin.castSucc_lt_succ_iff.1 (htmono.lt_iff_lt.1 (hpI.1.trans_lt h2))
    exact hg.injOn (cp i) p (hcp i).1 hp (by rw [(hcp i).2, ← hj, hji])
  have hchain : IsSlabChain (fun _ => D.slabMap f) (fun _ => Icc D.t₀ T) t cp := by
    refine ⟨htmono, fun _ => hF, htI, fun i => Icc_subset_Icc (htI _).1 (htI _).2,
      fun i => Or.inl ⟨(hcp' i).1, hg.nondegenerate _ (hcp' i).1, (hcp' i).2⟩,
      fun i p _ => ⟨id, contDiffAt_id, Eventually.of_forall fun _ => rfl, ?_⟩,
      fun i q _ => ⟨q, rfl⟩⟩
    rw [fderiv_id]
    simp [ContinuousLinearMap.det]
  -- the lowest level
  have hregbot : ∀ p, D.stripHeight p ∈ Icc D.t₀ (t 0) → fderiv ℝ D.stripHeight p ≠ 0 :=
    fun p hp h0 => (ht0V _ (hcritV p h0 (hp.2.trans ht0.2))).not_ge hp.2
  obtain ⟨X₀, D₀, hX₀, hD₀⟩ := D.exists_levelDiagram_lowest hP' (f := f) hUd hDU ht0 hregbot
  have hbot : ∀ p q, D.stripHeight p = t 0 → D.stripHeight q = t 0 →
      SlabJoined D.stripHeight (t 0) (t 0) p q := by
    intro p q hp hq
    obtain ⟨a, s, kp, rfl⟩ := X₀.isLevelLink.surj p hp
    obtain ⟨b, s', kq, rfl⟩ := X₀.isLevelLink.surj q hq
    have hab : a = b := by
      have h1 : X₀.n = 1 := congrArg Sigma.fst hX₀
      exact Fin.ext (by omega)
    subst hab
    have hj := X₀.isLevelLink.slabJoined (a := t 0) (b := t 0) ⟨le_rfl, le_rfl⟩ a s s'
    exact (((hj.add_deck_right kq).symm D.stripHeight_add_deck).add_deck_right kp).symm
      D.stripHeight_add_deck
  obtain ⟨q, hq, hqinj, hqsurj⟩ := D.exists_centres hP'
  have hbelow : ∀ p, fderiv ℝ D.stripHeight p = 0 → ¬ D.stripHeight p < t 0 := fun p hp hlt =>
    (ht0V _ (hcritV p hp (hlt.le.trans ht0.2))).not_ge hlt.le
  have htop : ∀ p q, D.stripHeight p = t (Fin.last N) → D.stripHeight q = t (Fin.last N) →
      SlabJoined D.stripHeight (t (Fin.last N)) 1 p q →
      SlabJoined D.stripHeight (t (Fin.last N)) (t (Fin.last N)) p q := by
    intro p q hp hq hpq
    rw [htN] at hp hq hpq ⊢
    refine D.slabJoined_highest hP' hw' (fun z hz => ?_) (fun l => ((hcol T ⟨?_, hT⟩).2 l).2)
      (fun x hx h0 => hreg (Fin.last N) x h0 (hx.trans htN.symm))
      (fun w hw'' he => hne (Fin.last N) w hw'' (he.trans htN.symm)) hp hq hpq
    · linarith [hmid z hz, hδa, min_le_left δ₁ δ₂]
    · linarith [hδb]
  obtain ⟨hjoined, heuler⟩ := isJoined_and_euler_eq (F := D.slabMap f) (S := Icc D.t₀ T) hF
    (Icc_subset_Icc (htI _).1 (htI _).2) hg htmono (D.level_pos.trans_le (htI 0).1)
    (by rw [htN]; linarith [D.level_lt_half]) hreg hcp' hbelow q
    (fun j => ⟨(hq j).1, htN.symm ▸ (hq j).2⟩) hqinj
    (fun p hp hlt => hqsurj p hp (htN ▸ hlt)) hbot htop
  obtain ⟨M, Y, hM0, hMN, hMe, -, hMc⟩ := hchain.exists_planeMovie X₀ hjoined
  obtain ⟨n, L, γ, DY, hL, hDY⟩ := Y
  obtain ⟨himg, hcov, hdir⟩ := D.levelLink_image hP' (htI (Fin.last N)) (hne (Fin.last N)) hL
  obtain ⟨e, he⟩ := hiso T ⟨by linarith [hδa, min_le_right δ₁ δ₂], hT⟩ n L
    (fun a s => discPolar D.p₀ D.A D.B (γ a s))
    (fun a => contDiff_discPolar.comp (hL.contDiff a))
    (fun a s => ⟨(himg a s).1, (himg a s).2.1.trans htN, (himg a s).2.2⟩) hdir
    fun w hw hwT => hcov w hw (hwT.trans htN.symm)
  obtain rfl : n = m + 1 := by simpa using (Fintype.card_congr e).symm
  refine ⟨M, D₀, DY, e.symm, hD₀, hM0.trans hX₀, hMN, hDY.of_isotopic ?_, hMe.trans heuler, ?_⟩
  · have h1 := he.sublink e.symm.toEmbedding
    have h2 : (L.sublink e.toEmbedding).sublink e.symm.toEmbedding = L := by
      ext i s
      simp
    rwa [h2] at h1
  · exact ⟨⟨0, by rw [hM0.trans hX₀]; exact one_ne_zero⟩, hMc⟩

end Kirby.ExoticTrace
