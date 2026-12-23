/-
The sheets of a filling by parallel cores, continued across the attaching regions.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Cores

/-!
# Sheets of core fillings

In a handle a filling by parallel cores consists of the graphs of the functions of its profile,
which are only supposed to be continuous at the rim.  Read in an open extension of the handle,
each of them continues to a graph of a smooth function over a larger disc: the surface is smooth,
and at the rim its tangent planes project onto the plane of the core, as the cylinders of the
0-handle leave the handle transversely.

## Main results

* `Lasagna.IsSeparating.eq_of_near`: a point is near at most one strand.
* `Lasagna.IsHandleMaps.exists_sheet`: the continued sheet.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Radii `δ` of discs about the coordinates of the strands of a cable which lie in the unit disc,
those of one component being disjoint. -/
def IsSeparatingRadii (k : (Fin m → ℕ) × (Fin m → ℕ)) (δ : Strand k → ℝ) : Prop :=
  (∀ a, 0 < δ a) ∧ (∀ a : Strand k, ‖a.point‖ + δ a ≤ 1) ∧
    ∀ a b : Strand k, a.1 = b.1 → a ≠ b → δ a + δ b ≤ ‖a.point - b.point‖

/-- A separating distance gives separating radii. -/
theorem IsSeparating.radii {δ : ℝ} (h : IsSeparating k δ) : IsSeparatingRadii k fun _ => δ :=
  ⟨fun _ => h.1, h.2.1, fun a b hab hne => (two_mul δ).symm.trans_le (h.2.2 a b hab hne)⟩

/-- A point is in the disc of one strand at most. -/
theorem IsSeparatingRadii.eq_of_near {δ : Strand k → ℝ} (h : IsSeparatingRadii k δ) {a b : Strand k}
    (hab : a.1 = b.1) {u : ℂ} (ha : ‖u - a.point‖ < δ a) (hb : ‖u - b.point‖ < δ b) : a = b := by
  by_contra hne
  have h1 := h.2.2 a b hab hne
  have h2 := norm_sub_le_norm_sub_add_norm_sub a.point u b.point
  rw [norm_sub_rev a.point u] at h2
  linarith

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

open HandleChart in
/-- **The continued sheet.**  Let `Γ` be an extension of the handle of the strand `a` and `S` a
surface which is made of radial cylinders and of the graphs of a profile `z`, with boundary on the
sphere of radius `r`.  Near the graph of `z a` the surface is, read by `Γ`, the graph of a smooth
function on an open set around the closed disc. -/
theorem IsHandleMaps.exists_sheet (h : IsHandleMaps o T g η) {S : Surface (𝓡∂ 4) W} {r : ℝ}
    {δ : Strand k → ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hδ : IsSeparatingRadii k δ) {z : Strand k → ℂ → ℂ}
    (hzc : ∀ a, ContinuousOn (z a) (closedBall 0 1)) (hzs : ∀ a, ContDiffOn ℝ ∞ (z a) (ball 0 1))
    (hz1 : ∀ a, ∀ w ∈ sphere (0 : ℂ) 1, z a w = a.point)
    (hzδ : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, ‖z a w - a.point‖ < δ a)
    (hS : S.carrier =
      {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc r 1,
        x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} ∪
      {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)})
    (hbd : S.boundary ⊆ g '' closedBall 0 r) (a : Strand k) {U : Set (ℂ × ℂ)} {Γ : ℂ × ℂ → W}
    (hU : IsOpen U) (hgU : ∀ w ∈ closedBall (0 : ℂ) 1, (w, z a w) ∈ U)
    (hΓ : ∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ y) (hΓi : InjOn Γ U)
    (hΓη : EqOn Γ (η a.1) (U ∩ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1))) :
    ∃ (V : Set ℂ) (zt : ℂ → ℂ) (N : Set (ℂ × ℂ)), IsOpen V ∧ closedBall 0 1 ⊆ V ∧
      ContDiffOn ℝ ∞ zt V ∧ EqOn zt (z a) (closedBall 0 1) ∧
      (∀ w ∈ V, (w, zt w) ∈ U ∧ Γ (w, zt w) ∈ S.carrier) ∧ IsOpen N ∧ N ⊆ U ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, (w, z a w) ∈ N) ∧
      ∀ y ∈ N, Γ y ∈ S.carrier → y.1 ∈ V ∧ zt y.1 = y.2 := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, hι, hιi, hιd, -, -, -, hSc, hSb, -, -⟩ :=
    S.exists_parametrization'
  have : Nonempty W := ⟨g 0⟩
  have hD : ∀ w ∈ closedBall (0 : ℂ) 1,
      (w, z a w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun w hw => by
    refine ⟨hw, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := norm_le_norm_add_norm_sub' (z a w) a.point
    linarith [hzδ a w hw, hδ.2.1 a]
  have hgS : ∀ w ∈ closedBall (0 : ℂ) 1, Γ (w, z a w) ∈ range ι := fun w hw => by
    rw [← hSc, hS, hΓη ⟨hgU w hw, hD w hw⟩]
    exact Or.inr ⟨a, w, hw, rfl⟩
  -- inverse coordinates
  set G : W → ℂ × ℂ := invFunOn Γ U with hG
  have hGl : ∀ y ∈ U, G (Γ y) = y := fun y hy => hΓi.leftInvOn_invFunOn hy
  have hGd : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ G (Γ y) := fun y hy =>
    Manifold.isLocalDiffeomorphAt_invFunOn hU hΓi hy (hΓ y hy)
  have hUo : IsOpen (Γ '' U) := Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hΓ
  set q : X → ℂ × ℂ := G ∘ ι with hq
  set N₁ : Set X := ι ⁻¹' (Γ '' U) with hN₁
  have hN₁o : IsOpen N₁ := hUo.preimage hι.continuous
  have hqd : ∀ s ∈ N₁, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ q s ∧
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q s) := by
    rintro s ⟨y, hy, e⟩
    have hd := e ▸ hGd y hy
    refine ⟨hd.contMDiffAt.comp s (hι s), ?_⟩
    rw [hq, mfderiv_comp s (hd.contMDiffAt.mdifferentiableAt (by simp))
      ((hι s).mdifferentiableAt (by simp))]
    exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hιd s)
  set π : X → ℂ := fun s => (q s).1 with hπ
  set K : Set X := ι ⁻¹' (Γ '' ((fun w => (w, z a w)) '' closedBall (0 : ℂ) 1)) with hK
  have hgc : IsCompact (Γ '' ((fun w => (w, z a w)) '' closedBall (0 : ℂ) 1)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (continuousOn_id.prodMk (hzc a))).image_of_continuousOn fun y hy => by
        obtain ⟨w, hw, rfl⟩ := hy
        exact (hΓ _ (hgU w hw)).contMDiffAt.continuousAt.continuousWithinAt
  have hKc : IsCompact K := (hgc.isClosed.preimage hι.continuous).isCompact
  have hKN : ∀ s ∈ K, s ∈ N₁ ∧ π s ∈ closedBall (0 : ℂ) 1 ∧ q s = (π s, z a (π s)) ∧
      ι s = η a.1 (π s, z a (π s)) := by
    rintro s ⟨_, ⟨w, hw, rfl⟩, e⟩
    have e' : q s = (w, z a w) := by rw [hq, comp_apply, ← e, hGl _ (hgU w hw)]
    have hπw : π s = w := by rw [hπ]; exact congrArg Prod.fst e'
    rw [hπw]
    exact ⟨⟨_, hgU w hw, e⟩, hw, e', e.symm.trans (hΓη ⟨hgU w hw, hD w hw⟩)⟩
  have hint : ∀ s ∈ K, (𝓡∂ 2).IsInteriorPoint s := fun s hs => by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s).resolve_right fun hb => ?_
    obtain ⟨-, hw, -, e⟩ := hKN s hs
    obtain ⟨p, hp, e'⟩ := hbd (hSb ▸ mem_image_of_mem ι hb)
    rw [mem_closedBall_zero_iff] at hp
    have hp1 : ‖p‖ ≤ 1 := by linarith [hr.2]
    obtain ⟨-, hpT⟩ := (h.ball_eq_handle_iff hp1 (hD _ hw)).1 (e'.trans e)
    have : ‖p‖ = 1 := hpT ▸ mem_sphere_zero_iff_norm.1 (T a.1 _).2
    linarith [hr.2]
  -- the points of the surface near the graph
  have hsheet : ∀ s, ∀ y ∈ U, Γ y = ι s → ‖y.1‖ < 1 → ‖y.2 - a.point‖ < δ a →
      y.2 = z a y.1 := fun s y hy e h1 h2 => by
    have hy2 : ‖y.2‖ ≤ 1 := by
      have := norm_le_norm_add_norm_sub' y.2 a.point
      linarith [hδ.2.1 a]
    have hyD : y ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 hy2⟩
    rw [hΓη ⟨hy, hyD⟩] at e
    have hc : η a.1 y ∈ S.carrier := by rw [e, hSc]; exact mem_range_self s
    rw [hS] at hc
    rcases hc with ⟨b, t, ρ, hρ, e'⟩ | ⟨b, w, hw, e'⟩
    · refine absurd e'.symm (h.ball_ne_handle ?_ hyD h1)
      rw [norm_smul, Real.norm_of_nonneg (hr.1.le.trans hρ.1),
        mem_sphere_zero_iff_norm.1 (T b.1 (t, b.point)).2, mul_one]
      exact hρ.2
    · have hwD : (w, z b w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
        refine ⟨hw, mem_closedBall_zero_iff.2 ?_⟩
        have h1 := norm_le_norm_add_norm_sub' (z b w) b.point
        linarith [hzδ b w hw, hδ.2.1 b]
      obtain ⟨hi, rfl⟩ := (h.handle_eq_handle_iff hyD hwD).1 e'
      obtain rfl : a = b := hδ.eq_of_near hi h2 (hzδ b w hw)
      rfl
  -- the projection is a local diffeomorphism at the graph
  have hbij : ∀ s ∈ K, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s) := by
    intro s hs
    obtain ⟨hsN, hw, hqs, hιs⟩ := hKN s hs
    obtain ⟨hqs', hqi⟩ := hqd s hsN
    have hqm := hqs'.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hπd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s =
        (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q s) := by
      rw [show π = ⇑(ContinuousLinearMap.fst ℝ ℂ ℂ) ∘ q from rfl,
        mfderiv_comp s (ContinuousLinearMap.fst ℝ ℂ ℂ).mdifferentiableAt hqm,
        ContinuousLinearMap.mfderiv_eq]
      rfl
    have hinj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s) := by
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
      · -- in the open core the surface is the graph
        have hev : q =ᶠ[𝓝 s] fun s' => ((π s', z a (π s')) : ℂ × ℂ) := by
          have hO : IsOpen {y : ℂ × ℂ | ‖y.1‖ < 1 ∧ ‖y.2 - a.point‖ < δ a} :=
            (isOpen_lt continuous_fst.norm continuous_const).inter
              (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
          have hmem : q s ∈ {y : ℂ × ℂ | ‖y.1‖ < 1 ∧ ‖y.2 - a.point‖ < δ a} := by
            rw [hqs]
            exact ⟨hlt, hzδ a _ hw⟩
          filter_upwards [hN₁o.mem_nhds hsN,
            hqs'.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)] with s' hs' hs''
          obtain ⟨y, hy, e⟩ := hs'
          have e' : q s' = y := by rw [hq, comp_apply, ← e, hGl y hy]
          rw [mem_preimage, e'] at hs''
          show q s' = ((q s').1, z a (q s').1)
          rw [e', ← hsheet s' y hy e hs''.1 hs''.2]
        have hzd : DifferentiableAt ℝ (fun v => ((v, z a v) : ℂ × ℂ)) (π s) :=
          differentiableAt_id.prodMk (((hzs a).contDiffAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))).differentiableAt (by simp))
        have hπm : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) π s :=
          (ContinuousLinearMap.fst ℝ ℂ ℂ).mdifferentiableAt.comp s hqm
        intro u v e
        refine hqi ?_
        rw [hev.mfderiv_eq, show (fun s' => ((π s', z a (π s')) : ℂ × ℂ)) =
          (fun v => ((v, z a v) : ℂ × ℂ)) ∘ π from rfl,
          mfderiv_comp s hzd.mdifferentiableAt hπm]
        show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun v => ((v, z a v) : ℂ × ℂ)) (π s))
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s u) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun v => ((v, z a v) : ℂ × ℂ)) (π s))
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s v)
        exact congrArg _ e
      · -- at the rim
        obtain ⟨H⟩ := h.nonempty_handleChart
        set w := π s
        have hzw : z a w = a.point := hz1 a w (mem_sphere_zero_iff_norm.2 heq)
        have hdom : (w, a.point) ∈ handleDomain :=
          mem_handleDomain (by linarith) a.norm_point_lt
        have hHι : H a.1 (w, a.point) = ι s := by
          rw [hιs, hzw, H.eq_radial' a.1 w a.point heq.ge (by linarith) a.norm_point_lt, heq,
            show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
          exact (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T a.1 _).2).le
            (hzw ▸ hD w hw)).2 ⟨heq, rfl⟩
        set G' : W → ℂ × ℂ := invFunOn (H a.1) handleDomain with hG'
        have hHi : InjOn (H a.1) handleDomain := fun x hx y hy e =>
          (H.injective' a.1 a.1 x hx y hy e).2
        have hG'l : ∀ y ∈ handleDomain, G' (H a.1 y) = y := fun y hy => hHi.leftInvOn_invFunOn hy
        set N₂ : Set X := ι ⁻¹' (H a.1 '' handleDomain)
        have hN₂ : IsOpen N₂ := (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_handleDomain
          fun y hy => H.isLocalDiffeomorphAt' a.1 y hy).preimage hι.continuous
        have hs₂ : s ∈ N₂ := ⟨_, hdom, hHι⟩
        set q' : X → ℂ × ℂ := G' ∘ ι
        have hq's : q' s = (w, a.point) := by
          show G' (ι s) = _
          rw [← hHι, hG'l _ hdom]
        have hq'sm : ∀ s' ∈ N₂, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ q' s' := by
          rintro s' ⟨y, hy, e⟩
          exact (e ▸ (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_handleDomain hHi hy
            (H.isLocalDiffeomorphAt' a.1 y hy))).contMDiffAt.comp s' (hι s')
        -- the part outside the handle is flat
        set O : Set X := {s' | s' ∈ N₂ ∧ 1 < ‖(q' s').1‖ ∧ ‖(q' s').2 - a.point‖ < δ a}
        have hflat : ∀ s' ∈ O, (q' s').2 = a.point := by
          rintro s' ⟨⟨⟨v, u⟩, ⟨hv, hu⟩, e⟩, h1, h2⟩
          have e' : q' s' = (v, u) := by
            show G' (ι s') = _
            rw [← e, hG'l _ ⟨hv, hu⟩]
          rw [e'] at h1 h2
          rw [e']
          rw [mem_ball_zero_iff] at hv hu
          rw [H.eq_radial' a.1 v u h1.le hv hu] at e
          have hP : ‖(2 - ‖v‖) • (T a.1 (v.arg, u) : EuclideanSpace ℝ (Fin 4))‖ = 2 - ‖v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith),
              mem_sphere_zero_iff_norm.1 (T a.1 (v.arg, u)).2, mul_one]
          have hc : ι s' ∈ S.carrier := hSc ▸ mem_range_self s'
          rw [hS, ← e] at hc
          rcases hc with ⟨b, t, ρ, hρ, e''⟩ | ⟨b, w', hw', e''⟩
          · have hn : ‖ρ • (T b.1 (t, b.point) : EuclideanSpace ℝ (Fin 4))‖ = ρ := by
              rw [norm_smul, Real.norm_of_nonneg (hr.1.le.trans hρ.1),
                mem_sphere_zero_iff_norm.1 (T b.1 (t, b.point)).2, mul_one]
            have e3 := h.injOn_ball (mem_closedBall_zero_iff.2 (by rw [hP]; linarith))
              (mem_closedBall_zero_iff.2 (by rw [hn]; exact hρ.2)) e''
            have e4 : 2 - ‖v‖ = ρ := by rw [← hP, e3, hn]
            rw [e4] at e3
            have e5 := T.injective (Subtype.ext (smul_right_injective _
              (by linarith : ρ ≠ 0) e3))
            obtain ⟨hi, hu', -⟩ := e5
            rw [hu'] at h2 ⊢
            rw [hδ.eq_of_near hi h2 (by rw [sub_self, norm_zero]; exact hδ.1 _)]
          · have hbD : (w', z b w') ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
              refine ⟨hw', mem_closedBall_zero_iff.2 ?_⟩
              have h1 := norm_le_norm_add_norm_sub' (z b w') b.point
              linarith [hzδ b w' hw', hδ.2.1 b]
            obtain ⟨-, hpT⟩ := (h.ball_eq_handle_iff (by rw [hP]; linarith) hbD).1 e''
            rw [hpT, mem_sphere_zero_iff_norm.1 (T b.1 _).2] at hP
            linarith
        have hO : IsOpen O := by
          refine isOpen_iff_mem_nhds.2 fun s' hs' => ?_
          filter_upwards [hN₂.mem_nhds hs'.1, ((hq'sm s' hs'.1).continuousAt).preimage_mem_nhds
            (((isOpen_lt continuous_const continuous_fst.norm).inter
              (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)).mem_nhds
              (⟨hs'.2.1, hs'.2.2⟩ : q' s' ∈ {y : ℂ × ℂ | 1 < ‖y.1‖} ∩
                {y | ‖y.2 - a.point‖ < δ a}))] with x hx hx' using ⟨hx, hx'.1, hx'.2⟩
        have hclos : s ∈ closure O := by
          rw [(hι.continuous.isClosedEmbedding hιi).isEmbedding.closure_eq_preimage_closure_image]
          show ι s ∈ closure (ι '' O)
          have hc : ContinuousAt (fun t : ℝ => H a.1 (((1 + t : ℝ) : ℂ) * w, a.point)) 0 := by
            refine (H.isLocalDiffeomorphAt' a.1 _ hdom).contMDiffAt.continuousAt.comp_of_eq
              (by fun_prop) ?_
            simp
          have hlim : Tendsto (fun t : ℝ => H a.1 (((1 + t : ℝ) : ℂ) * w, a.point)) (𝓝[>] 0)
              (𝓝 (ι s)) := by
            rw [← hHι]
            have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            simpa using this
          refine mem_closure_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - r by linarith [hr.2])] with t ht
          have hn : ‖((1 + t : ℝ) : ℂ) * w‖ = 1 + t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), heq, mul_one]
          have hd' : ((((1 + t : ℝ) : ℂ) * w, a.point) : ℂ × ℂ) ∈ handleDomain :=
            mem_handleDomain (by rw [hn]; linarith [ht.2, hr.1]) a.norm_point_lt
          have hcS : H a.1 (((1 + t : ℝ) : ℂ) * w, a.point) ∈ S.carrier := by
            rw [hS]
            refine Or.inl ⟨a, Complex.arg (((1 + t : ℝ) : ℂ) * w), 2 - (1 + t),
              ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
            rw [H.eq_radial' _ _ _ (by rw [hn]; linarith [ht.1]) (by rw [hn]; linarith [ht.2, hr.1])
              a.norm_point_lt, hn]
          rw [hSc] at hcS
          obtain ⟨s', hs'⟩ := hcS
          have e : q' s' = (((1 + t : ℝ) : ℂ) * w, a.point) := by
            show G' (ι s') = _
            rw [hs', hG'l _ hd']
          refine ⟨s', ⟨⟨_, hd', hs'.symm⟩, ?_, ?_⟩, hs'⟩
          · rw [e, hn]; linarith [ht.1]
          · rw [e, sub_self, norm_zero]; exact hδ.1 a
        -- so the differential of the second coordinate vanishes at the rim
        set f : X → ℂ := fun s' => (q' s').2 with hf
        have hfd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s = 0 := by
          set e := extChartAt (𝓡∂ 2) s
          have htgt : e.target ∈ 𝓝 (e s) :=
            mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 (hint s hs))
          have hfs : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f s :=
            (ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp s (hq'sm s hs₂)
          set φ : EuclideanSpace ℝ (Fin 2) → ℂ := f ∘ e.symm with hφ
          have hφs : ContDiffAt ℝ ∞ φ (e s) := by
            have h1 := (contMDiffAt_iff.1 hfs).2
            simp only [OpenPartialHomeomorph.extend, mfld_simps] at h1
            exact h1.contDiffAt (mem_of_superset htgt (extChartAt_target_subset_range s))
          obtain ⟨P, hP, hPφ⟩ := hφs.contDiffOn (m := 1) (by simp) (by simp)
          obtain ⟨P', hP'P, hP'o, hsP'⟩ := _root_.mem_nhds_iff.1
            (inter_mem hP htgt)
          have hcont : ContinuousOn (fderiv ℝ φ) P' :=
            (hPφ.mono (hP'P.trans inter_subset_left)).continuousOn_fderiv_of_isOpen hP'o le_rfl
          have hcl : e s ∈ closure (P' ∩ e.symm ⁻¹' O) := by
            have hmem : ∀ V ∈ 𝓝 (e s), ∃ y ∈ V, y ∈ P' ∩ e.symm ⁻¹' O := by
              intro V hV
              have hsrc : e.source ∩ e ⁻¹' (V ∩ P') ∈ 𝓝 s := inter_mem
                (extChartAt_source_mem_nhds s) ((continuousAt_extChartAt s).preimage_mem_nhds
                  (inter_mem hV (hP'o.mem_nhds hsP')))
              obtain ⟨x, hx, hxO⟩ := mem_closure_iff_nhds.1 hclos _ hsrc
              exact ⟨e x, hx.2.1, hx.2.2, by rwa [mem_preimage, e.left_inv hx.1]⟩
            exact mem_closure_iff_nhds.2 fun V hV =>
              let ⟨y, hy, hy'⟩ := hmem V hV; ⟨y, hy, hy'⟩
          have hzero : EqOn (fderiv ℝ φ) 0 (P' ∩ e.symm ⁻¹' O) := fun y hy => by
            have : φ =ᶠ[𝓝 y] fun _ => a.point := by
              have hyc : ContinuousAt e.symm y := by
                have hyt := (hP'P hy.1).2
                exact (continuousOn_extChartAt_symm s).continuousAt
                  (mem_of_superset (hP'o.mem_nhds hy.1) fun x hx => (hP'P hx).2)
              filter_upwards [hyc.preimage_mem_nhds (hO.mem_nhds hy.2)] with x hx
              exact hflat _ hx
            rw [this.fderiv_eq]
            simp
          have h0 : fderiv ℝ φ (e s) = 0 := by
            have hc : ContinuousWithinAt (fderiv ℝ φ) (P' ∩ e.symm ⁻¹' O) (e s) :=
              (hcont (e s) hsP').mono inter_subset_left
            simpa [closure_singleton] using hc.mem_closure hcl
              (t := {(0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)}) hzero
          rw [(hfs.mdifferentiableAt (by simp)).mfderiv]
          simp only [writtenInExtChartAt, mfld_simps]
          show fderivWithin ℝ φ (range (𝓡∂ 2)) (e s) = 0
          rw [fderivWithin_of_mem_nhds (mem_of_superset htgt (extChartAt_target_subset_range s)),
            h0]
        -- the change of coordinates fixes the vertical at the rim
        set Ψ : ℂ × ℂ → ℂ × ℂ := G ∘ H a.1 with hΨ
        have hHs : H a.1 (w, a.point) ∈ Γ '' U := hHι ▸ hsN
        obtain ⟨y₀, hy₀, hy₀e⟩ := hHs
        have hΨd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) Ψ (w, a.point) :=
          ((hy₀e ▸ hGd y₀ hy₀).contMDiffAt.mdifferentiableAt (by simp)).comp (w, a.point)
            ((H.isLocalDiffeomorphAt' a.1 _ hdom).contMDiffAt.mdifferentiableAt (by simp))
        have hΨi : Injective (fderiv ℝ Ψ (w, a.point)) := by
          rw [← mfderiv_eq_fderiv, hΨ, mfderiv_comp (w, a.point)
            ((hy₀e ▸ hGd y₀ hy₀).contMDiffAt.mdifferentiableAt (by simp))
            ((H.isLocalDiffeomorphAt' a.1 _ hdom).contMDiffAt.mdifferentiableAt (by simp))]
          exact ((hy₀e ▸ hGd y₀ hy₀).mfderivToContinuousLinearEquiv (by simp)).injective.comp
            ((H.isLocalDiffeomorphAt' a.1 _ hdom).mfderivToContinuousLinearEquiv
              (by simp)).injective
        have hvert : ∀ b : ℂ, fderiv ℝ Ψ (w, a.point) (0, b) = (0, b) := fun b => by
          have hl : HasFDerivAt (fun u : ℂ => ((w, u) : ℂ × ℂ))
              (ContinuousLinearMap.inr ℝ ℂ ℂ) a.point := hasFDerivAt_prodMk_right w a.point
          have hc := (mdifferentiableAt_iff_differentiableAt.1 hΨd).hasFDerivAt.comp a.point hl
          have hev : (Ψ ∘ fun u : ℂ => ((w, u) : ℂ × ℂ)) =ᶠ[𝓝 a.point]
              fun u => ((w, u) : ℂ × ℂ) := by
            have hwp : (w, a.point) ∈ U := hzw ▸ hgU w hw
            filter_upwards [(hU.preimage (by fun_prop : Continuous fun u : ℂ => (w, u))).mem_nhds
              (show a.point ∈ (fun u : ℂ => (w, u)) ⁻¹' U from hwp),
              continuous_norm.continuousAt.preimage_mem_nhds
                (Iio_mem_nhds a.norm_point_lt)] with u huU hu
            rw [mem_preimage, mem_Iio] at hu
            have hy : (w, u) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
              ⟨hw, mem_closedBall_zero_iff.2 hu.le⟩
            show G (H a.1 (w, u)) = (w, u)
            have e1 : g (T a.1 (w.arg, u)) = η a.1 (w, u) :=
              (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T a.1 (w.arg, u)).2).le hy).2
                ⟨heq, rfl⟩
            rw [H.eq_radial' a.1 w u heq.ge (by linarith) hu, heq,
              show (2 : ℝ) - 1 = 1 by norm_num, one_smul, e1, ← hΓη ⟨huU, hy⟩, hGl _ huU]
          have := congrArg (fun D : ℂ →L[ℝ] ℂ × ℂ => D b)
            ((hc.congr_of_eventuallyEq hev.symm).unique hl)
          simpa using this
        have hqd' : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q s =
            (fderiv ℝ Ψ (w, a.point)).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q' s) := by
          have hev : q =ᶠ[𝓝 s] Ψ ∘ q' := by
            filter_upwards [hN₂.mem_nhds hs₂] with s' hs'
            obtain ⟨y, hy, e⟩ := hs'
            show G (ι s') = G (H a.1 (G' (ι s')))
            rw [← e, hG'l y hy]
          rw [hev.mfderiv_eq, mfderiv_comp s (by rw [hq's]; exact hΨd)
            ((hq'sm s hs₂).mdifferentiableAt (by simp)), hq's, mfderiv_eq_fderiv]
          rfl
        rw [injective_iff_map_eq_zero]
        intro v hv
        set d : ℂ × ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q' s v with hd
        have hd2 : d.2 = 0 := by
          have e : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s =
              (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q' s) := by
            rw [show f = ⇑(ContinuousLinearMap.snd ℝ ℂ ℂ) ∘ q' from rfl,
              mfderiv_comp s (ContinuousLinearMap.snd ℝ ℂ ℂ).mdifferentiableAt
                ((hq'sm s hs₂).mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
            rfl
          exact (congrArg (fun D => (D v : ℂ)) (e.symm.trans hfd) :)
        have h1 : (fderiv ℝ Ψ (w, a.point) d).1 = 0 := by
          have : ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) q s v : ℂ × ℂ)).1 = 0 := by
            rw [hπd] at hv
            exact hv
          rw [hqd'] at this
          exact this
        have h2 : d = (0, (fderiv ℝ Ψ (w, a.point) d).2) := hΨi (by
          rw [hvert]
          exact Prod.ext h1 rfl)
        have h3 : d = 0 := Prod.ext ((congrArg Prod.fst h2).trans rfl) hd2
        refine hqi ?_
        rw [map_zero, hqd']
        show fderiv ℝ Ψ (w, a.point) d = 0
        rw [h3, map_zero]
    refine ⟨hinj, ?_⟩
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) π s
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hinj
  have hK₁ : ∀ s ∈ K, IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ π s := fun s hs =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint s hs)
      (mem_of_superset (hN₁o.mem_nhds (hKN s hs).1) fun x hx =>
        (ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt.comp x (hqd x hx).1)
      (hbij s hs)
  have hKi : InjOn π K := fun s hs s' hs' e => hιi (by
    rw [(hKN s hs).2.2.2, (hKN s' hs').2.2.2, e])
  obtain ⟨N₀, hN₀, hN₀i⟩ := hKi.exists_mem_nhdsSet hKc
    (fun s hs => (hK₁ s hs).contMDiffAt.continuousAt) fun s hs => by
      obtain ⟨Φ, hsΦ, hΦ⟩ := hK₁ s hs
      exact ⟨Φ.source, Φ.open_source.mem_nhds hsΦ,
        fun x hx y hy e => Φ.injOn hx hy (by rwa [← hΦ hx, ← hΦ hy])⟩
  set N : Set X := interior N₀ ∩ N₁ ∩ {s | IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ π s} with hN
  have hNo : IsOpen N := (isOpen_interior.inter hN₁o).inter (isOpen_iff_mem_nhds.2
    fun s ⟨Φ, hsΦ, hΦ⟩ => mem_of_superset (Φ.open_source.mem_nhds hsΦ) fun x hx => ⟨Φ, hx, hΦ⟩)
  have hKN' : K ⊆ N := fun s hs =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hN₀ hs, (hKN s hs).1⟩, hK₁ s hs⟩
  have hNi : InjOn π N := hN₀i.mono fun s hs => interior_subset hs.1.1
  have : Nonempty X := ⟨(hgS 0 (mem_closedBall_self zero_le_one)).choose⟩
  set P : ℂ → X := invFunOn π N with hP
  have hPl : ∀ s ∈ N, P (π s) = s := fun s hs => hNi.leftInvOn_invFunOn hs
  have hKw : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ s ∈ K, π s = w ∧ q s = (w, z a w) := by
    intro w hw
    obtain ⟨s, hs⟩ := hgS w hw
    have e : q s = (w, z a w) := by rw [hq, comp_apply, hs, hGl _ (hgU w hw)]
    exact ⟨s, ⟨_, mem_image_of_mem _ hw, hs.symm⟩, congrArg Prod.fst e, e⟩
  have hVo : IsOpen (π '' N) := isOpen_iff_mem_nhds.2 fun _ ⟨s, hs, e⟩ => e ▸ by
    obtain ⟨Φ, hsΦ, hΦ⟩ := hs.2
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hNo) inter_subset_left).mem_nhds ⟨s, ⟨hsΦ, hs⟩, (hΦ hsΦ).symm⟩) ?_
    rintro _ ⟨x, ⟨hxΦ, hx⟩, rfl⟩
    exact ⟨x, hx, hΦ hxΦ⟩
  refine ⟨π '' N, fun w => (q (P w)).2,
    U ∩ Γ ⁻¹' (ι '' Nᶜ)ᶜ, hVo,
    fun w hw => ?_, ?_, fun w hw => ?_, ?_, ?_, inter_subset_left, fun w hw => ?_,
    fun y hy hc => ?_⟩
  · obtain ⟨s, hs, e, -⟩ := hKw w hw
    exact ⟨s, hKN' hs, e⟩
  · rintro _ ⟨s, hs, rfl⟩
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hNo hNi hs hs.2).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => (q (P w)).2) (π s) :=
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp _
        (hqd s hs.1.2).1).comp_of_eq h1 (hPl s hs)
    exact (contMDiffAt_iff_contDiffAt.1 h2).contDiffWithinAt
  · obtain ⟨s, hs, e, e'⟩ := hKw w hw
    show (q (P w)).2 = _
    rw [← e, hPl s (hKN' hs), e', e]
  · intro w hw
    obtain ⟨s, hs, rfl⟩ := hw
    dsimp only
    obtain ⟨y, hy, e⟩ := hs.1.2
    have e' : q s = y := by rw [hq, comp_apply, ← e, hGl y hy]
    have e2 : ((π s, (q (P (π s))).2) : ℂ × ℂ) = y := by rw [hPl s hs, ← e']
    rw [e2, e, hSc]
    exact ⟨hy, mem_range_self s⟩
  · have hΓc : ContinuousOn Γ U := fun y hy =>
      (hΓ y hy).contMDiffAt.continuousAt.continuousWithinAt
    exact hΓc.isOpen_inter_preimage hU
      ((hNo.isClosed_compl.isCompact.image hι.continuous).isClosed.isOpen_compl)
  · obtain ⟨s, hs, e, e'⟩ := hKw w hw
    refine ⟨hgU w hw, ?_⟩
    rintro ⟨s', hs', e''⟩
    obtain ⟨-, -, -, e3⟩ := hKN s hs
    rw [hΓη ⟨hgU w hw, hD w hw⟩, ← e, ← e3] at e''
    exact hs' (hιi e'' ▸ hKN' hs)
  · obtain ⟨s, hs⟩ := hSc ▸ hc
    have hsN : s ∈ N := by_contra fun h' => hy.2 ⟨s, h', hs⟩
    have e : q s = y := by rw [hq, comp_apply, hs, hGl y hy.1]
    refine ⟨⟨s, hsN, congrArg Prod.fst e⟩, ?_⟩
    show (q (P y.1)).2 = y.2
    rw [← e]
    exact congrArg (fun x => (q x).2) (hPl s hsN)

end Lasagna

end
