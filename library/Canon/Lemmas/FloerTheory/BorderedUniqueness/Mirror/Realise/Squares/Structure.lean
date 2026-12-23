/-
The complex structure of a space glued from squares.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Local
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The glued squares as a Riemann surface

A chart is adapted when near every point of a square other than a corner it is a holomorphic
function of the point with a derivative that does not vanish.  Changes of adapted charts are
holomorphic off the finitely many points of corners, and so everywhere.  The charts inside a
square, on a side and at a point of corners are adapted.

## Main definitions

* `FloerTheory.BorderedUniqueness.SquareGluing.IsAdapted`: adapted charts.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.exists_inner_chart`, `exists_side_chart`,
  `exists_vert_chart`: the three kinds of charts.
* `FloerTheory.BorderedUniqueness.SquareGluing.hasDerivAt_change`: changes of charts.
* The instance `RiemannSurface S.Space`.
-/

noncomputable section

open Set Metric Complex Topology Filter
open scoped Real Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

namespace SquareGluing

variable {Q : Type} (S : SquareGluing Q)

/-- The point of a corner. -/
def IsVertexPoint (x : S.Space) : Prop :=
  ∃ c, x = S.pt (S.vert c)

theorem isVertexPoint_iff (p : S.Point) : S.IsVertexPoint (S.pt p) ↔ ∃ c, p = S.vert c := by
  refine ⟨?_, fun ⟨c, h⟩ => ⟨c, h ▸ rfl⟩⟩
  rintro ⟨c, h⟩
  obtain ⟨c', -, e⟩ := (S.pt_eq_pt_vert).1 h.symm
  exact ⟨c', e⟩

theorem finite_isVertexPoint [Finite Q] : {x | S.IsVertexPoint x}.Finite :=
  (finite_range fun c => S.pt (S.vert c)).subset fun _ ⟨c, h⟩ => ⟨c, h.symm⟩

/-- Near a point other than a corner the chart is a holomorphic function of the point. -/
def IsAdapted (e : OpenPartialHomeomorph S.Space ℂ) : Prop :=
  ∀ p : S.Point, S.pt p ∈ e.source → (∀ c, p ≠ S.vert c) →
    ∃ g : ℂ → ℂ, (∀ᶠ z in 𝓝 p.2.1, DifferentiableAt ℂ g z) ∧ deriv g p.2.1 ≠ 0 ∧
      ∀ᶠ p' in 𝓝 p, e (S.pt p') = g p'.2.1

variable {S}

/-- A property near a point of a square holds at the nearby points of the square. -/
theorem eventually_square {p : S.Point} {R : S.Point → Prop} (h : ∀ᶠ p' in 𝓝 p, R p') :
    ∀ᶠ z in 𝓝 p.2.1, ∀ hz : z ∈ square, R ⟨p.1, ⟨z, hz⟩⟩ := by
  obtain ⟨q, z₀⟩ := p
  have h' := (continuous_sigmaMk (i := q) (σ := fun _ : Q => square)).continuousAt.tendsto.eventually h
  rw [nhds_subtype_eq_comap, eventually_comap] at h'
  exact h'.mono fun z hz hzs => hz ⟨z, hzs⟩ rfl

/-- Charts made of pieces with holomorphic functions are adapted. -/
theorem IsPieceSystem.isAdapted {ι : Type*} {q : ι → Q} {z : ι → ℂ} {r : ℝ} {f : ι → ℂ → ℂ}
    {ρ : ℝ} (h : S.IsPieceSystem q z r f ρ) {e : OpenPartialHomeomorph S.Space ℂ}
    (hs : e.source = S.pt '' (⋃ i, S.openDisc (q i) (z i) r))
    (he : ∀ i, ∀ p ∈ S.disc (q i) (z i) r, e (S.pt p) = f i p.2.1)
    (hd : ∀ i, ∀ p ∈ S.openDisc (q i) (z i) r, (∀ c, p ≠ S.vert c) →
      (∀ᶠ w in 𝓝 p.2.1, DifferentiableAt ℂ (f i) w) ∧ deriv (f i) p.2.1 ≠ 0) :
    S.IsAdapted e := by
  intro p hp hv
  rw [hs] at hp
  obtain ⟨p', hp', hpe⟩ := hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
  obtain ⟨i, hi⟩ := h.saturated j p' hj p hpe.symm
  obtain ⟨h1, h2⟩ := hd i p hi hv
  refine ⟨f i, h1, h2, ?_⟩
  filter_upwards [(S.isOpen_openDisc _ _ _).mem_nhds hi] with p'' hp''
  exact he i p'' (S.openDisc_subset_disc _ _ _ hp'')

/-- Composing with a similarity keeps a chart adapted. -/
theorem IsAdapted.transHomeomorph {e : OpenPartialHomeomorph S.Space ℂ} (he : S.IsAdapted e)
    {L : ℂ ≃ₜ ℂ} {a b : ℂ} (ha : a ≠ 0) (hL : ∀ w, L w = a * w + b) :
    S.IsAdapted (e.transHomeomorph L) := by
  intro p hp hv
  obtain ⟨g, hg, hg0, hge⟩ := he p hp hv
  refine ⟨fun z => a * g z + b, hg.mono fun z hz => (hz.const_mul a).add_const b, ?_,
    hge.mono fun p' hp' => ?_⟩
  · rw [((hg.self_of_nhds.hasDerivAt.const_mul a).add_const b).deriv]
    exact mul_ne_zero ha hg0
  · rw [e.transHomeomorph_apply, Function.comp_apply, hp', hL]

theorem continuous_cornerCoord (k : ZMod 4) : Continuous (cornerCoord k) := by
  unfold cornerCoord
  fun_prop

theorem hasDerivAt_cornerCoord (k : ZMod 4) (z : ℂ) :
    HasDerivAt (cornerCoord k) (turn k)⁻¹ z := by
  unfold cornerCoord
  simpa [div_eq_mul_inv] using ((hasDerivAt_id z).sub_const (vertex k)).mul_const (turn k)⁻¹

theorem hasDerivAt_sideFun (s : Q × ZMod 4) (t : ℝ) (b : Bool) (z : ℂ) :
    HasDerivAt (S.sideFun s t b) ((bif b then -1 else 1) * (turn (S.sideSquare s b).2)⁻¹) z :=
  (((hasDerivAt_cornerCoord _ z).sub_const _).const_mul _)

variable [Finite Q]

/-- The branches are holomorphic off the centre. -/
theorem hasDerivAt_vertFun {c : Q × ZMod 4} {i : Fin (S.order c)} {z : ℂ} (hz : z ∈ square)
    (h0 : z ≠ vertex (S.cornerAt c i).2) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (S.vertFun c i) d z := by
  obtain ⟨hre, him⟩ := (cornerCoord_re_im (S.cornerAt c i).2 z).1.1 hz
  have hw : cornerCoord (S.cornerAt c i).2 z ≠ 0 := by
    rw [← cornerCoord_vertex (S.cornerAt c i).2]
    exact fun e => h0 (cornerCoord_injective _ e)
  have hs : cornerCoord (S.cornerAt c i).2 z ∈ slitPlane := by
    rcases hre.1.eq_or_lt with h | h
    · exact Or.inr fun e => hw (Complex.ext h.symm e)
    · exact Or.inl h
  have hn := S.order_pos c
  refine ⟨_, ?_, ((hasDerivAt_cornerCoord (S.cornerAt c i).2 z).cpow_const
    (c := ((4 / S.order c : ℝ) : ℂ)) hs).const_mul _⟩
  have hp : (0 : ℝ) < 4 / S.order c := by positivity
  refine mul_ne_zero (exp_ne_zero _) (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hp.ne') ?_)
    (inv_ne_zero (turn_ne_zero _)))
  exact fun e => hw (cpow_eq_zero_iff _ _ |>.1 e).1

omit [Finite Q] in
theorem eventually_differentiableAt_vertFun {c : Q × ZMod 4} {i : Fin (S.order c)} {z : ℂ}
    (hz : z ∈ square) (h0 : z ≠ vertex (S.cornerAt c i).2) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (S.vertFun c i) w := by
  obtain ⟨hre, -⟩ := (cornerCoord_re_im (S.cornerAt c i).2 z).1.1 hz
  have hw : cornerCoord (S.cornerAt c i).2 z ≠ 0 := by
    rw [← cornerCoord_vertex (S.cornerAt c i).2]
    exact fun e => h0 (cornerCoord_injective _ e)
  have hs : cornerCoord (S.cornerAt c i).2 z ∈ slitPlane := by
    rcases hre.1.eq_or_lt with h | h
    · exact Or.inr fun e => hw (Complex.ext h.symm e)
    · exact Or.inl h
  filter_upwards [(continuous_cornerCoord _).continuousAt.preimage_mem_nhds
    (isOpen_slitPlane.mem_nhds hs)] with w hw'
  exact (((hasDerivAt_cornerCoord _ w).cpow_const hw').const_mul _).differentiableAt

variable (S)

/-- A chart inside a square. -/
theorem exists_inner_chart (q : Q) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (h : closedBall z₀ r ⊆ openSquare) :
    ∃ e : OpenPartialHomeomorph S.Space ℂ, S.IsAdapted e ∧
      e.source = S.pt '' S.openDisc q z₀ r ∧ e.target = ball 0 r ∧
      ∀ p ∈ S.disc q z₀ r, e (S.pt p) = p.2.1 - z₀ := by
  obtain ⟨e, hs, ht, he⟩ := (S.isPieceSystem_inner q h).exists_chart hr
  refine ⟨e, (S.isPieceSystem_inner q h).isAdapted hs he fun _ p _ _ => ⟨?_, ?_⟩,
    by rwa [iUnion_const] at hs, ht, he ()⟩
  · exact Eventually.of_forall fun w => differentiableAt_id.sub_const z₀
  · simp

/-- A chart at a point of a side. -/
theorem exists_side_chart (s : Q × ZMod 4) {t r : ℝ} (hr : 0 < r) (ht : 2 * r < t)
    (ht' : 2 * r < 1 - t) :
    ∃ e : OpenPartialHomeomorph S.Space ℂ, S.IsAdapted e ∧
      e.source = S.pt '' (⋃ b, S.openDisc (S.sideSquare s b).1
        (sidePoint (S.sideSquare s b).2 (sideTime t b)) r) ∧
      e.target = ball 0 r ∧
      ∀ b, ∀ p ∈ S.disc (S.sideSquare s b).1 (sidePoint (S.sideSquare s b).2 (sideTime t b)) r,
        e (S.pt p) = S.sideFun s t b p.2.1 := by
  obtain ⟨e, hs, htg, he⟩ := (S.isPieceSystem_side s hr.le ht ht').exists_chart hr
  refine ⟨e, (S.isPieceSystem_side s hr.le ht ht').isAdapted hs he fun b p _ _ => ⟨?_, ?_⟩,
    hs, htg, he⟩
  · exact Eventually.of_forall fun w => (hasDerivAt_sideFun s t b w).differentiableAt
  · rw [(hasDerivAt_sideFun s t b p.2.1).deriv]
    cases b <;> simp [turn_ne_zero]

/-- A chart at a point of corners. -/
theorem exists_vert_chart (c : Q × ZMod 4) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ e : OpenPartialHomeomorph S.Space ℂ, S.IsAdapted e ∧
      e.source = S.pt '' (⋃ i, S.openDisc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r) ∧
      e.target = ball 0 (r ^ (4 / S.order c : ℝ)) ∧
      ∀ i, ∀ p ∈ S.disc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r,
        e (S.pt p) = S.vertFun c i p.2.1 := by
  have h := S.isPieceSystem_vert c hr hr'
  obtain ⟨e, hs, htg, he⟩ := h.exists_chart (Real.rpow_pos_of_pos hr _)
  refine ⟨e, h.isAdapted hs he fun i p hp hv => ?_, hs, htg, he⟩
  have h0 : p.2.1 ≠ vertex (S.cornerAt c i).2 := fun e' =>
    hv (S.cornerAt c i) (S.point_ext hp.1 e')
  obtain ⟨d, hd0, hd⟩ := hasDerivAt_vertFun p.2.2 h0
  exact ⟨eventually_differentiableAt_vertFun p.2.2 h0, hd.deriv.symm ▸ hd0⟩

/-- Every point has an adapted chart. -/
theorem exists_adapted (x : S.Space) :
    ∃ e : OpenPartialHomeomorph S.Space ℂ, x ∈ e.source ∧ S.IsAdapted e := by
  obtain ⟨p, rfl⟩ := S.surjective_pt x
  by_cases hi : p.2.1 ∈ openSquare
  · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_openSquare.mem_nhds hi)
    obtain ⟨e, he, hs, -, -⟩ := S.exists_inner_chart p.1 hr hsub
    exact ⟨e, hs ▸ ⟨p, ⟨rfl, by simpa using hr⟩, rfl⟩, he⟩
  obtain ⟨k, t, ht, hz⟩ := exists_sidePoint p.2.2 hi
  have hvert : ∀ k', p.2.1 = vertex k' →
      ∃ e : OpenPartialHomeomorph S.Space ℂ, S.pt p ∈ e.source ∧ S.IsAdapted e := fun k' hk => by
    obtain ⟨e, he, hs, -, -⟩ := S.exists_vert_chart (p.1, k') (r := 1 / 4) (by norm_num)
      (by norm_num)
    refine ⟨e, hs ▸ ⟨p, mem_iUnion.2 ⟨⟨0, S.order_pos _⟩, rfl, ?_⟩, rfl⟩, he⟩
    show dist p.2.1 (vertex k') < 1 / 4
    rw [hk, dist_self]
    norm_num
  rcases ht.1.eq_or_lt with h0 | h0
  · exact hvert k (by rw [hz, ← h0]; rfl)
  rcases ht.2.eq_or_lt with h1 | h1
  · exact hvert (k + 1) (by rw [hz, h1, sidePoint_one])
  obtain ⟨e, he, hs, -, -⟩ := S.exists_side_chart (p.1, k) (t := t) (r := min t (1 - t) / 3)
    (by have := lt_min h0 (sub_pos.2 h1); linarith) (by linarith [min_le_left t (1 - t)])
    (by linarith [min_le_right t (1 - t)])
  refine ⟨e, hs ▸ ⟨p, mem_iUnion.2 ⟨false, rfl, ?_⟩, rfl⟩, he⟩
  show dist p.2.1 (sidePoint k t) < _
  rw [hz, dist_self]
  have := lt_min h0 (sub_pos.2 h1)
  linarith

variable {S}

/-- Near a point off the corners an adapted chart is a holomorphic function of a natural one. -/
theorem exists_natural {p : S.Point} (hv : ∀ c, p ≠ S.vert c) :
    ∃ N : OpenPartialHomeomorph S.Space ℂ, S.pt p ∈ N.source ∧ N (S.pt p) = 0 ∧
      ∀ e, S.IsAdapted e → S.pt p ∈ e.source → ∃ d, d ≠ 0 ∧ HasDerivAt (e ∘ N.symm) d 0 := by
  by_cases hi : p.2.1 ∈ openSquare
  · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_openSquare.mem_nhds hi)
    obtain ⟨N, -, hs, ht, hN⟩ := S.exists_inner_chart p.1 hr hsub
    have hp : p ∈ S.openDisc p.1 p.2.1 r := ⟨rfl, by simpa using hr⟩
    have hpN : S.pt p ∈ N.source := hs ▸ ⟨p, hp, rfl⟩
    refine ⟨N, hpN, by rw [hN p (S.openDisc_subset_disc _ _ _ hp), sub_self], fun e he hpe => ?_⟩
    obtain ⟨g, hg, hg0, hge⟩ := he p hpe hv
    refine ⟨deriv g p.2.1, hg0, ?_⟩
    have hlim : Tendsto (fun w => w + p.2.1) (𝓝 (0 : ℂ)) (𝓝 p.2.1) :=
      (continuous_id.add continuous_const).tendsto' 0 p.2.1 (by simp)
    have hev : (e ∘ N.symm) =ᶠ[𝓝 0] fun w => g (w + p.2.1) := by
      filter_upwards [hlim.eventually (eventually_square hge),
        hlim.eventually (isOpen_openSquare.mem_nhds hi), ball_mem_nhds (0 : ℂ) hr] with w h1 h2 h3
      have hd : (⟨p.1, ⟨w + p.2.1, openSquare_subset_square h2⟩⟩ : S.Point) ∈
          S.openDisc p.1 p.2.1 r := ⟨rfl, by simpa [dist_eq] using h3⟩
      have e1 := hN _ (S.openDisc_subset_disc _ _ _ hd)
      simp only [add_sub_cancel_right] at e1
      show e (N.symm w) = g (w + p.2.1)
      conv_lhs => rw [← e1, N.left_inv (hs ▸ mem_image_of_mem _ hd)]
      exact h1 (openSquare_subset_square h2)
    have hg' : HasDerivAt g (deriv g p.2.1) (0 + p.2.1) := by
      rw [zero_add]; exact hg.self_of_nhds.hasDerivAt
    exact (HasDerivAt.comp_add_const 0 p.2.1 hg').congr_of_eventuallyEq hev
  obtain ⟨k, t, ht, hz⟩ := exists_sidePoint p.2.2 hi
  have h0 : 0 < t := ht.1.lt_of_ne fun e => hv (p.1, k) (S.point_ext rfl (by rw [hz, ← e]; rfl))
  have h1 : t < 1 := ht.2.lt_of_ne fun e =>
    hv (p.1, k + 1) (S.point_ext rfl (by rw [hz, e, sidePoint_one]; rfl))
  set r := min t (1 - t) / 3
  have hr : 0 < r := by have := lt_min h0 (sub_pos.2 h1); simp only [r]; linarith
  set s : Q × ZMod 4 := (p.1, k)
  obtain ⟨N, -, hs, htg, hN⟩ := S.exists_side_chart s hr (t := t)
    (by simp only [r]; linarith [min_le_left t (1 - t)])
    (by simp only [r]; linarith [min_le_right t (1 - t)])
  set u : Icc (0 : ℝ) 1 := ⟨t, ht⟩
  have hps : p = S.side s u := S.point_ext rfl hz
  set pb : Bool → S.Point := fun b => S.side (S.sideSquare s b) ⟨sideTime t b, by
    cases b <;> constructor <;> simp [sideTime] <;> linarith⟩ with hpb
  have hpt : ∀ b, S.pt (pb b) = S.pt p := fun b => by
    rw [hps]
    cases b
    · rfl
    · exact S.pt_side_pair s u
  have hmem : ∀ b, pb b ∈ S.openDisc (S.sideSquare s b).1
      (sidePoint (S.sideSquare s b).2 (sideTime t b)) r := fun b => ⟨rfl, by simp [pb, side_coe, hr]⟩
  have hpN : S.pt p ∈ N.source := hs ▸ ⟨pb false, mem_iUnion.2 ⟨_, hmem false⟩, hpt false⟩
  have hN0 : N (S.pt p) = 0 := by
    rw [← hpt false, hN false _ (S.openDisc_subset_disc _ _ _ (hmem false)), sideFun]
    simp [pb, side_coe, cornerCoord_sidePoint]
  refine ⟨N, hpN, hN0, fun e he hpe => ?_⟩
  have hvb : ∀ b c, pb b ≠ S.vert c := fun b c h => by
    have h' := hpt b
    rw [h, S.pt_eq_pt_vert] at h'
    obtain ⟨c', -, rfl⟩ := h'
    exact hv c' rfl
  choose g hg hg0 hge using fun b => he (pb b) (hpt b ▸ hpe) (hvb b)
  set σ : Bool → ℂ := fun b => bif b then -1 else 1
  set L : Bool → ℂ → ℂ := fun b w => (pb b).2.1 + turn (S.sideSquare s b).2 * (σ b * w) with hL
  have hLd : ∀ b w, HasDerivAt (L b) (turn (S.sideSquare s b).2 * σ b) w := fun b w => by
    simpa [L, mul_assoc] using
      (((hasDerivAt_id w).const_mul (σ b)).const_mul (turn (S.sideSquare s b).2)).const_add
        (pb b).2.1
  have hL0 : ∀ b, L b 0 = (pb b).2.1 := fun b => by simp [L]
  have hLc : ∀ b w, cornerCoord (S.sideSquare s b).2 (L b w) = sideTime t b + σ b * w := fun b w => by
    show ((pb b).2.1 + _ - vertex _) / turn _ = _
    rw [add_sub_right_comm, add_div, mul_div_cancel_left₀ _ (turn_ne_zero _)]
    exact congrArg (· + σ b * w) (cornerCoord_sidePoint _ _)
  have hLlim : ∀ b, Tendsto (L b) (𝓝 0) (𝓝 (pb b).2.1) := fun b => by
    have := (hLd b 0).continuousAt.tendsto
    rwa [hL0] at this
  have hGd : ∀ b, ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ (g b ∘ L b) w := fun b => by
    filter_upwards [(hLlim b).eventually (hg b)] with w hw
    exact hw.comp w (hLd b w).differentiableAt
  -- on the closed half disc of a side the chart is the function of that side
  have hside : ∀ b, ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ ((σ b * w).im) → e (N.symm w) = g b (L b w) := by
    intro b
    filter_upwards [(hLlim b).eventually (eventually_square (hge b)), ball_mem_nhds (0 : ℂ) hr]
      with w h1' hw him
    rw [mem_ball_zero_iff] at hw
    have hσ : ‖σ b * w‖ = ‖w‖ := by cases b <;> simp [σ]
    have hre := (abs_re_le_norm (σ b * w)).trans_lt (hσ ▸ hw)
    have hima := (abs_im_le_norm (σ b * w)).trans_lt (hσ ▸ hw)
    rw [abs_lt] at hre hima
    have hrt : r < t ∧ r < 1 - t := by
      constructor <;> simp only [r] <;>
        linarith [min_le_left t (1 - t), min_le_right t (1 - t), lt_min h0 (sub_pos.2 h1)]
    have hsq : L b w ∈ square := by
      rw [(cornerCoord_re_im (S.sideSquare s b).2 _).1, hLc]
      cases b <;> simp [sideTime, σ] at hre hima him ⊢ <;>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hrt.1, hrt.2]
    have hd : (⟨(S.sideSquare s b).1, ⟨L b w, hsq⟩⟩ : S.Point) ∈ S.openDisc (S.sideSquare s b).1
        (sidePoint (S.sideSquare s b).2 (sideTime t b)) r := by
      refine ⟨rfl, ?_⟩
      rw [← norm_cornerCoord_sub (S.sideSquare s b).2, cornerCoord_sidePoint]
      show ‖cornerCoord _ (L b w) - _‖ < r
      rw [hLc, add_sub_cancel_left, hσ]
      exact hw
    have eN : N (S.pt ⟨(S.sideSquare s b).1, ⟨L b w, hsq⟩⟩) = w := by
      rw [hN b _ (S.openDisc_subset_disc _ _ _ hd), sideFun]
      show (bif b then -1 else 1) * (cornerCoord _ (L b w) - _) = w
      rw [hLc, add_sub_cancel_left]
      cases b <;> simp [σ]
    conv_lhs => rw [← eN, N.left_inv (hs ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨b, hd⟩))]
    exact h1' hsq
  have hreal : ∀ᶠ w : ℝ in 𝓝[≠] 0, (g false ∘ L false) (w : ℂ) = (g true ∘ L true) (w : ℂ) := by
    have hc : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually (hside false), hc.eventually (hside true)] with w a b
    exact (a (by simp [σ])).symm.trans (b (by simp [σ]))
  have heq : ∀ᶠ w in 𝓝 (0 : ℂ), (g false ∘ L false) w = (g true ∘ L true) w := by
    refine ((analyticAt_iff_eventually_differentiableAt.2 (hGd false)).frequently_eq_iff_eventually_eq
      (analyticAt_iff_eventually_differentiableAt.2 (hGd true))).1 ?_
    have hc : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw => by simpa using hw⟩
    exact hc.frequently hreal.frequently
  have hev : (e ∘ N.symm) =ᶠ[𝓝 0] (g false ∘ L false) := by
    filter_upwards [hside false, hside true, heq] with w a b c
    rcases le_total 0 w.im with hw | hw
    · exact a (by simpa [σ] using hw)
    · exact (b (by simpa [σ] using hw)).trans c.symm
  refine ⟨deriv (g false) (pb false).2.1 * (turn (S.sideSquare s false).2 * σ false),
    mul_ne_zero (hg0 false) (mul_ne_zero (turn_ne_zero _) (by simp [σ])), ?_⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have := (hg false).self_of_nhds.hasDerivAt
  rw [← hL0 false] at this ⊢
  exact this.comp 0 (hLd false 0)

/-- **Changes of adapted charts off the corners.** -/
theorem hasDerivAt_change_of_notVertex {e e' : OpenPartialHomeomorph S.Space ℂ}
    (he : S.IsAdapted e) (he' : S.IsAdapted e') {x : S.Space} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hv : ¬S.IsVertexPoint x) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (e' ∘ e.symm) d (e x) := by
  obtain ⟨p, rfl⟩ := S.surjective_pt x
  rw [S.isVertexPoint_iff, not_exists] at hv
  obtain ⟨N, hpN, hN0, hN⟩ := exists_natural hv
  obtain ⟨d, hd0, hd⟩ := hN e he hx
  obtain ⟨d', hd0', hd'⟩ := hN e' he' hx'
  set f := N.symm.trans e
  have h0 : (0 : ℂ) ∈ N.target := hN0 ▸ N.map_source hpN
  have hsym : N.symm 0 = S.pt p := by rw [← hN0, N.left_inv hpN]
  have hfs : (0 : ℂ) ∈ f.source := ⟨h0, by
    show N.symm 0 ∈ e.source
    rw [hsym]; exact hx⟩
  have hf0 : f 0 = e (S.pt p) := congrArg e hsym
  have hft : e (S.pt p) ∈ f.target := hf0 ▸ f.map_source hfs
  have hfi : f.symm (e (S.pt p)) = 0 := by rw [← hf0, f.left_inv hfs]
  have hinv : HasDerivAt f.symm d⁻¹ (e (S.pt p)) :=
    f.hasDerivAt_symm hft hd0 (hfi.symm ▸ hd)
  refine ⟨d' * d⁻¹, mul_ne_zero hd0' (inv_ne_zero hd0), ?_⟩
  refine HasDerivAt.congr_of_eventuallyEq ((hfi.symm ▸ hd').comp _ hinv) ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
      (N.open_source.mem_nhds (by rw [e.left_inv hx]; exact hpN))] with w hw hw'
  show e' (e.symm w) = e' (N.symm (N (e.symm w)))
  rw [N.left_inv hw']

/-- **Changes of adapted charts are holomorphic.** -/
theorem differentiableOn_change {e e' : OpenPartialHomeomorph S.Space ℂ}
    (he : S.IsAdapted e) (he' : S.IsAdapted e') :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.symm.trans e').source := by
  intro y hy
  set U := (e.symm.trans e').source
  have hU : IsOpen U := (e.symm.trans e').open_source
  have hgen : ∀ w ∈ U, ¬S.IsVertexPoint (e.symm w) →
      DifferentiableAt ℂ (e' ∘ e.symm) w := fun w hw hv => by
    obtain ⟨d, -, hd⟩ := hasDerivAt_change_of_notVertex he he' (e.map_target hw.1) hw.2 hv
    rw [e.right_inv hw.1] at hd
    exact hd.differentiableAt
  by_cases hv : S.IsVertexPoint (e.symm y)
  swap
  · exact (hgen y hy hv).differentiableWithinAt
  set B : Set ℂ := e '' (({x | S.IsVertexPoint x} \ {e.symm y}) ∩ e.source)
  have hB : B.Finite := (S.finite_isVertexPoint.sdiff.inter_of_left _).image _
  have hyB : y ∉ B := by
    rintro ⟨x, ⟨⟨-, hx⟩, hxs⟩, hxy⟩
    exact hx (by rw [← hxy, e.left_inv hxs]; rfl)
  have hnhds : U ∩ Bᶜ ∈ 𝓝 y := inter_mem (hU.mem_nhds hy) (hB.isClosed.isOpen_compl.mem_nhds hyB)
  have hcont : ContinuousAt (e' ∘ e.symm) y :=
    (e.symm.trans e').continuousAt hy
  have hdiff : DifferentiableOn ℂ (e' ∘ e.symm) ((U ∩ Bᶜ) \ {y}) := by
    rintro w ⟨⟨hw, hwB⟩, hwy⟩
    refine (hgen w hw fun hvw => hwB ⟨e.symm w, ⟨⟨hvw, fun he => hwy ?_⟩, e.map_target hw.1⟩,
      e.right_inv hw.1⟩).differentiableWithinAt
    rw [mem_singleton_iff] at he ⊢
    exact e.symm.injOn hw.1 hy.1 he
  exact ((differentiableOn_compl_singleton_and_continuousAt_iff hnhds).1
    ⟨hdiff, hcont⟩).differentiableAt hnhds |>.differentiableWithinAt

instance : ChartedSpace ℂ S.Space where
  atlas := {e | S.IsAdapted e}
  chartAt x := (S.exists_adapted x).choose
  mem_chart_source x := (S.exists_adapted x).choose_spec.1
  chart_mem_atlas x := (S.exists_adapted x).choose_spec.2

theorem mem_atlas_iff {e : OpenPartialHomeomorph S.Space ℂ} :
    e ∈ atlas ℂ S.Space ↔ S.IsAdapted e :=
  Iff.rfl

instance : IsManifold 𝓘(ℂ) ω S.Space := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω S.Space fun e e' he he' => ?_
  have h := ((differentiableOn_change he he').analyticOnNhd
    (e.symm.trans e').open_source).analyticOn.contDiffOn (n := ω)
    (e.symm.trans e').open_source.uniqueDiffOn
  simpa [Function.comp_def] using h

instance : RiemannSurface S.Space :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- Adapted charts are holomorphic in both directions. -/
theorem IsAdapted.mdifferentiableOn {e : OpenPartialHomeomorph S.Space ℂ} (he : S.IsAdapted e) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
  ⟨mdifferentiableOn_atlas (mem_atlas_iff.2 he), mdifferentiableOn_atlas_symm (mem_atlas_iff.2 he)⟩

end SquareGluing

end FloerTheory.BorderedUniqueness

end
