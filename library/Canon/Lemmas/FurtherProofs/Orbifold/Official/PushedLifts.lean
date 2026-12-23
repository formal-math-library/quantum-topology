/-
Lifts of bifold bundles to determinant one are pulled back along smooth pushes.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.GaugeAnalysis.WebFrameHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Transport
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ContractibleLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameLift

/-!
# Lifts along pushes

A push moves the points of an open set along smooth tracks of regular points.  Parallel transport
along the tracks carries the frames of a bifold bundle at their ends back to the start, with the
same changes between them.  So a lift of the bundle to determinant one near the ends gives one near
the start.

## Main result

* `FurtherProofs.Orbifold.Official.exists_spinLift_of_push`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S R T V V' W : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- Two frames of a lift differ by a function of the point. -/
private theorem exists_change {L : SpinLift P R} {G G' : FrameZeroForm A}
    {s s' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]} (h : IsLiftedFrame L V G s)
    (h' : IsLiftedFrame L V' G' s') (hV : IsOpen V) (hV' : IsOpen V') :
    ∃ κ : M → ℍ[ℝ], (∀ m ∈ R ∩ (V ∩ V'), ContinuousAt κ m) ∧ ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      A.chart p.1 x ∈ V ∩ V' → κ (A.chart p.1 x) = star (s p x) * s' p x := by
  classical
  let κ (m : M) : ℍ[ℝ] := if e : ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x = m then
    star (s e.choose e.choose_spec.2.choose) * s' e.choose e.choose_spec.2.choose else 0
  have hκ {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hm : A.chart p.1 x ∈ V ∩ V') :
      κ (A.chart p.1 x) = star (s p x) * s' p x := by
    have e : ∃ p' ∈ L.pieces, ∃ x' ∈ p'.2, A.chart p'.1 x' = A.chart p.1 x := ⟨p, hp, x, hx, rfl⟩
    obtain ⟨hy, e'⟩ := e.choose_spec.2.choose_spec
    have hq := e.choose_spec.1
    refine (dif_pos e).trans ?_
    rw [← h.mul_eq hp hq hx hy e'.symm hm.1, ← h'.mul_eq hp hq hx hy e'.symm hm.2, star_mul,
      mul_assoc, ← mul_assoc (star (L.lift _ _ _ _)),
      (unit_mul_star (L.liftsRotation p hp _ hq x hx _ hy e'.symm).1).2, one_mul]
  refine ⟨κ, fun m hm => ?_, fun p hp x hx hm => hκ hp hx hm⟩
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm.1
  have hr {y} (hy : y ∈ p.2) := ((L.isOpen_piece p hp).2 y hy).1
  obtain ⟨O, τ, hO, hxO, -, hcO, hτ, hτs⟩ := exists_chartInverse A (hr hx)
  have hD : {y ∈ p.2 | A.chart p.1 y ∈ V ∩ V'} ∩ O ∈ 𝓝 x :=
    inter_mem ((((A.continuousOn_chart p.1).mono fun y hy => (hr hy).1).isOpen_inter_preimage
      (L.isOpen_piece p hp).1 (hV.inter hV')).mem_nhds ⟨hx, hm.2⟩) (hO.mem_nhds hxO)
  have h1 : ContinuousAt τ (A.chart p.1 x) :=
    hτs.continuousOn.continuousAt (hcO.mem_nhds ⟨x, hxO, rfl⟩)
  have h2 : ContinuousAt (fun y => star (s p y) * s' p y) (τ (A.chart p.1 x)) := by
    rw [hτ x hxO]
    exact ((h.continuousOn hp).continuousAt
      (mem_of_superset hD fun y hy => ⟨hy.1.1, hy.1.2.1⟩)).star.mul
        ((h'.continuousOn hp).continuousAt (mem_of_superset hD fun y hy => ⟨hy.1.1, hy.1.2.2⟩))
  refine (ContinuousAt.comp (f := τ) h2 h1).congr ?_
  have h3 : ∀ᶠ m in 𝓝 (A.chart p.1 x), m ∈ A.chart p.1 '' O := hcO.mem_nhds ⟨x, hxO, rfl⟩
  filter_upwards [h3, h1.eventually (by rwa [hτ x hxO] : _ ∈ 𝓝 (τ (A.chart p.1 x)))] with m h4 h5
  obtain ⟨y, hy, rfl⟩ := h4
  rw [hτ y hy] at h5
  rw [Function.comp_apply, hτ y hy, hκ hp h5.1.1 h5.1.2]

/-! ### Frames carried back along a push -/

/-- The maps `h (t, ·)` push the points of the open set `T` through regular points. -/
private structure IsPush (I : ModelWithCorners ℝ E H) (S T : Set M) (h : ℝ × M → M) : Prop where
  isOpen : IsOpen T
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ h (univ ×ˢ T)
  notMem {t : ℝ} : t ∈ Icc 0 1 → ∀ {m}, m ∈ T → h (t, m) ∉ S
  zero {m : M} : m ∈ T → h (0, m) = m

variable {h : ℝ × M → M} {B : FrameOneForm A} {G : FrameZeroForm A} {i j : A.Index}
  {x y : Coord n} {m : M}

/-- The transports over the track of a point. -/
private def IsTrack (P : BifoldBundle A) (B : FrameOneForm A) (h : ℝ × M → M) (m : M)
    (u : ℝ → A.Index → Coord n → End3) : Prop :=
  (rotationFrames P).IsTransport (formPotential B) (fun t => h (t, m)) 0 1 u

open Classical in
/-- The frame `G` at the ends of the tracks, carried back to the start. -/
private def carried (P : BifoldBundle A) (B : FrameOneForm A) (h : ℝ × M → M)
    (G : FrameZeroForm A) : FrameZeroForm A := fun i x =>
  if e : ∃ v, ∃ u j y, IsTrack P B h (A.chart i x) u ∧ u 0 i x = 1 ∧ A.IsRegularPoint j y ∧
    A.chart j y = h (1, A.chart i x) ∧ star (u 1 j y) * G j y = v then e.choose else 0

omit [IsManifold I ∞ M] in
private theorem IsPush.contMDiff_track (hh : IsPush I S T h) (hm : m ∈ T) :
    ContMDiff 𝓘(ℝ) I ∞ fun t => h (t, m) := fun t =>
  (hh.contMDiffOn.contMDiffAt ((isOpen_univ.prod hh.isOpen).mem_nhds ⟨trivial, hm⟩)).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)

private theorem IsPush.exists_point (hh : IsPush I S T h) (hm : m ∈ T) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, ∃ x ∈ (rotationFrames P).dom i,
      (rotationFrames P).chart i x = h (t, m) := fun t ht => by
  obtain ⟨i, x, hx, e⟩ := exists_isRegularPoint A (hh.notMem ht hm)
  exact ⟨i, x, hx, e⟩

/-- There is a transport over the track of a point from each frame there. -/
private theorem exists_isTrack (hB : P.IsConnection B) (hh : IsPush I S T h)
    (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ T) :
    ∃ u, IsTrack P B h (A.chart i x) u ∧ u 0 i x = 1 :=
  FrameSystem.exists_transport (isPotential_formPotential hB) (hh.contMDiff_track hm) zero_le_one
    (hh.exists_point hm) hx (hh.zero hm).symm

/-- **The frame which is carried back**, for any transport. -/
private theorem carried_eq (hB : P.IsConnection B) (hh : IsPush I S T h) (hG : IsFrameOver P W G)
    (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ T) (hW : h (1, A.chart i x) ∈ W)
    {u : ℝ → A.Index → Coord n → End3} (hu : IsTrack P B h (A.chart i x) u)
    (h0 : star (u 0 i x) * u 0 i x = 1) (hy : A.IsRegularPoint j y)
    (e : A.chart j y = h (1, A.chart i x)) :
    carried P B h G i x = u 0 i x * star (u 1 j y) * G j y := by
  have hx' : A.chart i x = h (0, A.chart i x) := (hh.zero hm).symm
  obtain ⟨u', hu', h1⟩ := exists_isTrack hB hh hx hm
  have he : ∃ v, ∃ u j y, IsTrack P B h (A.chart i x) u ∧ u 0 i x = 1 ∧ A.IsRegularPoint j y ∧
      A.chart j y = h (1, A.chart i x) ∧ star (u 1 j y) * G j y = v :=
    ⟨_, u', j, y, hu', h1, hy, e, rfl⟩
  obtain ⟨u', k, z, hu', h1, hz, e', h2⟩ := he.choose_spec
  refine (dif_pos he).trans (h2.symm.trans ?_)
  have h3 := hu.eq_mul hu' (isPotential_formPotential hB) (hh.contMDiff_track hm)
    (hh.exists_point hm) (by simp) (by simp) hx hz hx' e' h0
  have h4 : u 1 k z = P.transition j k y z * u 1 j y := hu.1 1 (by simp) j k y hy z hz e e'
  rw [h3, h1, mul_one, h4, ← hG.mul_eq hy hz (e.trans e'.symm) (e ▸ hW), star_mul, star_star,
    star_mul, mul_assoc, mul_assoc, ← mul_assoc (star (P.transition j k y z)),
    (P.isRotation j k y z hy hz (e.trans e'.symm)).1, one_mul, mul_assoc]

/-- All frames are carried back by the same rotation. -/
private theorem exists_carried_eq (hB : P.IsConnection B) (hh : IsPush I S T h)
    (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ T) (hy : A.IsRegularPoint j y)
    (e : A.chart j y = h (1, A.chart i x)) : ∃ r : End3, IsRotation r ∧
      ∀ {W : Set M} {G : FrameZeroForm A}, IsFrameOver P W G → A.chart j y ∈ W →
        carried P B h G i x = r * G j y := by
  obtain ⟨u, hu, h1⟩ := exists_isTrack hB hh hx hm
  refine ⟨star (u 1 j y), FarTopology.Excision.FrameHolonomy.isRotation_star
    (isRotation_of_isTransport hB (hh.contMDiff_track hm) (hh.exists_point hm) hu (by simp)
      (by simp) hx hy (hh.zero hm).symm e (h1 ▸ FlatModel.isRotation_one)), fun hG hW => ?_⟩
  rw [carried_eq hB hh hG hx hm (e ▸ hW) hu (by simp [h1]) hy e, h1, one_mul]

/-- The frame which is carried back is continuous. -/
private theorem isFrameOver_carried (hB : P.IsConnection B) (hh : IsPush I S T h)
    (hG : IsFrameOver P W G) (hW : IsOpen W) :
    IsFrameOver P {m ∈ T | h (1, m) ∈ W} (carried P B h G) := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨fun {i x} hx hm => ?_, fun {i j x y} hx hy e hm => ?_, fun i x₀ hx₀ => ?_⟩
  · obtain ⟨j, y, hy, e⟩ := exists_isRegularPoint A (hh.notMem h11 hm.1)
    obtain ⟨r, hr, h1⟩ := exists_carried_eq hB hh hx hm.1 hy e
    rw [h1 hG (e ▸ hm.2)]
    exact isRotation_mul hr (hG.isRotation hy (e ▸ hm.2))
  · obtain ⟨u, hu, h1⟩ := exists_isTrack hB hh hx hm.1
    obtain ⟨k, z, hz, e'⟩ := exists_isRegularPoint A (hh.notMem h11 hm.1)
    have h2 : u 0 j y = P.transition i j x y := by
      rw [hu.1 0 (by simp) i j x hx y hy (hh.zero hm.1).symm (e.symm.trans (hh.zero hm.1).symm), h1,
        mul_one]
      rfl
    rw [carried_eq hB hh hG hx hm.1 hm.2 hu (by simp [h1]) hz e', h1, one_mul,
      carried_eq hB hh hG hy (e ▸ hm.1) (e ▸ hm.2) (e ▸ hu) (h2 ▸ (P.isRotation i j x y hx hy e).1)
        hz (e ▸ e'), h2, mul_assoc]
  · obtain ⟨hx, hm, hm'⟩ := hx₀
    have hD : {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T} ∈ 𝓝 x₀ :=
      (((A.continuousOn_chart i).mono fun x h => h.1).isOpen_inter_preimage
        (isOpen_isRegularPoint A i) hh.isOpen).mem_nhds ⟨hx, hm⟩
    obtain ⟨ε, hε, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hD
    -- a map to a small ball which is the identity near its centre
    let f : ContDiffBump x₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    let ρ (x : Coord n) : Coord n := x₀ + f x • (x - x₀)
    have hρ : ContDiff ℝ ∞ ρ :=
      contDiff_const.add (f.contDiff.smul (contDiff_id.sub contDiff_const))
    have hρD (x : Coord n) : A.IsRegularPoint i (ρ x) ∧ A.chart i (ρ x) ∈ T := hD (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg f.nonneg]
      rcases le_or_gt ε ‖x - x₀‖ with h1 | h1
      · rw [f.zero_of_le_dist (by rwa [dist_eq_norm]), zero_mul]
        exact hε.le
      · exact (mul_le_of_le_one_left (norm_nonneg _) f.le_one).trans h1.le)
    have hρ1 : ∀ᶠ x in 𝓝 x₀, ρ x = x := f.eventuallyEq_one.mono fun x hx => by
      simp [ρ, hx]
    have hρ0 : ρ x₀ = x₀ := hρ1.self_of_nhds
    let q (p : ℝ × Coord n) : M := h (p.1, A.chart i (ρ p.2))
    have hq : ContMDiff 𝓘(ℝ, ℝ × Coord n) I ∞ q := fun p =>
      (hh.contMDiffOn.contMDiffAt ((isOpen_univ.prod hh.isOpen).mem_nhds
        ⟨trivial, (hρD p.2).2⟩)).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk
          ((A.contMDiffAt_chart i _ (hρD p.2).1.1 (hρD p.2).1.2).comp p
            (hρ.comp contDiff_snd).contMDiff.contMDiffAt))
    obtain ⟨a, ha, b, hb, O, u, hO, hxO, -, hu, hu1⟩ := FrameSystem.exists_transportFamily
      (F := rotationFrames P) (α := fun _ => formPotential B) (q := q)
      (fun _ => isPotential_formPotential hB)
      (fun j => ((isPotential_formPotential hB).1 j).comp contDiffOn_snd fun p hp => hp.2) hq
      zero_le_one (x₀ := x₀) (hh.exists_point (hρD x₀).2) (i₀ := i) (y₀ := ρ) isOpen_univ
      (mem_univ _) hρ.contDiffOn fun x _ => ⟨(hρD x).1, (hh.zero (hρD x).2).symm⟩
    obtain ⟨j, z, hz, e⟩ := exists_isRegularPoint A (hh.notMem h11 hm)
    obtain ⟨V, τ, hV, hzV, hVr, hcV, hτ, hτs⟩ := exists_chartInverse A hz
    let γ (p : ℝ × Coord n) : Coord n := τ (q p)
    have hq1 : q (1, x₀) = A.chart j z :=
      (congrArg (fun x => h (1, A.chart i x)) hρ0).trans e.symm
    have hqV : q (1, x₀) ∈ A.chart j '' V := ⟨z, hzV, hq1.symm⟩
    have hγ : ContDiffAt ℝ ∞ γ (1, x₀) := contMDiffAt_iff_contDiffAt.1
      ((hτs.contMDiffAt (hcV.mem_nhds hqV)).comp _ (hq _))
    have hγ1 : γ (1, x₀) = z := (congrArg τ hq1).trans (hτ z hzV)
    have hev : ∀ᶠ p in 𝓝 ((1 : ℝ), x₀), γ p ∈ (rotationFrames P).dom j ∧
        (rotationFrames P).chart j (γ p) = q p := by
      filter_upwards [(hcV.preimage hq.continuous).mem_nhds hqV] with p ⟨r, hr, hrp⟩
      simp only [γ, ← hrp, hτ r hr]
      exact ⟨hVr hr, rfl⟩
    have hl : ContinuousAt (fun x : Coord n => ((1 : ℝ), x)) x₀ := by fun_prop
    have h2 : ContinuousAt (fun x => u x 1 j (γ (1, x))) x₀ :=
      (hu.2 j γ 1 x₀ ⟨by linarith, hb⟩ hxO hγ hev).continuousAt.comp hl
    have h3 : ContinuousAt (fun x => G j (γ (1, x))) x₀ := by
      refine ContinuousAt.comp (f := fun x => γ (1, x)) ?_ (hγ.continuousAt.comp hl)
      rw [hγ1]
      exact (hG.continuousOn j).continuousAt ((((A.continuousOn_chart j).mono fun x h => h.1)
        |>.isOpen_inter_preimage (isOpen_isRegularPoint A j) hW).mem_nhds
          ⟨hz, mem_preimage.2 (e ▸ hm')⟩)
    refine ((h2.star.mul h3).congr ?_).continuousWithinAt
    have h4 : ∀ᶠ x in 𝓝 x₀, h (1, A.chart i (ρ x)) ∈ W := (hq.continuous.continuousAt.comp hl)
      |>.eventually (hW.mem_nhds (by rwa [← hρ0] at hm'))
    filter_upwards [hρ1, hO.mem_nhds hxO, hl.eventually hev, h4] with x h5 h6 h7 h8
    have h9 := hρD x
    have h10 : IsTrack P B h (A.chart i (ρ x)) (u x) := (hu.1 x h6).1.mono ha.le hb.le
    have h11 := hu1 x h6
    rw [h5] at h8 h9 h10 h11
    rw [carried_eq hB hh hG h9.1 h9.2 h8 h10 (by simp [h11]) h7.1
      (h7.2.trans (by simp only [q, h5])), h11, one_mul]
    rfl

/-- Where the push stands still the frame is kept. -/
private theorem carried_eq_self (hB : P.IsConnection B) (hh : IsPush I S T h)
    (hG : IsFrameOver P W G) (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ T ∩ W)
    (hs : ∀ t, h (t, A.chart i x) = A.chart i x) : carried P B h G i x = G i x := by
  have h1 : IsTrack P B h (A.chart i x) fun t k z => (rotationFrames P).trans i k x z * 1 :=
    FrameSystem.isTransport_piece (isPotential_formPotential hB) (δ := fun _ => x)
      fun t _ => ⟨contDiffAt_const, .of_forall fun s => ⟨hx, (hs s).symm⟩, by
        simpa using hasDerivAt_const t (1 : End3)⟩
  have h2 : (rotationFrames P).trans i i x x = 1 := P.transition_self i x hx
  rw [carried_eq hB hh hG hx hm.1 (by rw [hs]; exact hm.2) h1 (by simp [h2]) hx (hs 1).symm]
  simp [h2]

/-- **Lifts are pulled back along pushes.**  Where the push stands still the lift is kept. -/
theorem exists_spinLift_of_push (hB : P.IsConnection B) (hT : IsOpen T)
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ h (univ ×ˢ T))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m ∈ T, h (t, m) ∉ S) (h0 : ∀ m ∈ T, h (0, m) = m)
    (L : SpinLift P R) (h1 : ∀ m ∈ T, h (1, m) ∈ R) :
    ∃ L' : SpinLift P T, ∀ V, IsOpen V → V ⊆ T → (∀ t, ∀ m ∈ V, h (t, m) = m) →
      L.IsCompatible L' V fun _ _ => 1 := by
  have hp : IsPush I S T h := ⟨hT, hh, fun ht _ hm => hS _ ht _ hm, h0 _⟩
  have hRS {m} (hm : m ∈ R) : m ∉ S := by
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
    exact (isRegularPoint_iff ((L.isOpen_piece p hp).2 x hx).1.1).1 ((L.isOpen_piece p hp).2 x hx).1
  have hex (m : R) : ∃ N G s, IsOpen N ∧ (m : M) ∈ N ∧ IsFrameOver P N G ∧
      IsLiftedFrame L N G s := by
    obtain ⟨N, G, hN, hm, hG⟩ := exists_isFrameOver_nhds P (hRS m.2)
    obtain ⟨N', s, hN', hm', hNN, hs⟩ := exists_isLiftedFrame_nhds L hN hG hm m.2
    exact ⟨N', G, s, hN', hm', hG.mono hNN, hs⟩
  choose N G s hN hmN hG hs using hex
  choose κ hκ hκs using fun a b => exists_change (hs a) (hs b) (hN a) (hN b)
  have hu {a : R} {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hm : A.chart p.1 x ∈ N a) :
      star (s a p x) * s a p x = 1 ∧ s a p x * star (s a p x) = 1 :=
    (unit_mul_star ((hs a).liftsRotation hp hx hm).1).symm
  let V (a : R) : Set M := {m ∈ T | h (1, m) ∈ N a}
  have hcont : ContinuousOn (fun m => h (1, m)) T :=
    hh.continuousOn.comp (by fun_prop) fun m hm => ⟨trivial, hm⟩
  have hV : ⋃ a, V a = T := Subset.antisymm (iUnion_subset fun a m hm => hm.1)
    fun m hm => mem_iUnion.2 ⟨⟨_, h1 m hm⟩, hm, hmN _⟩
  have key := exists_spinLift_of_frames (P := P) (V := V)
    (fun a => hcont.isOpen_inter_preimage hT (hN a))
    (fun a m hm => h0 m hm.1 ▸ hS 0 (by simp) m hm.1)
    (fun a => isFrameOver_carried hB hp (hG a) (hN a)) (q := fun a b m => κ a b (h (1, m)))
    (fun a b m hm => ContinuousAt.comp_continuousWithinAt (f := fun m => h (1, m))
      (hκ a b _ ⟨h1 m hm.1.1, hm.1.2, hm.2.2⟩) ((hcont m hm.1.1).mono fun _ hm => hm.1.1))
    (fun a b i x hx hm => ?_) fun a b c m hm => ?_
  · rw [hV] at key
    obtain ⟨L', s', hs', hsq, -⟩ := key
    refine ⟨L', fun W hW hWT hst => ?_⟩
    have h2 {a : R} {m} (hm : m ∈ W ∩ N a) : m ∈ V a := ⟨hWT hm.1, by rw [hst 1 m hm.1]; exact hm.2⟩
    have h3 (a : R) : IsLiftedFrame L' (W ∩ N a) (fun i x => 1 * G a i x) (s' a) :=
      ⟨fun {p x} hp' hx hm => by
        rw [one_mul, ← carried_eq_self hB hp (hG a) ((L'.isOpen_piece p hp').2 x hx).1
          ⟨hWT hm.1, hm.2⟩ fun t => hst t _ hm.1]
        exact (hs' a).liftsRotation hp' hx (h2 hm), ((hs' a).mono fun _ => h2).mul_eq,
          ((hs' a).mono fun _ => h2).continuousOn⟩
    have h4 : W = ⋃ a, W ∩ N a := by
      refine Subset.antisymm (fun m hm => mem_iUnion.2 ⟨⟨m, hst 1 m hm ▸ h1 m (hWT hm)⟩, hm, hmN _⟩)
        (iUnion_subset fun a => inter_subset_left)
    rw [h4]
    refine isCompatible_iff.2 (exists_isLiftedIso_iUnion (fun a => hW.inter (hN a)) (fun a =>
      ((hs a).mono inter_subset_right).isLiftedIso (h3 a) (by
        simpa using (hG a).mono inter_subset_right)) fun a b p hp q hq x hx y hy e hm => ?_)
    rw [hsq a b q hq y hy (e ▸ ⟨h2 hm.1, h2 hm.2⟩), ← e, hst 1 _ hm.1.1,
      hκs a b p hp x hx ⟨hm.1.2, hm.2.2⟩, mul_assoc, mul_assoc, (hu hp hx hm.2.2).2, mul_one]
  · obtain ⟨p, hp', y, hy, e⟩ := L.exists_piece _ (h1 _ hm.1.1)
    obtain ⟨r, hr, h2⟩ := exists_carried_eq hB hp hx hm.1.1 ((L.isOpen_piece p hp').2 y hy).1 e
    have ha : A.chart p.1 y ∈ N a := e ▸ hm.1.2
    have hb : A.chart p.1 y ∈ N b := e ▸ hm.2.2
    rw [h2 (hG a) ha, h2 (hG b) hb, ← e, hκs a b p hp' y hy ⟨ha, hb⟩, star_mul, mul_assoc,
      ← mul_assoc (star r), hr.1, one_mul]
    exact lifts_mul (lifts_star ((hs a).liftsRotation hp' hy ha)).1 ((hs b).liftsRotation hp' hy hb)
  · obtain ⟨p, hp', y, hy, e⟩ := L.exists_piece _ (h1 _ hm.1.1.1)
    have ha : A.chart p.1 y ∈ N a := e ▸ hm.1.1.2
    have hb : A.chart p.1 y ∈ N b := e ▸ hm.1.2.2
    have hc : A.chart p.1 y ∈ N c := e ▸ hm.2.2
    rw [← e, hκs a b p hp' y hy ⟨ha, hb⟩, hκs b c p hp' y hy ⟨hb, hc⟩, hκs a c p hp' y hy ⟨ha, hc⟩,
      mul_assoc, ← mul_assoc (s b p y), (hu hp' hy hb).2, one_mul]

end FurtherProofs.Orbifold.Official
