/-
Solutions with conditions in the slices of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusLimit
import Canon.Lemmas.FurtherProofs.PropertyP.End.FreeSlab
import Canon.Lemmas.FurtherProofs.PropertyP.End.Law
import Canon.Lemmas.FurtherProofs.PropertyP.End.LiftedPaths
import Canon.Lemmas.FurtherProofs.PropertyP.End.SlabChange
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.NeckSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit

/-!
# Conditions in slices

Let the number of a space with insertions in the slices of a neck not be zero, and let a
perturbation on the neck be the gradient of a function of the connections on the slices.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_isSolution`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A cut-off of the time near the time `u`. -/
private def timeBump (u : ℝ) {s : ℝ} (hs : 0 < s) : ContDiffBump u :=
  ⟨s / 2, 3 * s / 4, by positivity, by linarith⟩

private theorem tsupport_timeBump (u : ℝ) {s : ℝ} (hs : 0 < s) :
    tsupport (timeBump u hs) ⊆ Ioo (u - s) (u + s) := by
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  have h1 : (timeBump u hs).rOut = 3 * s / 4 := rfl
  rw [h1]
  exact Icc_subset_Ioo (by linarith) (by linarith)

private theorem timeBump_eq_one {u t s : ℝ} (hs : 0 < s) (h : |t - u| ≤ s / 2) :
    timeBump u hs t = 1 :=
  (timeBump u hs).one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])

/-- A weight in the slices, cut off near the time `u`. -/
private def bumpWeight {N : Type*} (u : ℝ) {s : ℝ} (hs : 0 < s) (w : N → ℝ) (p : ℝ × N) : ℝ :=
  timeBump u hs p.1 * w p.2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {X : TwistedSpace} {O : Set ℝ}
  {τ : X → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) X}
  {κ : Type} [Fintype κ] {y₀ : N} {γ : κ → PathSystem f (Fin 2 → ℤˣ) y₀} {w : κ → N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The sums of transports do not depend on the width of the slab near the slice. -/
private theorem transportSum_eq_of_lt (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j)
    {u s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hss : s ≤ s') (hS : Ioo (u - s) (u + s) ⊆ O)
    (hS' : Ioo (u - s') (u + s') ⊆ O) (hu : u ∈ Ioo (u - s) (u + s))
    (hu' : u ∈ Ioo (u - s') (u + s')) (A : Fin 4 → X → ℍ[ℝ]) {t : ℝ} (ht : |t - u| < s / 2)
    (y : N) :
    transportSum pairTwist (fun k => h.liftPaths hS hu (γ k))
        (fun k => liftWeight j (bumpWeight u hs (w k))) A (j (t, y)) =
      transportSum pairTwist (fun k => h.liftPaths hS' hu' (γ k))
        (fun k => liftWeight j (bumpWeight u hs' (w k))) A (j (t, y)) := by
  have h1 : t ∈ O := hS (by
    rw [abs_lt] at ht
    constructor <;> linarith)
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (· • ·) ?_ rfl
  refine (liftWeight_apply (h.mem_source (p := (t, y)) h1)).trans
    (Eq.trans ?_ (liftWeight_apply (h.mem_source (p := (t, y)) h1)).symm)
  rw [bumpWeight, bumpWeight, timeBump_eq_one hs ht.le,
    timeBump_eq_one hs' (ht.le.trans (by linarith))]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [MeasurableSpace N] [BorelSpace N] [Fintype κ] in
/-- The weights near a slice. -/
private theorem isTransportWeight_bump (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j) {u s : ℝ}
    (hs : 0 < s) (hS : Ioo (u - s) (u + s) ⊆ O) (hu : u ∈ Ioo (u - s) (u + s))
    (hw : IsTransportWeight γ w) :
    IsTransportWeight (fun k => h.liftPaths hS hu (γ k))
      (fun k => liftWeight j (bumpWeight u hs (w k))) ∧
      ∀ k, (h.liftPaths hS hu (γ k)).RunsIn (j '' (Ioo (u - s) (u + s) ×ˢ univ)) ∧
        HasCompactSupport (liftWeight j (bumpWeight u hs (w k))) ∧
        tsupport (liftWeight j (bumpWeight u hs (w k))) ⊆ j '' (Ioo (u - s) (u + s) ×ˢ univ) :=
  h.isTransportWeight_liftPaths hS hu (K := fun k => tsupport (timeBump u hs) ×ˢ tsupport (w k))
    (fun k => ⟨(timeBump u hs).hasCompactSupport.isCompact.prod (isClosed_tsupport (w k)).isCompact,
      prod_mono (tsupport_timeBump u hs) (hw.tsupport_subset k)⟩)
    (fun k _ _ => (((timeBump u hs).contDiff.contMDiff.comp contMDiff_fst).mul
      ((hw.contMDiff k).comp contMDiff_snd)).contMDiffAt)
    fun k p hp => by
      by_contra h0
      exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul h0),
        subset_tsupport _ (right_ne_zero_of_mul h0)⟩

variable {n : Counting} {c : TwistedSpace → ℝ} {l : List (Place X.toPiece)} {u : Fin l.length → ℝ}
  {I : Set (Fin l.length)} {T : SliceTerm hf pairTwist} {ρ : ℝ → ℝ}
  {P : Perturbation (I := 𝓡 4) X.frame pairTwist}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- Slabs are open. -/
private theorem isOpen_image_slab (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j) {a b : ℝ}
    (hab : Ioo a b ⊆ O) : IsOpen (j '' (Ioo a b ×ˢ univ)) :=
  j.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) fun _ hp => h.mem_source (hab hp.1)

/-- Approximate solutions with the conditions, for a perturbation which is switched off near the
slices. -/
private theorem exists_thinSolution [PreconnectedSpace N] (hn : CountsSolutions n c)
    (hX : X.IsConnected) (hl : IsSeparated l) (h0 : n X l ≠ 0)
    (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j) (hO : IsOpen O) (hO' : IsPreconnected O)
    (hb : BddAbove (X.time '' (τ ⁻¹' O)))
    (ht' : IsTwist f pairTwist) {L : Set N} (hL : IsClosed L) (hL' : L ≠ univ)
    (hLG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ L, g • y ∈ L)
    (hT : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ O →
      ∃ P : Perturbation (I := 𝓡 4) X.frame pairTwist, P.IsSlabTerm T O τ R j ρ ∧
        P.support ⊆ j '' (O ×ˢ L))
    (hI : ∀ i ∈ I, (l.get i).zeros ⊆ j '' ({u i} ×ˢ univ))
    (hI' : ∀ i ∉ I, Disjoint (l.get i).zeros (j '' (tsupport ρ ×ˢ univ))) (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρO : tsupport ρ ⊂ O) (hw : IsTransportWeight γ w) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hO₀ : ∀ i, Ioo (u i - s₀) (u i + s₀) ⊆ O)
    (hd : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → 2 * s₀ ≤ |u i - u i'|)
    (hu₀ : ∀ i, u i ∈ Ioo (u i - s₀) (u i + s₀)) {s : ℝ} (hs : 0 < s) (hss : s ≤ s₀) {ε : ℝ}
    (hε : 0 < ε) (T₀ : ℝ) :
    ∃ (A : Fin 4 → X → ℍ[ℝ]) (P' : Perturbation (I := 𝓡 4) X.frame pairTwist) (ψ : ℝ → ℝ),
      P'.IsSlabTerm T O τ R j (fun t => ρ t * ψ t) ∧
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, (∀ i, 2 * s ≤ |t - u i|) → ψ t = 1) ∧
      IsSolutionUpTo X P' ε T₀ A ∧ charge X.isLocalFrameOn A = c X + l.length ∧
      ∀ i ∈ I, ∃ p : ℝ × N, |p.1 - u i| < s / 2 ∧ ‖transportSum pairTwist
        (fun k => h.liftPaths (hO₀ i) (hu₀ i) (γ k))
        (fun k => liftWeight j (bumpWeight (u i) hs₀ (w k))) A (j p)‖ ≤ ε := by
  classical
  obtain ⟨ψ, hψ, hψ01, hψ0, hψ1⟩ := exists_gapFunction (Finset.univ.image u) hs
  have hsub : tsupport (fun t => ρ t * ψ t) ⊆ tsupport ρ := tsupport_mul_subset_left
  have hKc : IsCompact (tsupport fun t => ρ t * ψ t) := hρc.mul_right.isCompact
  have hKO := hsub.trans hρO.1
  obtain ⟨P', hP', hPL⟩ := hT (fun t => ρ t * ψ t) (hρ.mul hψ) hρc.mul_right hKO
  have hS : ∀ i, Ioo (u i - s) (u i + s) ⊆ O := fun i =>
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans (hO₀ i)
  have hus : ∀ i, u i ∈ Ioo (u i - s) (u i + s) := fun i => ⟨by linarith, by linarith⟩
  have hS' : ∀ i, Ioo (u i - s / 2) (u i + s / 2) ⊆ Ioo (u i - s) (u i + s) := fun i =>
    Ioo_subset_Ioo (by linarith) (by linarith)
  -- the perturbation is a term on a neck and vanishes on a connected part
  have hPK : P'.support ⊆ j '' ((tsupport fun t => ρ t * ψ t) ×ˢ L) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hPL hx
    have h1 := (hP'.support_subset hx).2
    rw [h.height p hp.1] at h1
    exact mem_image_of_mem j ⟨h1, hp.2⟩
  have hW := h.isFreePart_compl hX hO hO' hKc (hsub.trans_ssubset hρO) hL hL' hLG hPK
  obtain ⟨r, hr⟩ := hb
  have hr' : ∀ x, r < X.time x → τ x ∉ O := fun x hx hxO =>
    (hr (mem_image_of_mem _ hxO)).not_gt hx
  let 𝓢 : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r :=
    { index := Unit
      free := _
      time := _
      neck := _
      times := _
      isNeckSystem := h.isNeckSystem hf X.isLocalFrameOn hO hO'.ordConnected hKc hKO
      time_smul := fun _ g x hx => h.time_smul g hx
      mem_free := fun x hx hxO => absurd hxO (hr' x hx)
      notMem_neck := fun _ => hr' }
  have hN : P'.IsSlicedBy 𝓢 := ⟨hP'.isSliced h X.isLocalFrameOn X.isTwist ht' subset_rfl,
    fun x hx => not_lt.1 fun hx' => hr' x hx' (hP'.support_subset hx).1⟩
  have hgap : ∀ i, j '' (Ioo (u i - s) (u i + s) ×ˢ univ) ⊆
      (j '' ((tsupport fun t => ρ t * ψ t) ×ˢ L))ᶜ := by
    rintro i _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
    have h1 : p' = p := j.injOn (h.mem_source (hKO hp'.1)) (h.mem_source (hS i hp.1)) hpp'
    subst h1
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp'.1
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with t ht
    rw [hψ0 t (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i)) (abs_le.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩), mul_zero, Pi.zero_apply]
  -- the neighbourhoods of the surfaces
  have hKρ : IsCompact (j '' (tsupport ρ ×ˢ univ)) :=
    (hρc.isCompact.prod isCompact_univ).image_of_continuousOn
      (j.continuousOn.mono fun p hp => h.mem_source (hρO.1 hp.1))
  let U : Fin l.length → Set X := fun i => if i ∈ I then
    j '' (Ioo (u i - s / 2) (u i + s / 2) ×ˢ univ) else (j '' (tsupport ρ ×ˢ univ))ᶜ
  have hU : ∀ i, IsOpen (U i) ∧ (l.get i).zeros ⊆ U i ∧
      U i ⊆ (j '' ((tsupport fun t => ρ t * ψ t) ×ˢ L))ᶜ := fun i => by
    by_cases hi : i ∈ I
    · simp only [U, if_pos hi]
      exact ⟨isOpen_image_slab h ((hS' i).trans (hS i)), (hI i hi).trans (image_mono (prod_mono_left
        (singleton_subset_iff.2 ⟨by linarith, by linarith⟩))),
          (image_mono (prod_mono_left (hS' i))).trans (hgap i)⟩
    · simp only [U, if_neg hi]
      exact ⟨hKρ.isClosed.isOpen_compl, disjoint_left.1 (hI' i hi),
        compl_subset_compl.2 (image_mono (prod_mono hsub (subset_univ L)))⟩
  -- the regions and weights
  let V : Fin l.length → Set X := fun i => if i ∈ I then
    j '' (Ioo (u i - s) (u i + s) ×ˢ univ) else ∅
  let w' : Fin l.length → κ → X → ℝ := fun i k => if i ∈ I then
    liftWeight j (bumpWeight (u i) hs (w k)) else 0
  have hV : ∀ i, IsOpen (V i) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V i, g • x ∈ V i) ∧
      V i ⊆ (j '' ((tsupport fun t => ρ t * ψ t) ×ˢ L))ᶜ := fun i => by
    by_cases hi : i ∈ I
    · simp only [V, if_pos hi]
      refine ⟨isOpen_image_slab h (hS i), ?_, hgap i⟩
      rintro g _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, g • p.2), ⟨hp.1, mem_univ _⟩, h.smul g p.1 p.2 (hS i hp.1)⟩
    · simp only [V, if_neg hi]
      exact ⟨isOpen_empty, fun _ _ hx => hx, empty_subset _⟩
  have hV' : Pairwise fun i i' => Disjoint (V i) (V i') := fun i i' hii => by
    by_cases hi : i ∈ I
    · by_cases hi' : i' ∈ I
      · simp only [V, if_pos hi, if_pos hi']
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
        have h1 : p' = p := j.injOn (h.mem_source (hS i' hp'.1)) (h.mem_source (hS i hp.1)) hpp'
        subst h1
        have h2 := hd i hi i' hi' hii
        have h3 := hp.1
        have h4 := hp'.1
        refine h2.not_gt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [h3.1, h3.2, h4.1, h4.2]
      · simp only [V, if_neg hi', disjoint_empty]
    · simp only [V, if_neg hi, empty_disjoint]
  obtain ⟨A, x, hA, hcA, hx⟩ := hn.exists_solution hX hl h0 P' hP'.hasCompactDomain 𝓢 hN _ hW U V hU
    hV hV' (fun i => j (u i, y₀)) (fun i k => h.liftPaths (hS i) (hus i) (γ k)) w' (fun i => by
      by_cases hi : i ∈ I
      · simp only [V, w', if_pos hi]
        obtain ⟨h1, h2⟩ := isTransportWeight_bump h hs (hS i) (hus i) hw
        exact ⟨h1, fun k => ⟨(h2 k).2.1, (h2 k).2.2, fun y hy r =>
          (h2 k).1 y (h1.tsupport_subset k hy) r⟩⟩
      · simp only [V, w', if_neg hi]
        refine ⟨⟨fun _ => contMDiff_const, fun k => ?_⟩, fun k =>
          ⟨HasCompactSupport.zero, ?_, ?_⟩⟩ <;> simp [tsupport]) ε hε T₀
  refine ⟨A, P', ψ, hP', hψ01, fun t ht => hψ1 t fun v hv => ?_, hA, hcA, fun i hi => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact ht i
  · obtain ⟨h1, h2⟩ := hx i
    simp only [U, if_pos hi] at h1
    simp only [w', if_pos hi] at h2
    obtain ⟨p, hp, hpx⟩ := h1
    have hp' : |p.1 - u i| < s / 2 := by
      have h1 := hp.1
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    refine ⟨p, hp', ?_⟩
    rw [← hpx] at h2
    refine (congrArg norm ?_).trans_le h2
    exact (transportSum_eq_of_lt h hs hs₀ hss (hS i) (hO₀ i) (hus i) (hu₀ i) A hp' _).symm

/-- **Solutions with conditions in slices.**  Let the number with insertions in the slices at the
times `u i`, and off the neck, not be zero, and let `P` be a slice term on the neck.  Then there are
a solution and finitely many points which cost a unit of the charge each, such that a sum of
transports has a zero in every slice which contains none of the points. -/
theorem CountsSolutions.exists_isSolution [PreconnectedSpace N] (hn : CountsSolutions n c)
    (hX : X.IsConnected) (hl : IsSeparated l) (h0 : n X l ≠ 0)
    (h : IsProductPart (Fin 2 → ℤˣ) f X.frame O τ R j) (hO : IsOpen O) (hO' : IsPreconnected O)
    (hb : BddAbove (X.time '' (τ ⁻¹' O)))
    (hτ : Measurable τ) (ht' : IsTwist f pairTwist) {L : Set N} (hL : IsClosed L) (hL' : L ≠ univ)
    (hLG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ L, g • y ∈ L)
    (hT : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ O →
      ∃ P : Perturbation (I := 𝓡 4) X.frame pairTwist, P.IsSlabTerm T O τ R j ρ ∧
        P.support ⊆ j '' (O ×ˢ L))
    (hu : ∀ i, u i ∈ O) (hI : ∀ i ∈ I, (l.get i).zeros ⊆ j '' ({u i} ×ˢ univ))
    (hI' : ∀ i ∉ I, Disjoint (l.get i).zeros (j '' (tsupport ρ ×ˢ univ))) (hd : InjOn u I)
    (hP : P.IsSlabTerm T O τ R j ρ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρO : tsupport ρ ⊂ O)
    (hw : IsTransportWeight γ w) :
    ∃ (B : Fin 4 → X → ℍ[ℝ]) (S : Set X), IsSolution X.isLocalFrameOn P B ∧ S.Finite ∧
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S) ∧
      charge X.isLocalFrameOn B + S.ncard ≤ c X + l.length ∧
      ∀ i ∈ I, (∀ y, j (u i, y) ∉ S) → ∃ y, transportSum pairTwist γ w
        (fun (k : Fin 3) y => productForm R j B k.succ (u i, y)) y = 0 := by
  have he := X.isLocalFrameOn
  have ht := X.isTwist
  obtain ⟨s₀, ⟨hO₀, hd₀⟩, hs₀⟩ : ∃ s : ℝ, ((∀ i, Ioo (u i - s) (u i + s) ⊆ O) ∧
      ∀ i i', u i ≠ u i' → 2 * s ≤ |u i - u i'|) ∧ 0 < s := by
    have h1 : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), Ioo (u i - s) (u i + s) ⊆ O := fun i => by
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (u i) (hu i)
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      rw [← Real.ball_eq_Ioo]
      exact (Metric.ball_subset_ball hs.2.le).trans hrO
    have h2 : ∀ i i', ∀ᶠ s in 𝓝[>] (0 : ℝ), u i ≠ u i' → 2 * s ≤ |u i - u i'| := fun i i' => by
      by_cases hi : u i = u i'
      · exact .of_forall fun s h => absurd hi h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.2 (sub_ne_zero.2 hi)))] with s hs _
        linarith [hs.2]
    exact (((eventually_all.2 h1).and (eventually_all.2 fun i => eventually_all.2 (h2 i))).and
      self_mem_nhdsWithin).exists
  have hu₀ : ∀ i, u i ∈ Ioo (u i - s₀) (u i + s₀) := fun i => ⟨by linarith, by linarith⟩
  let s : ℕ → ℝ := fun m => s₀ / (m + 1)
  have hs : ∀ m, 0 < s m := fun m => by positivity
  have hss : ∀ m, s m ≤ s₀ := fun m => div_le_self hs₀.le (by linarith [m.cast_nonneg (α := ℝ)])
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat s₀ |>.comp
    (tendsto_add_atTop_nat 1) |>.congr fun m => by simp [s]
  have hε0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose A P' ψ hP' hψ01 hψ1 hA hcA hx using fun m : ℕ => exists_thinSolution hn hX hl h0 h hO hO'
    hb ht' hL hL' hLG hT hI hI' hρ hρc hρO hw hs₀ hO₀ (fun i hi i' hi' hii =>
      hd₀ i i' fun h => hii (hd hi hi' h)) hu₀ (hs m) (hss m)
    (ε := 1 / (m + 1)) (by positivity) m
  -- the change of the perturbation
  obtain ⟨C, hC⟩ := hρc.exists_bound_of_continuous hρ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let D : ℝ≥0 := C.toNNReal * (3 * T.bound)
  let V : ℕ → Set ℝ := fun m => O ∩ ⋃ i, Metric.ball (u i) (2 * s m)
  have hV : ∀ m, MeasurableSet (V m) := fun m =>
    (hO.inter (isOpen_iUnion fun i => Metric.isOpen_ball)).measurableSet
  have hd : ∀ m k x, ‖P.toFun (A m) k x - (P' m).toFun (A m) k x‖ ≤
      (τ ⁻¹' V m).indicator (fun _ => (D : ℝ)) x := fun m k x => by
    refine (hP.norm_toFun_sub_le h he ht ht' (hA m).isConnection (hP' m) k x).trans ?_
    by_cases hxO : τ x ∈ O
    · rw [indicator_of_mem (show x ∈ τ ⁻¹' O from hxO)]
      by_cases hxV : τ x ∈ V m
      · rw [indicator_of_mem (show x ∈ τ ⁻¹' V m from hxV)]
        have h1 := hψ01 m (τ x)
        have h2 : |ρ (τ x) - ρ (τ x) * ψ m (τ x)| ≤ C := by
          rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 h1.2)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [h1.1])).trans (hC _)
        simp only [D, NNReal.coe_mul, Real.coe_toNNReal C hC0]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      · rw [indicator_of_notMem (show x ∉ τ ⁻¹' V m from hxV), hψ1 m (τ x) fun i => ?_, mul_one,
          sub_self, abs_zero, zero_mul]
        by_contra! h1
        exact hxV ⟨hxO, mem_iUnion_of_mem i (by rwa [Metric.mem_ball, Real.dist_eq])⟩
    · rw [indicator_of_notMem (show x ∉ τ ⁻¹' O from hxO)]
      exact indicator_nonneg (fun _ _ => D.coe_nonneg) _
  have hV0 : Tendsto (fun m => volume (V m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ∑ i : Fin l.length, volume (Metric.ball (u i) (2 * s m))) atTop
        (𝓝 0) := by
      simp only [Real.volume_ball, Finset.sum_const]
      have h2 := (ENNReal.tendsto_ofReal ((hs0.const_mul 2).const_mul 2)).nsmul
        (Finset.univ : Finset (Fin l.length)).card
      simpa using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun m => (measure_mono inter_subset_right).trans (measure_iUnion_fintype_le _ _)
  have hsum : ∀ m k x, selfDualCurvature he (A m) k x + P.toFun (A m) k x =
      selfDualCurvature he (A m) k x + (P' m).toFun (A m) k x +
        (P.toFun (A m) k x - (P' m).toFun (A m) k x) := fun m k x => by abel
  have h2 : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), ∀ k, Tendsto (fun m => eLpNorm
      (fun x => selfDualCurvature he (A m) k x + P.toFun (A m) k x) p (frameVolume X.frame)) atTop
        (𝓝 0) := fun p hp k => by
    obtain ⟨hp1, hp'⟩ : 1 ≤ p ∧ p ≠ ⊤ := by
      rcases hp with rfl | rfl
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨(ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).2
          (by norm_num), ENNReal.div_ne_top (by norm_num) (by norm_num)⟩
    have hp0 : p ≠ 0 := (one_pos.trans_le hp1).ne'
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
        D * (volume (V m) * frameVolume f univ) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have := isLocallyFiniteMeasure_frameVolume hf
      have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
      have h3 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hp0 hp'))] at h3
      have h4 := ENNReal.Tendsto.mul_const hV0 (b := frameVolume f univ)
        (.inr (measure_ne_top _ _))
      rw [zero_mul] at h4
      have h5 := ENNReal.Tendsto.const_mul (h3.comp h4) (a := D) (.inr ENNReal.coe_ne_top)
      simpa using (ENNReal.tendsto_ofReal hε0).add h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun m => ?_
    have hcF : Continuous (selfDualCurvature he (A m) k) := by
      have h3 := fun i j => (contMDiff_curvature he (fun i => ((hA m).isConnection i).1) i
        j).continuous
      exact (h3 _ _).add (h3 _ _)
    simp only [hsum]
    refine (eLpNorm_add_le (hcF.add ((P' m).contMDiff k
      (hA m).isConnection).continuous).aestronglyMeasurable ((P.contMDiff k
        (hA m).isConnection).continuous.sub ((P' m).contMDiff k
          (hA m).isConnection).continuous).aestronglyMeasurable hp1).trans (add_le_add
            ((hA m).eLpNorm_le k hp) ?_)
    exact h.eLpNorm_le hf he hτ (hV m) inter_subset_left (hd m k) hp0 hp'
  -- far out the equation holds
  have hK : IsCompact (j '' (tsupport ρ ×ˢ univ)) :=
    (hρc.isCompact.prod isCompact_univ).image_of_continuousOn
      (j.continuousOn.mono fun p hp => h.mem_source (hρO.1 hp.1))
  obtain ⟨r, hr⟩ := hK.bddAbove_image X.isEndSystem.contMDiff.continuous.continuousOn
  have hr' : P.support ⊆ {x | X.time x ≤ r} := fun x hx => by
    obtain ⟨h1, h2⟩ := hP.support_subset hx
    obtain ⟨y, hy⟩ := h.exists_eq h1
    rw [← hy]
    exact hr (mem_image_of_mem _ ⟨_, ⟨h2, mem_univ y⟩, rfl⟩)
  have hr'' : ∀ m, (P' m).support ⊆ {x | X.time x ≤ r} := fun m x hx => by
    obtain ⟨h1, h2⟩ := (hP' m).support_subset hx
    obtain ⟨y, hy⟩ := h.exists_eq h1
    rw [← hy]
    exact hr (mem_image_of_mem _ ⟨_, ⟨tsupport_mul_subset_left h2, mem_univ y⟩, rfl⟩)
  have hΛ : ∀ m k x, ‖selfDualCurvature he (A m) k x + P.toFun (A m) k x‖ ≤ 1 + D := fun m k x => by
    rw [hsum]
    refine norm_add_le_of_le (((hA m).norm_le k x).trans (div_le_one_of_le₀ ?_ (by positivity)))
      ((hd m k x).trans (indicator_le_self' (fun _ _ => D.coe_nonneg) x))
    linarith [m.cast_nonneg (α := ℝ)]
  have hend : ∀ R', ∀ᶠ m in atTop, ∀ k x, r < X.time x → X.time x < R' →
      selfDualCurvature he (A m) k x + P.toFun (A m) k x = 0 := fun R' => by
    filter_upwards [eventually_ge_atTop ⌈R'⌉₊] with m hm k x hx hx'
    have h1 := (hA m).eq_zero k (x := x)
      (hx'.le.trans ((Nat.le_ceil R').trans (by exact_mod_cast hm)))
    rw [(P' m).eq_zero k fun h => hx.not_ge (hr'' m h)] at h1
    rwa [P.eq_zero k fun h => hx.not_ge (hr' h)]
  obtain ⟨B, S, φ, hB, hS, hSg, hcB, hφ, hlim⟩ := X.exists_limit hX P hP.hasCompactDomain ⟨r, hr'⟩
    (k := c X + l.length) (fun m => (hA m).isConnection) (fun m => (hA m).integrable)
    (fun m => (hcA m).le) hΛ h2 hend
  refine ⟨B, S, hB, hS, hSg, hcB, fun i hi' hi => ?_⟩
  -- the points on the slice converge along an ultrafilter
  choose p hp hpt using fun m => hx m i hi'
  obtain ⟨𝓤, h𝓤⟩ : ∃ 𝓤 : Ultrafilter ℕ, (𝓤 : Filter ℕ) ≤ atTop := ⟨.of atTop, Ultrafilter.of_le _⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (𝓤.map fun m => (p (φ m)).2) (by simp)
  have hφ0 := hφ.tendsto_atTop.mono_left h𝓤
  have hy1 : Tendsto (fun m => (p (φ m)).1) 𝓤 (𝓝 (u i)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun m => (hp (φ m)).le.trans (half_le_self (hs _).le)) (hs0.comp hφ0))
  have hjx : Tendsto (fun m => j (p (φ m))) 𝓤 (𝓝 (j (u i, y))) :=
    (j.continuousAt (h.mem_source (p := (u i, y)) (hu i))).tendsto.comp
      (hy1.prodMk_nhds hy)
  have hv := (isTransportWeight_bump h hs₀ (hO₀ i) (hu₀ i) hw).1
  obtain ⟨v, hv1, hv2⟩ := h.exists_transportSum_liftPaths (γ := γ)
    (w := fun k => bumpWeight (u i) hs₀ (w k)) (hO₀ i) (hu₀ i) hB.isConnection (hu₀ i)
  have hu1 : ∀ k y, bumpWeight (u i) hs₀ (w k) (u i, y) = w k y := fun k y => by
    rw [bumpWeight, timeBump_eq_one hs₀ (by rw [sub_self, abs_zero]; positivity), one_mul]
  have hv3 := hv2 y fun k hk => hw.tsupport_subset k
    (subset_tsupport _ fun h0 => hk ((hu1 k y).trans h0))
  simp only [hu1] at hv3
  refine ⟨y, (mul_eq_zero.1 (hv3.symm.trans ?_)).resolve_right (norm_ne_zero_iff.1 (by simp [hv1]))⟩
  refine ConvergesOn.transportSum_eq_zero (l := (𝓤 : Filter ℕ))
    (fun L hL hLc ε hε => (hlim L hL hLc ε hε).filter_mono h𝓤) he hS.isClosed.isOpen_compl
    ht.norm_eq_one (fun m => (hA (φ m)).isConnection) hB.isConnection hjx
    (fun k => ((hv.contMDiff k).continuous.tendsto _).comp hjx) (fun k hk => ⟨?_, fun r _ => ?_⟩) ?_
  · exact hv.tsupport_subset k (subset_tsupport _ hk)
  · show j (u i + firstStep r * ((j.symm (j (u i, y))).1 - u i),
      (γ k).point (lastStep r, (j.symm (j (u i, y))).2)) ∉ S
    rw [j.left_inv (h.mem_source (p := (u i, y)) (hu i)), sub_self, mul_zero, add_zero]
    exact hi _
  · exact squeeze_zero_norm (fun m => hpt (φ m)) (hε0.comp hφ0)

end FurtherProofs.PropertyP
