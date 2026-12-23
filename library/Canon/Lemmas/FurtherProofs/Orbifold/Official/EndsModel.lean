/-
Bifolds of dimension four with cylindrical ends as orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EqualFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceValues

/-!
# Bifolds with cylindrical ends as orbifolds

A bifold of dimension four with cylindrical ends is an orbifold with a bundle of quaternion algebras
and with cylindrical ends, after a change of the frames and of the fibres.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model`: the orbifold with its ends.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.read`: one-forms on the bifold as one-forms on
  the orbifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsStandard`: the frames and the bundle are
  those of the slices also before the ends begin.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_isStandard`
* `FurtherProofs.Orbifold.Official.BifoldEnds.nonempty_model`
-/

open scoped Manifold ContDiff Quaternion
open Set Function InstantonWeb
open FarTopology.Excision (selfDual)
open FurtherProofs.InstantonKnot (consForm formMap translate)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  (D : BifoldEnds g P N ε ρ) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  (S : ∀ e, SliceTerm (N e).quaternions) (δ : ℝ)

/-- An orbifold with the metric of the bifold and with its bundle, whose ends begin later by `δ`.
On the ends the frames, the fibres and the connection are those of the slices. -/
structure Model where
  /-- A connection which is constant on the ends. -/
  form : FrameOneForm A
  isConnection : P.IsConnection form
  isConstantAfter : D.IsConstantAfter form δ
  /-- The metric. -/
  frame : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  isIsometry : frame.IsIsometry (metricFrame g ho hA) (.refl (Bifold A))
  /-- The change of the fibres. -/
  turn : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The change of the frames. -/
  matrix : Bifold A → Matrix (Fin 4) (Fin 4) ℝ
  isBundleMap : bundle.IsBundleMap (quaternionBundle g ho hA isConnection) (.refl (Bifold A)) turn
    matrix 0
  /-- The ends. -/
  ends : bundle.Ends (fun e => (N e).datum (S e)) ε
  map_eq (e : κ) (p : ℝ × (N e).Space) : 0 < ε e * p.1 →
    ((ends.endAt e).map p : W) = D.collar e (D.time δ e p.1, p.2)
  turn_toSection (e : κ) (p : ℝ × (N e).Slice) {γ : FrameZeroForm A} : P.IsZeroForm γ →
    0 < ε e * p.1 → (turn ((ends.endAt e).map p)).symm (toSection γ ((ends.endAt e).map p)) =
      toSection (fun i x => γ (D.index e i) (timeCons (D.time δ e p.1) x)) p.2
  formMap_toForm (e : κ) (p : ℝ × (N e).Slice) {b : FrameOneForm A} : P.IsOneForm b →
    0 < ε e * p.1 → formMap (matrix ((ends.endAt e).map p)) (turn ((ends.endAt e).map p)).symm
      (toForm g hA b ((ends.endAt e).map p)) = consForm 3 ℍ[ℝ] (WithLp.toLp 2
        (toSection (timePart (D.index e) b (D.time δ e p.1)) p.2,
          toForm (N e).metric (N e).convex_domain (slicePart (D.index e) b (D.time δ e p.1)) p.2))
  formMap_toValue (e : κ) (p : ℝ × (N e).Slice) {v : FrameZeroForm A × FrameTwoForm A} :
    P.IsZeroForm v.1 → P.IsTwoForm v.2 →
      (∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) → 0 < ε e * p.1 →
        formMap (valueTurn (matrix ((ends.endAt e).map p))) (turn ((ends.endAt e).map p)).symm
          (toValue g hA v ((ends.endAt e).map p)) = consForm 3 ℍ[ℝ] (WithLp.toLp 2
            (toSection (fun i x => v.1 (D.index e i) (timeCons (D.time δ e p.1) x)) p.2,
              toForm (N e).metric (N e).convex_domain
                ((2 : ℝ) • timeContraction (D.index e) v.2 (D.time δ e p.1)) p.2))

variable {D ho hA S δ}

/-- One-forms on the bifold as one-forms on the orbifold with its ends. -/
def Model.read (m : D.Model ho hA S δ) (b : FrameOneForm A) (x : Bifold A) : FormSpace :=
  formMap (m.matrix x) (m.turn x).symm (toForm g hA b x)

omit [LindelofSpace W] [T2Space W] in
theorem sign_mul_time (D : BifoldEnds g P N ε ρ) (δ : ℝ) (e : κ) (t : ℝ) :
    ε e * D.time δ e t = ε e * t + (ρ e + δ) := by
  rw [time, mul_add, ← mul_assoc, D.sign_mul_self, one_mul]

omit [LindelofSpace W] [T2Space W] in
theorem exists_time_eq (D : BifoldEnds g P N ε ρ) (δ : ℝ) (e : κ) (s : ℝ) :
    ∃ t, D.time δ e t = s ∧ ε e * t + (ρ e + δ) = ε e * s :=
  ⟨s - ε e * (ρ e + δ), sub_add_cancel _ _, by
    rw [← D.sign_mul_time, time, sub_add_cancel]⟩

/-- The frames are those of the slices on the whole ends of the bifold, and elsewhere those of the
bifold.  The bundle is that of the slices already before the ends of the model begin. -/
structure Model.IsStandard (m : D.Model ho hA S δ) : Prop where
  isIdentification_frame (e : κ) : (N e).frame.cylinder.IsIdentification m.frame (D.isPiece e).map
  frame_eq (i : Fin 4) {z : Over A} : (∀ e, proj z ∉ (D.isPiece e).map.target) →
    m.frame.cover.frame i z = (metricFrame g ho hA).cover.frame i z
  isIdentification (e : κ) : (N e).quaternions.toMetricBundle.cylinder.IsIdentification
    m.bundle.toMetricBundle ((D.isPiece e).map.restrOpen {p | ρ e + δ / 2 < ε e * p.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)))
  exists_eq {x : Bifold A} : 0 ≤ m.ends.time x → ∃ e p, ρ e + δ ≤ ε e * p.1 ∧ D.collar e p = x

/-- **Bifolds with cylindrical ends are orbifolds with cylindrical ends.** -/
theorem exists_isStandard [Finite κ] {B : FrameOneForm A} (hB : P.IsConnection B) (hδ : 0 < δ) :
    ∃ m : D.Model ho hA S δ, m.IsStandard := by
  obtain ⟨B₁, hB₁, hc⟩ := D.exists_isConstantAfter ho hA hB (half_pos hδ)
  set F := quaternionBundle g ho hA hB₁
  obtain ⟨G, hG, hm, R, hR, hRm, hb, hU, hoff⟩ := F.exists_forall_isBundleMap
    (F' := fun e => (N e).quaternions.cylinder) (j := fun e => (D.isPiece e).map)
    (U := fun e => pieceTurn P (D.index e))
    (fun e => (D.isPiece e).isIsometry ho hA (N e).isOriented (N e).convex_domain)
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _)
    (fun e => (D.isPiece e).isCovered (D.isPullBack e) ho hA (N e).isOriented (N e).convex_domain
      hB₁ (N e).isConnection) (fun _ _ h =>
        (D.disjoint h).mono (image_mono fun _ hp => hp.1) (image_mono fun _ hp => hp.1))
  choose b hb using hb
  set F₁ := F.regauge hG hm R hR hRm
  have hUR (e : κ) (q : ℝ × (N e).Slice) (hq : ρ e < ε e * q.1) (hK : q.2 ∉ (N e).singular) :
      R ((D.isPiece e).map q) = (pieceTurn P (D.index e) q).symm := by
    have h1 := hU e (lift q) ⟨mem_univ _, (lift_mem_regular_iff_notMem q.2).2 hK⟩
    rw [proj_lift] at h1
    exact h1 ⟨hq, mem_univ _⟩
  have hO (e : κ) : IsOpen {t : ℝ | ρ e + δ / 2 < ε e * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  let j (e : κ) : OpenPartialHomeomorph (ℝ × (N e).Slice) (Bifold A) :=
    (translate (N e).Slice (ε e * (ρ e + δ))).trans ((D.isPiece e).map.restrOpen
      {p | ρ e + δ / 2 < ε e * p.1} ((hO e).preimage continuous_fst))
  have hid₀ (e : κ) := ((hb e).restrOpen ((hO e).preimage continuous_fst)).isIdentification
    fun p hp => ⟨rfl, rfl, (D.isPiece e).shift_eq_zero (D.isPullBack e) ho hA (N e).isOriented
      (N e).convex_domain hB₁ (N e).isConnection hG hm hR hRm (hb e) (hUR e) (hO e)
        (fun t (ht : ρ e + δ / 2 < ε e * t) => show ρ e < ε e * t by linarith) (hc e) hp.2⟩
  have hid (e : κ) : (N e).quaternions.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      (j e) :=
    ((N e).quaternions.toMetricBundle.isIdentification_translate _).trans (hid₀ e)
  have hj (e : κ) (p : ℝ × (N e).Slice) : p ∈ (j e).source ↔ -(δ / 2) < ε e * p.1 := by
    have h1 := D.sign_mul_time δ e p.1
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _, ⟨?_, mem_univ _⟩, ?_⟩⟩
    · have h2 : ρ e + δ / 2 < ε e * D.time δ e p.1 := h.2.2
      linarith
    · show ρ e < ε e * D.time δ e p.1
      linarith
    · show ρ e + δ / 2 < ε e * D.time δ e p.1
      linarith
  have hjd : Pairwise (onFun Disjoint fun e => (j e).target) := fun e e' h =>
    (D.disjoint h).mono (fun x hx => image_mono (fun _ hp => hp.1) hx.1.1)
      fun x hx => image_mono (fun _ hp => hp.1) hx.1.1
  have hjC (e : κ) : IsClosed (j e '' {p | -(δ / 4) ≤ ε e * p.1}) := by
    have h1 : j e '' {p | -(δ / 4) ≤ ε e * p.1} =
        D.collar e '' {p | ρ e + (δ - δ / 4) ≤ ε e * p.1} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨(D.time δ e p.1, p.2), ?_, rfl⟩
        have h1 := D.sign_mul_time δ e p.1
        have h2 : -(δ / 4) ≤ ε e * p.1 := hp
        show ρ e + (δ - δ / 4) ≤ ε e * D.time δ e p.1
        linarith
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨t, h1, h2⟩ := D.exists_time_eq δ e p.1
        have h3 : ρ e + (δ - δ / 4) ≤ ε e * p.1 := hp
        exact ⟨(t, p.2), show -(δ / 4) ≤ ε e * t by linarith,
          congrArg (fun t => D.collar e (t, p.2)) h1⟩
    exact (congrArg (IsClosed (X := W)) h1).mpr (D.isClosed e (by linarith))
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (I := 𝓘(ℝ, Coord 4)) (by positivity : 0 < δ / 4)
    (fun e p hp => (hid e p hp).imp fun _ he => he.toIsLift) hjd
      (fun e p hp => (hj e p).2 (by linarith)) hjC
  let m (e : κ) : OpenPartialHomeomorph (ℝ × (N e).Slice) (Bifold A) := (j e).restrOpen
    {p | 0 < ε e * p.1} (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hm' (e : κ) (p : ℝ × (N e).Slice) : p ∈ (m e).source ↔ 0 < ε e * p.1 :=
    and_iff_right_of_imp fun (h : 0 < ε e * p.1) => (hj e p).2 (by linarith)
  have hp' {e : κ} {t : ℝ} (ht : 0 < ε e * t) : D.time δ e t ∈ {t | ρ e < ε e * t} := by
    show ρ e < ε e * D.time δ e t
    linarith [D.sign_mul_time δ e t]
  refine ⟨{
    form := B₁
    isConnection := hB₁
    isConstantAfter := fun e t ht => hc e t (by linarith)
    frame := _
    bundle := F₁
    isIsometry := ?_
    turn := fun x => (R x).symm
    matrix := G
    isBundleMap := F.isBundleMap_regauge hG hm hR hRm
    ends := ⟨fun e => ⟨m e, hm' e, (hid e).restrOpen _⟩, D.sign_mul_self, τ, hτ, fun r => ?_,
      fun e p hp => hτ1 e p ((hm' e p).1 hp).le, ?_, fun e e' h => ?_⟩
    map_eq := fun e p _ => rfl
    turn_toSection := fun e p γ hγ hp => ?_
    formMap_toForm := fun e p a hb' hp => ?_
    formMap_toValue := fun e p v h₁ h₂ hv hp => ?_ },
      fun e => (hb e).isIdentification_frame fun _ _ => rfl, fun i z hz => ?_, hid₀,
        fun {x} hx => ?_⟩
  · exact fun x _ => ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
      fun y _ => ⟨G (proj y), hG _, fun i => by
        show mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) id y _ = _
        rw [mfderiv_id]
        rfl⟩⟩
  · refine (D.isCompact (δ := δ + max r 0) (by positivity)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ r) => ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro e ⟨p, hp, rfl⟩
    obtain ⟨t, h1, h2⟩ := D.exists_time_eq δ e p.1
    have h3 : ρ e + (δ + max r 0) < ε e * p.1 := hp
    have h4 : j e (t, p.2) = D.collar e p := congrArg (fun t => D.collar e (t, p.2)) h1
    have h5 := hτ1 e (t, p.2) (show 0 ≤ ε e * t by linarith [le_max_right r 0])
    rw [h4] at h5
    linarith [le_max_left r 0]
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e, hx⟩
      obtain ⟨p, hp, rfl⟩ := (m e).image_source_eq_target.symm ▸ hx
      have h1 := (hm' e p).1 hp
      exact h1.trans_eq (hτ1 e p h1.le).symm
    · intro (hx : 0 < τ x)
      obtain ⟨e, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨e, (m e).map_source ((hm' e p).2 (hτ1 e p hp ▸ hx))⟩
  · exact (hjd h).mono (fun _ hx => hx.1) fun _ hx => hx.1
  · exact (D.isPiece e).apply_toSection (D.isPullBack e) ho hA (N e).isOriented (N e).convex_domain
      hB₁ (N e).isConnection hG hm hR hRm (hb e) (hUR e) (q := (D.time δ e p.1, p.2)) hγ (hp' hp)
  · exact (D.isPiece e).formMap_toForm_regauge (D.isPullBack e) ho hA (N e).isOriented
      (N e).convex_domain hB₁ (N e).isConnection hG hm hR hRm (hb e) (hUR e)
        (q := (D.time δ e p.1, p.2)) hb' (hp' hp)
  · exact (D.isPiece e).formMap_toValue_regauge (D.isPullBack e) ho hA (N e).isOriented
      (N e).convex_domain hB₁ (N e).isConnection hG hm hR hRm (hb e) (hUR e)
        (q := (D.time δ e p.1, p.2)) h₁ h₂ hv (hp' hp)
  · show ∑ l, G (proj z) i l • (metricFrame g ho hA).cover.frame l z = _
    rw [(hoff _ hz).1]
    simp [Matrix.one_apply]
  · obtain ⟨e, p, hp, rfl⟩ := hτ2 x hx
    exact ⟨e, (D.time δ e p.1, p.2), by linarith [D.sign_mul_time δ e p.1], rfl⟩

/-- Each bifold with cylindrical ends is an orbifold with cylindrical ends. -/
theorem nonempty_model [Finite κ] {B : FrameOneForm A} (hB : P.IsConnection B) (hδ : 0 < δ) :
    Nonempty (D.Model ho hA S δ) :=
  (exists_isStandard hB hδ).nonempty

end FurtherProofs.Orbifold.Official.BifoldEnds
