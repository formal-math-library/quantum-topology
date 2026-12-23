/-
Transports around the loops of a cylinder datum that start in the gauge of a patch, and the weight
field read in them.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameField
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameFieldAnchor
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameWeightLift
import Canon.Lemmas.GaugeAnalysis.CritFinite.TransportReading

/-!
# Transports that start in the gauge of a patch

Near a point of the disc the loops of a cylinder datum start in one patch.  Transports from its
gauge form smooth families over any interval of times, and carry the gauged weight at time zero to
the weight field.  That weight is the function of the datum at the holonomies read in the gauge,
whose quaternions are, near each point, continuous lifts of the rotations.

## Main definitions

* `GaugeAnalysis.Patch.baseGauge`, `GaugeAnalysis.IsGaugedSpin`.

## Main results

* `GaugeAnalysis.exists_normalTransport`: the families.
* `GaugeAnalysis.carriedField_eq_transport`: the weight field is carried by them.
* `GaugeAnalysis.exists_gaugedSpin`: the gauged weight at time zero.
* `GaugeAnalysis.exists_norm_gaugedSpin_sub_le`: the quaternions of two connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U w : Set M} {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The chart point of a patch over a point of the manifold. -/
def Patch.baseLift (a : Patch A) (m : M) : Coord 3 :=
  a.toFun (a.pointInv m)

/-- A field of the patch at the point over a point of the manifold. -/
def Patch.baseGauge (a : Patch A) (u : Coord 3 → End3) (m : M) : End3 :=
  u (a.pointInv m)

/-- The value is regular and lies over the point. -/
theorem Patch.baseLift_spec (a : Patch A) {m : M} (hm : m ∈ a.point '' cube 3 1) :
    A.IsRegularPoint a.index (a.baseLift m) ∧ A.chart a.index (a.baseLift m) = m :=
  ⟨a.mapsTo (a.point_pointInv (image_mono (a.cube_subset le_rfl) hm)).1,
    (a.point_pointInv (image_mono (a.cube_subset le_rfl) hm)).2⟩

variable [IsManifold I ∞ M] {D : CylinderDatum A U w} {a : Patch A} {u : Coord 3 → End3}
  (hus : ContDiffOn ℝ ∞ u (cube 3 1)) (hur : ∀ x ∈ cube 3 1, IsRotation (u x))

include hur in
omit [IsManifold I ∞ M] in
/-- The gauge over a point of the patch is a rotation. -/
theorem Patch.isRotation_baseGauge {m : M} (hm : m ∈ a.point '' cube 3 1) :
    IsRotation (a.baseGauge u m) :=
  hur _ (a.pointInv_mem le_rfl hm)

variable {P : BifoldBundle A} {L : SpinLift P (U \ (∅ ∪ w))} {B : FrameOneForm A}
  (hB : P.IsConnection B) {t₁ t₂ : ℝ}

include hB in
/-- A transport that starts in the gauge of a patch differs from that of a family by a fixed
rotation. -/
theorem normalTransport_eq {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Bf : Z → FrameOneForm A} {z₀ : Z} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (h : HolonomyFamily D L Bf z₀ y₀) {zz : Z} (hzz : Bf zz = B)
    {y : EuclideanSpace ℝ (Fin 2)} (hz : (zz, y) ∈ h.dom) (j : Fin D.l)
    (hm : D.q j 0 y ∈ a.point '' cube 3 1) {v : ℝ → A.Index → Coord 3 → End3}
    (hv : (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t y) t₁ t₂ v)
    (h₁ : t₁ ≤ 0) (h₂ : 0 ≤ t₂)
    (hv0 : v 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u (D.q j 0 y)) {t : ℝ}
    (ht : t ∈ Icc t₁ t₂) (ht' : t ∈ Icc h.a h.b) {i : A.Index} {x : Coord 3}
    (hx : A.IsRegularPoint i x) (hix : A.chart i x = D.q j t y) :
    v t i x = h.transport j (zz, y) t i x *
      (star (P.transition h.piece.1 a.index (h.base y) (a.baseLift (D.q j 0 y))) *
        a.baseGauge u (D.q j 0 y)) := by
  obtain ⟨hr, hc⟩ := a.baseLift_spec hm
  have hb := h.regular_base _ hz
  have hbc := h.chart_base _ hz j
  have hu := ((h.isFamily j).1 _ hz).1
  simp only [hzz] at hu
  have h0h : (0 : ℝ) ∈ Icc h.a h.b := ⟨h.a_neg.le, (Real.two_pi_pos.trans h.lt_b).le⟩
  have hu0 : h.transport j (zz, y) 0 a.index (a.baseLift (D.q j 0 y)) =
      P.transition h.piece.1 a.index (h.base y) (a.baseLift (D.q j 0 y)) := by
    rw [hu.1 0 h0h h.piece.1 a.index _ hb _ hr hbc hc, h.transport_base j _ hz, mul_one]
    rfl
  have hone : star (h.transport j (zz, y) 0 a.index (a.baseLift (D.q j 0 y))) *
      h.transport j (zz, y) 0 a.index (a.baseLift (D.q j 0 y)) = 1 := by
    rw [hu0]
    exact (Unitary.mem_iff.1
      (mem_unitary_of_isRotation (P.isRotation _ _ _ _ hb hr (hbc.trans hc.symm)))).1
  rw [(hu.mono (le_max_left h.a t₁) (min_le_left h.b t₂)).eq_mul
    (hv.mono (le_max_right h.a t₁) (min_le_right h.b t₂)) (isPotential_formPotential hB)
    (contMDiff_loop D j y) (fun r _ => exists_isRegularPoint A (D.regular_q j r y (h.norm_lt _ hz).le))
    ⟨max_le h0h.1 h₁, le_min h0h.2 h₂⟩ ⟨max_le ht'.1 ht.1, le_min ht'.2 ht.2⟩ hr hx hc hix hone,
    hu0, hv0]

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩb : ∀ y ∈ Ω, ‖y‖ < 1)
  (hΩa : ∀ j, ∀ y ∈ Ω, D.q j 0 y ∈ a.point '' cube 3 1) (h₁ : t₁ < 0) (h₂ : 2 * Real.pi < t₂)

include hB hus hΩb hΩa h₁ h₂ in
/-- **Families of transports that start in the gauge of a patch.** -/
theorem exists_normalTransport (L : SpinLift P (U \ (∅ ∪ w))) (hΩ : IsOpen Ω) (j : Fin D.l) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ → A.Index → Coord 3 → End3,
      (rotationFrames P).IsTransportFamily (fun _ => formPotential B)
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q j p.1 p.2) t₁ t₂ Ω v ∧
        ∀ y ∈ Ω, v y 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u (D.q j 0 y) := by
  classical
  have h2π := Real.two_pi_pos
  have hsm : IsSmoothFormFamily fun _ : ℝ => B := fun i μ =>
    (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2
  choose h ha hb using fun (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ Ω) =>
    exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B) (fun _ => hB) hsm 0
      (hΩb y hy) j.pos h₁ h₂
  set C : ∀ y ∈ Ω, EuclideanSpace ℝ (Fin 2) → End3 := fun y hy z =>
    star (P.transition (h y hy).piece.1 a.index ((h y hy).base z) (a.baseLift (D.q j 0 z))) *
      a.baseGauge u (D.q j 0 z)
  set v : EuclideanSpace ℝ (Fin 2) → ℝ → A.Index → Coord 3 → End3 := fun y t i x =>
    if hy : y ∈ Ω then (h y hy).transport j (0, y) t i x * C y hy y else 0
  have htr : ∀ y (hy : y ∈ Ω) z, ((0 : ℝ), z) ∈ (h y hy).dom →
      (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t z) t₁ t₂
        fun t i x => (h y hy).transport j (0, z) t i x * C y hy z := fun y hy z hz => by
    have := (((h y hy).isFamily j).1 _ hz).1.mul_const (C y hy z)
    rwa [ha y hy, hb y hy] at this
  have hv : ∀ y ∈ Ω, (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t y) t₁ t₂
      (v y) := fun y hy => by
    have e : v y = fun t i x => (h y hy).transport j (0, y) t i x * C y hy y := by
      simp only [v, dif_pos hy]
    rw [e]
    exact htr y hy y (h y hy).mem_dom
  have hv0 : ∀ y ∈ Ω, v y 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u (D.q j 0 y) :=
    fun y hy => by
      obtain ⟨hr, hc⟩ := a.baseLift_spec (hΩa j y hy)
      have hb0 := (h y hy).regular_base _ (h y hy).mem_dom
      have hbc := (h y hy).chart_base _ (h y hy).mem_dom j
      simp only [v, dif_pos hy, C]
      rw [(((h y hy).isFamily j).1 _ (h y hy).mem_dom).1.1 0
        ⟨(h y hy).a_neg.le, (h2π.trans (h y hy).lt_b).le⟩ (h y hy).piece.1 a.index _ hb0 _ hr hbc
        hc, (h y hy).transport_base j _ (h y hy).mem_dom, mul_one, ← mul_assoc]
      show P.transition _ _ _ _ * star (P.transition _ _ _ _) * _ = _
      rw [mul_star_of_isRotation (P.isRotation _ _ _ _ hb0 hr (hbc.trans hc.symm)), one_mul]
  refine ⟨v, ⟨fun y hy => ⟨hv y hy, fun t _ =>
    exists_isRegularPoint A (D.regular_q j t y (hΩb y hy).le)⟩, fun i γ t x ht hx hγ hl => ?_⟩,
    hv0⟩
  set hh := h x hx
  have hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q j p.1 p.2 := D.contMDiff_q j
  have hm := hΩa j x hx
  have hms : D.q j 0 x ∈ a.point '' a.source := image_mono (a.cube_subset le_rfl) hm
  have hline : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hpi : ContDiffAt ℝ ∞ (fun z => a.pointInv (D.q j 0 z)) x :=
    (a.contDiffAt_pointInv_comp hq (p := ((0 : ℝ), x)) hms).comp x
      (f := fun z : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), z)) hline
  have hd : ∀ {j' : Fin D.l} {δ : ℝ × EuclideanSpace ℝ (Fin 2) → Coord 3} {i' : A.Index}
      {p₀ : ℝ × EuclideanSpace ℝ (Fin 2)}, p₀.1 ∈ Ioo hh.a hh.b → ((0 : ℝ), p₀.2) ∈ hh.dom →
      ContDiffAt ℝ ∞ δ p₀ → (∀ᶠ p in 𝓝 p₀, A.IsRegularPoint i' (δ p) ∧
        A.chart i' (δ p) = D.q j' p.1 p.2) →
      ContDiffAt ℝ ∞ (fun p => hh.transport j' (0, p.2) p.1 i' (δ p)) p₀ :=
    fun {j' δ i' p₀} hp hpd hδ hev => by
      have hπ : ContDiff ℝ ∞ fun r : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => (r.1, r.2.2) :=
        contDiff_fst.prodMk contDiff_snd.snd
      have h' := (hh.isFamily j').2 i' (fun r => δ (r.1, r.2.2)) p₀.1 (0, p₀.2) hp hpd
        (hδ.comp (p₀.1, ((0 : ℝ), p₀.2)) hπ.contDiffAt)
        ((hπ.continuous.tendsto' (p₀.1, ((0 : ℝ), p₀.2)) p₀ rfl).eventually hev)
      exact h'.comp p₀ (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, ((0 : ℝ), p.2)))
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hd0 : ContDiffAt ℝ ∞ (fun z => P.transition hh.piece.1 a.index (hh.base z)
      (a.baseLift (D.q j 0 z))) x := by
    refine (rotationFrames P).contDiffAt_trans (hh.contDiffAt_base _ hh.mem_dom)
      ((a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds (a.point_pointInv hms).1)).comp x
        hpi) ?_
    filter_upwards [(hh.isOpen_dom.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (show x ∈ _ from hh.mem_dom), ((a.isOpen_preimage_cube hq).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds (show x ∈ _ from hm)] with z hz hza
    exact ⟨hh.regular_base _ hz, (a.baseLift_spec hza).1,
      (hh.chart_base _ hz j).trans (a.baseLift_spec hza).2.symm⟩
  have hC : ContDiffAt ℝ ∞ (C x hx) x :=
    ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp x hd0).mul
      ((hus.contDiffAt ((isOpen_cube 1).mem_nhds (a.pointInv_mem le_rfl hm))).comp x hpi)
  have ht' : t ∈ Ioo hh.a hh.b := by rwa [ha x hx, hb x hx]
  refine ((hd (p₀ := (t, x)) ht' hh.mem_dom hγ hl).mul
    (hC.comp (t, x) contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [hl, continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2),
    continuousAt_snd.preimage_mem_nhds (hΩ.mem_nhds hx),
    continuousAt_snd.preimage_mem_nhds ((hh.isOpen_dom.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds (show x ∈ _ from hh.mem_dom))]
    with p hp hpt hpΩ hpd
  exact normalTransport_eq hB hh rfl hpd j (hΩa j p.2 hpΩ) (hv p.2 hpΩ) h₁.le
    (h2π.trans h₂).le (hv0 p.2 hpΩ) (Ioo_subset_Icc_self hpt)
    (by rw [ha x hx, hb x hx]; exact Ioo_subset_Icc_self hpt) hp.1 hp.2

variable {v : Fin D.l → EuclideanSpace ℝ (Fin 2) → ℝ → A.Index → Coord 3 → End3}
  (hv : ∀ j, ∀ y ∈ Ω, (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t y)
    t₁ t₂ (v j y))
  (hv0 : ∀ j, ∀ y ∈ Ω, v j y 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u (D.q j 0 y))

/-- The weight field at time zero in the gauge of the patch. -/
def Patch.baseWeight (a : Patch A) (u : Coord 3 → End3) (D : CylinderDatum A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) (B : FrameOneForm A) (k : Fin D.l)
    (y : EuclideanSpace ℝ (Fin 2)) : End3 :=
  star (a.baseGauge u (D.q k 0 y)) *
    carriedField D L B k (0, y) a.index (a.baseLift (D.q k 0 y)) * a.baseGauge u (D.q k 0 y)

include hB hur hΩb hΩa h₁ h₂ hv hv0 in
/-- **The transports carry the weight at time zero to the weight field.** -/
theorem carriedField_eq_transport (L : SpinLift P (U \ (∅ ∪ w))) (k : Fin D.l)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) {t : ℝ} (ht : t ∈ Icc t₁ t₂) {i : A.Index}
    {x : Coord 3} (hx : A.IsRegularPoint i x) (hix : A.chart i x = D.q k t y) :
    carriedField D L B k (t, y) i x =
      v k y t i x * a.baseWeight u D L B k y * star (v k y t i x) := by
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 (hΩb y hy) k.pos
    h₁ h₂
  have hm := hΩa k y hy
  obtain ⟨hr, hc⟩ := a.baseLift_spec hm
  have h2 : (0 : ℝ) ≤ t₂ := (Real.two_pi_pos.trans h₂).le
  have hbr := h.regular_base _ h.mem_dom
  have hbc := h.chart_base _ h.mem_dom k
  have h0 : (0 : ℝ) ∈ Icc h.a h.b := by rw [ha, hb]; exact ⟨h₁.le, h2⟩
  have ht' : t ∈ Icc h.a h.b := by rwa [ha, hb]
  set T := P.transition h.piece.1 a.index (h.base y) (a.baseLift (D.q k 0 y))
  have hT : T * star T = 1 := mul_star_of_isRotation (P.isRotation _ _ _ _ hbr hr (hbc.trans hc.symm))
  have hU := mul_star_of_isRotation (Patch.isRotation_baseGauge hur hm)
  have hTs : star T * T = 1 := (Unitary.mem_iff.1
    (mem_unitary_of_isRotation (P.isRotation _ _ _ _ hbr hr (hbc.trans hc.symm)))).1
  rw [carriedField_eq_weight h k (z := 0) rfl hB h.mem_dom ht' hx hix, Patch.baseWeight,
    carriedField_eq_weight h k (z := 0) (p := (0, y)) rfl hB h.mem_dom h0 hr hc,
    normalTransport_eq hB h rfl h.mem_dom k hm (hv k y hy) h₁.le h2 (hv0 k y hy) ht ht' hx
      hix]
  simp only [HolonomyFamily.weight, carriedWeight]
  rw [(h.isFamily k).1 _ h.mem_dom |>.1.1 0 h0 h.piece.1 a.index _ hbr _ hr hbc hc,
    h.transport_base k _ h.mem_dom, mul_one]
  show _ = h.transport k (0, y) t i x * (star T * _) *
    (star _ * (T * _ * star T) * _) * star (h.transport k (0, y) t i x * (star T * _))
  simp only [star_mul, star_star, mul_assoc]
  simp only [← mul_assoc (a.baseGauge u _) (star (a.baseGauge u _)), hU, one_mul,
    ← mul_assoc (star T) T, hTs]

/-- The quaternion `g` is the holonomy in the lift around a loop, read in the gauge at its
start. -/
def IsGaugedSpin (a : Patch A) (u : Coord 3 → End3) (D : CylinderDatum A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) (B : FrameOneForm A) (j : Fin D.l)
    (y : EuclideanSpace ℝ (Fin 2)) (g : ℍ[ℝ]) : Prop :=
  ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x = D.q j 0 y ∧ ∃ g₀ r : ℍ[ℝ],
    IsSpinHolonomy L B (fun t => D.q j t y) p x g₀ ∧
      LiftsRotation r (star (a.baseGauge u (D.q j 0 y)) *
        P.transition p.1 a.index x (a.baseLift (D.q j 0 y))) ∧ g = r * g₀ * star r

include hB hus hur hΩb hΩa h₁ h₂ hv hv0 in
/-- **The gauged weight at time zero** is the weight at the holonomies read in the gauge, whose
quaternions are continuous lifts near each point. -/
theorem exists_gaugedSpin (L : SpinLift P (U \ (∅ ∪ w))) (hΩ : IsOpen Ω) (k : Fin D.l)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → Fin D.l → ℍ[ℝ], ContinuousAt g y ∧
      (∀ᶠ z in 𝓝 y, IsLoopLift D (g z) (fun j => a.transportReading u
          (fun p => D.q j p.1 p.2) (v j) (2 * Real.pi, z)) ∧
        a.baseWeight u D L B k z = loopWeight D k (g z, fun j => a.transportReading u
          (fun p => D.q j p.1 p.2) (v j) (2 * Real.pi, z))) ∧
      ∀ j, D.marked j = true → IsGaugedSpin a u D L B j y (g y j) := by
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 (hΩb y hy) k.pos
    h₁ h₂
  have h2π := Real.two_pi_pos
  have h2 : (0 : ℝ) ≤ t₂ := (h2π.trans h₂).le
  set S : EuclideanSpace ℝ (Fin 2) → End3 := fun z => star (a.baseGauge u (D.q k 0 z)) *
    P.transition h.piece.1 a.index (h.base z) (a.baseLift (D.q k 0 z))
  have hq : ∀ j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q j p.1 p.2 := D.contMDiff_q
  have hdom : {z | ((0 : ℝ), z) ∈ h.dom} ∈ 𝓝 y :=
    (h.isOpen_dom.preimage (continuous_const.prodMk continuous_id)).mem_nhds h.mem_dom
  have hSrot : ∀ z ∈ Ω, ((0 : ℝ), z) ∈ h.dom → IsRotation (S z) := fun z hz hzd =>
    isRotation_mul (isRotation_star (Patch.isRotation_baseGauge hur (hΩa k z hz)))
      (P.isRotation _ _ _ _ (h.regular_base _ hzd) (a.baseLift_spec (hΩa k z hz)).1
        ((h.chart_base _ hzd k).trans (a.baseLift_spec (hΩa k z hz)).2.symm))
  have hSc : ContinuousAt S y := by
    have hm := hΩa k y hy
    have hms : D.q k 0 y ∈ a.point '' a.source := image_mono (a.cube_subset le_rfl) hm
    have hpi : ContDiffAt ℝ ∞ (fun z => a.pointInv (D.q k 0 z)) y :=
      (a.contDiffAt_pointInv_comp (hq k) (p := ((0 : ℝ), y)) hms).comp y
        (f := fun z : EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), z))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hU : ContinuousAt (fun z => a.baseGauge u (D.q k 0 z)) y :=
      ContinuousAt.comp (g := u) (f := fun z => a.pointInv (D.q k 0 z))
        (hus.continuousOn.continuousAt ((isOpen_cube 1).mem_nhds (a.pointInv_mem le_rfl hm)))
        hpi.continuousAt
    have hl : ContDiffAt ℝ ∞ (fun z => a.baseLift (D.q k 0 z)) y :=
      ContDiffAt.comp (g := a.toFun) (f := fun z => a.pointInv (D.q k 0 z)) y
        (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds (a.point_pointInv hms).1)) hpi
    refine hU.star.mul ((rotationFrames P).contDiffAt_trans (h.contDiffAt_base _ h.mem_dom) hl
      ?_).continuousAt
    filter_upwards [hdom, hΩ.mem_nhds hy] with z hz hzΩ
    exact ⟨h.regular_base _ hz, (a.baseLift_spec (hΩa k z hzΩ)).1,
      (h.chart_base _ hz k).trans (a.baseLift_spec (hΩa k z hzΩ)).2.symm⟩
  obtain ⟨r₀, hr₀⟩ := ParallelFrame.exists_lifts (hSrot y hy h.mem_dom)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ Ω ∧ ((0 : ℝ), z) ∈ h.dom ∧ ‖S z - S y‖ < 1 := by
    filter_upwards [hdom, hΩ.mem_nhds hy,
      (hSc.sub continuousAt_const).norm.eventually_lt_const
        (show ‖S y - S y‖ < 1 by simp)] with z h1 h2 h3
    exact ⟨h2, h1, h3⟩
  set r := fun z => liftNear r₀ (S y) (S z)
  have hr : ∀ z, z ∈ Ω ∧ ((0 : ℝ), z) ∈ h.dom ∧ ‖S z - S y‖ < 1 → LiftsRotation (r z) (S z) :=
    fun z hz => liftsRotation_liftNear hr₀
      (ParallelFrame.exists_lifts (hSrot z hz.1 hz.2.1)).choose_spec hz.2.2
  have hrc : ContinuousAt r y := by
    have hcl : Continuous fun S : End3 => quaternionPart S := by
      unfold quaternionPart
      fun_prop
    have hQ : ContinuousAt (fun z => quaternionPart (star (S y) * S z)) y :=
      hcl.continuousAt.comp (continuousAt_const.mul hSc)
    exact continuousAt_const.mul ((hQ.norm.inv₀ (norm_ne_zero_iff.2
      (quaternionPart_ne_zero hr₀ hr₀ (by simp)))).smul hQ)
  refine ⟨fun z j => r z * h.spin j (0, z) * star (r z), ?_, ?_, fun j hj => ?_⟩
  · refine continuousAt_pi.2 fun j => (hrc.mul ?_).mul hrc.star
    exact ((h.contDiffOn_spin j).continuousOn.continuousAt (h.isOpen_dom.mem_nhds h.mem_dom)).comp
      (x := y) (continuousAt_const.prodMk continuousAt_id)
  · filter_upwards [hnear] with z hz
    obtain ⟨hzΩ, hzd, -⟩ := id hz
    have hl := hr z hz
    have hR : ∀ j, a.transportReading u (fun p => D.q j p.1 p.2) (v j) (2 * Real.pi, z) =
        S z * h.rot j (0, z) * star (S z) := fun j => by
      have hj0 : D.q j 0 z = D.q k 0 z := loop_base D j k (hΩb z hzΩ).le
      obtain ⟨hr', hc'⟩ := a.baseLift_spec (hΩa k z hzΩ)
      have hcl : D.q j (2 * Real.pi) z = D.q k 0 z := (loop_closed D j z).trans hj0
      have ht : (2 * Real.pi : ℝ) ∈ Icc h.a h.b :=
        ⟨(h.a_neg.trans h2π).le, h.lt_b.le⟩
      show star (u (a.pointInv (D.q j (2 * Real.pi) z))) *
        v j z (2 * Real.pi) a.index (a.toFun (a.pointInv (D.q j (2 * Real.pi) z))) = _
      rw [hcl]
      show star (a.baseGauge u _) * v j z (2 * Real.pi) a.index (a.baseLift (D.q k 0 z)) = _
      rw [normalTransport_eq hB h rfl hzd j (hΩa j z hzΩ) (hv j z hzΩ) h₁.le h2
          (hv0 j z hzΩ) ⟨(h₁.trans h2π).le, h₂.le⟩ ht hr' (hc'.trans hcl.symm),
        ((h.isFamily j).1 _ hzd).1.1 (2 * Real.pi) ht h.piece.1 a.index _ (h.regular_base _ hzd) _
          hr' ((h.chart_base _ hzd j).trans (loop_closed D j z).symm) (hc'.trans hcl.symm), hj0]
      show star _ * (P.transition _ _ _ _ * h.rot j (0, z) * (star (P.transition _ _ _ _) * _)) = _
      simp only [S, star_mul, star_star, mul_assoc]
    have hpair : ((fun j => r z * h.spin j (0, z) * star (r z)),
        fun j => a.transportReading u (fun p => D.q j p.1 p.2) (v j) (2 * Real.pi, z)) =
          conjHolonomy (r z) (S z) (h.pair (0, z)) := by
      rw [conjHolonomy_apply]
      simp only [hR]
      rfl
    refine ⟨fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
    · beta_reduce
      rw [hR j]
      exact ParallelFrame.lifts_mul (ParallelFrame.lifts_mul hl
        (h.liftsRotation_pair (fun _ => hB) hj hzd)) (ParallelFrame.lifts_star hl).1
    · beta_reduce
      rw [(h.isSpin j _ hzd).2 hj, mul_one, (ParallelFrame.unit_mul_star hl.1).1]
    · rw [hpair, loopWeight_conj D k hl]
      obtain ⟨hr', hc'⟩ := a.baseLift_spec (hΩa k z hzΩ)
      have h0 : (0 : ℝ) ∈ Icc h.a h.b := ⟨h.a_neg.le, (h2π.trans h.lt_b).le⟩
      rw [Patch.baseWeight, carriedField_eq_weight h k (z := 0) (p := (0, z)) rfl hB hzd h0 hr' hc']
      simp only [HolonomyFamily.weight, carriedWeight]
      rw [((h.isFamily k).1 _ hzd).1.1 0 h0 h.piece.1 a.index _ (h.regular_base _ hzd) _ hr'
        (h.chart_base _ hzd k) hc', h.transport_base k _ hzd, mul_one]
      show star _ * (P.transition _ _ _ _ * _ * star (P.transition _ _ _ _)) * _ = _
      simp only [S, star_mul, star_star, mul_assoc]
  · obtain ⟨hp, hbp⟩ := h.piece_mem _ h.mem_dom ⟨j, hj⟩
    refine ⟨h.piece, hp, h.base y, hbp, h.chart_base _ h.mem_dom j, h.spin j (0, y), r y,
      (h.isSpin j _ h.mem_dom).1 hj, ?_, rfl⟩
    rw [loop_base D j k (hΩb y hy).le]
    exact hr y ⟨hy, h.mem_dom, by simp⟩

/-- **The quaternions of two connections** read in two gauges differ by a multiple of the
differences of the gauges and the transports. -/
theorem exists_norm_gaugedSpin_sub_le (D : CylinderDatum A U w) : ∃ K, 0 ≤ K ∧
    ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (∅ ∪ w))) (B B' : FrameOneForm A),
      P.IsConnection B → P.IsConnection B' → ∀ (a : Patch A) (u u' : Coord 3 → End3),
      (∀ x ∈ cube 3 1, IsRotation (u x)) → (∀ x ∈ cube 3 1, IsRotation (u' x)) →
      ∀ j, D.marked j = true → ∀ (y : EuclideanSpace ℝ (Fin 2)) (t₁ t₂ : ℝ), ‖y‖ < 1 → t₁ ≤ 0 →
      2 * Real.pi ≤ t₂ → D.q j 0 y ∈ a.point '' cube 3 1 →
      ∀ v v' : ℝ → A.Index → Coord 3 → End3,
      (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t y) t₁ t₂ v →
      (rotationFrames P).IsTransport (formPotential B') (fun t => D.q j t y) t₁ t₂ v' →
      v 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u (D.q j 0 y) →
      v' 0 a.index (a.baseLift (D.q j 0 y)) = a.baseGauge u' (D.q j 0 y) →
      ∀ g g' : ℍ[ℝ], IsGaugedSpin a u D L B j y g → IsGaugedSpin a u' D L B' j y g' →
      ∀ ε : ℝ, ‖a.baseGauge u' (D.q j 0 y) - a.baseGauge u (D.q j 0 y)‖ ≤ ε →
      (∀ t ∈ Icc 0 (2 * Real.pi), ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j t y →
        ‖v' t i x - v t i x‖ ≤ ε) → ‖g' - g‖ ≤ K * ε := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_sub_one_le_of_path
  obtain ⟨Cq, hCq0, hCq⟩ := exists_norm_sub_one_le_of_re_nonneg
  refine ⟨Cp * 2 + 2 * Cq, by positivity, fun P L B B' hB hB' a u u' hur hur' j hj y t₁ t₂ hy h₁
    h₂ hm v v' hv hv' hv0 hv0' g g' hg hg' ε hε hεv => ?_⟩
  obtain ⟨p, hp, x, hx, hpx, g₀, r, hg₀, hr, rfl⟩ := hg
  obtain ⟨p', hp', x', hx', hpx', g₀', r', hg₀', hr', rfl⟩ := hg'
  have h2π := Real.two_pi_pos.le
  obtain ⟨hra, hca⟩ := a.baseLift_spec hm
  have hpr : A.IsRegularPoint p.1 x := ((L.isOpen_piece p hp).2 x hx).1
  have hpr' : A.IsRegularPoint p'.1 x' := ((L.isOpen_piece p' hp').2 x' hx').1
  have hT := P.isRotation p.1 a.index x (a.baseLift (D.q j 0 y)) hpr hra (hpx.trans hca.symm)
  set T := P.transition p.1 a.index x (a.baseLift (D.q j 0 y))
  set U₀ := a.baseGauge u (D.q j 0 y)
  set U₀' := a.baseGauge u' (D.q j 0 y)
  have hU := Patch.isRotation_baseGauge hur hm
  have hU' := Patch.isRotation_baseGauge hur' hm
  -- the holonomy of the second connection in the piece of the first
  set l := L.lift p' p x' x
  have hll := L.liftsRotation p' hp' p hp x' hx' x hx (hpx'.trans hpx.symm)
  set g'' := l * g₀' * star l
  have hg'' : IsSpinHolonomy L B' (fun t => D.q j t y) p x g'' := by
    obtain ⟨v₀, hv₀⟩ := exists_isSpinHolonomy D L hB' hj hy.le hp hx hpx
    rwa [isSpinHolonomy_eq_conj D L hB' hj hy.le hp' hp hx' hx hpx' hpx hg₀' hv₀] at hv₀
  -- a lift of the change of base frames near that of the first
  obtain ⟨e₀, he₀⟩ := ParallelFrame.exists_lifts (isRotation_mul (isRotation_star hU') hT)
  obtain ⟨r'', hr'', hre⟩ : ∃ r'', LiftsRotation r'' (star U₀' * T) ∧ 0 ≤ (star r * r'').re := by
    rcases le_total 0 (star r * e₀).re with h | h
    · exact ⟨e₀, he₀, h⟩
    · exact ⟨-e₀, ⟨by rw [norm_neg, he₀.1], fun v => by simpa using he₀.2 v⟩,
        by rw [mul_neg, Quaternion.re_neg]; linarith⟩
  have heq : r' * g₀' * star r' = r'' * g'' * star r'' := by
    have hl' : LiftsRotation (r'' * l) (star U₀' * P.transition p'.1 a.index x'
        (a.baseLift (D.q j 0 y))) := by
      have h := ParallelFrame.lifts_mul hr'' hll
      rwa [mul_assoc, show T * P.transition p'.1 p.1 x' x = P.transition p'.1 a.index x' _ from
        (rotationFrames P).trans_comp p'.1 p.1 a.index x' hpr' x hpr _ hra (hpx'.trans hpx.symm)
          (hpx.trans hca.symm)] at h
    rcases eq_or_eq_neg_of_liftsRotation hl' hr' with h | h <;>
      simp [h, g'', star_mul, mul_assoc]
  rw [heq]
  -- the path between the holonomies in the piece of the first
  have hd : ‖(star U₀' * T) - (star U₀ * T)‖ ≤ ε := by
    rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ (mem_unitary_of_isRotation hT), ← star_sub,
      norm_star]
    exact hε
  have hr''d : ‖r'' - r‖ ≤ Cq * ε := by
    have hs := ParallelFrame.lifts_mul (ParallelFrame.lifts_star hr).1 hr''
    have h := (hCq _ _ hs hre).trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (by
      rw [← ParallelFrame.star_mul_self_of_lifts hr, ← mul_sub,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (mem_unitary_of_isRotation
          (isRotation_mul (isRotation_star hU) hT)))]) hd) hCq0)
    rwa [← (ParallelFrame.unit_mul_star hr.1).2, ← mul_sub, norm_mul, norm_star, hr.1,
      one_mul] at h
  set c := star T * U₀
  set c' := star T * U₀'
  have hcu : c ∈ unitary End3 := mem_unitary_of_isRotation (isRotation_mul (isRotation_star hT) hU)
  have hcu' : c' ∈ unitary End3 :=
    mem_unitary_of_isRotation (isRotation_mul (isRotation_star hT) hU')
  set tr := fun t i z => v t i z * star c
  set tr' := fun t i z => v' t i z * star c'
  have hstart : ∀ {B : FrameOneForm A} {v : ℝ → A.Index → Coord 3 → End3} {U₀ : End3},
      (rotationFrames P).IsTransport (formPotential B) (fun t => D.q j t y) t₁ t₂ v →
      v 0 a.index (a.baseLift (D.q j 0 y)) = U₀ → IsRotation U₀ →
      v 0 p.1 x * star (star T * U₀) = 1 := fun {B v U₀} hv h0 hU₀ => by
    have h := hv.1 0 ⟨h₁, h2π.trans h₂⟩ p.1 a.index x hpr _ hra hpx hca
    rw [h0] at h
    change U₀ = T * v 0 p.1 x at h
    have hv0 : v 0 p.1 x = star T * U₀ := by
      rw [h, ← mul_assoc, (Unitary.mem_iff.1 (mem_unitary_of_isRotation hT)).1, one_mul]
    rw [hv0, mul_star_of_isRotation (isRotation_mul (isRotation_star hT) hU₀)]
  obtain ⟨e, hec, he0, he1, -, hel⟩ := exists_spin_path D L hj hy.le hB hB' hp hx hpx hg₀ hg''
    (u := tr) (u' := tr') ((hv.mul_const _).mono h₁ h₂) ((hv'.mul_const _).mono h₁ h₂)
    (hstart hv hv0 hU) (hstart hv' hv0' hU')
  choose i z hiz hzc hlift using hel
  classical
  set Se : ℝ → End3 := fun t => if ht : t ∈ Icc 0 (2 * Real.pi) then
    star (tr t (i t ht) (z t ht)) * tr' t (i t ht) (z t ht) else 1
  have hSe : ∀ t ∈ Icc 0 (2 * Real.pi), ‖Se t - 1‖ ≤ 2 * ε := fun t ht => by
    simp only [Se, dif_pos ht]
    have hu : v t (i t ht) (z t ht) ∈ unitary End3 := by
      have hα := isPotential_formPotential hB
      have hvm := hv.mono h₁ h₂
      have h0 := hvm.star_mul_eq hvm hα (contMDiff_loop D j y)
        (fun s _ => exists_isRegularPoint A (D.regular_q j s y hy.le)) ht
        (left_mem_Icc.2 h2π) (i₂ := a.index) (hiz t ht) hra (hzc t ht) hca
      rw [hv0, (Unitary.mem_iff.1 (mem_unitary_of_isRotation hU)).1] at h0
      have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
      exact Unitary.mem_iff.2 ⟨h0, mul_eq_one_comm.1 h0⟩
    have e : star (tr t (i t ht) (z t ht)) * tr' t (i t ht) (z t ht) - 1 =
        c * (star (v t (i t ht) (z t ht)) *
          ((v' t (i t ht) (z t ht) - v t (i t ht) (z t ht)) * star c')) +
            (c * star c' - 1) := by
      simp only [tr, tr', star_mul, star_star, sub_mul, mul_sub, ← mul_assoc]
      rw [mul_assoc c (star (v t (i t ht) (z t ht))) (v t (i t ht) (z t ht)),
        (Unitary.mem_iff.1 hu).1, mul_one]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul ε).symm)
    · rw [CStarRing.norm_mem_unitary_mul _ hcu,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),
        CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hcu')]
      exact hεv t ht _ _ (hiz t ht) (hzc t ht)
    · rw [← (Unitary.mem_iff.1 hcu).2, ← mul_sub, CStarRing.norm_mem_unitary_mul _ hcu,
        ← star_sub, norm_star, ← mul_sub,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (mem_unitary_of_isRotation hT))]
      exact hε
  have hg : ‖g'' - g₀‖ ≤ Cp * (2 * ε) := by
    have h := hCp (Icc 0 (2 * Real.pi)) isPreconnected_Icc e Se hec
      (fun t ht => by simp only [Se, dif_pos ht]; exact hlift t ht) 0 (left_mem_Icc.2 h2π) he0
      (2 * ε) hSe _ (right_mem_Icc.2 h2π)
    have hn : ‖g₀‖ = 1 := by
      obtain ⟨-, -, -, -, hn, -⟩ := exists_spin_path D L hj hy.le hB hB hp hx hpx hg₀ hg₀
        (u := tr) (u' := tr) ((hv.mul_const _).mono h₁ h₂) ((hv.mul_const _).mono h₁ h₂)
        (hstart hv hv0 hU) (hstart hv hv0 hU)
      exact hn
    rwa [he1, ← (ParallelFrame.unit_mul_star hn).2, ← mul_sub, norm_mul, norm_star, hn,
      one_mul] at h
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have e : r'' * g'' * star r'' - r * g₀ * star r = (r'' - r) * g'' * star r'' +
      r * (g'' - g₀) * star r'' + r * g₀ * (star r'' - star r) := by
    simp only [sub_mul, mul_sub]
    abel
  have hg''n : ‖g''‖ = 1 := by
    have hg₀'n : ‖g₀'‖ = 1 := by
      obtain ⟨w₀, hw, hw0, hw1⟩ := (isSpinHolonomy_iff hp').1 hg₀'
      rw [← hw1]
      have := hw.star_mul_eq hw (isPotential_spinPotential L hB') (contMDiff_loop D j y)
        (fun s _ => by
          obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (marked_mem D hj hy.le s)
          exact ⟨⟨o, ho⟩, z, hz, hoz⟩) (right_mem_Icc.2 h2π) (left_mem_Icc.2 h2π)
        (i₁ := ⟨p', hp'⟩) (i₂ := ⟨p', hp'⟩) hx' hx' (hpx'.trans (loop_closed D j y).symm) hpx'
      rw [hw0, star_one, one_mul] at this
      have e := congrArg norm this
      rw [norm_mul, norm_star, norm_one] at e
      nlinarith [norm_nonneg (w₀ (2 * Real.pi) ⟨p', hp'⟩ x')]
    simp only [g'', norm_mul, norm_star, show ‖l‖ = 1 from hll.1, hg₀'n, mul_one]
  have hn₀ : ‖g₀‖ ≤ 1 := by
    obtain ⟨-, -, -, -, hn, -⟩ := exists_spin_path D L hj hy.le hB hB hp hx hpx hg₀ hg₀
      (u := tr) (u' := tr) ((hv.mul_const _).mono h₁ h₂) ((hv.mul_const _).mono h₁ h₂)
      (hstart hv hv0 hU) (hstart hv hv0 hU)
    exact hn.le
  calc ‖r'' * g'' * star r'' - r * g₀ * star r‖
      ≤ ‖(r'' - r) * g'' * star r''‖ + ‖r * (g'' - g₀) * star r''‖ +
          ‖r * g₀ * (star r'' - star r)‖ := e ▸ norm_add₃_le
    _ ≤ Cq * ε + Cp * (2 * ε) + Cq * ε := by
      gcongr
      · simpa [norm_mul, norm_star, hg''n, hr''.1] using hr''d
      · simpa [norm_mul, norm_star, hr.1, hr''.1] using hg
      · rw [norm_mul, norm_mul, hr.1, one_mul, ← star_sub, norm_star]
        exact (mul_le_mul hn₀ hr''d (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Cp * 2 + 2 * Cq) * ε := by ring

end GaugeAnalysis

end
