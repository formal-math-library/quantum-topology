/-
Lifts and markings of bifold bundles over some charts of an atlas.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Carried
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Restriction
import Canon.Lemmas.GaugeAnalysis.ConvexCharts

/-!
# Markings and the charts of an atlas

A lift of a bifold bundle to `SU(2)` is given on pieces of charts.  Up to isomorphism these may be
taken in any charts which cover.  So a bundle has the same lifts and the same markings over some
charts as over all.

## Main definitions

* `InstantonWeb.SpinLift.ofPart`: a lift over some charts as a lift over all charts.

## Main results

* `InstantonWeb.SpinLift.exists_isCompatible_ofPart`: every lift is one over the given charts, up to
  isomorphism.
* `InstantonWeb.SpinLift.isMarking_ofPart_iff`: markings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace InstantonWeb.SpinLift

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {R R' T U w : Set M}

/-- The quaternions of a lift depend continuously on points of two pieces over one point. -/
theorem continuousAt_lift {X : Type*} [TopologicalSpace X] (L : SpinLift Q R)
    {p q : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) {f g : X → Coord n}
    {a : X} (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hfa : f a ∈ p.2) (hga : g a ∈ q.2)
    (h : ∀ᶠ t in 𝓝 a, A.chart p.1 (f t) = A.chart q.1 (g t)) :
    ContinuousAt (fun t => L.lift p q (f t) (g t)) a := by
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece p hp
  obtain ⟨hqo, hqr⟩ := L.isOpen_piece q hq
  obtain ⟨V, χ, hV, haV, hVd, hχa, hχm, hχ, hχc⟩ := A.exists_lift p.1 q.1 (f a) (hpr _ hfa).1.1
    (g a) (hqr _ hga).1.1 h.self_of_nhds
  have hc : ContinuousAt (fun r => L.lift p q r (χ r)) (f a) :=
    ((L.continuousOn_lift p hp q hq V χ ⟨hV, hVd, hχm, hχ, hχc⟩).mono fun r hr =>
      ⟨hr.1, hr.2⟩).continuousAt (((hχ.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hV.inter hpo) hqo).mem_nhds ⟨⟨haV, hfa⟩, by rwa [mem_preimage, hχa]⟩)
  refine (hc.comp hf).congr ?_
  have hχf : ContinuousAt (χ ∘ f) a := (hχ.continuousOn.continuousAt (hV.mem_nhds haV)).comp hf
  filter_upwards [ConvexCharts.eventuallyEq_of_chart_eq (A := A) (j := q.1) hχf hg hχa
    (by rw [Function.comp_apply, hχa]; exact (hqr _ hga).1.2) (by
      filter_upwards [hf.eventually (hV.mem_nhds haV), hg.eventually (hqo.mem_nhds hga), h]
        with t ht ht' e
      exact ⟨hχm ht, (hqr _ ht').1.1, (hχc _ ht).trans e⟩)] with t ht
  exact congrArg (L.lift p q (f t)) ht

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} (hi : κ.Injective)

/-- A lift over some charts as a lift over all charts. -/
def ofPart (L : SpinLift (Q.part hκ) R) : SpinLift Q R where
  pieces := Prod.map κ id '' L.pieces
  isOpen_piece := forall_mem_image.2 fun p hp => L.isOpen_piece p hp
  exists_piece m hm := exists_mem_image.2 (L.exists_piece m hm)
  lift := Function.extend (Prod.map κ id) (fun p => Function.extend (Prod.map κ id) (L.lift p) 0) 0
  liftsRotation := forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq x hx y hy e => by
    rw [(hi.prodMap Function.injective_id).extend_apply,
      (hi.prodMap Function.injective_id).extend_apply]
    exact L.liftsRotation p hp q hq x hx y hy e
  lift_comp := forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq =>
    forall_mem_image.2 fun o ho x hx y hy z hz e e' => by
    simp only [(hi.prodMap Function.injective_id).extend_apply]
    exact L.lift_comp p hp q hq o ho x hx y hy z hz e e'
  continuousOn_lift := forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq V ψ hψ => by
    simp only [(hi.prodMap Function.injective_id).extend_apply]
    exact L.continuousOn_lift p hp q hq V ψ hψ

theorem ofPart_lift (L : SpinLift (Q.part hκ) R) (p q : ι × Set (Coord n)) :
    (L.ofPart hi).lift (Prod.map κ id p) (Prod.map κ id q) = L.lift p q := by
  simp only [ofPart, (hi.prodMap Function.injective_id).extend_apply]

/-- An isomorphism of bundles extends to lifts over some charts exactly if it does to them as lifts
over all charts. -/
theorem isCompatible_ofPart_iff {L : SpinLift (P.part hκ) R} {L' : SpinLift (Q.part hκ) R'}
    {τ : FrameZeroForm A} :
    (L.ofPart hi).IsCompatible (L'.ofPart hi) T τ ↔ L.IsCompatible L' T (τ ∘ κ) := by
  have hj := hi.prodMap (Function.injective_id (α := Set (Coord n)))
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨fun p q => u (Prod.map κ id p) (Prod.map κ id q), fun p hp q hq =>
      h1 _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq), fun p hp p' hp' q hq q' hq' => ?_,
      fun p hp q hq => h3 _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq)⟩
    have h := h2 _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hp') _ (mem_image_of_mem _ hq) _
      (mem_image_of_mem _ hq')
    simp only [ofPart_lift] at h
    exact h
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨Function.extend (Prod.map κ id) (fun p => Function.extend (Prod.map κ id) (u p) 0) 0,
      forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq => ?_,
      forall_mem_image.2 fun p hp => forall_mem_image.2 fun p' hp' => forall_mem_image.2
        fun q hq => forall_mem_image.2 fun q' hq' => ?_,
      forall_mem_image.2 fun p hp => forall_mem_image.2 fun q hq => ?_⟩
    · simp only [hj.extend_apply]
      exact h1 p hp q hq
    · simp only [ofPart_lift, hj.extend_apply]
      exact h2 p hp p' hp' q hq q' hq'
    · simp only [hj.extend_apply]
      exact h3 p hp q hq

/-- **Every lift is a lift over the given charts**, up to isomorphism. -/
theorem exists_isCompatible_ofPart (K : SpinLift Q R) :
    ∃ L : SpinLift (Q.part hκ) R, K.IsCompatible (L.ofPart hi) R fun _ _ => 1 := by
  classical
  let good : Set (ι × Set (Coord n)) := {p | IsOpen p.2 ∧
    ∃ (p₀ : A.Index × Set (Coord n)) (ψ : Coord n → Coord n) (v : Coord n → ℍ[ℝ]), p₀ ∈ K.pieces ∧
      A.IsLift (κ p.1) p₀.1 p.2 ψ ∧ MapsTo ψ p.2 p₀.2 ∧ ContinuousOn v p.2 ∧
        ∀ x ∈ p.2, LiftsRotation (v x) (Q.transition (κ p.1) p₀.1 x (ψ x))}
  choose par ψ v hpar hψ hm hv hvl using fun p (hp : p ∈ good) => hp.2
  have hK : ∀ p (hp : p ∈ good), ∀ x ∈ p.2, A.IsRegularPoint (par p hp).1 (ψ p hp x) ∧
      A.chart (par p hp).1 (ψ p hp x) ∈ R := fun p hp x hx =>
    (K.isOpen_piece _ (hpar p hp)).2 _ (hm p hp hx)
  have hc : ∀ p (hp : p ∈ good), ∀ x ∈ p.2, A.chart (par p hp).1 (ψ p hp x) = A.chart (κ p.1) x :=
    fun p hp => (hψ p hp).2.2.2.2
  have hreg : ∀ p (hp : p ∈ good), ∀ x ∈ p.2, A.IsRegularPoint (κ p.1) x := fun p hp x hx =>
    ⟨(hψ p hp).2.1 hx, (isFree_iff_of_isLift (hψ p hp) hx).1 (hK p hp x hx).1.2⟩
  have hstar : ∀ p (hp : p ∈ good), ∀ x ∈ p.2, LiftsRotation (star (v p hp x))
      (star (Q.transition (κ p.1) (par p hp).1 x (ψ p hp x))) := fun p hp x hx =>
    BifoldConnection.liftsRotation_star (Q.isRotation _ _ _ _ (hreg p hp x hx) (hK p hp x hx).1
      (hc p hp x hx).symm) (hvl p hp x hx)
  let lift : ι × Set (Coord n) → ι × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] := fun p q x y =>
    if h : p ∈ good ∧ q ∈ good then
      star (v q h.2 y) * K.lift (par p h.1) (par q h.2) (ψ p h.1 x) (ψ q h.2 y) * v p h.1 x else 0
  have hL : ∀ p (hp : p ∈ good) q (hq : q ∈ good) (x y), lift p q x y =
      star (v q hq y) * K.lift (par p hp) (par q hq) (ψ p hp x) (ψ q hq y) * v p hp x :=
    fun p hp q hq x y => dif_pos ⟨hp, hq⟩
  let L : SpinLift (Q.part hκ) R :=
  { pieces := good
    isOpen_piece := fun p hp => ⟨hp.1, fun x hx =>
      ⟨hreg p hp x hx, hc p hp x hx ▸ (hK p hp x hx).2⟩⟩
    exists_piece := fun m hmR => by
      obtain ⟨p, hp, x, hx, rfl⟩ := K.exists_piece m hmR
      obtain ⟨hpo, hpr⟩ := K.isOpen_piece p hp
      obtain ⟨j, y, hy, e⟩ := hκ (A.chart p.1 x)
      obtain ⟨V, φ, hV, hyV, hVd, hφy, hφm, hφ, hφc⟩ :=
        A.exists_lift (κ j) p.1 y hy x (hpr x hx).1.1 e
      have hW : IsOpen (V ∩ φ ⁻¹' p.2) := hφ.continuousOn.isOpen_inter_preimage hV hpo
      have hφ' : A.IsLift (κ j) p.1 (V ∩ φ ⁻¹' p.2) φ :=
        BifoldAtlas.IsLift.mono ⟨hV, hVd, hφm, hφ, hφc⟩ hW inter_subset_left
      have hf : ∀ r ∈ V ∩ φ ⁻¹' p.2, IsFree (A.axes (κ j)) r := fun r hr =>
        (isFree_iff_of_isLift hφ' hr).1 (hpr _ hr.2).1.2
      obtain ⟨h, hh, hhe⟩ := Q.exists_extension _ _ _ _ hφ'
      obtain ⟨N, c, hN, hyN, hNV, hcN, hcl⟩ := Marking.exists_continuousOn_lifts hW
        (f := fun r => Q.transition (κ j) p.1 r (φ r))
        (hh.continuousOn.congr fun r hr => (hhe r hr (hf r hr)).symm)
        (fun r hr => Q.isRotation _ _ _ _ ⟨hVd hr.1, hf r hr⟩ (hpr _ hr.2).1 (hφc r hr.1).symm)
        ⟨hyV, by rwa [mem_preimage, hφy]⟩
      exact ⟨(j, N), ⟨hN, p, φ, c, hp, hφ'.mono hN hNV, fun r hr => (hNV hr).2, hcN, hcl⟩, y, hyN,
        e⟩
    lift := lift
    liftsRotation := fun p hp q hq x hx y hy h => by
      have hxy := h.trans (hc q hq y hy).symm
      have h1 := (hc p hp x hx).trans hxy
      have a := lifts_mul (lifts_mul (hstar q hq y hy) (K.liftsRotation _ (hpar p hp) _ (hpar q hq)
        _ (hm p hp hx) _ (hm q hq hy) h1)) (hvl p hp x hx)
      rw [mul_assoc (star (Q.transition _ _ _ _)), Q.transition_comp _ _ _ _ _ _ (hreg p hp x hx)
        (hK p hp x hx).1 (hK q hq y hy).1 (hc p hp x hx).symm h1,
        Q.star_transition_mul (hreg p hp x hx) (hreg q hq y hy) (hK q hq y hy).1 hxy
          (hc q hq y hy).symm, ← hL p hp q hq] at a
      exact a
    lift_comp := fun p hp q hq o ho x hx y hy z hz h1 h2 => by
      obtain ⟨hu, -⟩ := unit_mul_star (hvl q hq y hy).1
      rw [hL q hq o ho, hL p hp q hq, hL p hp o ho, ← K.lift_comp _ (hpar p hp) _ (hpar q hq) _
        (hpar o ho) _ (hm p hp hx) _ (hm q hq hy) _ (hm o ho hz)
        ((hc p hp x hx).trans (h1.trans (hc q hq y hy).symm))
        ((hc q hq y hy).trans (h2.trans (hc o ho z hz).symm))]
      simp only [mul_assoc]
      rw [← mul_assoc (v q hq y), hu, one_mul]
    continuousOn_lift := fun p hp q hq V φ hφ r hr => by
      have hφr := hφ.continuousAt hr.1.1
      have hvr {p} (hp : p ∈ good) {y} (hy : y ∈ p.2) : ContinuousAt (v p hp) y :=
        (hv p hp).continuousAt (hp.1.mem_nhds hy)
      refine ContinuousAt.continuousWithinAt ?_
      simp only [hL p hp q hq]
      refine ((continuous_star.continuousAt.comp ((hvr hq hr.2).comp hφr)).mul
        (K.continuousAt_lift (hpar p hp) (hpar q hq) ((hψ p hp).continuousAt hr.1.2)
          (((hψ q hq).continuousAt hr.2).comp hφr) (hm p hp hr.1.2) (hm q hq hr.2) ?_)).mul
        (hvr hp hr.1.2)
      filter_upwards [hp.1.mem_nhds hr.1.2, hφr.eventually (hq.1.mem_nhds hr.2),
        hφ.1.mem_nhds hr.1.1] with t ht ht' htV
      exact (hc p hp t ht).trans ((hφ.2.2.2.2 t htV).symm.trans (hc q hq _ ht').symm) }
  have hj := hi.prodMap (Function.injective_id (α := Set (Coord n)))
  let u : A.Index × Set (Coord n) → ι × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] := fun p q x y =>
    if h : q ∈ good then star (v q h y) * K.lift p (par q h) x (ψ q h y) else 0
  have hu : ∀ p q (hq : q ∈ good) (x y), u p q x y =
      star (v q hq y) * K.lift p (par q hq) x (ψ q hq y) := fun p q hq x y => dif_pos hq
  refine ⟨L, fun p => Function.extend (Prod.map κ id) (u p) 0, fun p hp => forall_mem_image.2
    fun q hq x hx y hy e _ => ?_, fun p hp p' hp' => forall_mem_image.2 fun q hq =>
    forall_mem_image.2 fun q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 _ => ?_,
    fun p hp => forall_mem_image.2 fun q hq V φ hφ r hr => ?_⟩
  · replace hq : q ∈ good := hq
    have hxr := ((K.isOpen_piece p hp).2 x hx).1
    have a := lifts_mul (hstar q hq y hy) (K.liftsRotation p hp _ (hpar q hq) x hx _ (hm q hq hy)
      (e.trans (hc q hq y hy).symm))
    rw [Q.star_transition_mul hxr (hreg q hq y hy) (hK q hq y hy).1 (e.trans (hc q hq y hy).symm)
      (hc q hq y hy).symm, ← hu] at a
    simp only [hj.extend_apply, mul_one]
    exact a
  · replace hq : q ∈ good := hq
    replace hq' : q' ∈ good := hq'
    simp only [ofPart_lift, hj.extend_apply]
    show u p' q' x' y' * K.lift p p' x x' = lift q q' y y' * u p q x y
    have h2 := e2.trans (hc q hq y hy).symm
    have h3 := e3.trans (hc q' hq' y' hy').symm
    rw [hu _ _ hq, hu _ _ hq', hL q hq q' hq', mul_assoc, mul_assoc, ← mul_assoc (v q hq y),
      (unit_mul_star (hvl q hq y hy).1).1, one_mul, mul_assoc, K.lift_comp p hp p' hp' _
        (hpar q' hq') x hx x' hx' _ (hm q' hq' hy') e1 (e1.symm.trans h3), K.lift_comp p hp _
        (hpar q hq) _ (hpar q' hq') x hx _ (hm q hq hy) _ (hm q' hq' hy') h2 (h2.symm.trans h3)]
  · replace hq : q ∈ good := hq
    have hφr := hφ.continuousAt hr.1.1
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hj.extend_apply, hu _ _ hq]
    refine (continuous_star.continuousAt.comp (((hv q hq).continuousAt
      (hq.1.mem_nhds hr.2.1)).comp hφr)).mul (K.continuousAt_lift hp (hpar q hq) continuousAt_id
        (((hψ q hq).continuousAt hr.2.1).comp hφr) hr.1.2 (hm q hq hr.2.1) ?_)
    filter_upwards [hφr.eventually (hq.1.mem_nhds hr.2.1), hφ.1.mem_nhds hr.1.1] with t ht htV
    exact (hφ.2.2.2.2 t htV).symm.trans (hc q hq _ ht).symm

/-- **A lift over some charts is a marking exactly if it is one over all charts.** -/
theorem isMarking_ofPart_iff {L : SpinLift (Q.part hκ) R} :
    (L.ofPart hi).IsMarking U w ↔ L.IsMarking U w := by
  refine and_congr_right fun _ => forall₂_congr fun m _ => and_congr_right fun _ =>
    forall₄_congr fun N _ _ _ => ⟨fun h L' hc => h (L'.ofPart hi)
      ((isCompatible_ofPart_iff hi).2 hc), fun h K hc => ?_⟩
  obtain ⟨L', hL'⟩ := exists_isCompatible_ofPart (hκ := hκ) hi K
  refine h L' ((isCompatible_ofPart_iff hi (τ := fun _ _ => 1)).1 ?_)
  simpa using BifoldConnection.isCompatible_trans (BifoldConnection.isBundleIso_refl Q)
    sdiff_subset hc (BifoldConnection.isCompatible_mono sdiff_subset hL')

end InstantonWeb.SpinLift
