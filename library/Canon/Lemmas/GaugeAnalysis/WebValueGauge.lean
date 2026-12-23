/-
Cylinder functions are invariant under isomorphisms of marked connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# Gauge invariance of cylinder functions

An isomorphism of bundles that carries one connection to another, and is compatible with the lifts
over an open set holding the marked loops, conjugates all holonomies of a cylinder datum at once.
So the datum has the same value at both.

## Main results

* `GaugeAnalysis.isValue_of_isBundleIso`: the values agree.
* `GaugeAnalysis.eval_eq_of_isBundleIso`: the cylinder functions agree.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A} {B B' : FrameOneForm A}

/-- The derivative of rotations of frames that carry one connection form to another. -/
theorem fderiv_carries (hc : Carries τ B B') {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (v : Coord n) :
    fderiv ℝ (τ i) x v = τ i x * formPotential B i x v - formPotential B' i x v * τ i x := by
  have key : ∀ μ, fderiv ℝ (τ i) x (EuclideanSpace.single μ 1) =
      τ i x * B i x μ - B' i x μ * τ i x := fun μ => by
    rw [hc i x hx μ, sub_sub_cancel]
    rfl
  have hv : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, key, formPotential_apply, Finset.mul_sum, Finset.sum_mul,
    smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]

variable [IsManifold I ∞ M]

/-- Rotations of frames followed by a change of frames, along two lifts of a curve. -/
theorem hasDerivAt_gauge (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB' : Q.IsConnection B')
    {i j : A.Index} {γ δ : ℝ → Coord n} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hδ : ContinuousAt δ t)
    (h : ∀ᶠ r in 𝓝 t, A.IsRegularPoint i (γ r) ∧ A.IsRegularPoint j (δ r) ∧
      A.chart i (γ r) = A.chart j (δ r)) :
    HasDerivAt (fun r => Q.transition i j (γ r) (δ r) * τ i (γ r))
      (Q.transition i j (γ t) (δ t) * τ i (γ t) * formPotential B i (γ t) (deriv γ t) -
        formPotential B' j (δ t) (deriv δ t) * (Q.transition i j (γ t) (δ t) * τ i (γ t))) t := by
  have hQ := FrameSystem.hasDerivAt_trans (F := rotationFrames Q)
    (isPotential_formPotential hB') hγ hδ h
  have hd := h.self_of_nhds.1.1
  have hτd : HasDerivAt (fun r => τ i (γ r)) (fderiv ℝ (τ i) (γ t) (deriv γ t)) t :=
    (((hτ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hd)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  refine (hQ.mul hτd).congr_deriv ?_
  rw [fderiv_carries hc hd]
  simp only [rotationFrames]
  noncomm_ring

omit [IsManifold I ∞ M] in
/-- The rotations of frames of an isomorphism followed by changes of frames are unitary. -/
theorem star_mul_gauge (hτ : P.IsBundleIso Q τ) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (h : A.chart i x = A.chart j y) :
    star (Q.transition i j x y * τ i x) * (Q.transition i j x y * τ i x) = 1 := by
  rw [star_mul, mul_assoc, ← mul_assoc (star (Q.transition i j x y)),
    (Q.isRotation i j x y hx hy h).1, one_mul, (hτ.2.1 i x hx.1).1]

/-- **An isomorphism of bundles that carries one connection to another conjugates holonomy.** -/
theorem isHolonomy_gauge (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB' : Q.IsConnection B')
    {c : ℝ → M} (hsm : ContMDiff 𝓘(ℝ) I ∞ c) (hper : c (2 * Real.pi) = c 0)
    (hreg : ∀ t, c t ∉ S) {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (hcx : A.chart i x = c 0) (hcy : A.chart j y = c 0) {v : End3}
    (h : IsHolonomy P B c i x v) :
    IsHolonomy Q B' c j y
      (Q.transition i j x y * τ i x * v * star (Q.transition i j x y * τ i x)) := by
  refine isHolonomy_iff.2 (FrameSystem.IsEndpoint.map (F := rotationFrames P)
    (F' := rotationFrames Q) (α' := formPotential B')
    (g := fun i j x y => Q.transition i j x y * τ i x) (isHolonomy_iff.1 h) Real.two_pi_pos.le hper
    hsm (fun t _ => exists_isRegularPoint A (hreg t)) hx hcx ?_ ?_ ?_ hy hcy
    (star_mul_gauge hτ hx hy (hcx.trans hcy.symm)))
  · intro t _ i i' j j' a ha a' ha' b hb b' hb' h1 h2 h3 h4
    change Q.transition i' j' a' b' * τ i' a' * P.transition i i' a a' =
      Q.transition j j' b b' * (Q.transition i j a b * τ i a)
    rw [mul_assoc, ← hτ.2.2 i i' a a' ha ha' (h1.trans h2.symm), ← mul_assoc, ← mul_assoc,
      Q.transition_comp i i' j' a a' b' ha ha' hb' (h1.trans h2.symm) (h2.trans h4.symm),
      Q.transition_comp i j j' a b b' ha hb hb' (h1.trans h3.symm) (h3.trans h4.symm)]
  · intro i j γ δ s t ht _ hγ hδ hl
    have h' : ∀ r ∈ s, A.IsRegularPoint i (γ r) ∧ A.IsRegularPoint j (δ r) ∧
        A.chart i (γ r) = A.chart j (δ r) := fun r hr =>
      ⟨(hl r hr).1, (hl r hr).2.1, (hl r hr).2.2.1.trans (hl r hr).2.2.2.symm⟩
    exact (FrameSystem.continuousWithinAt_trans (F := rotationFrames Q) ht hγ hδ h').mul
      (((hτ.1 i).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds
        (hl t ht).1.1)).comp_continuousWithinAt hγ)
  · intro i j γ δ t _ hγ hδ hev
    exact hasDerivAt_gauge hτ hc hB' (hγ.differentiableAt (by simp)) hδ.continuousAt
      (hev.mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1.trans hr.2.2.2.symm⟩)

variable {R R' T : Set M} {L : SpinLift P R} {L' : SpinLift Q R'}

/-- The quaternions of a compatibility are smooth along changes of charts. -/
theorem exists_change_gauge (hτ : P.IsBundleIso Q τ) (hT : IsOpen T)
    {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    {p q : A.Index × Set (Coord n)}
    (hu : ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
      LiftsRotation (u p q x y) (Q.transition p.1 q.1 x y * τ p.1 x))
    (hcont : ∀ W ψ, A.IsLift p.1 q.1 W ψ →
      ContinuousOn (fun r => u p q r (ψ r)) {r ∈ W ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T})
    (hp : p ∈ L.pieces) (hq : q ∈ L'.pieces) {x y : Coord n} (hx : x ∈ p.2) (hy : y ∈ q.2)
    (hc : A.chart p.1 x = A.chart q.1 y) (hxT : A.chart p.1 x ∈ T) :
    ∃ h : Coord n → ℍ[ℝ], ContDiffAt ℝ ∞ h x ∧ ∀ᶠ z in 𝓝 (x, y), z.1 ∈ p.2 → z.2 ∈ q.2 →
      A.chart p.1 z.1 = A.chart q.1 z.2 →
        u p q z.1 z.2 = h z.1 ∧
          LiftsRotation (h z.1) (Q.transition p.1 q.1 z.1 z.2 * τ p.1 z.1) := by
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece p hp
  obtain ⟨hqo, hqr⟩ := L'.isOpen_piece q hq
  obtain ⟨hxr, -⟩ := hpr x hx
  obtain ⟨W, φ, hφ, hxW, hφx, hreg⟩ := exists_lift_regular hxr (hqr y hy).1.1 hc
  obtain ⟨f, hf, hfe⟩ := Q.exists_extension p.1 q.1 W φ hφ
  have hφs := hφ.2.2.2.1.contDiffAt (hφ.1.mem_nhds hxW)
  set O := {r ∈ W ∩ p.2 | φ r ∈ q.2 ∧ A.chart p.1 r ∈ T}
  have hO : O ∈ 𝓝 x := inter_mem ((hφ.1.inter hpo).mem_nhds ⟨hxW, hx⟩)
    (inter_mem (hφs.continuousAt.preimage_mem_nhds
        (hqo.mem_nhds (show φ x ∈ q.2 by rwa [hφx])))
      (((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
        hxr.1)).preimage_mem_nhds (hT.mem_nhds hxT)))
  have hl : ∀ᶠ r in 𝓝 x, LiftsRotation (u p q r (φ r)) (f r * τ p.1 r) := by
    filter_upwards [hO] with r hr
    rw [hfe r hr.1.1 (hpr r hr.1.2).1.2]
    exact hu r hr.1.2 _ hr.2.1 (hφ.2.2.2.2 r hr.1.1).symm hr.2.2
  have hsm := contDiffAt_of_liftsRotation ((hcont W φ hφ).continuousAt hO)
    ((hf.contDiffAt (hφ.1.mem_nhds hxW)).mul
      ((hτ.1 p.1).contDiffAt ((A.isOpen_domain p.1).mem_nhds hxr.1))) hl
  refine ⟨fun r => u p q r (φ r), hsm, ?_⟩
  filter_upwards [eventually_eq_lift hxr (hqr y hy).1.1 hc hφs.continuousAt hφx
    (eventually_of_mem (hφ.1.mem_nhds hxW) hφ.2.2.2.2),
    continuousAt_fst.eventually (show ∀ᶠ r in 𝓝 x, r ∈ O from hO),
    continuousAt_fst.eventually hl] with z hz hzO hzl h1 _ h3
  rw [hfe z.1 hzO.1.1 (hpr z.1 h1).1.2] at hzl
  rw [hz h3]
  exact ⟨rfl, hzl⟩

/-- **An isomorphism compatible with the lifts conjugates holonomy in them.** -/
theorem isSpinHolonomy_gauge (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B') (hT : IsOpen T)
    {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (hu : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T → LiftsRotation (u p q x y) (Q.transition p.1 q.1 x y * τ p.1 x))
    (hcomp : ∀ p ∈ L.pieces, ∀ p' ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ q' ∈ L'.pieces,
      ∀ x ∈ p.2, ∀ x' ∈ p'.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, A.chart p.1 x = A.chart p'.1 x' →
        A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x ∈ T →
          u p' q' x' y' * L.lift p p' x x' = L'.lift q q' y y' * u p q x y)
    (hcont : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ W ψ, A.IsLift p.1 q.1 W ψ →
      ContinuousOn (fun r => u p q r (ψ r)) {r ∈ W ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T})
    {c : ℝ → M} (hsm : ContMDiff 𝓘(ℝ) I ∞ c) (hper : c (2 * Real.pi) = c 0)
    (hR : ∀ t, c t ∈ R) (hcT : ∀ t, c t ∈ T) {p q : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) (hq : q ∈ L'.pieces) {x y : Coord n} (hx : x ∈ p.2) (hy : y ∈ q.2)
    (hcx : A.chart p.1 x = c 0) (hcy : A.chart q.1 y = c 0) {v : ℍ[ℝ]}
    (h : IsSpinHolonomy L B c p x v) :
    IsSpinHolonomy L' B' c q y (u p q x y * v * star (u p q x y)) := by
  refine (isSpinHolonomy_iff hq).2 (FrameSystem.IsEndpoint.map (F := spinFrames L)
    (F' := spinFrames L') (α' := spinPotential L' B')
    (g := fun a b x y => u a.1 b.1 x y) ((isSpinHolonomy_iff hp).1 h) Real.two_pi_pos.le hper
    hsm (fun t _ => ?_) hx hcx ?_ ?_ ?_ (j := ⟨q, hq⟩) hy hcy ?_)
  · obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (hR t)
    exact ⟨⟨o, ho⟩, z, hz, hoz⟩
  · intro t _ a a' b b' z hz z' hz' r hr r' hr' h1 h2 h3 h4
    change u a'.1 b'.1 z' r' * L.lift a.1 a'.1 z z' = L'.lift b.1 b'.1 r r' * u a.1 b.1 z r
    exact hcomp a.1 a.2 a'.1 a'.2 b.1 b.2 b'.1 b'.2 z hz z' hz' r hr r' hr' (h1.trans h2.symm)
      (h1.trans h3.symm) (h1.trans h4.symm)
      (by rw [show A.chart a.1.1 z = c t from h1]; exact hcT t)
  · intro a b γ δ s t ht _ hγ hδ hl
    obtain ⟨ha, hb, hac, hbc⟩ := hl t ht
    obtain ⟨f, hf, hev⟩ := exists_change_gauge (L := L) (L' := L') hτ hT (hu a.1 a.2 b.1 b.2)
      (hcont a.1 a.2 b.1 b.2) a.2 b.2 ha hb (hac.trans hbc.symm)
      (by rw [show A.chart a.1.1 (γ t) = c t from hac]; exact hcT t)
    refine (hf.continuousAt.comp_continuousWithinAt hγ).congr_of_eventuallyEq ?_
      (hev.self_of_nhds ha hb (hac.trans hbc.symm)).1
    filter_upwards [self_mem_nhdsWithin, (hγ.tendsto.prodMk_nhds hδ.tendsto).eventually hev]
      with r hr hr'
    exact (hr' (hl r hr).1 (hl r hr).2.1 ((hl r hr).2.2.1.trans (hl r hr).2.2.2.symm)).1
  · intro a b γ δ t _ hγ hδ hl
    obtain ⟨ha, hb, hac, hbc⟩ := hl.self_of_nhds
    obtain ⟨f, hf, hev⟩ := exists_change_gauge (L := L) (L' := L') hτ hT (hu a.1 a.2 b.1 b.2)
      (hcont a.1 a.2 b.1 b.2) a.2 b.2 ha hb (hac.trans hbc.symm)
      (by rw [show A.chart a.1.1 (γ t) = c t from hac]; exact hcT t)
    have hboth : ∀ᶠ r in 𝓝 t, u a.1 b.1 (γ r) (δ r) = f (γ r) ∧
        LiftsRotation (f (γ r)) (Q.transition a.1.1 b.1.1 (γ r) (δ r) * τ a.1.1 (γ r)) := by
      filter_upwards [hl, (hγ.continuousAt.prodMk hδ.continuousAt).eventually hev] with r hr hr'
      exact hr' hr.1 hr.2.1 (hr.2.2.1.trans hr.2.2.2.symm)
    have hreg : ∀ᶠ r in 𝓝 t, A.IsRegularPoint a.1.1 (γ r) ∧ A.IsRegularPoint b.1.1 (δ r) ∧
        A.chart a.1.1 (γ r) = A.chart b.1.1 (δ r) := hl.mono fun r hr =>
      ⟨((L.isOpen_piece a.1 a.2).2 _ hr.1).1, ((L'.isOpen_piece b.1 b.2).2 _ hr.2.1).1,
        hr.2.2.1.trans hr.2.2.2.symm⟩
    have hR := hasDerivAt_gauge hτ hc hB' (hγ.differentiableAt (by simp)) hδ.continuousAt hreg
    have hg : DifferentiableAt ℝ (fun r => f (γ r)) t :=
      (hf.differentiableAt (by simp)).comp t (hγ.differentiableAt (by simp))
    have hα := (isPotential_formPotential hB).2.1 a.1.1 _ hreg.self_of_nhds.1 (deriv γ t)
    have hα' := (isPotential_formPotential hB').2.1 b.1.1 _ hreg.self_of_nhds.2.1 (deriv δ t)
    have e := fderiv_of_liftsRotation (v := (1 : ℝ)) hg hR.differentiableAt
      (hboth.mono fun r hr => hr.2) hα hα' (by rw [fderiv_apply_one_eq_deriv, hR.deriv])
    rw [fderiv_apply_one_eq_deriv] at e
    have hd := hg.hasDerivAt
    rw [e, ← hboth.self_of_nhds.1] at hd
    exact hd.congr_of_eventuallyEq (hboth.mono fun r hr => hr.1)
  · exact (ParallelFrame.unit_mul_star (hu p hp q hq x hx y hy (hcx.trans hcy.symm)
      (by rw [hcx]; exact hcT 0)).1).2

omit [IsManifold I ∞ M] in
/-- The data of a cylinder function for another atlas and another region, which holds the marked
loops. -/
def recast (D : CylinderDatum A U w) (A' : BifoldAtlas n I M S) {U' w' : Set M}
    (h : ∀ k t y, D.marked k = true → ‖y‖ ≤ 1 → D.q k t y ∈ U' \ w') : CylinderDatum A' U' w' :=
  { D with marked_q := h }

variable {D : CylinderDatum A U w} {U' w' : Set M}
  {hD : ∀ k t y, D.marked k = true → ‖y‖ ≤ 1 → D.q k t y ∈ U' \ w'}

/-- **The values agree.**  An isomorphism of bundles that carries `B` to `B'` and is compatible
with the lifts over an open set holding the marked loops carries values to values, also to those of
the same loops in another region. -/
theorem isValue_of_isBundleIso {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U' \ (S ∪ w'))}
    (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hT : IsOpen T) (hL : L.IsCompatible L' T τ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    (hmem : ∀ k, D.marked k = true → ∀ t, D.q k t y ∈ T) {v : ℝ} (h : D.IsValue L B y v) :
    (recast D A hD).IsValue L' B' y v := by
  classical
  obtain ⟨p, x, g, R₀, hx, hp, hk, rfl⟩ := h
  obtain ⟨u, hu, hcomp, hcont⟩ := hL
  obtain ⟨p', x', hx', hp', hc'⟩ : ∃ (p' : A.Index × Set (Coord n)) (x' : Coord n),
      A.IsRegularPoint p'.1 x' ∧ ((∃ k, D.marked k = true) → p' ∈ L'.pieces ∧ x' ∈ p'.2) ∧
        A.chart p.1 x = A.chart p'.1 x' := by
    by_cases hm : ∃ k, D.marked k = true
    · obtain ⟨k, hkm⟩ := hm
      obtain ⟨o, ho, z, hz, hoz⟩ := L'.exists_piece _ (marked_mem (recast D A hD) hkm hy 0)
      exact ⟨o, z, ((L'.isOpen_piece o ho).2 z hz).1, fun _ => ⟨ho, hz⟩,
        (hk k).1.trans hoz.symm⟩
    · exact ⟨p, x, hx, fun h => absurd h hm, rfl⟩
  set G := Q.transition p.1 p'.1 x x' * τ p.1 x
  have hrot : IsRotation G := by
    refine ⟨star_mul_gauge hτ hx hx' hc', ?_⟩
    have := congrArg₂ (· * ·) (Q.isRotation p.1 p'.1 x x' hx hx' hc').2 (hτ.2.1 p.1 x hx.1).2
    simp only [G, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul, map_mul] at this ⊢
    simpa using this
  obtain ⟨s, hs, hsm⟩ : ∃ s, LiftsRotation s G ∧
      ((∃ k, D.marked k = true) → s = u p p' x x') := by
    by_cases hm : ∃ k, D.marked k = true
    · obtain ⟨k, hkm⟩ := hm
      exact ⟨_, hu p (hp ⟨k, hkm⟩).1 p' (hp' ⟨k, hkm⟩).1 x (hp ⟨k, hkm⟩).2 x' (hp' ⟨k, hkm⟩).2
        hc'
        (by rw [(hk k).1]; exact hmem k hkm 0), fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := ParallelFrame.exists_lifts hrot
      exact ⟨s, hs, fun h => absurd h hm⟩
  refine ⟨p', x', fun k => s * g k * star s, fun k => G * R₀ k * star G, hx', hp',
    fun k => ⟨hc'.symm.trans (hk k).1, ?_, fun hm => ?_, fun hm => ?_⟩, ?_⟩
  · exact isHolonomy_gauge hτ hc hB' (contMDiff_loop D k y) (loop_closed D k y)
      (fun t => D.regular_q k t y hy) hx hx' (hk k).1 (hc'.symm.trans (hk k).1) (hk k).2.1
  · simp only [hsm ⟨k, hm⟩]
    exact isSpinHolonomy_gauge hτ hc hB hB' hT hu hcomp hcont (contMDiff_loop D k y)
      (loop_closed D k y) (marked_mem D hm hy) (hmem k hm) (hp ⟨k, hm⟩).1 (hp' ⟨k, hm⟩).1
      (hp ⟨k, hm⟩).2 (hp' ⟨k, hm⟩).2 (hk k).1 (hc'.symm.trans (hk k).1) ((hk k).2.2.1 hm)
  · simp only [(hk k).2.2.2 hm, mul_one, (ParallelFrame.unit_mul_star hs.1).1]
  · exact (D.invariant_h s G hs g R₀).symm

variable (hD) in
/-- **The cylinder functions agree**, also for another region. -/
theorem eval_recast {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U' \ (S ∪ w'))}
    (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hT : IsOpen T) (hL : L.IsCompatible L' T τ)
    (hmem : ∀ k, D.marked k = true → ∀ t y, ‖y‖ ≤ 1 → D.q k t y ∈ T) :
    (recast D A hD).eval L' B' = D.eval L B := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : ‖y‖ ≤ 1
  swap
  · have h0 := hμ y (hr.le.trans (not_le.1 hy).le)
    exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  by_cases hne : 0 < D.l ∨ ∃ i x, A.IsRegularPoint i x
  · obtain ⟨v, hv, -⟩ := existsUnique_isValue D L hB hy hne
    rw [value_eq_of_isValue D L hB hy hv, value_eq_of_isValue (recast D A hD) L' hB' hy
      (isValue_of_isBundleIso hτ hc hB hB' hT hL hy (fun k hk t => hmem k hk t y hy) hv)]
    rfl
  · have h0 {U w : Set M} (D : CylinderDatum A U w) {P : BifoldBundle A}
        (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) : D.value L B y = 0 := by
      rw [CylinderDatum.value, dif_neg]
      rintro ⟨v, ⟨p, x, g, R₀, hx, -⟩, -⟩
      exact hne (Or.inr ⟨p.1, x, hx⟩)
    rw [h0 D L B, h0 (recast D A hD) L' B', zero_mul, zero_mul]

/-- **The cylinder functions agree.** -/
theorem eval_eq_of_isBundleIso {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}
    (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hT : IsOpen T) (hL : L.IsCompatible L' T τ)
    (hmem : ∀ k, D.marked k = true → ∀ t y, ‖y‖ ≤ 1 → D.q k t y ∈ T) :
    D.eval L B = D.eval L' B' :=
  (eval_recast D.marked_q hτ hc hB hB' hT hL hmem).symm

end GaugeAnalysis

end
