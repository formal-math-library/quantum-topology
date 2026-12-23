/-
The real part of the holonomy around a loop in a lift.
-/
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.GaugeAnalysis.WebValueFamily
import Canon.Lemmas.FurtherTheorems.DottedFoams.BallCover
import Canon.Lemmas.FurtherTheorems.DottedFoams.LoopMonodromy

/-!
# The trace of the holonomy around a loop

The real part of the holonomy of a connection around a loop, in a lift of the bundle to `SU(2)`, is
a smooth function of the connection which depends on the connection and the lift near the loop only,
up to isomorphism.  Around a loop that links a disc in a ball it changes sign when the lift over the
ball less the disc is exchanged for the other one: it is a section of the real line bundle of a dot.

## Main definitions

* `FurtherTheorems.DottedFoams.loopTrace`: the real part of the holonomy.
* `FurtherTheorems.DottedFoams.openForm`: restriction of connection forms to an open set.
* `FurtherTheorems.DottedFoams.LinksDisc`: loops that run once around a disc.

## Main results

* `FurtherTheorems.DottedFoams.contDiff_loopTrace`: smoothness along families.
* `FurtherTheorems.DottedFoams.loopTrace_eq_of_iso`: invariance.
* `FurtherTheorems.DottedFoams.loopTrace_eq_neg`: the change of sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FarTopology.Excision

noncomputable section

namespace FurtherTheorems.DottedFoams

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R R' : Set M}

open Classical in
/-- The real part of the holonomy of `B` around the loop `c` in the lift `L`. -/
def loopTrace (L : SpinLift P R) (B : FrameOneForm A) (c : ℝ → M) : ℝ :=
  if h : ∃ v : ℍ[ℝ], ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x = c 0 ∧ IsSpinHolonomy L B c p x v
  then h.choose.re else 0

variable [IsManifold I ∞ M] {L : SpinLift P R} {L' : SpinLift Q R'} {B B' : FrameOneForm A}
  {c : ℝ → M}

/-- It is read from the holonomy in any frame. -/
theorem loopTrace_eq (hB : P.IsConnection B) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hper : c (2 * Real.pi) = c 0) (hcR : ∀ t, c t ∈ R) {p : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) (hpx : A.chart p.1 x = c 0) {v : ℍ[ℝ]}
    (h : IsSpinHolonomy L B c p x v) : loopTrace L B c = v.re := by
  have hex : ∃ v : ℍ[ℝ], ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x = c 0 ∧
    IsSpinHolonomy L B c p x v := ⟨v, p, hp, x, hx, hpx, h⟩
  obtain ⟨q, hq, y, hy, hqy, h'⟩ := hex.choose_spec
  rw [loopTrace, dif_pos hex]
  have := FrameSystem.IsEndpoint.unique (F := spinFrames L) ((isSpinHolonomy_iff hq).1 h')
    (FrameSystem.IsEndpoint.change (F := spinFrames L) (j := ⟨q, hq⟩) ((isSpinHolonomy_iff hp).1 h)
      Real.two_pi_pos.le hper hx hpx hy hqy)
    (isPotential_spinPotential L hB) hc Real.two_pi_pos.le hper
    (fun t _ => by
      obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (hcR t)
      exact ⟨⟨o, ho⟩, z, hz, hoz⟩) hy hqy
  rw [this]
  exact CylinderExamples.re_conj (L.liftsRotation p hp q hq x hx y hy (hpx.trans hqy.symm)).1 v

/-- The holonomy exists. -/
theorem exists_spinHolonomy (hB : P.IsConnection B) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcR : ∀ t, c t ∈ R) {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n}
    (hx : x ∈ p.2) (hpx : A.chart p.1 x = c 0) : ∃ v, IsSpinHolonomy L B c p x v := by
  obtain ⟨v, hv⟩ := FrameSystem.exists_endpoint (F := spinFrames L) (i := ⟨p, hp⟩)
    (isPotential_spinPotential L hB) hc (b := 2 * Real.pi) (a := 0) Real.two_pi_pos.le
    (fun t _ => by
      obtain ⟨q, hq, z, hz, hqz⟩ := L.exists_piece _ (hcR t)
      exact ⟨⟨q, hq⟩, z, hz, hqz⟩) hx hpx
  exact ⟨v, (isSpinHolonomy_iff hp).2 hv⟩

/-- **Smoothness** along families of connections. -/
theorem contDiff_loopTrace {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {Bf : Z → FrameOneForm A} (hBc : ∀ z, P.IsConnection (Bf z))
    (hBs : IsSmoothFormFamily Bf) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : c (2 * Real.pi) = c 0)
    (hcR : ∀ t, c t ∈ R) : ContDiff ℝ ∞ fun z => loopTrace L (Bf z) c := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  obtain ⟨p, hp, x₀, hx₀, hpx₀⟩ := L.exists_piece _ (hcR 0)
  have hα : ∀ o : L.pieces, ContDiffOn ℝ ∞
      (fun r : Z × Coord n => spinPotential L (Bf r.1) o r.2) (univ ×ˢ (spinFrames L).dom o) :=
    fun o => (contDiff_const (c := ParallelFrame.spinCLM)).contDiffOn.clm_comp
      ((contDiffOn_formPotential (Z := Z × Coord n) (B := fun r => Bf r.1) (f := Prod.snd)
        fun μ => hBs o.1.1 μ).mono fun r hr =>
          ⟨trivial, ((L.isOpen_piece o.1 o.2).2 r.2 hr.2).1.1⟩)
  have hq : ContMDiff 𝓘(ℝ, ℝ × Z) I ∞ fun r : ℝ × Z => c r.1 := hc.comp contDiff_fst.contMDiff
  obtain ⟨a', ha', b', hb', W, u, hW, hzW, -, hu, hu1⟩ :=
    FrameSystem.exists_transportFamily (F := spinFrames L) (q := fun r : ℝ × Z => c r.1)
      (α := fun z => spinPotential L (Bf z)) (fun z => isPotential_spinPotential L (hBc z)) hα hq
      Real.two_pi_pos.le (x₀ := z₀) (fun t _ => by
        obtain ⟨o, ho, r, hr, hor⟩ := L.exists_piece _ (hcR t)
        exact ⟨⟨o, ho⟩, r, hr, hor⟩) (i₀ := ⟨p, hp⟩) (y₀ := fun _ => x₀) isOpen_univ (mem_univ _)
      contDiffOn_const fun _ _ => ⟨hx₀, hpx₀⟩
  have hval : ∀ z ∈ W, loopTrace L (Bf z) c = (u z (2 * Real.pi) ⟨p, hp⟩ x₀).re := fun z hz =>
    loopTrace_eq (hBc z) hc hper hcR hp hx₀ hpx₀ ((isSpinHolonomy_iff hp).2
      ⟨u z, (hu.1 z hz).1.mono ha'.le hb'.le, hu1 z hz, rfl⟩)
  obtain ⟨V, τ, hVo, hxV, hVd, himo, hτ, hτs⟩ :=
    (spinFrames L).exists_inverse ⟨p, hp⟩ x₀ hx₀
  have hqx : c (2 * Real.pi) ∈ A.chart p.1 '' V := ⟨_, hxV, hpx₀.trans hper.symm⟩
  have hd := hu.2 ⟨p, hp⟩ (fun r => τ (c r.1)) (2 * Real.pi) z₀
    ⟨by linarith [Real.two_pi_pos], hb'⟩ hzW
    (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hqx)).comp
      (2 * Real.pi, z₀) (hq _))) (by
      filter_upwards [(himo.preimage hq.continuous).mem_nhds hqx] with r ⟨z, hz, hzr⟩
      have e : τ (c r.1) = z := by rw [← hτ z hz, hzr]
      exact ⟨e ▸ hVd hz, e ▸ hzr⟩)
  have e : τ (c (2 * Real.pi)) = x₀ := by
    rw [hper, ← hpx₀]
    exact hτ _ hxV
  refine ((CylinderExamples.contDiff_re.contDiffAt.comp z₀ (hd.comp z₀
    (f := fun z => ((2 * Real.pi : ℝ), z))
    (contDiffAt_const.prodMk contDiffAt_id)))).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hzW] with z hz
  simp only [Function.comp_apply, e, hval z hz]

/-! ### Restriction to open parts -/

variable {O : Opens M} (hO : Disjoint (O : Set M) S)

open Classical in
/-- The restriction of a connection form to an open part off the singular set. -/
def openForm (B : FrameOneForm A) : FrameOneForm (openAtlas A O hO) := fun a x μ =>
  if x ∈ Patch.dom a then B (Patch.index a) x μ else 0

variable {hO}

/-- On a patch the form is unchanged. -/
theorem openForm_apply {a : Patch A O} {x : Coord n} (hx : x ∈ a.dom) :
    openForm hO B a x = B a.index x := by
  funext μ
  exact if_pos hx

/-- The restriction of a connection is a connection. -/
theorem isConnection_openForm (hB : P.IsConnection B) :
    (openBundle hO P).IsConnection (openForm hO B) := by
  refine ⟨fun a μ => ?_, fun a x hx => ?_, fun a x μ => ?_, fun a b U ψ h r hr _ μ => ?_⟩
  · exact ((hB.1 (Patch.index a) μ).mono fun x hx => (Patch.mem_dom a x hx).1.1).congr
      fun x hx => congrFun (openForm_apply hx) μ
  · funext μ
    exact if_neg hx
  · unfold openForm
    split_ifs
    · exact hB.2.2.1 _ _ _
    · rw [FlatModel.star_zero_end, neg_zero]
  · have h' := isLift_of_openAtlas h
    rw [openForm_apply (h.2.1 hr), openForm_apply (h.2.2.1 hr)]
    exact hB.2.2.2 _ _ U ψ h' r hr (Patch.mem_dom a r (h.2.1 hr)).1.2 μ

/-- Holonomy restricts. -/
theorem isSpinHolonomy_openLift {c : ℝ → O} {a : Patch A O} {x : Coord n} {v : ℍ[ℝ]}
    (h : IsSpinHolonomy L B (fun t => (c t : M)) (pieceAround L a) x v) :
    IsSpinHolonomy (openLift hO L) (openForm hO B) c (a, a.dom) x v := by
  obtain ⟨u, h0, h1, h2, h3⟩ := h
  refine ⟨fun t q y => u t (pieceAround L q.1) y, h0, h1, ?_, ?_⟩
  · rintro t ht _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ y hy z hz e e'
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L hb
    obtain ⟨b1', b2', b3'⟩ := pieceAround_spec L hb'
    exact h2 t ht _ b1 _ b1' y (b3 hy) z (b3' hz)
      (by rw [b2, ← b.coe_chart hy]; exact congrArg Subtype.val e)
      (by rw [b2', ← b'.coe_chart hz]; exact congrArg Subtype.val e')
  · rintro s₁ s₂ _ γ ⟨b, hb, rfl⟩ hs₁ hs₂ hγ hl
    obtain ⟨b1, b2, b3⟩ := pieceAround_spec L hb
    obtain ⟨h4, h5⟩ := h3 s₁ s₂ _ γ b1 hs₁ hs₂ hγ fun t ht => ⟨b3 (hl t ht).1, by
      rw [b2, ← b.coe_chart (hl t ht).1]; exact congrArg Subtype.val (hl t ht).2⟩
    refine ⟨h4, fun t ht => ?_⟩
    have := h5 t ht
    rw [b2] at this
    simpa only [openForm_apply (hl t (Ioo_subset_Icc_self ht)).1] using this

/-- The trace of the holonomy around a loop in an open part. -/
theorem loopTrace_openLift (hB : P.IsConnection B) {c : ℝ → O} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hper : c (2 * Real.pi) = c 0) (hcR : ∀ t, (c t : M) ∈ R) :
    loopTrace (openLift hO L) (openForm hO B) c = loopTrace L B fun t => (c t : M) := by
  have hc' : ContMDiff 𝓘(ℝ) I ∞ fun t => (c t : M) := contMDiff_subtype_val.comp hc
  obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece _ (hcR 0)
  obtain ⟨a, ha, hxa, had⟩ := exists_patch (O := O) ((L.isOpen_piece p hp).2 x hx).1
    (hpx ▸ (c 0).2) ((L.isOpen_piece p hp).1.mem_nhds hx)
  have ha' : ∃ p ∈ L.pieces, p.1 = a.index ∧ a.dom ⊆ p.2 := ⟨p, hp, ha.symm, had⟩
  obtain ⟨a1, a2, a3⟩ := pieceAround_spec L ha'
  have hax : A.chart (pieceAround L a).1 x = c 0 := by rw [a2, ha, hpx]
  obtain ⟨v, hv⟩ := exists_spinHolonomy hB hc' hcR a1 (a3 hxa) hax
  rw [loopTrace_eq hB hc' (congrArg Subtype.val hper) hcR a1 (a3 hxa) hax hv]
  refine loopTrace_eq (L := openLift hO L) (p := (a, a.dom)) (isConnection_openForm hB) hc hper hcR
    ⟨a, ha', rfl⟩ hxa (Subtype.ext ?_) (isSpinHolonomy_openLift hv)
  exact (a.coe_chart hxa).trans (by rw [ha, hpx])

/-- **Invariance.**  The trace depends on the connection and the lift near the loop only, up to
isomorphism. -/
theorem loopTrace_eq_of_iso {τ : FrameZeroForm A} (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hO : Disjoint (O : Set M) S) (hR : IsOpen R)
    (h₁ : ∀ i, ContDiffOn ℝ ∞ (τ i) (A.domain i ∩ A.chart i ⁻¹' O))
    (h₂ : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → IsRotation (τ i x) ∧
      ∀ μ, B' i x μ * τ i x = τ i x * B i x μ - pderiv μ (τ i) x)
    (h₃ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      A.chart i x ∈ O → Q.transition i j x y * τ i x = τ j y * P.transition i j x y)
    (h₄ : L.IsCompatible L' (O ∩ R) τ) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hper : c (2 * Real.pi) = c 0) (hcO : ∀ t, c t ∈ O) (hcR : ∀ t, c t ∈ R)
    (hcR' : ∀ t, c t ∈ R') : loopTrace L B c = loopTrace L' B' c := by
  let c' : ℝ → O := fun t => ⟨c t, hcO t⟩
  have hc' : ContMDiff 𝓘(ℝ) I ∞ c' := fun t => (ContMDiffAt.subtypeVal_comp_iff O c' t).1 (hc t)
  have hper' : c' (2 * Real.pi) = c' 0 := Subtype.ext hper
  rw [← loopTrace_openLift (hO := hO) hB hc' hper' hcR,
    ← loopTrace_openLift (hO := hO) hB' hc' hper' hcR']
  have hiso : (openBundle hO P).IsBundleIso (openBundle hO Q) fun a => τ (Patch.index a) := by
    refine ⟨fun a => (h₁ _).mono fun x hx => ⟨(Patch.mem_dom a x hx).1.1, (Patch.mem_dom a x hx).2⟩,
      fun a x hx => (h₂ _ x (Patch.mem_dom a x hx).1.1 (Patch.mem_dom a x hx).2).1,
      fun a b x y hx hy e => h₃ _ _ x y (Patch.mem_dom a x hx.1).1 (Patch.mem_dom b y hy.1).1
        ((Patch.chart_eq_chart_iff a b hx.1 hy.1).1 e) (Patch.mem_dom a x hx.1).2⟩
  have hcar : Carries (fun a => τ (Patch.index a)) (openForm hO B) (openForm hO B') :=
    fun a x hx μ => by
      rw [openForm_apply hx, openForm_apply hx]
      exact (h₂ _ x (Patch.mem_dom a x hx).1.1 (Patch.mem_dom a x hx).2).2 μ
  obtain ⟨u, hu, hcomp, hcont⟩ := isCompatible_openLift (hO := hO) (T := R) (by rwa [inter_comm])
  obtain ⟨p, hp, x, hx, hpx⟩ := (openLift hO L).exists_piece (c' 0) (hcR 0)
  obtain ⟨q, hq, y, hy, hqy⟩ := (openLift hO L').exists_piece (c' 0) (hcR' 0)
  obtain ⟨v, hv⟩ := exists_spinHolonomy (isConnection_openForm hB) hc' hcR hp hx hpx
  have hv' := isSpinHolonomy_gauge hiso hcar (isConnection_openForm hB) (isConnection_openForm hB')
    (hR.preimage continuous_subtype_val) hu hcomp hcont hc' hper' hcR hcR hp hq hx hy hpx hqy hv
  rw [loopTrace_eq (isConnection_openForm hB) hc' hper' hcR hp hx hpx hv,
    loopTrace_eq (isConnection_openForm hB') hc' hper' hcR' hq hy hqy hv']
  exact (CylinderExamples.re_conj (hu p hp q hq x hx y hy (hpx.trans hqy.symm)
    (hpx ▸ hcR 0)).1 v).symm

/-! ### Loops around a disc -/

variable [FiniteDimensional ℝ E] {D : Set M} (hD : IsOpen D)
  (h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥D) (hS : ∀ z, (h z : M) ∈ S ↔ z.1 2 = 0 ∧ z.1 3 = 0)

/-- The loop runs once around the disc: half a turn through the angle `0` and half a turn through
the angle `π`. -/
def LinksDisc (c : ℝ → offDisc hD h hS) : Prop :=
  (∀ t ∈ Icc 0 Real.pi, ballCoord hD h hS (c t) ∈ slitBall 1) ∧
    (∀ t ∈ Icc Real.pi (2 * Real.pi), ballCoord hD h hS (c t) ∈ slitBall (-1)) ∧
      0 < (ballCoord hD h hS (c 0)).2.im ∧ (ballCoord hD h hS (c Real.pi)).2.im < 0

variable {hD h hS}

/-- **The trace changes sign** when a lift over the ball less the disc is exchanged for one that is
not isomorphic to it. -/
theorem loopTrace_eq_neg {L L' : SpinLift P (D \ S)} (hB : P.IsConnection B)
    {c : ℝ → offDisc hD h hS} (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : c (2 * Real.pi) = c 0)
    (hl : LinksDisc hD h hS c) (hL : ¬ L.IsCompatible L' (D \ S) fun _ _ => 1) :
    (loopTrace L' B fun t => (c t : M)) = -loopTrace L B fun t => (c t : M) := by
  have hO : Disjoint (offDisc hD h hS : Set M) S := disjoint_left.2 fun _ hm => hm.2
  have hR : ∀ t, (c t : M) ∈ D \ S := fun t => (c t).2
  obtain ⟨σ, hσ, hm⟩ := (discCover hD h hS).exists_isMonodromy (openLift hO L) (openLift hO L')
  rcases hσ with rfl | rfl
  · refine absurd ?_ hL
    have := (isCompatible_openLift_iff (hO := hO) (T := D \ S) (τ := fun _ _ => 1)).1
      ((discCover hD h hS).isCompatible_of_isMonodromy hm)
    rwa [show (offDisc hD h hS : Set M) = D \ S from rfl, inter_self] at this
  obtain ⟨p, hp, x, hx, hpx⟩ := (openLift hO L).exists_piece (c 0) (hR 0)
  obtain ⟨q, hq, y, hy, hqy⟩ := (openLift hO L').exists_piece (c 0) (hR 0)
  obtain ⟨v, hv⟩ := exists_spinHolonomy (isConnection_openForm hB) hc hR hp hx hpx
  obtain ⟨v', hv'⟩ := exists_spinHolonomy (isConnection_openForm hB) hc hR hq hy hqy
  have hb : ∀ t, ballCoord hD h hS (c t) ∈ productBall := fun t =>
    ((range_ballCoord hD h hS).subset ⟨_, rfl⟩).1
  have key := (discCover hD h hS).re_eq_of_isMonodromy hm (Or.inr rfl) (isConnection_openForm hB) hc
    hper (s := Real.pi) ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ hl.1 hl.2.1
    ⟨hb 0, by simpa using hl.2.2.1⟩ ⟨hb _, by simpa using hl.2.2.2⟩ hp hq hx hy hpx hqy hv hv'
  rw [← loopTrace_openLift (hO := hO) hB hc hper hR, ← loopTrace_openLift (hO := hO) hB hc hper hR,
    loopTrace_eq (isConnection_openForm hB) hc hper hR hp hx hpx hv,
    loopTrace_eq (isConnection_openForm hB) hc hper hR hq hy hqy hv', key, neg_one_mul]

end FurtherTheorems.DottedFoams

end
