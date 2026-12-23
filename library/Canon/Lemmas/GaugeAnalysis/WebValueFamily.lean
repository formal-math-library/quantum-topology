/-
Holonomies and values of cylinder data along smooth families of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# Values along families

Along a smooth family of connections the holonomies around the loops of a cylinder datum, read in
one frame near a point of the disc, are smooth in the parameter and the point, and so is the value.

## Main definitions

* `GaugeAnalysis.HolonomyFamily`: the holonomies near a parameter and a point.

## Main results

* `GaugeAnalysis.exists_holonomyFamily`: they exist.
* `GaugeAnalysis.HolonomyFamily.value_eq`, `GaugeAnalysis.contDiffAt_value`: the value.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A family of forms is smooth in the parameter and the point. -/
def IsSmoothFormFamily (Bf : Z → FrameOneForm A) : Prop :=
  ∀ i μ, ContDiffOn ℝ ∞ (fun p : Z × Coord n => Bf p.1 i p.2 μ) (univ ×ˢ A.domain i)

omit [IsManifold I ∞ M] in
/-- An affine family of forms is smooth. -/
theorem isSmoothFormFamily_affine {N : ℕ} {B : FrameOneForm A} {b : Fin N → FrameOneForm A}
    (hB : P.IsConnection B) (hb : ∀ k, P.IsOneForm (b k)) :
    IsSmoothFormFamily fun s : Fin N → ℝ => B + ∑ k, s k • b k := by
  intro i μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  exact ((hB.1 i μ).comp contDiffOn_snd fun p hp => hp.2).add (ContDiffOn.sum fun k _ =>
    ((contDiff_apply ℝ ℝ k).comp contDiff_fst).contDiffOn.smul
      (((hb k).1 i μ).comp contDiffOn_snd fun p hp => hp.2))

omit [IsManifold I ∞ M] in
/-- A line of forms is smooth. -/
theorem isSmoothFormFamily_line {B b : FrameOneForm A} (hB : P.IsConnection B)
    (hb : P.IsOneForm b) : IsSmoothFormFamily fun s : ℝ => B + s • b := fun i μ => by
  simp only [Pi.add_apply, Pi.smul_apply]
  exact ((hB.1 i μ).comp contDiffOn_snd fun p hp => hp.2).add
    (contDiff_fst.contDiffOn.smul ((hb.1 i μ).comp contDiffOn_snd fun p hp => hp.2))

variable (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w))) (Bf : Z → FrameOneForm A)

/-- The transports of rotations around the loops near a parameter and a point of the disc from one
frame over their common start, and the holonomies in the lift there. -/
structure HolonomyFamily (z₀ : Z) (y₀ : EuclideanSpace ℝ (Fin 2)) where
  /-- The earliest time. -/
  a : ℝ
  /-- The latest time. -/
  b : ℝ
  /-- The times extend below `0`. -/
  a_neg : a < 0
  /-- The times extend beyond a period. -/
  lt_b : 2 * Real.pi < b
  /-- The parameters and points. -/
  dom : Set (Z × EuclideanSpace ℝ (Fin 2))
  /-- They form an open set. -/
  isOpen_dom : IsOpen dom
  /-- It holds the given ones. -/
  mem_dom : (z₀, y₀) ∈ dom
  /-- The points lie in the disc. -/
  norm_lt : ∀ x ∈ dom, ‖x.2‖ < 1
  /-- The chart of the base frames. -/
  piece : A.Index × Set (Coord n)
  /-- The base frames. -/
  base : EuclideanSpace ℝ (Fin 2) → Coord n
  /-- They are smooth. -/
  contDiffAt_base : ∀ x ∈ dom, ContDiffAt ℝ ∞ base x.2
  /-- They are regular. -/
  regular_base : ∀ x ∈ dom, A.IsRegularPoint piece.1 (base x.2)
  /-- They lie in the lift if a loop is marked. -/
  piece_mem : ∀ x ∈ dom, (∃ k, D.marked k = true) → piece ∈ L.pieces ∧ base x.2 ∈ piece.2
  /-- They lie over the starts of the loops. -/
  chart_base : ∀ x ∈ dom, ∀ k, A.chart piece.1 (base x.2) = D.q k 0 x.2
  /-- The transports. -/
  transport : Fin D.l → Z × EuclideanSpace ℝ (Fin 2) → ℝ → A.Index → Coord n → End3
  /-- They form smooth families. -/
  isFamily : ∀ k, (rotationFrames P).IsTransportFamily (fun x => formPotential (Bf x.1))
    (fun p : ℝ × (Z × EuclideanSpace ℝ (Fin 2)) => D.q k p.1 p.2.2) a b dom (transport k)
  /-- They start at `1`. -/
  transport_base : ∀ k, ∀ x ∈ dom, transport k x 0 piece.1 (base x.2) = 1
  /-- The holonomies in the lift. -/
  spin : Fin D.l → Z × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]
  /-- They are holonomies in the lift for marked loops and `1` for the others. -/
  isSpin : ∀ k, ∀ x ∈ dom,
    (D.marked k = true → IsSpinHolonomy L (Bf x.1) (fun t => D.q k t x.2) piece (base x.2)
      (spin k x)) ∧ (D.marked k = false → spin k x = 1)
  /-- They are smooth. -/
  contDiffOn_spin : ∀ k, ContDiffOn ℝ ∞ (spin k) dom

variable {D L Bf}

namespace HolonomyFamily

variable {z₀ : Z} {y₀ : EuclideanSpace ℝ (Fin 2)} (h : HolonomyFamily D L Bf z₀ y₀)

/-- The holonomies of rotations of the family. -/
def rot (k : Fin D.l) (x : Z × EuclideanSpace ℝ (Fin 2)) : End3 :=
  h.transport k x (2 * Real.pi) h.piece.1 (h.base x.2)

/-- The holonomies of the family. -/
def pair (x : Z × EuclideanSpace ℝ (Fin 2)) : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3) :=
  (fun k => h.spin k x, fun k => h.rot k x)

/-- The rotations of the family are holonomies. -/
theorem isHolonomy_rot (k : Fin D.l) {x : Z × EuclideanSpace ℝ (Fin 2)} (hx : x ∈ h.dom) :
    IsHolonomy P (Bf x.1) (fun t => D.q k t x.2) h.piece.1 (h.base x.2) (h.rot k x) :=
  isHolonomy_iff.2 ⟨_, ((h.isFamily k).1 x hx).1.mono h.a_neg.le h.lt_b.le,
    h.transport_base k x hx, rfl⟩

/-- The rotations of the family are smooth. -/
theorem contDiffOn_rot (k : Fin D.l) : ContDiffOn ℝ ∞ (h.rot k) h.dom := fun x hx => by
  have hγ : ∀ᶠ p in 𝓝 ((2 * Real.pi : ℝ), x), p.2 ∈ h.dom :=
    continuousAt_snd.eventually (h.isOpen_dom.mem_nhds hx)
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A (h.regular_base x hx)
  set q : ℝ × (Z × EuclideanSpace ℝ (Fin 2)) → M := fun p => D.q k p.1 p.2.2
  have hq : ContMDiff 𝓘(ℝ, ℝ × (Z × EuclideanSpace ℝ (Fin 2))) I ∞ q :=
    (D.contMDiff_q k).comp (contDiff_fst.prodMk contDiff_snd.snd).contMDiff
  have hqx : q (2 * Real.pi, x) ∈ A.chart h.piece.1 '' V :=
    ⟨_, hxV, (h.chart_base x hx k).trans (loop_closed D k x.2).symm⟩
  have hu := (h.isFamily k).2 h.piece.1 (fun p => τ (q p)) (2 * Real.pi) x
    ⟨by linarith [h.a_neg, Real.two_pi_pos], h.lt_b⟩ hx
    (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hqx)).comp _ (hq _))) (by
      filter_upwards [(himo.preimage hq.continuous).mem_nhds hqx] with p ⟨r, hr, hrp⟩
      simp only [← hrp, hτ r hr]
      exact ⟨hVreg hr, hrp⟩)
  refine ContDiffAt.contDiffWithinAt ?_
  refine (hu.comp x (f := fun x => ((2 * Real.pi : ℝ), x))
    (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen_dom.mem_nhds hx,
    ((h.contDiffAt_base x hx).continuousAt.comp continuousAt_snd).preimage_mem_nhds
      (hVo.mem_nhds hxV)] with x' hx' hV'
  have e : τ (q (2 * Real.pi, x')) = h.base x'.2 := by
    simp only [q, loop_closed, ← h.chart_base x' hx' k]
    exact hτ _ hV'
  simp only [Function.comp_apply, rot, e]

/-- The holonomies of the family are smooth. -/
theorem contDiffOn_pair : ContDiffOn ℝ ∞ h.pair h.dom :=
  (contDiffOn_pi.2 h.contDiffOn_spin).prodMk (contDiffOn_pi.2 h.contDiffOn_rot)

/-- **The value along the family.** -/
theorem value_eq (hBc : ∀ z, P.IsConnection (Bf z)) {x : Z × EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ h.dom) : D.value L (Bf x.1) x.2 = D.h (h.pair x) :=
  value_eq_of_isValue D L (hBc x.1) (h.norm_lt x hx).le
    ⟨h.piece, h.base x.2, fun k => h.spin k x, fun k => h.rot k x, h.regular_base x hx,
      h.piece_mem x hx, fun k => ⟨h.chart_base x hx k, h.isHolonomy_rot k hx, h.isSpin k x hx⟩,
      rfl⟩

end HolonomyFamily

variable [FiniteDimensional ℝ Z] (hBc : ∀ z, P.IsConnection (Bf z))
  (hBs : IsSmoothFormFamily Bf)

include hBc hBs in
/-- **The holonomies near a parameter and a point of the disc.** -/
theorem exists_holonomyFamily (z₀ : Z) {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : ‖y₀‖ < 1)
    (hl : 0 < D.l) : Nonempty (HolonomyFamily D L Bf z₀ y₀) := by
  classical
  set X := Z × EuclideanSpace ℝ (Fin 2)
  set k₀ : Fin D.l := ⟨0, hl⟩
  obtain ⟨p, x₀, hx₀, hp₀, hc₀⟩ := exists_baseFrame D L hy₀.le k₀
  obtain ⟨V₁, τ, hV₁o, hxV₁, hV₁reg, -, hτ, hτs⟩ := exists_chartInverse A hx₀
  obtain ⟨V, hVo, hxV, hVV₁, hVp⟩ : ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ V₁ ∧
      ((∃ k, D.marked k = true) → p ∈ L.pieces ∧ V ⊆ p.2) := by
    by_cases hm : ∃ k, D.marked k = true
    · exact ⟨V₁ ∩ p.2, hV₁o.inter (L.isOpen_piece p (hp₀ hm).1).1, ⟨hxV₁, (hp₀ hm).2⟩,
        inter_subset_left, fun _ => ⟨(hp₀ hm).1, inter_subset_right⟩⟩
    · exact ⟨V₁, hV₁o, hxV₁, subset_rfl, fun h => absurd h hm⟩
  have himo : IsOpen (A.chart p.1 '' V) :=
    A.isOpen_image _ _ hVo fun r hr => (hV₁reg (hVV₁ hr)).1
  set q : Fin D.l → ℝ × X → M := fun k r => D.q k r.1 r.2.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × X) I ∞ (q k) := fun k =>
    (D.contMDiff_q k).comp (contDiff_fst.prodMk contDiff_snd.snd).contMDiff
  have hq0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun y => D.q k₀ 0 y :=
    (D.contMDiff_q k₀).comp (contDiff_const.prodMk contDiff_id).contMDiff
  set base : EuclideanSpace ℝ (Fin 2) → Coord n := fun y => τ (D.q k₀ 0 y)
  set W₀ : Set X := {x | ‖x.2‖ < 1} ∩ (fun x => D.q k₀ 0 x.2) ⁻¹' (A.chart p.1 '' V)
  have hW₀ : IsOpen W₀ := (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
    (himo.preimage (hq0.continuous.comp continuous_snd))
  have hmem : (z₀, y₀) ∈ W₀ := ⟨hy₀, x₀, hxV, hc₀ k₀⟩
  have hbaseV : ∀ x ∈ W₀, base x.2 ∈ V ∧ A.chart p.1 (base x.2) = D.q k₀ 0 x.2 := by
    rintro x ⟨-, r, hr, hrx⟩
    simp only [base, ← hrx, hτ r (hVV₁ hr)]
    exact ⟨hr, trivial⟩
  have hcb : ∀ x ∈ W₀, ∀ k, A.chart p.1 (base x.2) = D.q k 0 x.2 := fun x hx k =>
    (hbaseV x hx).2.trans (loop_base D k₀ k hx.1.le)
  have hbs : ∀ x ∈ W₀, ContDiffAt ℝ ∞ base x.2 := fun x hx =>
    contMDiffAt_iff_contDiffAt.1 (((hτs.mono (image_mono hVV₁)).contMDiffAt
      (himo.mem_nhds hx.2)).comp x.2 (hq0 x.2))
  have hbon : ContDiffOn ℝ ∞ (fun x : X => base x.2) W₀ := fun x hx =>
    ((hbs x hx).comp x contDiffAt_snd).contDiffWithinAt
  have hrotα : ∀ i, ContDiffOn ℝ ∞ (fun r : X × Coord n => formPotential (Bf r.1.1) i r.2)
      (univ ×ˢ (rotationFrames P).dom i) := fun i =>
    contDiffOn_formPotential (Z := X × Coord n) (B := fun r => Bf r.1.1) (f := Prod.snd) fun μ =>
      (hBs i μ).comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn
        fun r hr => ⟨trivial, hr.2.1⟩
  choose a ha b hb W u hW hxW hWW hu hu1 using fun k =>
    FrameSystem.exists_transportFamily (F := rotationFrames P) (q := q k)
      (α := fun x : X => formPotential (Bf x.1)) (fun x => isPotential_formPotential (hBc x.1))
      hrotα (hq k) Real.two_pi_pos.le (x₀ := (z₀, y₀))
      (fun t _ => exists_isRegularPoint A (D.regular_q k t y₀ hy₀.le)) (i₀ := p.1) hW₀ hmem hbon
      fun x hx => ⟨hV₁reg (hVV₁ (hbaseV x hx).1), hcb x hx k⟩
  have hspin : ∀ k, ∃ (Wk : Set X) (g : X → ℍ[ℝ]), IsOpen Wk ∧ (z₀, y₀) ∈ Wk ∧ Wk ⊆ W₀ ∧
      (∀ x ∈ Wk, (D.marked k = true →
        IsSpinHolonomy L (Bf x.1) (fun t => D.q k t x.2) p (base x.2) (g x)) ∧
          (D.marked k = false → g x = 1)) ∧ ContDiffOn ℝ ∞ g Wk := by
    intro k
    cases hk : D.marked k
    · exact ⟨W₀, fun _ => 1, hW₀, hmem, subset_rfl, fun x _ => ⟨fun h => absurd h (by simp),
        fun _ => rfl⟩, contDiffOn_const⟩
    obtain ⟨hp, hVp'⟩ := hVp ⟨k, hk⟩
    have hspinα : ∀ o : L.pieces, ContDiffOn ℝ ∞
        (fun r : X × Coord n => spinPotential L (Bf r.1.1) o r.2)
        (univ ×ˢ (spinFrames L).dom o) := fun o =>
      (contDiff_const (c := FarTopology.Excision.ParallelFrame.spinCLM)).contDiffOn.clm_comp
        ((hrotα o.1.1).mono fun r hr =>
          ⟨trivial, ((L.isOpen_piece o.1 o.2).2 r.2 hr.2).1⟩)
    obtain ⟨a', ha', b', hb', W', v, hW', hxW', hW'W, hv, hv1⟩ :=
      FrameSystem.exists_transportFamily (F := spinFrames L) (q := q k)
        (α := fun x : X => spinPotential L (Bf x.1))
        (fun x => isPotential_spinPotential L (hBc x.1))
        hspinα (hq k) Real.two_pi_pos.le (x₀ := (z₀, y₀))
        (fun t _ => by
          obtain ⟨o, ho, r, hr, hor⟩ := L.exists_piece _ (marked_mem D hk hy₀.le t)
          exact ⟨⟨o, ho⟩, r, hr, hor⟩) (i₀ := ⟨p, hp⟩) hW₀ hmem hbon
        fun x hx => ⟨hVp' (hbaseV x hx).1, hcb x hx k⟩
    refine ⟨W', fun x => v x (2 * Real.pi) ⟨p, hp⟩ (base x.2), hW', hxW', hW'W,
      fun x hx => ⟨fun _ => (isSpinHolonomy_iff hp).2 ⟨_, (hv.1 x hx).1.mono ha'.le hb'.le,
        hv1 x hx, rfl⟩, fun h => absurd h (by simp)⟩, fun x hx => ContDiffAt.contDiffWithinAt ?_⟩
    have hcl : ∀ x' ∈ W₀, q k (2 * Real.pi, x') = A.chart p.1 (base x'.2) := fun x' hx' =>
      (loop_closed D k x'.2).trans (hcb x' hx' k).symm
    have hqx : q k (2 * Real.pi, x) ∈ A.chart p.1 '' V :=
      ⟨_, (hbaseV x (hW'W hx)).1, (hcl x (hW'W hx)).symm⟩
    have hd := hv.2 ⟨p, hp⟩ (fun r => τ (q k r)) (2 * Real.pi) x
      ⟨by linarith [Real.two_pi_pos], hb'⟩ hx
      (contMDiffAt_iff_contDiffAt.1 (((hτs.mono (image_mono hVV₁)).contMDiffAt
        (himo.mem_nhds hqx)).comp _ (hq k _))) (by
      filter_upwards [(himo.preimage (hq k).continuous).mem_nhds hqx] with r ⟨z, hz, hzr⟩
      simp only [← hzr, hτ z (hVV₁ hz)]
      exact ⟨hVp' hz, rfl⟩)
    refine (hd.comp x (f := fun x => ((2 * Real.pi : ℝ), x))
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq ?_
    filter_upwards [hW'.mem_nhds hx] with x' hx'
    have e : τ (q k (2 * Real.pi, x')) = base x'.2 := by
      rw [hcl x' (hW'W hx')]
      exact hτ _ (hVV₁ (hbaseV x' (hW'W hx')).1)
    simp only [Function.comp_apply, e]
  choose Ws g hWs hxWs hWsW hg hgs using hspin
  have : Nonempty (Fin D.l) := ⟨k₀⟩
  set a₀ := Finset.univ.sup' Finset.univ_nonempty a
  set b₀ := Finset.univ.inf' Finset.univ_nonempty b
  set O : Set X := (⋂ k, W k) ∩ ⋂ k, Ws k
  have hO : ∀ x ∈ O, ∀ k, x ∈ W k ∧ x ∈ Ws k := fun x hx k =>
    ⟨mem_iInter.1 hx.1 k, mem_iInter.1 hx.2 k⟩
  have hO₀ : ∀ x ∈ O, x ∈ W₀ := fun x hx => hWW k₀ (hO x hx k₀).1
  exact ⟨{
    a := a₀
    b := b₀
    a_neg := (Finset.sup'_lt_iff _).2 fun k _ => ha k
    lt_b := (Finset.lt_inf'_iff _).2 fun k _ => hb k
    dom := O
    isOpen_dom := (isOpen_iInter_of_finite hW).inter (isOpen_iInter_of_finite hWs)
    mem_dom := ⟨mem_iInter.2 hxW, mem_iInter.2 hxWs⟩
    norm_lt := fun x hx => (hO₀ x hx).1
    piece := p
    base := base
    contDiffAt_base := fun x hx => hbs x (hO₀ x hx)
    regular_base := fun x hx => hV₁reg (hVV₁ (hbaseV x (hO₀ x hx)).1)
    piece_mem := fun x hx hm => ⟨(hVp hm).1, (hVp hm).2 (hbaseV x (hO₀ x hx)).1⟩
    chart_base := fun x hx => hcb x (hO₀ x hx)
    transport := u
    isFamily := fun k => ⟨fun x hx =>
        ⟨((hu k).1 x (hO x hx k).1).1.mono (Finset.le_sup' a (Finset.mem_univ k))
          (Finset.inf'_le b (Finset.mem_univ k)), fun t ht => ((hu k).1 x (hO x hx k).1).2 t
            ⟨(Finset.le_sup' a (Finset.mem_univ k)).trans ht.1,
              ht.2.trans (Finset.inf'_le b (Finset.mem_univ k))⟩⟩,
      fun i γ t x ht hx => (hu k).2 i γ t x ⟨(Finset.le_sup' a (Finset.mem_univ k)).trans_lt ht.1,
        ht.2.trans_le (Finset.inf'_le b (Finset.mem_univ k))⟩ (hO x hx k).1⟩
    transport_base := fun k x hx => hu1 k x (hO x hx k).1
    spin := g
    isSpin := fun k x hx => hg k x (hO x hx k).2
    contDiffOn_spin := fun k => (hgs k).mono fun x hx => (hO x hx k).2 }⟩

include hBc hBs in
/-- **The value is smooth** in the parameter and the point inside the disc. -/
theorem contDiffAt_value (z₀ : Z) {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : ‖y₀‖ < 1) :
    ContDiffAt ℝ ∞ (fun x : Z × EuclideanSpace ℝ (Fin 2) => D.value L (Bf x.1) x.2) (z₀, y₀) := by
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    have hv : ∀ (z : Z) (y : EuclideanSpace ℝ (Fin 2)),
        D.value L (Bf z) y = D.value L (Bf z₀) y₀ := fun z y => by
      have he : D.IsValue L (Bf z) y = D.IsValue L (Bf z₀) y₀ := by
        ext v
        simp only [CylinderDatum.IsValue, IsEmpty.forall_iff]
      unfold CylinderDatum.value
      generalize D.IsValue L (Bf z) y = ok at he ⊢
      subst he
      rfl
    simp only [hv]
    exact contDiffAt_const
  obtain ⟨h⟩ := exists_holonomyFamily (L := L) hBc hBs z₀ hy₀ hl
  exact ((D.contDiff_h.comp_contDiffOn h.contDiffOn_pair).contDiffAt
    (h.isOpen_dom.mem_nhds h.mem_dom)).congr_of_eventuallyEq (eventually_of_mem
      (h.isOpen_dom.mem_nhds h.mem_dom) fun x hx => h.value_eq hBc hx)

end GaugeAnalysis

end
