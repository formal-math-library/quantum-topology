/-
Functions of loops are limits of official cylinder functions.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OffCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact

/-!
# Functions of loops as limits of cylinder functions

For flat loops off the curve and an invariant function `h` of as many quaternions, the derivative
of `h` of the transports in a frame of the lift is the limit of the derivatives of official
cylinder functions: those on thin solid tori round the loops.

## Main results

* `FurtherProofs.InstantonKnot.value_markedDatum`: the value of an official cylinder datum.
* `FurtherProofs.InstantonKnot.exists_seq_cylinderDatum`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace MeasureTheory InstantonWeb
open InstantonFloer.Closed (OrientedFrame Form CylinderData)
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {w : Set M}

/-- Cylinder data of the manifold with solid tori off the curve are official data, with the
holonomy of each loop taken in the lift. -/
def markedDatum (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (D : CylinderData M)
    (hD : ∀ j t y, ‖y‖ ≤ 1 → D.q j t y ∉ w) : CylinderDatum A univ w where
  l := D.l
  q := D.q
  marked _ := true
  h v := D.h v.1
  μ := D.μ
  contMDiff_q := D.contMDiff_q
  periodic_q := D.periodic_q
  immersion_q := D.immersion_q
  regular_q _ _ _ _ := notMem_empty _
  marked_q j t y _ hy := ⟨mem_univ _, hD j t y hy⟩
  base_q j j' y hy := by
    obtain ⟨η, hη, h⟩ := D.base_q
    refine Quotient.sound ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_fst.tendsto ((0 : ℝ), y)).eventually (Metric.closedBall_mem_nhds 0 hη))]
      with p hp hp'
    exact h j j' p.1 p.2 (by simpa using hp') hp
  contDiff_h := D.contDiff_h.comp contDiff_fst
  invariant_h g R hgR u v := D.invariant_h g u hgR.1
  contDiff_μ := D.contDiff_μ
  nonneg_μ := D.nonneg_μ
  support_μ := D.support_μ
  integral_μ := D.integral_μ

/-- Solid tori in an open subset as solid tori in the manifold. -/
def pushData {U : Opens M} (D : CylinderData U) : CylinderData M where
  l := D.l
  q j t y := D.q j t y
  h := D.h
  μ := D.μ
  contMDiff_q j := contMDiff_subtype_val.comp (D.contMDiff_q j)
  periodic_q j y t := congrArg Subtype.val (D.periodic_q j y t)
  immersion_q j t y hy := by
    have h := mfderiv_comp (t, y) (contMDiff_subtype_val.mdifferentiableAt
      (x := (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q j p.1 p.2) (t, y)) one_ne_zero)
        ((D.contMDiff_q j).mdifferentiableAt (x := (t, y)) (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      Function.Injective L) h).mpr (D.immersion_q j t y hy)
  base_q := D.base_q.imp fun η h => ⟨h.1, fun j k t y ht hy =>
    congrArg Subtype.val (h.2 j k t y ht hy)⟩
  contDiff_h := D.contDiff_h
  invariant_h := D.invariant_h
  contDiff_μ := D.contDiff_μ
  nonneg_μ := D.nonneg_μ
  support_μ := D.support_μ
  integral_μ := D.integral_μ

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : BifoldBundle A} (hw : IsClosed w) {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)

/-- Forms read in a frame of the lift depend linearly on the form. -/
theorem LiftFrame.read_add_smul {U : Opens M} {L : SpinLift P U} (σ : LiftFrame L)
    (B b : FrameOneForm A) (s : ℝ) :
    σ.read e (B + s • b) = σ.read e B + s • σ.read e b := by
  funext a u
  simp only [LiftFrame.read, ← FarTopology.Excision.ParallelFrame.spinCLM_apply, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, smul_add, Finset.sum_add_distrib, mul_add, add_mul,
    smul_comm _ s, ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc]

/-- A line of connections in a frame of the lift. -/
theorem LiftFrame.form_add_smul {U : Opens M} {L : SpinLift P U} (σ : LiftFrame L)
    (B b : FrameOneForm A) (s : ℝ) :
    σ.form e (B + s • b) = σ.form e B + s • σ.read e b := by
  funext a u
  simp only [LiftFrame.form, σ.read_add_smul e, Pi.add_apply, Pi.smul_apply]
  exact add_right_comm _ _ _

variable {hw} in
/-- **The value of an official datum** is the function of the transports in a frame of the lift. -/
theorem value_markedDatum {B : FrameOneForm A} (hB : P.IsConnection B) (D : CylinderData M)
    (hD : ∀ j t y, ‖y‖ ≤ 1 → D.q j t y ∉ w) [Nonempty (offCurve hw)]
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {c : Fin D.l → ℝ → offCurve hw}
    (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j)) (hcq : ∀ j t, (c j t : M) = D.q j t y) :
    (markedDatum A D hD).value L B y = D.h fun j =>
      curveTransport (openFrame e _) (σ.form e B) (c j) (2 * Real.pi) := by
  obtain ⟨p, hp, x, hx, hpx⟩ : ∃ p ∈ L.pieces, ∃ x ∈ p.2, ∀ k, A.chart p.1 x = D.q k 0 y := by
    rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
    · obtain ⟨u⟩ := ‹Nonempty (offCurve hw)›
      obtain ⟨p, hp, x, hx, -⟩ := L.exists_piece u u.2
      exact ⟨p, hp, x, hx, fun k => hl.elim k⟩
    · obtain ⟨p, hp, x, hx, h⟩ := L.exists_piece (c k₀ 0) (c k₀ 0).2
      obtain ⟨η, hη, hb⟩ := D.base_q
      exact ⟨p, hp, x, hx, fun k => h.trans ((hcq k₀ 0).trans
        (hb k₀ k 0 y (by simpa using hη.le) hy))⟩
  have hreg := ((L.isOpen_piece p hp).2 x hx).1
  choose R hR using fun k => GaugeAnalysis.exists_isHolonomy (markedDatum A D hD) hB k hy hreg (hpx k)
  refine (GaugeAnalysis.value_eq_of_isValue (markedDatum A D hD) L hB hy ⟨p, x, _, R, hreg,
    fun _ => ⟨hp, hx⟩, fun k => ⟨hpx k, hR k, fun _ => ?_,
      fun h => absurd h (by simp [markedDatum])⟩, rfl⟩).trans
        (D.invariant_h _ _ (σ.norm_eq_one p hp x hx))
  have hper : D.q k (2 * Real.pi) y = D.q k 0 y := by simpa using D.periodic_q k y 0
  have h := (isSpinHolonomy_iff e σ (hc k) (Subtype.ext ((hcq k _).trans
    (hper.trans (hcq k 0).symm))) hp hx ((hpx k).trans (hcq k 0).symm) hB _).2 rfl
  rw [show (fun t => (c k t : M)) = fun t => D.q k t y from funext (hcq k)] at h
  exact h

variable {hw} in
/-- **Thin tori.**  For flat loops off the curve and an invariant function `h` of as many
quaternions, official cylinder functions have derivatives that tend to the derivative of `h` of
the transports in a frame of the lift, at all connections and in all directions, with one bound.
They are constant at last near each connection near whose transports `h` is constant.  All loops
take their holonomy in the lift. -/
theorem exists_seq_cylinderDatum [CompactSpace M] [T2Space M] {l : ℕ} {x₀ : offCurve hw}
    {c : Fin l → ℝ → offCurve hw} (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (q : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖q‖ = 1 → h (fun j => q * v j * star q) = h v) :
    ∃ D : ℕ → CylinderDatum A univ w, (∀ n k, (D n).marked k = true) ∧
      (∀ B b, P.IsConnection B → P.IsOneForm b →
        Tendsto (fun n => deriv (fun s : ℝ => (D n).eval L (B + s • b)) 0) atTop
          (𝓝 (loopVariation (openFrame e _) h c (σ.form e B) (σ.read e b)))) ∧
      (∃ K : ℝ, ∀ n B b (R : ℝ), P.IsConnection B → P.IsOneForm b →
        (∀ a u, ‖σ.read e b a u‖ ≤ R) →
          |deriv (fun s : ℝ => (D n).eval L (B + s • b)) 0| ≤ K * R) ∧
      ∀ B₀, P.IsConnection B₀ → ∀ {r : ℝ},
        (∀ᶠ v in 𝓝 fun j => curveTransport (openFrame e _) (σ.form e B₀) (c j) 1, h v = r) →
          ∃ ε > 0, ∀ᶠ n in atTop, ∀ B, P.IsConnection B →
            (∀ a u, ‖σ.read e (B - B₀) a u‖ ≤ ε) → (D n).eval L B = r := by
  have : Nonempty (offCurve hw) := ⟨x₀⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyCompactSpace (offCurve hw) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨D, h1, ⟨K, hK⟩, h2⟩ := exists_seq_cylinderData (openFrame e (offCurve hw)) hc hh hinv
  have hD : ∀ n j t y, ‖y‖ ≤ 1 → (pushData (D n)).q j t y ∉ w := fun n j t y _ =>
    (mem_offCurve hw).1 ((D n).q j t y).2
  have heval : ∀ n B, P.IsConnection B → (markedDatum A (pushData (D n)) (hD n)).eval L B =
      (D n).eval (openFrame e _) (σ.form e B) := fun n B hB => by
    have hF := isConnection_form e σ hB
    rw [CylinderData.eval_eq_loopHolonomy _ (D n) 0 hF]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : ‖y‖ ≤ 1
    · refine congrArg (· * (D n).μ y) ?_
      rw [(loopHolonomy_eq _ (D n) hF hF y).1]
      exact value_markedDatum e σ hB _ _ hy (fun j => contMDiff_line (D n) j y) fun j t => rfl
    · simp [density_eq_zero (D n) hy, markedDatum, pushData]
  have hderiv : ∀ n B b, P.IsConnection B → P.IsOneForm b →
      deriv (fun s : ℝ => (markedDatum A (pushData (D n)) (hD n)).eval L (B + s • b)) 0 =
        deriv (fun s : ℝ => (D n).eval (openFrame e _) (σ.form e B + s • σ.read e b)) 0 :=
    fun n B b hB hb => congrArg (deriv · 0) (funext fun s => by
      rw [heval n _ (GaugeAnalysis.isConnection_line hB hb s), σ.form_add_smul])
  refine ⟨fun n => markedDatum A (pushData (D n)) (hD n), fun _ _ => rfl, fun B b hB hb => ?_,
    ⟨K, fun n B b R hB hb hR => ?_⟩, fun B₀ hB₀ r h0 => ?_⟩
  · simp only [fun n => hderiv n B b hB hb]
    exact h1 _ _ (isConnection_form e σ hB) (isConnection_read e σ hb)
  · exact (congrArg abs (hderiv n B b hB hb)).trans_le (hK n _ _ R (isConnection_form e σ hB)
      (isConnection_read e σ hb) ((norm_nonneg _).trans (hR 0 x₀)) hR)
  · obtain ⟨ε, hε, h3⟩ := h2 _ (isConnection_form e σ hB₀) h0
    refine ⟨ε, hε, h3.mono fun n hn B hB hBε =>
      (heval n B hB).trans (hn _ (isConnection_form e σ hB) ?_)⟩
    have h4 := σ.form_add_smul e B₀ (B - B₀) 1
    rw [one_smul, add_sub_cancel, one_smul] at h4
    rwa [h4, add_sub_cancel_left]

end FurtherProofs.InstantonKnot
